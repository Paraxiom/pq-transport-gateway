//! The gateway's request to the key manager stays where `qkd.vendor_api`
//! points. A key manager (or whatever answers on its port) that replies with
//! a redirect must not send the request, the API key and the gateway's trust
//! in the answer to another address.

use base64::engine::general_purpose::STANDARD as B64;
use base64::Engine as _;
use httpmock::prelude::*;
use pq_qkd_proxy::{ProxyConfig, QkdClient};
use serde_json::json;

#[tokio::test]
async fn a_redirect_from_the_key_manager_is_not_followed() {
    let elsewhere = MockServer::start_async().await;
    // The first route that matches takes the request: the one that asks for
    // the API key comes first.
    let with_api_key = elsewhere
        .mock_async(|when, then| {
            when.path_contains("/api/v1/keys/")
                .header("X-API-Key", "the-key-manager-secret");
            then.status(200).json_body(json!({
                "keys": [{ "key_ID": "from-elsewhere", "key": B64.encode([0x11u8; 32]) }]
            }));
        })
        .await;
    let without_api_key = elsewhere
        .mock_async(|when, then| {
            when.path_contains("/api/v1/keys/");
            then.status(200).json_body(json!({
                "keys": [{ "key_ID": "from-elsewhere", "key": B64.encode([0x11u8; 32]) }]
            }));
        })
        .await;

    let kme = MockServer::start_async().await;
    kme.mock_async(|when, then| {
        when.method(POST)
            .path("/api/v1/keys/default-slave/enc_keys");
        then.status(307).header(
            "Location",
            elsewhere.url("/api/v1/keys/default-slave/enc_keys"),
        );
    })
    .await;

    let mut config = ProxyConfig::default();
    config.qkd.vendor_api = kme.url("");
    config.qkd.vendor_api_key = Some("the-key-manager-secret".to_string());
    let client = QkdClient::new(&config).unwrap();

    let got = client.get_key(32).await;
    let went_elsewhere = with_api_key.hits_async().await + without_api_key.hits_async().await;
    assert_eq!(
        went_elsewhere,
        0,
        "the key request followed a redirect to another address (with the API key: {}), and the \
         gateway took what came back as a QKD key: {:?}",
        with_api_key.hits_async().await > 0,
        got.as_ref()
            .map(|k| k.key_id().to_string())
            .map_err(|e| e.to_string())
    );
    assert!(got.is_err(), "a redirect is not a key");
}
