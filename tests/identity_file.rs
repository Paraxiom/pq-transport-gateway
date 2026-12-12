//! The identity file holds the gateway's long-term secret keys. It must be
//! private from the moment it exists, not from a moment later, and writing it
//! must not go through whatever already sits at its temporary name.

use pq_qkd_proxy::PqKeyExchange;
use std::os::unix::fs::PermissionsExt;
use std::process::Command;

fn temp_dir(what: &str) -> std::path::PathBuf {
    let dir = std::env::temp_dir().join(format!("pqtg-identity-{what}-{}", uuid::Uuid::new_v4()));
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

/// Runs `--generate-keys` with a file size limit of zero and umask 022, so
/// the write of the secret keys fails right after the file was created. What
/// is left shows the mode the file was created with: the mode it has while
/// the keys are being written.
#[test]
fn the_identity_file_is_private_from_the_moment_it_is_created() {
    let dir = temp_dir("mode");
    let out = Command::new("sh")
        .arg("-c")
        .arg("umask 022; trap '' XFSZ; ulimit -f 0; exec \"$0\" --generate-keys")
        .arg(env!("CARGO_BIN_EXE_pq-qkd-proxy"))
        .env("PQTG_IDENTITY_KEY", dir.join("proxy.key"))
        .output()
        .unwrap();
    assert!(
        !out.status.success(),
        "with a file size limit of zero the keys cannot have been written"
    );
    for name in ["proxy.key.tmp", "proxy.key"] {
        let path = dir.join(name);
        if let Ok(meta) = std::fs::metadata(&path) {
            let mode = meta.permissions().mode() & 0o777;
            assert_eq!(
                mode & 0o077,
                0,
                "{name} was created with mode {mode:o}: until the mode is corrected, another \
                 account can open the file that receives the secret keys"
            );
        }
    }
    assert!(
        !dir.join("proxy.key").exists(),
        "a save that failed left an identity file"
    );
    std::fs::remove_dir_all(dir).ok();
}

#[test]
fn saving_an_identity_does_not_write_through_a_link_at_its_temporary_name() {
    let dir = temp_dir("link");
    let elsewhere = dir.join("elsewhere");
    std::os::unix::fs::symlink(&elsewhere, dir.join("proxy.key.tmp")).unwrap();

    let identity = PqKeyExchange::new().unwrap();
    let saved = identity.save(dir.join("proxy.key"));

    assert!(
        !elsewhere.exists(),
        "the secret keys were written through the link, into {}",
        elsewhere.display()
    );
    saved.expect("a leftover at the temporary name does not stop a save");
    {
        let meta = std::fs::symlink_metadata(dir.join("proxy.key")).unwrap();
        assert!(
            meta.file_type().is_file(),
            "the identity is not a regular file"
        );
        assert_eq!(meta.permissions().mode() & 0o777, 0o600);
        assert!(PqKeyExchange::load_if_present(dir.join("proxy.key"))
            .unwrap()
            .is_some());
        assert!(
            std::fs::symlink_metadata(dir.join("proxy.key.tmp")).is_err(),
            "the temporary file is gone after a save"
        );
    }
    std::fs::remove_dir_all(dir).ok();
}
