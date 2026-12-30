"""Turns NIST's 2012 GCM test files (CAVS 14.0) into ACVP's prompt and expectedResults form.

Usage: python3 -I gcm-from-cavs.py <gcmEncryptExtIV256.rsp> <gcmDecrypt256.rsp> <output directory>

Every case is carried over, also those PQTG cannot express: acvp-symmetric leaves those out and
counts them. Needed because the AES-GCM example set in usnistgov/ACVP-Server is AES-128 only.
"""
import json, os, re, sys

enc, dec, out = sys.argv[1:]
prompt, expected, tc = [], [], 0
for path, direction in ((enc, "encrypt"), (dec, "decrypt")):
    params, case, group = {}, None, None

    def finish():
        if case is None:
            return
        want = {"tcId": case["tcId"]}
        ask = {"tcId": case["tcId"], "key": case["Key"], "iv": case["IV"], "aad": case["AAD"]}
        if direction == "encrypt":
            ask["pt"] = case["PT"]
            want.update(ct=case["CT"], tag=case["Tag"])
        else:
            ask.update(ct=case["CT"], tag=case["Tag"])
            want.update({"testPassed": False} if "FAIL" in case else {"pt": case["PT"]})
        prompt[-1]["tests"].append(ask)
        expected[-1]["tests"].append(want)

    for line in open(path, encoding="ascii"):
        line = line.strip()
        m = re.fullmatch(r"\[(\w+) = (\d+)\]", line)
        if m:
            finish()
            case, group = None, None
            params[m[1]] = int(m[2])
        elif line == "FAIL":
            case["FAIL"] = True
        elif " =" in line and not line.startswith("#"):
            name, value = (s.strip() for s in line.split("=", 1))
            if name == "Count":
                finish()
                if group is None:
                    group = len(prompt) + 1
                    prompt.append({"tgId": group, "testType": "AFT", "direction": direction,
                                   "keyLen": params["Keylen"], "ivLen": params["IVlen"],
                                   "ivGen": "external", "payloadLen": params["PTlen"],
                                   "aadLen": params["AADlen"], "tagLen": params["Taglen"], "tests": []})
                    expected.append({"tgId": group, "tests": []})
                tc += 1
                case = {"tcId": tc}
            else:
                case[name] = value
    finish()

os.makedirs(out, exist_ok=True)
head = {"vsId": 0, "algorithm": "ACVP-AES-GCM", "revision": "1.0", "isSample": False}
for name, groups in (("prompt.json", prompt), ("expectedResults.json", expected)):
    with open(os.path.join(out, name), "w") as f:
        json.dump({**head, "testGroups": groups}, f)
