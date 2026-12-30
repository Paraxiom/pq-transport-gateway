"use strict";
// Every value from the log is written with textContent, never as markup.
const $ = id => document.getElementById(id);
const el = (tag, cls, text) => { const e = document.createElement(tag); if (cls) e.className = cls;
  if (text !== undefined) e.textContent = text; return e; };

// ── Two languages ─────────────────────────────────────────────────────────
// The page is written in English and the gateway's log is in English. These
// two lists are the French for both: one line per sentence, the English as
// the page or the log has it, then the French. A {name} stands for whatever
// is there (a client, a number, a key's identifier) and is carried over as it
// is. What has no line is shown as it was written. A test in src/console.rs
// reads both lists: it fails when a text of the page, or a sentence the
// console builds from the log, has no line.
//
// The page's own words.
const FR_PAGE = [
  ["PQTG console", "Console PQTG"],
  ["post-quantum transport gateway", "passerelle de transport postquantique"],
  ["still here", "toujours là"],
  ["reading the log, quietly", "lecture du journal, en silence"],
  ["Language", "Langue"],
  ["Display mode", "Mode d'affichage"],
  ["Day", "Jour"],
  ["Dark", "Sombre"],
  ["Overview", "Vue d'ensemble"],
  ["Diagram", "Schéma"],
  ["What this gateway is connected to right now, as its log shows it. A line is drawn for each link the log has seen: a tunnel, or sessions that deliver keys.", "Ce à quoi cette passerelle est reliée en ce moment, selon son journal. Une ligne est tracée pour chaque lien que le journal a vu : un tunnel, ou des sessions qui remettent des clés."],
  ["The names of places and of the key manager are given to this page when it starts. The addresses, the clients, the algorithms and the states are read from the log. What the application received is the application's own account, read from a file.", "Les noms des lieux et du gestionnaire de clés sont donnés à cette page à son démarrage. Les adresses, les clients, les algorithmes et les états sont lus dans le journal. Ce que l'application a reçu est le relevé de l'application elle-même, lu dans un fichier."],
  ["seen from {address}", "vu depuis {address}"],
  ["device", "appareil"],
  ["tunnel client {id}", "client du tunnel {id}"],
  ["the gateway sees it at {address}", "la passerelle le voit à {address}"],
  ["application behind the tunnel", "application derrière le tunnel"],
  ["received {ago}", "reçu {ago}"],
  ["The application's file cannot be read ({error}).", "Le fichier de l'application ne peut pas être lu ({error})."],
  ["post-quantum tunnel", "tunnel postquantique"],
  ["open since {time}", "ouvert depuis {time}"],
  ["closed at {time}: {up} bytes from the device, {down} bytes to it", "fermé à {time} : {up} octets venus de l'appareil, {down} octets vers lui"],
  ["ended at {time}: {error}", "terminé à {time} : {error}"],
  ["key delivery (wire 4.0)", "remise de clés (wire 4.0)"],
  ["last session {time} · {n} key(s) delivered", "dernière session {time} · {n} clé(s) remise(s)"],
  ["ALARM: {kinds}", "ALARME : {kinds}"],
  ["PQTG gateway", "passerelle PQTG"],
  ["{n} tunnel(s) open", "{n} tunnel(s) ouvert(s)"],
  ["ETSI GS QKD 014 · {n} key(s) taken", "ETSI GS QKD 014 · {n} clé(s) prise(s)"],
  ["not described to this page", "non décrit à cette page"],
  ["No device seen since the last start.", "Aucun appareil vu depuis le dernier démarrage."],
  ["Live", "En direct"],
  ["This page reads the log of one gateway. The gateway lets in the clients its file lists, takes keys from its key manager and hands them to those clients.", "Cette page lit le journal d'une seule passerelle. La passerelle laisse entrer les clients inscrits dans son fichier, prend des clés chez son gestionnaire de clés et les remet à ces clients."],
  ["This page reads the logs of two gateways, one per site: {a} and {b}. Each card says what that gateway did last, step by step.", "Cette page lit les journaux de deux passerelles, une par site : {a} et {b}. Chaque carte dit ce que cette passerelle vient de faire, étape par étape."],
  ["Between a client and a gateway only signed hellos, which carry a key's name, and sealed messages cross. The link between the two key managers is not seen from this page: only what each gateway got from its own.", "Entre un client et une passerelle ne passent que des hellos signés, qui portent le nom d'une clé, et des messages scellés. Le lien entre les deux gestionnaires de clés n'est pas vu de cette page : seulement ce que chaque passerelle a obtenu du sien."],
  ["gave a key at {time}", "a donné une clé à {time}"],
  ["ALARM at {time}: it had no key to give ({kind})", "ALARME à {time} : il n'avait pas de clé à donner ({kind})"],
  ["no key asked of it yet", "aucune clé demandée pour l'instant"],
  ["{n} session(s) · {k} key(s) delivered · {r} refused", "{n} session(s) · {k} clé(s) remise(s) · {r} refus"],
  ["last refusal", "dernier refus"],
  ["algorithms", "algorithmes"],
  ["key exchange {kem} · signature {sig}", "échange de clés {kem} · signature {sig}"],
  ["What just happened", "Ce qui vient de se passer"],
  ["No session yet.", "Aucune session pour l'instant."],
  ["{time} · {client} with the gateway of {site}", "{time} · {client} avec la passerelle de {site}"],
  ["{time} · {client} with this gateway", "{time} · {client} avec cette passerelle"],
  ["{client} showed its key. The gateway knew it, and they agreed on suite {suite} ({algorithms}).", "{client} a présenté sa clé. La passerelle l'a reconnue, et ils ont convenu de la suite {suite} ({algorithms})."],
  ["The gateway took key {id} from its key manager and named it in its signed answer. The client takes the key of that name from its own key manager: the key itself does not cross.", "La passerelle a pris la clé {id} chez son gestionnaire de clés et l'a nommée dans sa réponse signée. Le client prend la clé de ce nom chez son propre gestionnaire de clés : la clé elle-même ne traverse pas."],
  ["The key manager had no key to give: ALARM ({kinds}).", "Le gestionnaire de clés n'avait pas de clé à donner : ALARME ({kinds})."],
  ["No key from the key manager was mixed into this session.", "Aucune clé du gestionnaire de clés n'a été mêlée à cette session."],
  ["Hybrid session: the post-quantum exchange and that key, mixed into the session's keys.", "Session hybride : l'échange postquantique et cette clé, mêlés dans les clés de la session."],
  ["Post-quantum only session: its keys come from the post-quantum exchange alone.", "Session postquantique seulement : ses clés viennent de l'échange postquantique seul."],
  ["{n} key(s) delivered to the client, sealed under the session's keys.", "{n} clé(s) remise(s) au client, scellée(s) sous les clés de la session."],
  ["The gateway opened the client's sealed requests: both ends held the same session keys, so the same key from their key managers.", "La passerelle a pu ouvrir les demandes scellées du client : les deux bouts tenaient les mêmes clés de session, donc la même clé venue de leurs gestionnaires de clés."],
  ["The gateway opened the client's sealed requests: both ends held the same session keys.", "La passerelle a pu ouvrir les demandes scellées du client : les deux bouts tenaient les mêmes clés de session."],
  ["No key delivered in this session.", "Aucune clé remise dans cette session."],
  ["Inventory", "Inventaire"],
  ["Gateway at a glance", "La passerelle d'un coup d'œil"],
  ["GATEWAY", "PASSERELLE"],
  ["clients", "clients"],
  ["key manager", "gestionnaire de clés"],
  ["gateway", "passerelle"],
  ["sessions agreed", "sessions établies"],
  ["keys delivered", "clés remises"],
  ["keys from the key manager", "clés du gestionnaire de clés"],
  ["sessions post-quantum only", "sessions postquantiques seulement"],
  ["Traffic", "Trafic"],
  ["Traffic on each link", "Trafic sur chaque lien"],
  ["clients ⇄ gateway", "clients ⇄ passerelle"],
  ["gateway ⇄ key manager", "passerelle ⇄ gestionnaire de clés"],
  ["clear", "en clair"],
  ["sealed", "scellé"],
  ["local", "local"],
  ["anyone on the path can read it; it is signed, so no one can change it.", "quiconque est sur le chemin peut le lire; c'est signé, donc personne ne peut le modifier."],
  ["AES-256-GCM under the session's keys: on the path it is noise.", "AES-256-GCM sous les clés de la session : sur le chemin, ce n'est que du bruit."],
  ["between the gateway and the key manager, on this machine.", "entre la passerelle et le gestionnaire de clés, sur cette machine."],
  ["This is the gateway's own record of what it sent and received, not a capture of the wire. A key is shown by its identifier and its length. Its bytes are not in the log, and are shown nowhere.", "C'est le relevé que la passerelle tient elle-même de ce qu'elle a envoyé et reçu, et non une capture du lien. Une clé est désignée par son identifiant et sa longueur. Ses octets ne sont pas dans le journal et ne sont affichés nulle part."],
  ["Clients", "Clients"],
  ["Client", "Client"],
  ["Profile", "Profil"],
  ["Last session", "Dernière session"],
  ["Suite", "Suite"],
  ["Session keys", "Clés de session"],
  ["Sessions", "Sessions"],
  ["Keys delivered", "Clés remises"],
  ["Activity", "Activité"],
  ["Refused", "Refus"],
  ["Alarms", "Alarmes"],
  ["This gateway", "Cette passerelle"],
  ["Cryptographic inventory", "Inventaire cryptographique"],
  ["Algorithm", "Algorithme"],
  ["Does", "Rôle"],
  ["Category", "Catégorie"],
  ["Standard", "Norme"],
  ["Where", "Où"],
  ["What this gateway was set up with and what its sessions agreed, since its last start, as its audit log states it. It is an inventory of what was configured and agreed, not a proof of what runs. An earlier wire version is listed by its handshake signature only. Category is the NIST security category, 1 to 5; a symmetric algorithm has none.", "Ce avec quoi cette passerelle a été configurée et ce dont ses sessions ont convenu depuis son dernier démarrage, selon son journal d'audit. C'est un inventaire de ce qui a été configuré et convenu, et non une preuve de ce qui s'exécute. Une version antérieure du protocole (wire) n'y figure que par la signature de sa poignée de main. La catégorie est la catégorie de sécurité du NIST, de 1 à 5; un algorithme symétrique n'en a pas."],
  ["The same list as a CycloneDX 1.6 file:", "La même liste en fichier CycloneDX 1.6 :"],
  ["The same log gives the same file. It has not been checked against the CycloneDX schema.", "Le même journal donne le même fichier. Il n'a pas été vérifié par rapport au schéma CycloneDX."],
  ["Network: services found by a scan", "Réseau : services trouvés par un balayage"],
  ["No scan is attached. An operator runs nmap on a network they may scan, turns its result into an assessment with paraxiom-cbom (nmap, then assess --json), and starts this console with --network FILE. This page starts no scan.", "Aucun balayage n'est joint. Un opérateur lance nmap sur un réseau qu'il a le droit de balayer, en tire une évaluation avec paraxiom-cbom (nmap, puis assess --json) et démarre cette console avec --network FICHIER. Cette page ne lance aucun balayage."],
  ["Point", "Point"],
  ["Service", "Service"],
  ["Function", "Fonction"],
  ["Shows", "Présente"],
  ["To choose now", "À choisir maintenant"],
  ["Verdict", "Verdict"],
  ["{n} s ago", "il y a {n} s"],
  ["{n} min ago", "il y a {n} min"],
  ["{n} h ago", "il y a {n} h"],
  ["{n} d ago", "il y a {n} j"],
  ["ML-KEM-1024 with ML-DSA-87", "ML-KEM-1024 avec ML-DSA-87"],
  ["ML-KEM-768 with ML-DSA-65", "ML-KEM-768 avec ML-DSA-65"],
  ["ML-KEM-768 with Falcon-512", "ML-KEM-768 avec Falcon-512"],
  ["ML-KEM-1024 with SLH-DSA-SHAKE-256s", "ML-KEM-1024 avec SLH-DSA-SHAKE-256s"],
  ["ML-KEM-768 with SLH-DSA-SHAKE-128f", "ML-KEM-768 avec SLH-DSA-SHAKE-128f"],
  ["ML-KEM-1024 with SLH-DSA-SHAKE-256f", "ML-KEM-1024 avec SLH-DSA-SHAKE-256f"],
  ["with a key from the key manager", "avec une clé du gestionnaire de clés"],
  ["post-quantum only", "postquantique seulement"],
  ["The audit log cannot be read ({error}): {path}", "Le journal d'audit ne peut pas être lu ({error}) : {path}"],
  ["audit_enabled is false in the gateway's configuration: it writes no log, and this page has nothing to show.", "audit_enabled est à false dans la configuration de la passerelle : elle n'écrit aucun journal, et cette page n'a rien à montrer."],
  ["The log holds no start of the gateway yet.", "Le journal ne contient encore aucun démarrage de la passerelle."],
  ["{n} line(s) of the log could not be read.", "{n} ligne(s) du journal n'ont pas pu être lues."],
  ["{n} line(s) of the clients' file were refused at the start: see --print-policy.", "{n} ligne(s) du fichier des clients ont été refusées au démarrage : voir --print-policy."],
  ["no log", "pas de journal"],
  ["not started", "pas démarrée"],
  ["last line {ago}", "dernière ligne {ago}"],
  ["install", "installation"],
  ["listens on", "écoute sur"],
  ["{n} registered", "{n} inscrit(s)"],
  ["up since {time}", "en marche depuis {time}"],
  ["quiet line", "ligne calme"],
  ["{n} session(s) with its key", "{n} session(s) avec sa clé"],
  ["refused {n}", "refus {n}"],
  ["alarms {n}", "alarmes {n}"],
  ["suites", "suites"],
  ["no session yet", "aucune session pour l'instant"],
  ["not in the clients' file", "absent du fichier des clients"],
  ["may ask the key manager", "peut demander au gestionnaire de clés"],
  ["over its limit {n}×", "au-delà de sa limite {n}×"],
  ["none yet", "aucune encore"],
  ["No client of wire 4.0 is registered.", "Aucun client de wire 4.0 n'est inscrit."],
  ["Nothing yet.", "Rien encore."],
  ["{peer}: {reason}", "{peer} : {reason}"],
  ["No refusal since the last start.", "Aucun refus depuis le dernier démarrage."],
  ["No alarm since the last start. Noted without comment.", "Aucune alarme depuis le dernier démarrage. Noté sans commentaire."],
  ["version", "version"],
  ["started", "démarrée"],
  ["handshake key", "clé de poignée de main"],
  ["clients of earlier versions", "clients des versions antérieures"],
  ["connections", "connexions"],
  ["Nothing on this link since the last start.", "Rien sur ce lien depuis le dernier démarrage."],
  ["{n} bytes", "{n} octets"],
  ["Algorithms in the inventory", "Algorithmes dans l'inventaire"],
  ["Post-quantum", "Postquantiques"],
  ["Symmetric", "Symétriques"],
  ["Lowest category among the post-quantum", "Catégorie la plus basse parmi les postquantiques"],
  ["Without a final standard", "Sans norme définitive"],
  ["symmetric", "symétrique"],
  ["The log names no algorithm yet.", "Le journal ne nomme encore aucun algorithme."],
  ["The network assessment cannot be shown ({error}): {path}", "L'évaluation du réseau ne peut pas être affichée ({error}) : {path}"],
  ["Points found", "Points trouvés"],
  ["Critical services", "Services critiques"],
  ["With no cryptography", "Sans cryptographie"],
  ["Signature short of what is asked", "Signature en deçà de ce qui est demandé"],
  ["Meets what is asked", "Répond à ce qui est demandé"],
  ["critical", "critique"],
  ["declared", "déclaré"],
  ["From {source}: what a scan found when it was run, read from a file, not live. Points are named, not addressed. Critical is a judgment by kind of service.", "De {source} : ce qu'un balayage a trouvé lorsqu'il a été lancé, lu dans un fichier et non en direct. Les points sont nommés, sans adresse. « Critique » est un jugement selon le genre de service."],
  ["read from {path} · {n} line(s) since the last start", "lu dans {path} · {n} ligne(s) depuis le dernier démarrage"],
  [" · last number {seq}", " · dernier numéro {seq}"],
  [" · only the end of the file was read", " · seule la fin du fichier a été lue"],
  [" · shown as written: --verify-audit-log checks the chain and the signatures · this page never shows a key, and has not seen one either", " · affiché tel qu'écrit : --verify-audit-log vérifie la chaîne et les signatures · cette page n'affiche jamais de clé, et n'en a jamais vu non plus"],
  ["no access key: open the address the console printed when it started", "pas de clé d'accès : ouvrez l'adresse que la console a affichée à son démarrage"],
  ["the console does not answer", "la console ne répond pas"],
];
// What comes from the log: the console's sentences about its lines
// (src/console.rs), then the gateway's own reasons for a refusal.
const FR_LOG = [
  // The activity.
  ["gateway {version} started on {listen}", "passerelle {version} démarrée sur {listen}"],
  ["{who} agreed a session: {suite}, with a key from the key manager", "{who} a établi une session : {suite}, avec une clé du gestionnaire de clés"],
  ["{who} agreed a session: {suite}, post-quantum only", "{who} a établi une session : {suite}, postquantique seulement"],
  ["{who} was delivered key {id}", "{who} a reçu la clé {id}"],
  ["a key from the key manager was mixed into the session of {who}", "une clé du gestionnaire de clés a été mêlée à la session de {who}"],
  ["{who} refused: {reason}", "{who} refusé : {reason}"],
  ["{who} went over its limit of {n} {what} a minute", "{who} a dépassé sa limite de {n} {what} par minute"],
  ["handshakes", "poignées de main"],
  ["key requests", "demandes de clé"],
  ["alarm: {kind}", "alarme : {kind}"],
  ["tunnel open with {who} (client {id})", "tunnel ouvert avec {who} (client {id})"],
  ["tunnel with {who} closed: {up} bytes from it, {down} bytes to it", "tunnel avec {who} fermé : {up} octets venus de lui, {down} octets vers lui"],
  ["tunnel with {who} ended: {error}", "tunnel avec {who} terminé : {error}"],
  ["tunnel refused to {who}: {reason}", "tunnel refusé à {who} : {reason}"],
  ["relay client {id} is not in the allow-list; refusing before encapsulation", "le client du tunnel {id} n'est pas dans la liste des clients admis; refusé avant l'encapsulation"],
  ["a signing fault: the gateway stops", "une défaillance de signature : la passerelle s'arrête"],
  ["error in {context}: {error}", "erreur dans {context} : {error}"],
  // The traffic.
  ["hello refused", "hello refusé"],
  ["key for a session", "clé pour une session"],
  ["key to deliver", "clé à remettre"],
  ["signed by the client: suites offered, a key share, its public key, the time", "signé par le client : les suites offertes, une part de clé, sa clé publique, l'heure"],
  ["signed by the gateway: suite {suite} chosen, the identifier of a key at the key manager", "signé par la passerelle : suite {suite} choisie, l'identifiant d'une clé chez le gestionnaire de clés"],
  ["signed by the gateway: suite {suite} chosen, no key from the key manager", "signé par la passerelle : suite {suite} choisie, aucune clé du gestionnaire de clés"],
  ["key {id} mixed into the session's keys; its bytes are never shown", "clé {id} mêlée aux clés de la session; ses octets ne sont jamais affichés"],
  ["asks for a key of {n} bytes", "demande une clé de {n} octets"],
  ["key {id} ({n} bytes); its bytes are never shown", "clé {id} ({n} octets); ses octets ne sont jamais affichés"],
  ["carries key {id} ({n} bytes)", "transporte la clé {id} ({n} octets)"],
  // The inventory.
  ["key establishment", "établissement de clé"],
  ["signature", "signature"],
  ["authenticated encryption", "chiffrement authentifié"],
  ["key derivation", "dérivation de clé"],
  ["hash", "hachage"],
  ["no final standard", "aucune norme définitive"],
  ["handshake key of this gateway", "clé de poignée de main de cette passerelle"],
  ["handshake signature of the earlier wire versions", "signature de poignée de main des versions antérieures du protocole (wire)"],
  ["chain of the audit log", "chaîne du journal d'audit"],
  ["checkpoints of the audit log", "points de contrôle du journal d'audit"],
  ["checkpoints of the audit log (the identity's key)", "points de contrôle du journal d'audit (la clé de l'identité)"],
  ["{n} client key(s)", "{n} clé(s) de client"],
  ["suite {name}", "suite {name}"],
  ["every message of a wire 4.0 session", "chaque message d'une session wire 4.0"],
  ["session keys of wire 4.0", "clés de session de wire 4.0"],
  ["handshake transcript of wire 4.0", "transcription de la poignée de main de wire 4.0"],
  // The gateway's reasons for a refusal, as its log has them (src/proxy.rs, src/handshake4.rs).
  ["wire {v}, unauthenticated: {why}", "wire {v}, non authentifié : {why}"],
  ["wire {v}, a registered client: {why}", "wire {v}, un client inscrit : {why}"],
  ["malformed hello: {e}", "hello mal formé : {e}"],
  ["the hello is addressed to another gateway, or to this one for another purpose", "le hello est adressé à une autre passerelle, ou à celle-ci pour un autre usage"],
  ["no line of this client says tunnel=yes", "aucune ligne de ce client ne dit tunnel=yes"],
  ["the client's key is not registered", "la clé du client n'est pas inscrite"],
  ["the client's policy does not sign with {alg}", "la politique du client ne signe pas avec {alg}"],
  ["the key may not name this SAE ID", "la clé ne peut pas nommer cet identifiant SAE"],
  ["the offer: {why}", "l'offre : {why}"],
  ["the suite {suite} is retired by order {n} of the root and refused from now on, and the hello can have no other", "la suite {suite} est retirée par l'ordre {n} de la racine et refusée désormais, et le hello ne peut en avoir d'autre"],
  ["the hello's signature does not verify", "la signature du hello n'est pas valide"],
  ["the hello's time is {n} s from the server's clock", "l'heure du hello est à {n} s de l'horloge du serveur"],
  ["the hello was already admitted", "le hello a déjà été admis"],
  ["the replay guard is full", "la garde contre le rejeu est pleine"],
];
// In French a colon and a closing guillemet take a space that does not break.
const FRENCH = new Map([...FR_PAGE, ...FR_LOG].map(([en, fr]) => [en, fr.replace(/ ([:»])/g, "\u00a0$1").replace(/« /g, "«\u00a0")]));
const fillIn = (s, a) => s.replace(/\{(\w+)\}/g, (whole, name) => a && name in a ? String(a[name]) : whole);
let lang = "en";
// The page's own words, by their English: T(sentence, {n: 3}).
const T = (s, a) => fillIn(lang === "fr" && FRENCH.has(s) ? FRENCH.get(s) : s, a);
// A sentence from the log or from the console's reading of it. In English it
// is shown as written. In French, the line it matches: its own line, or a
// pattern of the second list, those that begin with fixed words first. What a
// {name} stood for is looked up the same way, and carried over as it is when
// nothing matches. A long text is never matched: it is shown as written.
const PATTERNS = FR_LOG.filter(([en]) => en.includes("{")).sort(([a], [b]) => a.startsWith("{") - b.startsWith("{")).map(([en]) => { const names = [];
  const source = en.split(/\{(\w+)\}/).map((part, i) => i % 2 ? (names.push(part), "(.*?)") : part.replace(/[.*+?^${}()|[\]\\]/g, "\\$&")).join("");
  return [new RegExp("^" + source + "$"), names, en]; });
function said(s) {
  if (lang !== "fr" || typeof s !== "string" || s.length > 600) return s;
  if (FRENCH.has(s)) return FRENCH.get(s);
  for (const [re, names, en] of PATTERNS) { const m = re.exec(s);
    if (m) { const a = {}; names.forEach((name, i) => { a[name] = said(m[i + 1]); }); return fillIn(FRENCH.get(en), a); } }
  return s;
}

const clock = when => { const d = new Date(when); return isNaN(d) ? "" : d.toLocaleTimeString(lang === "fr" ? "fr" : [], {hour12: false}); };
const ago = when => { const s = Math.round((Date.now() - new Date(when)) / 1000);
  if (isNaN(s)) return ""; if (s < 60) return T("{n} s ago", {n: s}); if (s < 3600) return T("{n} min ago", {n: Math.round(s / 60)});
  if (s < 86400) return T("{n} h ago", {n: Math.round(s / 3600)}); return T("{n} d ago", {n: Math.round(s / 86400)}); };
const SUITES = {"std-5": "ML-KEM-1024 with ML-DSA-87", "std-3": "ML-KEM-768 with ML-DSA-65", "compact": "ML-KEM-768 with Falcon-512",
  "hash-5": "ML-KEM-1024 with SLH-DSA-SHAKE-256s", "hash-1": "ML-KEM-768 with SLH-DSA-SHAKE-128f",
  "hash-5f": "ML-KEM-1024 with SLH-DSA-SHAKE-256f"};
const suiteName = name => SUITES[name] ? said(SUITES[name]) : "";
// A suite's two algorithms, each by the name people say. ML-DSA is the
// standard (FIPS 204) made from Dilithium, and is still called that.
// SLH-DSA is the standard (FIPS 205) made from SPHINCS+.
const SUITE_PARTS = {"std-5": ["ML-KEM-1024", "ML-DSA-87 (Dilithium)"], "std-3": ["ML-KEM-768", "ML-DSA-65 (Dilithium)"], "compact": ["ML-KEM-768", "Falcon-512"],
  "hash-5": ["ML-KEM-1024", "SLH-DSA-SHAKE-256s (SPHINCS+)"], "hash-1": ["ML-KEM-768", "SLH-DSA-SHAKE-128f (SPHINCS+)"],
  "hash-5f": ["ML-KEM-1024", "SLH-DSA-SHAKE-256f (SPHINCS+)"]};
const mode = m => m === "Hybrid" ? T("with a key from the key manager") : m === "PqcOnly" ? T("post-quantum only") : "";
const role = who => who === "gateway" ? T("gateway") : who === "key manager" ? T("key manager") : who;
const box = word => "╔" + "═".repeat(word.length + 2) + "╗\n║ " + word + " ║\n╚" + "═".repeat(word.length + 2) + "╝";
const calm = !window.matchMedia || window.matchMedia("(prefers-reduced-motion: reduce)").matches;
function fill(node, items) { node.replaceChildren(...items); }

// Tabs.
const TABS = ["overview", "diagram", "live", "inventory"];
function show(tab) { for (const t of TABS) { $(t).hidden = t !== tab; $("tab-" + t).setAttribute("aria-selected", String(t === tab)); } }
for (const t of TABS) $("tab-" + t).addEventListener("click", () => { show(t); history.replaceState(null, "", "#" + t); });
// The address can name a tab, a mode and a language: #diagram, #live, #inventory, #dark, #diagram+dark+fr.
const asked = location.hash.slice(1).split("+");
// The access key comes in the address the console printed (#key=...). It is
// kept for this tab only, and taken out of the address bar at once.
let accessKey = "";
try { accessKey = sessionStorage.getItem("pqtg-console-key") || ""; } catch (e) { /* a private window: fine */ }
const given = asked.find(x => x.startsWith("key="));
if (given) {
  accessKey = given.slice(4);
  try { sessionStorage.setItem("pqtg-console-key", accessKey); } catch (e) { /* same */ }
  history.replaceState(null, "", "#" + asked.filter(x => !x.startsWith("key=")).join("+"));
}
const ask = path => fetch(path, {cache: "no-store", headers: {Authorization: "Bearer " + accessKey}});
show(TABS.find(t => t !== "overview" && asked.includes(t)) || "overview");

// Modes: day and dark. The choice is kept in this browser when it lets us.
const MODES = ["day", "dark"];
function setMode(m, keep) {
  document.documentElement.dataset.mode = m;
  for (const x of MODES) $("mode-" + x).setAttribute("aria-pressed", String(x === m));
  if (keep) try { localStorage.setItem("pqtg-console-mode", m); } catch (e) { /* a private window: fine */ }
}
let kept = null; try { kept = localStorage.getItem("pqtg-console-mode"); } catch (e) { /* same */ }
const named = asked.find(x => MODES.includes(x));
setMode(named || (MODES.includes(kept) ? kept : (window.matchMedia && window.matchMedia("(prefers-color-scheme: light)").matches ? "day" : "dark")));
for (const m of MODES) $("mode-" + m).addEventListener("click", () => setMode(m, true));

// Languages: English and French. The choice is kept in this browser when it
// lets us; with none kept and none in the address, a browser set to French
// gets French. Every fixed text of the page is marked data-t and holds text
// only; what the page writes itself goes through T(), and what comes from the
// log through said().
const LANGS = ["en", "fr"];
const marked = [...document.querySelectorAll("[data-t]")].map(e => [e, e.textContent.replace(/\s+/g, " ").trim()]);
let stateSaid = () => T("reading the log, quietly"), lastState = null;
function say(make) { stateSaid = make; $("state").textContent = make(); }
function setLang(l, keep) {
  lang = l;
  document.documentElement.lang = l;
  for (const x of LANGS) $("lang-" + x).setAttribute("aria-pressed", String(x === l));
  if (keep) try { localStorage.setItem("pqtg-console-lang", l); } catch (e) { /* a private window: fine */ }
  document.title = T("PQTG console");
  for (const [e, en] of marked) e.textContent = T(en);
  $("langs").setAttribute("aria-label", T("Language")); $("modes").setAttribute("aria-label", T("Display mode"));
  $("hud").setAttribute("aria-label", T("Gateway at a glance"));
  $("dot").title = T("still here");
  $("gateway-art").textContent = box(T("GATEWAY"));
  $("state").textContent = stateSaid();
  if (lastState) draw(lastState);
}
let keptLang = null; try { keptLang = localStorage.getItem("pqtg-console-lang"); } catch (e) { /* same */ }
for (const l of LANGS) $("lang-" + l).addEventListener("click", () => setLang(l, true));

// A number that changed counts up and lights for a moment.
const shown = {};
function count(node, key, to, pad) {
  const from = shown[key] ?? 0, write = v => { node.textContent = pad ? String(v).padStart(2, "0") : String(v); };
  to = to ?? 0;
  if (from === to) { write(to); return; }
  shown[key] = to;
  if (calm) { write(to); return; }
  node.classList.add("bump"); setTimeout(() => node.classList.remove("bump"), 720);
  // Eight steps on a timer, so a tab in the background still ends on the right number.
  for (let k = 1; k <= 8; k++) setTimeout(() => { if (shown[key] !== to) return;
    write(k === 8 ? to : Math.round(from + (to - from) * (1 - Math.pow(1 - k / 8, 3)))); }, k * 60);
}
function tiles(id, list) {
  const node = $(id);
  if (node.children.length !== list.length) fill(node, list.map(() => { const d = el("div", "glass tile"); d.append(el("b", "", "0"), el("span")); return d; }));
  list.forEach(([label, n, cls], i) => { const d = node.children[i]; d.lastChild.textContent = label; d.className = "glass tile " + (cls || ""); count(d.firstChild, id + i, n); });
}

// Lists: a row that was not there a moment ago slides in.
const seen = {};
function list(id, rows, cls, written, line, none) {
  const first = !(id in seen), had = seen[id] || new Set(), now = new Set();
  fill($(id), rows.length ? rows.map(r => { const key = r.time + written(r); now.add(key);
      const li = el("li", cls(r) + (!first && !had.has(key) ? " fresh" : "")); li.append(el("time", "", clock(r.time)), el("span", "", line(r))); return li; })
    : [el("li", "empty", none)]);
  seen[id] = now;
}

// The traffic panel: what each link carried, as the gateway recorded it.
$("traffic-btn").addEventListener("click", () => {
  const open = $("traffic").hidden; $("traffic").hidden = !open; $("traffic-btn").setAttribute("aria-expanded", String(open));
});
if (asked.includes("traffic")) { $("traffic").hidden = false; $("traffic-btn").setAttribute("aria-expanded", "true"); }
const seenTraffic = {};
function traffic(id, rows, none) {
  const first = !(id in seenTraffic), had = seenTraffic[id] || new Set(), now = new Set();
  fill($(id), rows.length ? rows.map(m => {
    const key = m.time + m.name + m.from + m.detail; now.add(key);
    const li = el("li", !first && !had.has(key) ? "fresh" : ""), body = el("span", "msg");
    body.append(el("span", "route", role(m.from) + " ▸ " + role(m.to) + "  "), el("b", "", said(m.name)),
      el("span", "tag " + (m.seen === "clear" ? "warn" : m.seen === "sealed" ? "" : "plain"), said(m.seen)),
      el("span", "route", m.bytes ? T("{n} bytes", {n: m.bytes.toLocaleString(lang === "fr" ? "fr-CA" : [])}) : ""), el("span", "detail", said(m.detail)));
    li.append(el("time", "", clock(m.time)), body); return li; })
    : [el("li", "empty", none)]);
  seenTraffic[id] = now;
}

// The two lanes of the display: what is on its way, as characters.
const W = 64, pulses = [];
let last = {sessions: null, mixed: null, keys: null}, idle = 0, quiet = false;
function lane(id, lanePulses, cls, glyph) {
  const cells = Array(W).fill("─");
  if (!pulses.length && !calm && id === "lane-l") { idle = (idle + 1) % (W * 5); if (idle < W) cells[idle] = "·"; }
  for (const p of lanePulses) { const i = p.back ? W - 1 - p.at : p.at; if (i >= 0 && i < W) cells[i] = p.back ? "◂" : glyph; }
  const row = el("span"); let run = "";
  const flush = () => { if (run) { row.append(document.createTextNode(run)); run = ""; } };
  for (const c of cells) { if (c === "─" || c === "·") run += c; else { flush(); row.append(el("span", cls, c)); } }
  flush(); fill($(id), [row]);
}
function wire() {
  lane("lane-l", pulses.filter(p => p.lane === "L"), "hot", "▸");
  lane("lane-r", pulses.filter(p => p.lane === "R"), "hot2", "◆");
  for (const p of pulses) p.at += 1;
  for (let i = pulses.length - 1; i >= 0; i--) if (pulses[i].at >= W) pulses.splice(i, 1);
}
function signal(t) {
  if (last.sessions !== null && !calm) {
    for (let i = 0; i < Math.min(3, t.sessions - last.sessions); i++) pulses.push({lane: "L", at: -5 * i});
    for (let i = 0; i < Math.min(3, t.key_manager_keys_mixed - last.mixed); i++) pulses.push({lane: "R", at: -5 * i, back: true});
    for (let i = 0; i < Math.min(4, t.keys_delivered - last.keys); i++) pulses.push({lane: "L", at: -4 * i - 3, back: true});
  }
  last = {sessions: t.sessions, mixed: t.key_manager_keys_mixed, keys: t.keys_delivered};
}
setInterval(wire, 80); wire();

// The overview: each gateway as a card, and under it what it did last, in
// sentences. Everything is from the state: names, counts, times and a key's
// identifier, cut short. A second gateway is drawn the same way from its own.
const KEY_ALARMS = ["sae_drained", "qkd_key_unavailable"];
const shortId = id => id.length > 13 ? id.slice(0, 8) + "…" : id;
const at = when => { const n = new Date(when).getTime(); return isNaN(n) ? 0 : n; };
function story(row, site) {
  const alarms = row.alarms || [], hybrid = row.key_mode === "Hybrid";
  const block = el("div", "story-block" + (alarms.length ? " alarm" : "")), steps = el("ol");
  block.append(el("div", "story-title", site
    ? T("{time} · {client} with the gateway of {site}", {time: clock(row.time), client: row.client, site})
    : T("{time} · {client} with this gateway", {time: clock(row.time), client: row.client})));
  steps.append(el("li", "", T("{client} showed its key. The gateway knew it, and they agreed on suite {suite} ({algorithms}).",
    {client: row.client, suite: row.suite, algorithms: suiteName(row.suite) || "?"})));
  if (hybrid) steps.append(el("li", "", T("The gateway took key {id} from its key manager and named it in its signed answer. The client takes the key of that name from its own key manager: the key itself does not cross.",
    {id: shortId(row.key_manager_key || "?")})));
  if (alarms.length) steps.append(el("li", "alarm", T("The key manager had no key to give: ALARM ({kinds}).", {kinds: [...new Set(alarms)].join(", ")})));
  else if (!hybrid) steps.append(el("li", "", T("No key from the key manager was mixed into this session.")));
  steps.append(el("li", "", hybrid ? T("Hybrid session: the post-quantum exchange and that key, mixed into the session's keys.")
    : T("Post-quantum only session: its keys come from the post-quantum exchange alone.")));
  if (row.keys_delivered) steps.append(el("li", "", T("{n} key(s) delivered to the client, sealed under the session's keys.", {n: row.keys_delivered})),
    el("li", "", hybrid ? T("The gateway opened the client's sealed requests: both ends held the same session keys, so the same key from their key managers.")
      : T("The gateway opened the client's sealed requests: both ends held the same session keys.")));
  else steps.append(el("li", alarms.length ? "alarm" : "", T("No key delivered in this session.")));
  block.append(steps); return block;
}
// The key manager, as the gateway's log lets it be seen: the last key it gave, or a later alarm.
function keyManagerLamp(g) {
  const lastKey = Math.max(0, ...(g.sessions || []).filter(r => r.key_manager_key).map(r => at(r.time)), ...(g.feed || []).filter(r => r.kind === "key").map(r => at(r.time)));
  const alarm = (g.alarms || []).find(a => KEY_ALARMS.includes(a.kind));
  return alarm && at(alarm.time) >= lastKey ? el("span", "lamp bad", T("ALARM at {time}: it had no key to give ({kind})", {time: clock(alarm.time), kind: alarm.kind}))
    : lastKey ? el("span", "lamp ok", T("gave a key at {time}", {time: clock(lastKey)})) : el("span", "lamp", T("no key asked of it yet"));
}
function siteCard(g, name) {
  const card = el("section", "glass panel site"), t = g.totals || {}, gw = g.gateway || {}, log = g.log || {};
  card.append(el("h2", "", name || T("This gateway")));
  if (log.error || !g.started) { card.append(el("div", "note", log.error
    ? T("The audit log cannot be read ({error}): {path}", {error: log.error, path: log.path}) : T("The log holds no start of the gateway yet."))); return card; }
  const row = (what, value, cls) => { const d = el("div", "site-row" + (cls ? " " + cls : "")); d.append(el("span", "site-what", what), value); card.append(d); };
  row(T("key manager"), keyManagerLamp(g));
  row(T("gateway"), el("span", "", (gw.listen ? T("listens on") + " " + gw.listen + (gw.versions ? " · wire " + gw.versions.join(", ") : "") + " · " : "") +
    T("{n} session(s) · {k} key(s) delivered · {r} refused", {n: t.sessions || 0, k: t.keys_delivered || 0, r: t.refused || 0})));
  // The algorithms of the latest session, in full view: they are what a client and the gateway agreed.
  const latest = (g.sessions || [])[0];
  if (latest) { const parts = SUITE_PARTS[latest.suite], v = el("span");
    v.append(el("span", "tag", latest.suite), document.createTextNode(parts ? "  " + T("key exchange {kem} · signature {sig}", {kem: parts[0], sig: parts[1]}) : ""));
    row(T("algorithms"), v, "algorithms"); }
  const refusal = (g.refusals || [])[0];
  if (refusal) row(T("last refusal"), el("span", "", clock(refusal.time) + " · " + said(refusal.reason)), "refusal");
  card.append(el("h3", "", T("What just happened")));
  // The latest round: the latest session of each client, the newest first,
  // three at most, and none from more than five seconds before the newest.
  const shown = new Set(), blocks = [], newest = latest ? at(latest.time) : 0;
  for (const r of g.sessions || []) { if (shown.has(r.client) || blocks.length === 3 || newest - at(r.time) > 5000) continue; shown.add(r.client); blocks.push(story(r, name)); }
  if (blocks.length) card.append(...blocks); else card.append(el("p", "fine", T("No session yet.")));
  return card;
}
function overview(s) {
  const two = !!s.peer;
  $("ov-caption").textContent = two
    ? T("This page reads the logs of two gateways, one per site: {a} and {b}. Each card says what that gateway did last, step by step.", {a: s.site, b: s.peer.site})
    : T("This page reads the log of one gateway. The gateway lets in the clients its file lists, takes keys from its key manager and hands them to those clients.");
  fill($("ov-sites"), two ? [siteCard(s, s.site), siteCard(s.peer, s.peer.site)] : [siteCard(s, s.site)]);
  $("ov-foot").textContent = two ? T("Between a client and a gateway only signed hellos, which carry a key's name, and sealed messages cross. The link between the two key managers is not seen from this page: only what each gateway got from its own.") : "";
}

// The diagram: the places clients come from (by the address the gateway sees
// them at), this gateway and its key manager, and a line for each link the
// log has seen. Names of places and of the key manager are the operator's;
// everything else is from the state.
const ipOf = peer => { const i = (peer || "").lastIndexOf(":"); return i > 0 ? peer.slice(0, i) : (peer || "?"); };
const number = n => (n || 0).toLocaleString(lang === "fr" ? "fr-CA" : []);
function link(cls, what, state) {
  const d = el("div", "dg-link " + cls), w = el("div", "dg-what");
  w.append(...what); d.append(w, el("div", "dg-line"), el("div", "dg-state", state)); return d;
}
function diagram(s) {
  const labels = s.labels || {}, app = s.application || {}, t = s.totals || {}, gw = s.gateway || {};
  $("dg-caption").textContent = T("What this gateway is connected to right now, as its log shows it. A line is drawn for each link the log has seen: a tunnel, or sessions that deliver keys.");
  $("dg-foot").textContent = T("The names of places and of the key manager are given to this page when it starts. The addresses, the clients, the algorithms and the states are read from the log. What the application received is the application's own account, read from a file.");
  // The places, by address: the latest session and the latest tunnel of each.
  const places = new Map();
  const place = peer => { const ip = ipOf(peer); if (!places.has(ip)) places.set(ip, {ip, clients: new Set(), session: null, tunnel: null, last: 0}); return places.get(ip); };
  for (const r of s.sessions || []) { const p = place(r.peer); p.clients.add(r.client); if (!p.session) p.session = r; p.last = Math.max(p.last, at(r.time)); }
  for (const r of s.tunnels || []) { const p = place(r.peer); if (!p.tunnel) p.tunnel = r; p.last = Math.max(p.last, at(r.closed || r.time)); }
  const rows = [...places.values()].sort((a, b) => b.last - a.last).slice(0, 4);
  // The application's account goes with the place whose tunnel is open, the latest first.
  const withApp = app.attached ? rows.find(p => p.tunnel && p.tunnel.open) || rows.find(p => p.tunnel) : null;
  const cells = [];
  for (const p of rows) {
    const zone = el("div", "dg-zone"), box = el("div", "dg-box");
    zone.append(el("div", "dg-zone-title", labels[p.ip] || T("seen from {address}", {address: p.ip})));
    box.append(el("b", "", p.clients.size ? [...p.clients].join(", ") : T("tunnel client {id}", {id: (p.tunnel.client || "?").startsWith("SHA3-256:") ? shortId(p.tunnel.client.replace("SHA3-256:", "")) : p.tunnel.client || "?"})),
      el("small", "", T("device") + (labels[p.ip] ? " · " + T("the gateway sees it at {address}", {address: p.ip}) : "")));
    if (p === withApp) { const a = el("div", "dg-app");
      if (app.error) a.append(el("span", "", T("The application's file cannot be read ({error}).", {error: app.error})));
      else { a.append(el("b", "", app.title || T("application behind the tunnel")));
        for (const line of app.lines || []) a.append(el("div", "", line));
        if (app.received) a.append(el("small", "", T("received {ago}", {ago: ago(app.received * 1000)}))); }
      box.append(a); }
    zone.append(box);
    const links = el("div", "dg-links");
    if (p.tunnel) { const u = p.tunnel;
      links.append(link(u.open ? "live" : u.error ? "off bad" : "off",
        [document.createTextNode(T("post-quantum tunnel") + (u.key_exchange ? " · " + T("key exchange {kem} · signature {sig}", {kem: u.key_exchange, sig: u.signature}) : ""))],
        u.open ? T("open since {time}", {time: clock(u.time)})
          : u.error ? T("ended at {time}: {error}", {time: clock(u.closed), error: u.error})
          : T("closed at {time}: {up} bytes from the device, {down} bytes to it", {time: clock(u.closed), up: number(u.bytes_from_client), down: number(u.bytes_to_client)}))); }
    if (p.session) { const r = p.session, parts = SUITE_PARTS[r.suite], alarms = r.alarms || [];
      links.append(link(alarms.length ? "bad" : Date.now() - at(r.time) < 90000 ? "live" : "",
        [el("span", "tag", r.suite), document.createTextNode(T("key delivery (wire 4.0)") + (parts ? " · " + T("key exchange {kem} · signature {sig}", {kem: parts[0], sig: parts[1]}) : ""))],
        T("last session {time} · {n} key(s) delivered", {time: clock(r.time), n: r.keys_delivered || 0}) + (r.key_mode === "Hybrid" ? " · " + T("with a key from the key manager") : "") +
          (alarms.length ? " · " + T("ALARM: {kinds}", {kinds: [...new Set(alarms)].join(", ")}) : ""))); }
    cells.push(zone, links);
  }
  if (!rows.length) cells.push(el("div", "dg-empty", T("No device seen since the last start.")));
  const house = el("div", "dg-gw"), g = el("div", "dg-box"), km = el("div", "dg-box");
  house.style.gridRow = "1 / span " + Math.max(1, rows.length);
  house.append(el("div", "dg-zone-title", s.site || T("This gateway")));
  g.append(el("b", "", T("PQTG gateway")),
    el("small", "", (gw.listen ? T("listens on") + " " + gw.listen : "") + (gw.versions ? " · wire " + gw.versions.join(", ") : "")),
    el("small", "", T("{n} session(s) · {k} key(s) delivered · {r} refused", {n: t.sessions || 0, k: t.keys_delivered || 0, r: t.refused || 0})),
    el("small", "", T("{n} tunnel(s) open", {n: t.tunnels_open || 0})));
  km.append(el("b", "", T("key manager")), el("small", "", s.key_manager || T("not described to this page")), keyManagerLamp(s));
  house.append(g, el("div", "dg-vert"), el("div", "dg-down", T("ETSI GS QKD 014 · {n} key(s) taken", {n: (t.keys_delivered || 0) + (t.key_manager_keys_mixed || 0)})), el("div", "dg-vert"), km);
  cells.push(house);
  fill($("dg"), cells);
}

function draw(s) {
  lastState = s;
  overview(s);
  diagram(s);
  const g = s.gateway || {}, t = s.totals || {}, log = s.log || {}, inv = s.inventory || [];
  const notes = [];
  if (log.error) notes.push(T("The audit log cannot be read ({error}): {path}", {error: log.error, path: log.path}));
  else if (log.audit_enabled === false) notes.push(T("audit_enabled is false in the gateway's configuration: it writes no log, and this page has nothing to show."));
  else if (!s.started) notes.push(T("The log holds no start of the gateway yet."));
  if (log.lines_not_read) notes.push(T("{n} line(s) of the log could not be read.", {n: log.lines_not_read}));
  if (g.lines_refused) notes.push(T("{n} line(s) of the clients' file were refused at the start: see --print-policy.", {n: g.lines_refused}));
  fill($("notes"), notes.map(n => el("div", "note", n)));
  const fresh = log.last_time ? (Date.now() - new Date(log.last_time)) / 1000 : NaN;
  quiet = fresh > 300;
  $("dot").className = "dot " + (log.error || !s.started ? "down" : fresh < 120 ? "live" : "stale");
  say(log.error ? () => T("no log") : !s.started ? () => T("not started") : () => T("last line {ago}", {ago: ago(log.last_time)}));
  const who = [];
  if (g.install_id) { const d = el("div"); d.append(document.createTextNode(T("install") + " "), el("b", "", g.install_id.slice(0, 16) + "…")); who.push(d); }
  if (g.listen) { const d = el("div"); d.append(document.createTextNode(T("listens on") + " "), el("b", "", g.listen), document.createTextNode(g.versions ? "  wire " + g.versions.join(", ") : "")); who.push(d); }
  fill($("who"), who);
  signal(t);
  count($("n-sessions"), "sessions", t.sessions, true); count($("n-keys"), "keys", t.keys_delivered, true);
  count($("n-mixed"), "mixed", t.key_manager_keys_mixed, true); count($("n-pq"), "pq", t.sessions_pqc_only, true);
  const registered = (s.clients || []).filter(c => c.registered).length;
  $("hud-clients").textContent = T("{n} registered", {n: registered});
  $("hud-gateway").textContent = (g.versions ? "wire " + g.versions.join(", ") : "") + (g.started ? " · " + T("up since {time}", {time: clock(g.started)}) : "");
  $("hud-km").textContent = quiet ? T("quiet line") : T("{n} session(s) with its key", {n: t.sessions_hybrid || 0});
  const lamp = (id, label, n, cls) => { $(id).textContent = label; $(id).className = "lamp" + (n ? " " + cls : ""); };
  lamp("lamp-refused", T("refused {n}", {n: t.refused || 0}), t.refused, "warn"); lamp("lamp-alarms", T("alarms {n}", {n: t.alarms || 0}), t.alarms, "bad");
  const suites = Object.entries(t.suites || {}), total = suites.reduce((a, [, n]) => a + n, 0), parts = [];
  if (total) {
    const bar = el("span", "ascii-bar"); let used = 0;
    suites.forEach(([, n], i) => { const w = i === suites.length - 1 ? 24 - used : Math.max(1, Math.round(24 * n / total)); used += w; bar.append(el("span", "abc"[i % 3], "▮".repeat(Math.max(0, w)))); });
    parts.push(document.createTextNode(T("suites") + "  "), bar);
    suites.forEach(([name, n], i) => parts.push(document.createTextNode("   "), el("span", "ascii-bar " , ""), el("b", "", n), document.createTextNode(" " + name + (SUITES[name] ? " · " + suiteName(name) : ""))));
  } else parts.push(document.createTextNode(T("no session yet")));
  fill($("suites"), parts);
  fill($("clients"), (s.clients || []).length ? s.clients.map(c => {
    const tr = el("tr"), lastS = c.last || {};
    const name = el("td"); name.append(el("b", "", c.name));
    if (!c.registered) name.append(document.createTextNode(" "), el("span", "tag bad", T("not in the clients' file")));
    const profile = el("td"); profile.append(el("span", "tag plain", c.profile || "?"));
    if (c.may_ask_key_manager) profile.append(document.createTextNode(" "), el("span", "tag plain", T("may ask the key manager")));
    const suite = el("td"); if (lastS.suite) suite.append(el("span", "tag", lastS.suite), el("span", "dim", "  " + suiteName(lastS.suite)));
    const keys = el("td", "", mode(lastS.key_mode));
    if (c.rate_limited) keys.append(document.createTextNode(" "), el("span", "tag warn", T("over its limit {n}×", {n: c.rate_limited})));
    tr.append(name, profile, el("td", "dim", lastS.time ? ago(lastS.time) : T("none yet")), suite, keys,
      el("td", "n", c.sessions), el("td", "n", c.keys_delivered));
    return tr; }) : [(() => { const tr = el("tr"); const td = el("td", "dim", T("No client of wire 4.0 is registered.")); td.colSpan = 7; tr.append(td); return tr; })()]);
  list("feed", s.feed || [], r => r.kind, r => r.text, r => said(r.text), T("Nothing yet."));
  list("refusals", s.refusals || [], () => "refused", r => r.peer + r.reason, r => T("{peer}: {reason}", {peer: r.peer, reason: said(r.reason)}), T("No refusal since the last start."));
  // An alarm is shown as the log has it, in the log's words.
  const alarm = r => r.kind + " " + JSON.stringify(r.details);
  list("alarms", s.alarms || [], () => "alarm", alarm, alarm, T("No alarm since the last start. Noted without comment."));
  const facts = [[T("version"), g.version], [T("started"), g.started ? new Date(g.started).toLocaleString(lang === "fr" ? "fr-CA" : []) : ""],
    [T("install"), g.install_id], ...(g.handshake_keys || []).map(k => [T("handshake key"), k]),
    [T("clients of earlier versions"), t.clients_of_earlier_versions], [T("connections"), t.connections]];
  fill($("gateway"), facts.filter(([, v]) => v !== undefined && v !== "").flatMap(([k, v]) => [el("dt", "", k), el("dd", "", v)]));

  const messages = s.traffic || [];
  traffic("traffic-clients", messages.filter(m => m.link === "clients"), T("Nothing on this link since the last start."));
  traffic("traffic-km", messages.filter(m => m.link === "key-manager"), T("Nothing on this link since the last start."));

  // Inventory.
  $("inv-count").textContent = inv.length ? String(inv.length) : "";
  const pq = inv.filter(a => a.quantum === "post-quantum"), lowest = pq.reduce((m, a) => Math.min(m, a.category || 9), 9);
  tiles("inv-tiles", [[T("Algorithms in the inventory"), inv.length], [T("Post-quantum"), pq.length],
    [T("Symmetric"), inv.filter(a => a.quantum === "symmetric").length],
    [T("Lowest category among the post-quantum"), pq.length ? lowest : 0, pq.length && lowest < 3 ? "warn" : ""],
    [T("Without a final standard"), inv.filter(a => a.standard === "no final standard").length]]);
  fill($("inv"), inv.length ? inv.map(a => {
    const tr = el("tr"), name = el("td"); name.append(el("b", "", a.name));
    const cat = el("td");
    if (a.category) { const m = el("span", "meter", "▮".repeat(a.category)); m.append(el("i", "", "▮".repeat(5 - a.category))); cat.append(m, el("span", "dim", "  " + a.category)); }
    else cat.append(el("span", "dim", T("symmetric")));
    const std = el("td"); std.append(el("span", a.standard === "no final standard" ? "tag warn" : "tag plain", said(a.standard)));
    const where = el("td", "dim"); (a.where || []).forEach((w, i) => where.append(...(i ? [el("br")] : []), document.createTextNode(said(w))));
    tr.append(name, el("td", "", said(a.kind)), cat, std, where, el("td", "n", a.sessions || "–"));
    return tr; }) : [(() => { const tr = el("tr"); const td = el("td", "dim", T("The log names no algorithm yet.")); td.colSpan = 6; tr.append(td); return tr; })()]);

  // The network, when a scan's assessment is attached. Its verdicts, functions
  // and services are another tool's words, read from a file: shown as written.
  const net = s.network || {};
  $("net-none").hidden = !!net.attached; $("net").hidden = !net.attached || !!net.error;
  $("net-error").hidden = !net.error;
  if (net.error) $("net-error").textContent = T("The network assessment cannot be shown ({error}): {path}", {error: net.error, path: net.path});
  if (net.attached && !net.error) {
    const c = net.counts || {}, bad = (c["quantum-vulnerable"] || 0) + (c["below"] || 0) + (c["accepts-weaker"] || 0);
    tiles("net-tiles", [[T("Points found"), (net.points || []).length], [T("Critical services"), net.critical, net.critical ? "warn" : ""],
      [T("With no cryptography"), c["no-cryptography"] || 0, c["no-cryptography"] ? "bad" : ""],
      [T("Signature short of what is asked"), bad, bad ? "warn" : ""], [T("Meets what is asked"), c["meets"] || 0]]);
    const tone = v => v === "meets" ? "" : v === "no-cryptography" ? "bad" : v === "no-policy" || v === "not-visible" || v === "not-reached" ? "plain" : "warn";
    fill($("net-rows"), (net.points || []).map(p => {
      const tr = el("tr"), name = el("td"); name.append(el("b", "", p.point));
      if (p.critical) name.append(document.createTextNode(" "), el("span", "tag warn", T("critical")));
      const svc = el("td"); svc.append(document.createTextNode(p.service || T("declared")), ...(p.product ? [el("br"), el("span", "dim", p.product)] : []));
      const fn = el("td", "dim", p.function && p.function !== "none" ? p.function + ", " + p.importance : "");
      const shows = el("td", "dim"); (p.shown || []).forEach((x, i) => shows.append(...(i ? [el("br")] : []), document.createTextNode(x)));
      const verdict = el("td"); verdict.append(el("span", "tag " + tone(p.verdict), p.verdict)); verdict.title = (p.reasons || []).join("; ");
      tr.append(name, svc, fn, shows, el("td", "dim", p.asked || ""), verdict); return tr; }));
    $("net-foot").textContent = T("From {source}: what a scan found when it was run, read from a file, not live. Points are named, not addressed. Critical is a judgment by kind of service.",
      {source: net.path + (net.name ? " (" + net.name + ")" : "")});
  }

  $("foot").textContent = T("read from {path} · {n} line(s) since the last start", {path: log.path || "?", n: log.lines || 0}) +
    (log.last_seq != null ? T(" · last number {seq}", {seq: log.last_seq}) : "") + (log.only_the_end_was_read ? T(" · only the end of the file was read") : "") +
    T(" · shown as written: --verify-audit-log checks the chain and the signatures · this page never shows a key, and has not seen one either");
}
async function tick() {
  try {
    const r = await ask("state.json");
    if (r.status === 401) { $("dot").className = "dot down"; say(() => T("no access key: open the address the console printed when it started")); return; }
    draw(await r.json());
  } catch (e) { $("dot").className = "dot down"; say(() => T("the console does not answer")); }
}
const namedLang = asked.find(x => LANGS.includes(x));
setLang(namedLang || (LANGS.includes(keptLang) ? keptLang : ((navigator.language || "").toLowerCase().startsWith("fr") ? "fr" : "en")));
tick(); setInterval(tick, 2000);

// The inventory as a file: fetched with the key, then handed to the browser to save.
$("cbom").addEventListener("click", async () => {
  try {
    const r = await ask("cbom.json"); if (!r.ok) return;
    const url = URL.createObjectURL(new Blob([await r.text()], {type: "application/vnd.cyclonedx+json"}));
    const a = el("a"); a.href = url; a.download = "pqtg-cbom.json"; a.click();
    setTimeout(() => URL.revokeObjectURL(url), 2000);
  } catch (e) { /* the status line already says when the console does not answer */ }
});
