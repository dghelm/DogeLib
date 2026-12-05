# Security policy

This policy covers two kinds of problem:

- A defect in DogeLib itself, such as a false theorem statement or a gap in the trust policy.
  An oracle that reports a wrong result, or a harness that hides a disagreement with Dogecoin Core, is also a defect.
- A suspected security problem in Dogecoin Core that DogeLib work found.
  The [section on Dogecoin Core](#a-suspected-security-problem-in-dogecoin-core) lists the kinds of work that it covers.

## Supported versions

DogeLib is in its 0.x releases. Fixes go to `main` and to the next release. Older releases get no fixes.

## Report a problem privately

Report privately first. Do not open a public issue, pull request or discussion for a problem that someone could exploit.

1. Use GitHub's private vulnerability reporting for this repository. Open the **Security** tab and choose **Report a vulnerability**.
2. If you cannot use GitHub, email `dan.helm@gmail.com`.

You may encrypt an email report to the maintainer's OpenPGP key:

| Name | Email | Key | Fingerprint |
| --- | --- | --- | --- |
| Daniel Helm | `dan.helm@gmail.com` | ed25519 | `E1B2 D6BE E2A3 9B34 22E4 DE52 157A 86BC 4E06 F875` |

The key is on keys.openpgp.org and at <https://github.com/dghelm.gpg>.
Import it with one of these commands:

```bash
gpg --keyserver hkps://keys.openpgp.org --recv-keys E1B2D6BEE2A39B3422E4DE52157A86BC4E06F875
```

```bash
curl https://github.com/dghelm.gpg | gpg --import
```

The second command also imports older keys of the maintainer.
Encrypt only to the key with the fingerprint above.

Give the DogeLib revision, the commands you ran, what you expected and what happened. Include the smallest input that reproduces the problem, if you have one.

## A suspected security problem in Dogecoin Core

This section applies to any suspected security problem in Dogecoin Core that you find through DogeLib.
The source can be any of this work:

- A proof, or a proof attempt that fails.
- A comparison of the oracle with Core.
- The bug-finding campaign of [design record 0009](docs/design/0009-bug-finding-campaign.md).
- The rejection search of [design record 0013](docs/design/0013-rejection-paths.md).
- The conformance corpora of [design records 0011](docs/design/0011-mainnet-ranges.md) and 0013.
- Your reading of the specification.

### From a candidate to a finding

A disagreement between DogeLib and Core is a candidate, not a finding. The cause can be in the Lean model, in the Core harness, in a missing caller precondition, or in Core. Section 9 of design record 0009 says how a candidate becomes a finding:

1. Replay it through Core's production code.
2. Check it against the current upstream revision.

### Where not to put it

Keep a candidate and a finding out of every public place until Core resolves the report.
Do not publish the input, an exploit or a description of its effect in any of these places:

- A public issue, pull request, discussion or comment.
- Any part of a pull request, even of one on another subject.
  The parts include fixtures, test names, theorem and definition names, comments, commit messages and CI logs.

Keep the saved failure in the uncommitted `build/campaign/` directory.

### Two routes for a report

You can use either route:

- Report the problem directly to Dogecoin Core, through the process in [Dogecoin Core's SECURITY.md](https://github.com/dogecoin/dogecoin/blob/master/SECURITY.md) at its current revision.
  This route never needs the involvement of DogeLib.
- Report the problem to the DogeLib maintainer first, through one of the [private channels](#report-a-problem-privately).
  Use this route if you are not sure that the problem is real, or if you want help to assess it.

When you report to the DogeLib maintainer, the maintainer:

- Keeps the report private.
- Helps you assess the problem.
- Forwards the report to the security contacts of Core only with your consent, and gives you the credit.
  Alternatively, the maintainer helps you report it yourself.
- Never delays a report to Core, and never replaces it.
- Publishes nothing about the problem before Core resolves it.

### After Core resolves the report

Add a regression fixture or a public description only after Core resolves the report.

### Seeds and CI

Run a campaign with a fresh seed on your own machine, never in CI.
CI runs only fixed seeds whose results a person has already reviewed, so a public CI log never shows a first candidate.

### Precedence

These rules take precedence over the rule in [CONTRIBUTING.md](CONTRIBUTING.md#sources-of-truth) that records a minimal reproducer in SOURCES.md, until Core resolves the report.
