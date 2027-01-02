# What the Pia roots have signed

Each `release-<series>.cert` here is a root's certificate that a release key may sign the releases of one minor series ([ADR 0111](../../../docs/adr/0111-signed-provenance-for-modules.md), sections 4 and 10.5). The folder is the public log of everything the roots sign, so a certificate that is not in it is evidence of a forgery, and nothing is ever removed. `//security/roots:roots_test` checks each one against the roots.

There are none yet: the roots are made when Dean's hardware tokens arrive ([docs/release-signing.md](../../../docs/release-signing.md)).
