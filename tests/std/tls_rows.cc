// What Pia.Tls.Boring and Pia.Tls.Session write as numbers, against BoringSSL's
// headers (#1685). Compiling this is the test, as it is of tls_rows_types.cc,
// which extern_rows.py writes from Boring.pia's externs.
#include <openssl/bio.h>
#include <openssl/err.h>
#include <openssl/pem.h>
#include <openssl/ssl.h>

static_assert(TLS1_3_VERSION == 0x0304);
// Session.heard.
static_assert(SSL_ERROR_WANT_READ == 2);
static_assert(SSL_ERROR_WANT_WRITE == 3);
static_assert(SSL_ERROR_ZERO_RETURN == 6);
// Session.begin_one: a write may be of part of the bytes, and may be made again
// from another address.
static_assert((SSL_MODE_ENABLE_PARTIAL_WRITE |
               SSL_MODE_ACCEPT_MOVING_WRITE_BUFFER) == 3);
// Session.for_client.
static_assert(SSL_VERIFY_PEER == 1);
// Boring.pick.
static_assert(SSL_TLSEXT_ERR_OK == 0);
static_assert(SSL_TLSEXT_ERR_ALERT_FATAL == 2);
static_assert(OPENSSL_NPN_NEGOTIATED == 1);
// Session.read_all: what the end of a PEM file gives.
static_assert(ERR_PACK(ERR_LIB_PEM, PEM_R_NO_START_LINE) == 0x0900006E);

int main() { return 0; }
