# Certificates for the TLS tests

`ca.pem` is an authority made for these tests, whose key was thrown away. `host.pem` is a certificate from it for `localhost`, and `host.key` is that one's key, which protects nothing. They hold for a hundred years. OpenSSL made them:

```sh
openssl req -x509 -newkey ec -pkeyopt ec_paramgen_curve:P-256 -nodes -days 36500 -subj "/CN=Pia tests" -keyout ca.key -out ca.pem
openssl req -newkey ec -pkeyopt ec_paramgen_curve:P-256 -nodes -subj "/CN=localhost" -keyout host.key -out host.csr
echo "subjectAltName=DNS:localhost" > names
openssl x509 -req -in host.csr -CA ca.pem -CAkey ca.key -CAcreateserial -days 36500 -extfile names -out host.pem
```
