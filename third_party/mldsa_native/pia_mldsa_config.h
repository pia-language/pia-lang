/*
 * mldsa-native configuration for Pia's builder, release and library keys
 * (ADR 0111, section 10.1): ML-DSA-65 only, the portable C code that CBMC
 * proves free of undefined behaviour, and no randombytes(): Pia passes the
 * 32 bytes of signing randomness itself (see src/sign/Sign.cpp).
 */
#ifndef PIA_MLDSA_CONFIG_H
#define PIA_MLDSA_CONFIG_H

#define MLD_CONFIG_PARAMETER_SET 65
#define MLD_CONFIG_NAMESPACE_PREFIX pia_mldsa65
#define MLD_CONFIG_NO_RANDOMIZED_API

#endif /* PIA_MLDSA_CONFIG_H */
