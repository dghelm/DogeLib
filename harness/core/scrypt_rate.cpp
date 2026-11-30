// The hash rate of Core's scrypt_1024_1_1_256 on one core, for design record 0013, stage 0.
//
// It computes the digest of 200,000 headers of 80 bytes that differ in their last four bytes, the
// nonce, and prints the count, the seconds and the rate as one JSON object. It links Core's
// src/crypto/scrypt.cpp from a harness build, which has --disable-scrypt-sse2, so the generic code runs.
// docs/comparison-evidence.md, "The cost of a mined block", gives the build and run commands.
#include "crypto/scrypt.h"

#include <chrono>
#include <cstdio>
#include <cstring>

int main() {
    char header[80];
    char out[32];
    std::memset(header, 0, sizeof header);
    const int n = 200000;
    auto start = std::chrono::steady_clock::now();
    for (int i = 0; i < n; i++) {
        std::memcpy(header + 76, &i, 4);
        scrypt_1024_1_1_256(header, out);
    }
    double seconds = std::chrono::duration<double>(std::chrono::steady_clock::now() - start).count();
    std::printf("{\"hashes\":%d,\"seconds\":%.3f,\"rate\":%.0f}\n", n, seconds, n / seconds);
}
