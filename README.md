# Abacist

[Open the live demo](https://videogameoutlaw.github.io/abacist/)

Abacist is a computer algebra system in C++20 whose answers carry certificates, and a separate TypeScript program that checks those certificates without sharing any code with it.

![Two integrals: one found, one proved not elementary](docs/abacist.svg)

> Built by Claude Opus 5.5, published as an experiment.

## What it does

- Integers of any size (Karatsuba, Toom-3, three-prime NTT, Burnikel-Ziegler division, half-GCD), rationals, modular integers, number fields and ball arithmetic with rigorous error bounds.
- Primality with Pocklington certificates, factoring (rho, ECM, self-initialising quadratic sieve), discrete logarithms.
- Polynomials: factorisation over Fp, Z (van Hoeij), number fields (Trager, library only) and in several variables; gcds, resultants, certified real root intervals, Groebner bases over Q with cofactors, ideal membership, elimination.
- Exact linear algebra: determinant, Hermite and Smith forms with transforms, LLL, characteristic polynomial.
- Calculus: differentiation, zero testing, Gruntz limits, power series, integration by the transcendental Risch algorithm with three verdicts (found, proved not elementary, no decision), Gosper and Zeilberger summation.
- A command language with interactive and script modes and text, LaTeX and JSON output.

## Run it

```
cmake -S . -B build && cmake --build build -j 4
build/abacist -e "integrate(1/(x^3+1), x)"
build/abacist --steps                          # interactive, "help" lists the commands
build/abacist --format json --cert out.jsonl tests/corpus.abc
node --no-warnings checker/src/cli.ts out.jsonl   # Node 22.18 or newer
```

`tools/build.sh OUTDIR` builds the same binary without CMake. There are no third-party libraries.

```
p := x^4 - 3*x + 1
realroots(p)
factor(2^128 + 1)
integrate(exp(-x^2), x)
limit((exp(1/x-exp(-x))-exp(1/x))*exp(x), x, oo)
zeilberger(binomial(n,k)^2, n, k)
groebner([x^2+y^2-1, x*y-1], [x,y], lex)
```

## How it works

An expression becomes a rational function in kernels: symbols, rationally independent exponentials, logarithms of irreducible polynomials, sines with their relation, roots. A Hermite normal form of the exponents finds the independent ones, which makes zero testing a polynomial reduction. Integration builds a tower of such kernels, removes multiple poles by Hermite reduction, reads logarithms from the residues (a residue that is not constant ends the search with a proof), and solves a Risch differential equation for each power of an exponential. Groebner bases are computed modulo primes by a signature algorithm that carries cofactors, reconstructed over Q, and accepted only after exact checks. [docs/algorithms.md](docs/algorithms.md) describes every part and what the checker does for each kind of certificate.

## Tests

```
ctest --test-dir build            # or run the scripts in tests/ by hand
npm ci && npm run typecheck && npm run build
python3 tests/mutants.py /tmp/mutants
python3 tests/bench.py build/bench build/arith_driver --siqs
```

Measured on an 8-core Xeon E5-1680 v2 at 3.0 GHz, Apple clang 17, -O2:

- 4,000,000 integer and rational operations agree with Python 3.14 (four seeds, half of them with thresholds lowered so that every algorithm is reached by small operands), plus products, quotients, gcds and decimal conversions up to 1.5 million bits.
- 22,013 ball evaluations contain an independent high-precision value; 1,987 trigonometric cases with very large arguments were skipped by the oracle.
- 229 black-box checks of known answers, recurrences against direct sums and constants against Python fractions; 31,595 property checks, among them integrating the derivatives of 220 random functions: no wrong verdict, 3 left undecided.
- 120 reduced Groebner bases equal an independent Buchberger written in Python; 6,012 fuzzed statements end without a crash.
- The corpus of 114 statements gives 106 certificates: 94 verified in full, 12 in part, none rejected. Of 757 corrupted copies 728 were rejected and 29 led only to a partial verdict. 17 forged certificates of false claims are not accepted.
- 22 of 22 planted bugs are caught.
- Address and undefined-behaviour sanitizers are clean over the property tests, the black-box tests and 2,012 fuzzed statements.

| operation | digits | abacist | Python int |
| --- | ---: | ---: | ---: |
| multiply | 1,000 | 2.9 us | 9.5 us |
| multiply | 100,000 | 9.8 ms | 16 ms |
| multiply | 1,000,000 | 100 ms | 640 ms |
| divide (2n by n) | 100,000 | 17 ms | 34 ms |
| gcd | 1,000 | 165 us | 44 us |
| gcd | 100,000 | 143 ms | 159 ms |
| to decimal | 1,000 | 27 us | 12 us |
| to decimal | 100,000 | 17 ms | 32 ms |

Python is faster for gcds of moderate size and for small conversions. The sieve with 4 threads factors a 64-digit semiprime in 4.3 s and a 70-digit one in 23 s. Over Q with cofactors and verification, katsura-5 takes 3.8 s and cyclic-6 2.7 s.

## Limitations

- Integration treats towers of exponentials and logarithms. Roots of x are outside it. Trigonometric integrands go through product-to-sum or the half-angle substitution, which can find an antiderivative but never prove that none exists; `integrate(sin(x)/x, x)` answers "no decision". Half-angle answers can jump where tan(x/2) has poles.
- Claims of "not elementary" are re-decided by the checker for a single exponential over Q(x) and for a simple pole on a single logarithm. For the other cases the checker verifies part of the argument and says so. Parameters are treated as free, and constants such as pi or sqrt(2) turn a negative verdict into "no decision".
- Antiderivative and summation certificates are checked at random points of 127-bit prime fields, which is a probabilistic identity test, not a formal proof.
- Primality proofs need a factor of n-1; there is no ECPP. Irreducibility over Z is certified by degree patterns when they suffice, and left uncertified otherwise (for example x^4+1). Several-variable irreducibility and gcds have no certificate.
- Multivariate factoring makes its input monic first, which is slow for large leading coefficients. Multivariate gcds are dense. Polynomials and kernels are limited to 15 variables.
- Discrete logarithms need the prime factors of the group order to fit in 62 bits. The quadratic sieve has one large prime and dense linear algebra; about 75 digits is comfortable.
- Formulas assume a generic real domain: log(x^2) and 2*log(x) are the same kernel expression, and simplification does not track branch cuts.
- There is no equation solver, no differential equations and no complex arithmetic. Limits have a derivation but no certificate. A definite sum needs a summand without poles in its range; with a symbolic limit the poles are only noted. Sums with b < a follow Karr's convention.
- Developed and measured on one x86-64 Mac; Linux with gcc and clang is exercised by CI.

## License

MIT
