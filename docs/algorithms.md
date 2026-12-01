# Algorithms

Paths are relative to the repository root.

## Integers (`src/arith`)

Limbs are 64 bits, stored inline up to two limbs. Multiplication is schoolbook below 32 limbs, Karatsuba to 160, Toom-3 (Bodrato's sequence, points 0, 1, -1, -2, infinity) to 2200, and above that a number-theoretic transform modulo three primes c*2^40 + 1 just under 2^62 with Garner recombination into a 192-bit carry chain. Division is Knuth's algorithm D, or Burnikel-Ziegler recursion from 80 limbs. The gcd uses Lehmer steps and, from 220 limbs, a recursive half-gcd; every row operation is unimodular, so a rounding slip in the recursion costs progress and never correctness. Radix conversion splits recursively both ways. All thresholds are variables, and the test driver can shrink them so that small operands reach every branch. `wide.hpp` has a standard C++ fallback for the 128-bit products.

## Balls (`ball.cpp`)

A ball is a midpoint m*2^e with an arbitrary integer m, and a radius kept in 32 bits that is always rounded up. Pi uses Chudnovsky's series with binary splitting, log 2 a Machin-like formula, Euler's constant Brent-McMillan. Elementary functions are evaluated at the exact midpoint with argument halving and a Taylor series with an explicit tail bound, then widened by a bound on the derivative over the input ball.

## Number theory (`src/nt`)

Baillie-PSW is a base-2 strong test plus a strong Lucas test with Selfridge parameters; below 2^64 twelve Miller-Rabin bases decide. `prove_prime` factors n-1 far enough for Pocklington's theorem, or for the cube-root form of Brillhart, Lehmer and Selfridge, and certifies the factors recursively. There is no ECPP, so a number whose n-1 resists ECM is reported as unproved. Factoring runs trial division, Brent's rho to 64 bits, ECM (Suyama curves in Montgomery form, baby-step giant-step stage 2), and a self-initialising quadratic sieve with one large prime and dense elimination over GF(2). Discrete logarithms use Pohlig-Hellman, with baby-step giant-step to 40-bit prime orders and distinguished-point rho to 62.

## Polynomials (`src/poly`)

Fp[x] is factored by distinct-degree and Cantor-Zassenhaus equal-degree splitting. Z[x] uses the best of several primes, quadratic Hensel lifting on a factor tree, subset recombination up to 11 local factors and van Hoeij's lattice beyond that, with the coefficients of f g'/g as data columns added one at a time. The final answer is accepted only after exact division. Multivariate gcds use Brown's dense modular algorithm with trial division at the end. Multivariate factoring makes the input monic in one variable, factors an evaluation in Z[x], lifts by total degree in the other variables and recombines by trial division. Resultants are subresultant chains. Real roots are isolated by bisection with Descartes' rule (the Collins-Akritas form of Vincent's method).

Groebner bases over Fp use the signature algorithm of Gao, Volny and Wang with a Schreyer order, syzygy, Koszul and rewriting criteria, carrying cofactors. Over Q the same computation is repeated modulo 60-bit primes, the basis and all cofactors are reconstructed, and the result is accepted only if three exact checks pass over Q: every element is the stated combination of the generators, every generator reduces to zero, every S-polynomial reduces to zero.

## Expressions (`src/calc/expr.cpp`, `field.cpp`)

Expressions are hash-consed in a canonical form. For algebra they become rational functions in kernels. Exponential and trigonometric arguments are collected first, and a Hermite normal form of their coefficient vectors gives rationally independent generators; logarithms are split over irreducible factors; sines satisfy s^2 = 1 - c^2 and roots satisfy r^q = b. Zero testing then means reducing a numerator modulo those relations.

## Integration (`tower.cpp`, `rde.cpp`, `risch.cpp`)

Bronstein's transcendental algorithm: Hermite reduction in each level, the Lazard-Rioboo-Trager subresultants for the logarithmic part with the test that residues are constant, limited integration for logarithms, and the Risch differential equation for exponentials (weak normalisation, normal and special denominators, degree bounds, SPDE, the cancelling and non-cancelling polynomial cases). The result is one of three verdicts: an antiderivative whose derivative was tested, a proved obstruction, or no decision. Cases that would need the parametric logarithmic derivative problem end in no decision. Trigonometric integrands go through product-to-sum with undetermined coefficients, or t = tan(u/2); those routes never claim that an integral does not exist.

## Limits, series, sums (`limit.cpp`, `sum.cpp`)

Gruntz's algorithm computes the most rapidly varying subexpressions, rewrites them in one of their members and takes the leading term of a generalised series. Gosper's algorithm normalises the term ratio by dispersion; Zeilberger's method tries orders 0 to 4 and returns the telescoping certificate R.

## Certificates (`checker/src`)

| kind | the checker's argument |
| --- | --- |
| ifactor, prime | product; Pocklington conditions; trial division at the leaves |
| polyfactor | product; degree patterns modulo primes leave no proper factor degree |
| fpfactor | product; Rabin's test |
| igcd, pgcd | common divisor and a Bezout identity |
| groebner, member | cofactor identities; reduction of generators and S-polynomials |
| realroots | Sturm's theorem, also for multiplicities |
| hnf, snf, lll, charpoly | matrix identities with explicit inverses; exact Gram-Schmidt; n+1 determinants |
| antiderivative | forward-mode derivative in a 127-bit prime field with independent kernels random |
| nonelementary | bounded-degree linear algebra for y' + f y = g over Q(x); a non-constant residue |
| gosper, zeilberger | the telescoping identity at random points of the field |
| dlog, sieve | one modular power; the sampled congruences |

Field evaluation is a Schwartz-Zippel test: an accepted identity can be false only with probability around degree/2^127 per point, and a relation between kernels that the evaluator does not know can only cause a rejection.
