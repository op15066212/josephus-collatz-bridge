# Josephus–Collatz Bridge

[中文](README.zh-CN.md) · [Lean statements](Audit.lean) · [Sources & scope](REFERENCES.md) · [Verification workflow](.github/workflows/lean.yml)

**This is not a proof of the Collatz conjecture.** This Lean 4 research snapshot studies what the step-three Josephus recurrence can tell us about the order of Collatz endpoints and the number of distinct finite reset records.

## A small example: 7 grows to 8

Take an odd step together with its mandatory division by two. Count each remaining even step separately:

    7 → 11 → 17 → 26 → 13 → 20 → 10 → 5 → 8

There are five odd rounds and three separate halvings. The multiplicative part is only 243/256, but the endpoint is larger. When can one trust the multiplier?

### A sufficient height test

Let $D_0=1$, $D_{i+1}=\lceil 3D_i/2\rceil$ and $I(x)=\min\{i:D_i>2x\}$. A separate halving counts as a **reset** when the index drops by one. For a [walk](JOW.lean#L943) from $x>0$ to $y$ with $o$ odd rounds, $s$ separate halvings and $R$ resets, [index balance](OrbitMass.lean#L1395) gives

$$I(y)+2s=I(x)+o+R.$$

Put $\rho=2-\log(2)/\log(3/2)$, and let $f(j)$ be the fractional part of $j\rho$. For $N\ge1$ pick $u$ maximizing $f(j)$ over $1\le j\le N$. The [one-index test](OrbitMass.lean#L9788) for the full window condition is

$$u+4\le 2M(1-f(u))\log(3/2).$$

* **Endpoint order.** If $1\le s\le N$ and all standard steps in the segment stay at or above the positive integer $M$, then under this test the endpoints differ and [the following comparisons agree](OrbitMass.lean#L9908):

$$y>x\iff 3^o>2^{o+s}\iff I(x)+R\le I(y)+\lfloor\rho s\rfloor.$$

* **Complexity.** If the entire orbit stays at or above $M$, the same test implies [exactly $n+1$ cumulative reset profiles](OrbitMass.lean#L9545) of length $n$ in every infinite tail, for $0\le n\le N$. A profile includes its initial zero. Its clock counts separate halvings, not all standard steps. This does not assert that an orbit satisfying the height hypothesis exists for arbitrary $M$.
* **Scales.** For [arbitrarily large choices of $N$](OrbitMass.lean#L9735), $2M\ge3(N+1)(N+4)$ suffices. The quantifier is not ‘every $N$’. See also the [record law](OrbitMass.lean#L9216) and [cycle bound](OrbitMass.lean#L9940).

## Reproduce

Install Git, [elan](https://github.com/leanprover/elan) and Python 3.10+. Run:

```sh
git clone https://github.com/op15066212/josephus-collatz-bridge.git
cd josephus-collatz-bridge
lake exe cache get
lake build
python3 verify.py
```

The toolchain is Lean 4.35.0. [Lake](lakefile.toml) pins Mathlib; the manifest fixes transitive packages. The cache step downloads upstream build artifacts, not this project's proofs. The full build is substantial. The final command runs Lean on [Audit.lean](Audit.lean), prints the statements, and checks the axiom reports of 20 selected declarations against the standard allowlist. A successful audit is **not** a check that all hypotheses hold. The script checks those declarations only, not the entire Mathlib dependency graph.

## What remains open here

[An equivalence](OrbitMass.lean#L6936) leaves two tasks: exclude nontrivial cycles and rule out arbitrarily long gain paths from a single fixed positive integer. Neither task is solved here. In particular:

- [The 46,407 bound](OrbitMass.lean#L9475) assumes an orbit staying at least 1,400,000,000. Its [avoidance corollary](OrbitMass.lean#L9483) takes finite convergence below that threshold as an explicit input, not an axiom or an included kernel certificate.
- [The near-quadratic bound](OrbitMass.lean#L9598) assumes an irrationality exponent statement. [The effective polynomial bound](OrbitMass.lean#L9669) takes a separate logarithmic gap hypothesis.
- A small exceptional proportion in the [descent sieve](OrbitMass.lean#L7225) is not the absence of exceptions.

## Attribution and reuse

Maintained by [op15066212](https://github.com/op15066212). AI-assisted research, formalization and documentation. This is a source release, not a peer-reviewed paper or a claim of priority. Please cite the repository and exact revision. Original code and Lean sources: [Apache-2.0](LICENSE). Original Markdown prose: [CC BY 4.0](LICENSE-DOCS). External dependencies and cited works retain their own terms.
