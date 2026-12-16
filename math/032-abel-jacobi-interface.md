# Abel–Jacobi, the period dictionary, and the bridge between the two presentations

Thirty-second of the `math/` notes. This note is purely mathematical: it records the
Abel–Jacobi interface, the Hodge-theoretic content of the converse of Abel's theorem, the
obstruction met when trying to identify the algebraic and analytic presentations of a modular
curve, and the mathematical plan for the period dictionary and the chart/path bridge.

The question throughout is the mathematical one: what data and what identities are needed to
pass between the algebraic presentation of a curve by places and divisors and the analytic
presentation by a quotient of the upper half-plane?

## 0. The principal conclusions

1. **Converse Abel is Hodge-theoretic.** For a compact Riemann surface $`X`$, a degree-zero
   divisor is principal if and only if its Abel–Jacobi class is zero. The forward direction is a
   fibre/monodromy argument. The converse direction is the identification
   $`\mathrm{Pic}^0(X) \cong H^0(X,\Omega^1)^*/\Lambda`$; its proof uses a third-kind
   differential, the Riemann bilinear relation, the Lagrangian/positivity property of the
   period subspace of holomorphic forms, and exponentiation. Equivalently, it is the comparison
   $`\mathrm{Pic}^0(X) \cong H^1(X,\mathcal{O}_X)/H^1(X,\mathbb{Z}) \cong H^{0,1}(X)/H^1(X,\mathbb{Z})`$
   obtained from the exponential sequence, Serre duality and the Hodge decomposition. The
   statement mentions only integrals of holomorphic forms, but its sufficiency is a
   Hodge-theoretic comparison.

2. **A trace-of-pullback proof of Hecke equivariance is not a proof of converse Abel.** The trace
   argument for a finite correspondence $`X \leftarrow Y \to X`$ proves functoriality of the
   Abel–Jacobi map once the Jacobian is already defined: it lifts paths, takes traces of
   pullbacks of holomorphic forms, and checks that closed lifts push forward to closed cycles.
   It avoids Hodge theory because it proves only an equality in a given Jacobian. It says
   nothing about the kernel of the Abel–Jacobi map or about principal divisors, and therefore
   cannot replace the converse theorem.

3. **The bridge is a dictionary, not another converse Abel theorem.** A general converse Abel
   theorem for compact Riemann surfaces does not construct the identification between the
   analytic quotient $`\Gamma\backslash\mathbb{H}^*`$ and the algebraic curve with its places
   and divisors. Three pieces must be supplied: a differential dictionary
   $`\Phi : S_2(\Gamma) \cong H^0(X,\Omega^1)`$, a value/chart compatibility of the place map
   $`\pi : \mathbb{H} \to X`$, and the exact projected-segment identity
   $`\int_\sigma \Phi(f) = \int f\,d\tau`$. Once these exist, the general converse Abel theorem
   gives the modular converse Abel theorem without a separate modular Riemann bilinear block
   or multiplier chain.

4. **The differential dictionary is the more mechanical half; the chart/path dictionary is the
   uncertain half.** The differential dictionary is $`q`$-expansion algebra (Rankin–Cohen
   brackets for $`q\,dt/dq`$, weight bookkeeping, cuspidal clearing, generalization from level
   $`\Gamma_1`$ to $`\Gamma_H`$). The chart/path dictionary is elementary in mathematical
   content (local charts, local branches, path integration, chain rule), but it is the place
   where the valuation-level presentation of the curve meets the analytic one; several naive
   formulations are literally false.

5. **The algebraic place space already carries its compact Riemann surface structure.** For a
   function field $`F`$ of one variable over $`\mathbb{C}`$, the set of places of $`F`$ is a
   compact connected Riemann surface, with the chart at a place given by a local uniformizer of
   $`F`$. Therefore the bridge does not need a second manifold $`\Gamma\backslash\mathbb{H}^*`$
   compared with the place surface: it needs the map $`\pi : \mathbb{H} \to X_{\mathrm{alg}}`$
   to be holomorphic into the existing charts of the place surface, and then the
   pullback/path identities along $`\pi`$.

## 1. The interface and the Abel criterion

### 1.1 Curves, places and divisors

Let $`K`$ be an algebraically closed field of characteristic $`0`$ and $`F`$ a function field in
one variable over $`K`$: some $`x \in F`$ is transcendental over $`K`$ and $`[F : K(x)]`$ is
finite. A place of $`F`$ over $`K`$ is a discrete valuation ring
$`\mathcal{O}_v \subset F`$ containing $`K`$ with fraction field $`F`$; write
$`\mathrm{ord}_v`$ for its normalized valuation, $`\mathrm{ev}_v`$ for the residue evaluation
on $`\mathcal{O}_v`$, and $`\mathrm{Res}_v`$ for residues of differentials. Let

$$\mathrm{Div}(F) = \bigoplus_v \mathbb{Z}\cdot v, \qquad
\mathrm{Div}^0(F) = \Bigl\\{ D = \sum_v n_v v : \sum_v n_v = 0 \Bigr\\},$$

$$\mathrm{Prin}(F) = \\{\mathrm{div}(f) : f \in F^\times\\}, \qquad
\mathrm{Pic}^0(K,F) = \mathrm{Div}^0(F)/\mathrm{Prin}(F).$$

When $`K = \mathbb{C}`$ and $`X`$ is the compact Riemann surface whose meromorphic function
field is $`F`$, the places are the points of $`X`$, $`F = \mathbb{C}(X)`$, and

$$V = H^0(X,\Omega^1), \qquad g = \dim_{\mathbb{C}} V.$$

The period pairing is

$$H_1(X,\mathbb{Z}) \times V \longrightarrow \mathbb{C}, \qquad
(\gamma,\omega) \longmapsto \int_\gamma \omega.$$

Its adjoint $`H_1(X,\mathbb{Z}) \to V^*`$ has image the **period lattice**
$`\Lambda \subset V^*`$:

$$\Lambda = \mathrm{im}\bigl(H_1(X,\mathbb{Z}) \to V^{\ast}\bigr), \qquad
\gamma \longmapsto \Bigl(\omega \mapsto \int_\gamma \omega\Bigr).$$

### 1.2 The Abel–Jacobi map and its criterion

For a base point $`P_0 \in X`$ and a degree-zero divisor
$`D = \sum_v n_v v`$, the **Abel–Jacobi class**

$$\mathrm{AJ}(D) = \Bigl(\omega \mapsto \sum_v n_v \int_{P_0}^{v} \omega\Bigr)
\in V^{\ast}/\Lambda$$

is the class modulo $`\Lambda`$ of the linear functional obtained by integrating from $`P_0`$
to the support of $`D`$. It is independent of the chosen paths modulo $`\Lambda`$, additive in
divisor chains, and well defined on divisor classes exactly by the forward direction of Abel's
theorem.

**(Ab) Abel's criterion.** For every $`D \in \mathrm{Div}^0(F)`$,

$$D \in \mathrm{Prin}(F) \quad \Longleftrightarrow \quad
\mathrm{AJ}(D) = 0 \quad \text{in } V^{\ast}/\Lambda.$$

The two implications are:

* **Forward Abel** $`(C_0)`$: if $`D = \mathrm{div}(f)`$, then $`\mathrm{AJ}(D) = 0`$, i.e.
  $`\mathrm{AJ}(D) \in \Lambda`$.
* **Converse Abel** $`(C_1)`$: if $`\deg D = 0`$ and $`\mathrm{AJ}(D) \in \Lambda`$, then
  $`D = \mathrm{div}(f)`$ for some $`f \in F^\times`$.

The **uniformization** is the assertion that $`\mathrm{AJ}`$ induces an isomorphism

$$\mathrm{Pic}^0(\mathbb{C},F) \\;\cong\\; V^{\ast}/\Lambda.$$

Equivalently, uniformization is the conjunction of Abel's criterion and the surjectivity of
$`\mathrm{AJ}`$ (together with the fact that $`\Lambda`$ is a full lattice in $`V^*`$, i.e.
free of rank $`2g`$, discrete and $`\mathbb{R}`$-spanning $`V^*`$).

Some arithmetic consequences of uniformization and lattice algebra are worth naming, though they
are not the subject of the bridge:

* $`(T)`$: the $`n`$-torsion of $`\mathrm{Pic}^0`$ has order $`n^{2g}`$;
* $`(D)`$: $`\mathrm{Pic}^0`$ is divisible;
* $`(F)`$: $`\mathrm{Pic}^0[n]`$ is finite;
* $`(C)`$: a correspondence acting trivially on $`V`$ acts trivially on $`\mathrm{Pic}^0`$.

They follow from the torus presentation $`V^*/\Lambda`$ and the change-of-variables identity
for divisor-level correspondence actions.

### 1.3 Forward Abel

Let $`f \in F^\times`$ and $`D = \mathrm{div}(f) = \sum_v \mathrm{ord}_v(f)\, v`$. Then

$$D = f^{\ast}(0) - f^{\ast}(\infty)$$

is the difference of two fibres of the rational map $`f : X \to \mathbb{P}^1`$. For nearby values
$`t, t'`$, the fibres $`f^*t`$ and $`f^*t'`$ are homologous: the preimage of a path from $`t`$
to $`t'`$ is an annulus whose boundary consists of the two fibres. Hence
$`\mathrm{AJ}(f^*t) - \mathrm{AJ}(f^*t')`$ is a sum of loop integrals of holomorphic forms, i.e.
lies in $`\Lambda`$. Thus $`t \mapsto \mathrm{AJ}(f^*t)`$ is locally constant modulo $`\Lambda`$
off the finitely many critical values of $`f`$. Since the complement of a finite set in
$`\mathbb{P}^1`$ is connected, it is globally constant there, and its limits at $`0`$ and
$`\infty`$ give

$$\mathrm{AJ}(D) = 0 \in V^{\ast}/\Lambda.$$

No bilinear relation enters this direction.

### 1.4 The two directions have different mathematical content

The forward direction is a fibration/monodromy argument about fibres of a function. The converse
direction is the genuinely Hodge-theoretic comparison between period data and principal
divisors. This asymmetry is fundamental for the bridge problem: a topological or
trace-of-pullback proof of a statement about $`\mathrm{AJ}`$ on divisor chains does not address
the converse.

## 2. Why converse Abel is Hodge-theoretic

### 2.1 The Hodge-theoretic form of the statement

On a compact Riemann surface $`X`$ of genus $`g`$, Hodge theory gives the decomposition

$$H^1(X,\mathbb{C}) = H^{1,0}(X) \oplus H^{0,1}(X), \qquad
H^0(X,\Omega^1) = H^{1,0}(X).$$

The period map is the map $`H_1(X,\mathbb{Z}) \to H^{1,0}(X)^*`$; its image $`\Lambda`$ is a
full lattice, and the analytic Jacobian is

$$J(X) = H^{1,0}(X)^{\ast}/\Lambda.$$

The exponential sequence

$$0 \longrightarrow \mathbb{Z} \longrightarrow \mathcal{O}_X
\longrightarrow \mathcal{O}_X^\times \longrightarrow 1$$

gives

$$\mathrm{Pic}^0(X) \cong H^1(X,\mathcal{O}_X)/H^1(X,\mathbb{Z}).$$

By Serre duality and the Hodge decomposition,
$`H^1(X,\mathcal{O}_X) \cong H^{0,1}(X) \cong H^{1,0}(X)^*`$, so
$`\mathrm{Pic}^0(X)`$ and $`J(X)`$ are the same complex torus. Converse Abel is precisely the
assertion that the Abel–Jacobi map on degree-zero divisors induces this isomorphism. In other
words,

$$\mathrm{AJ} : \mathrm{Div}^0(X)/\mathrm{Prin}(X) \longrightarrow V^{\ast}/\Lambda$$

is an isomorphism of groups. The hypothesis $`\mathrm{AJ}(D) \in \Lambda`$ is a condition on the
periods of holomorphic $`1`$-forms—on $`H^{1,0}`$—and the conclusion
$`D \in \mathrm{Prin}(X)`$ is the assertion that the kernel of this Hodge-theoretic period map
is exactly the principal divisors. The statement is therefore about the comparison of the
algebraic divisor group with the Hodge period torus, not about a purely topological invariant.

### 2.2 The bilinear relation and the Lagrangian period subspace

Choose a symplectic basis $`A_1,\dots,A_g,B_1,\dots,B_g`$ of $`H_1(X,\mathbb{Z})`$ and write

$$\Omega(\omega) = \Bigl( \bigl(\int_{A_j}\omega\bigr)_j \\;
\bigl(\int_{B_j}\omega\bigr)_j \Bigr) \in \mathbb{C}^{2g}.$$

Let $`W = \Omega(V)`$ be the space of period vectors of holomorphic $`1`$-forms. The Riemann
bilinear relations say:

* for a third-kind form $`\eta`$ with residue divisor $`D = \sum n_v v`$ (so
  $`\mathrm{Res}_v \eta = n_v`$) and every holomorphic $`\omega`$, the symplectic pairing
  $`\langle(a,b),(c,d)\rangle = b\cdot c - a\cdot d`$ satisfies
  $`\langle\Omega(\eta),\Omega(\omega)\rangle = 2\pi i\,\mathrm{AJ}(D)(\omega)`$;
* $`W`$ is isotropic: for holomorphic $`\omega, \omega'`$,
  $`\langle\Omega(\omega),\Omega(\omega')\rangle = 0`$ (Riemann's first relation);
* $`W`$ has real dimension $`2g`$, half of $`\dim_{\mathbb{R}} \mathbb{C}^{2g}`$: positivity
  of the Hodge–Riemann form
  $`i\langle\overline{\Omega(\omega)},\Omega(\omega)\rangle \gt 0`$ for $`\omega \ne 0`$
  (together with the injectivity of $`\omega \mapsto \Omega(\omega)`$) makes the period map
  injective and $`W`$ a maximal isotropic, i.e. Lagrangian, subspace of
  $`(\mathbb{C}^{2g},\langle\cdot,\cdot\rangle)`$. Hence

$$W^\perp = W.$$

The positivity is an independent analytic input; it is proved by the maximum modulus principle
for a primitive of a suitable linear combination of holomorphic forms.

### 2.3 Converse Abel by normalization of a third-kind form

Let $`D \in \mathrm{Div}^0(F)`$ and suppose $`\mathrm{AJ}(D) \in \Lambda`$. Choose
$`w \in \mathbb{Z}^{2g}`$ representing $`\mathrm{AJ}(D)`$ under the identification
$`\Lambda = \{\omega \mapsto \langle w,\Omega(\omega)\rangle : w \in \mathbb{Z}^{2g}\}`$,
and set $`v = 2\pi i\,w`$. Then

$$2\pi i\\,\mathrm{AJ}(D)(\omega) = \langle v,\Omega(\omega)\rangle
\qquad \text{for every holomorphic } \omega.$$

Choose a third-kind differential $`\eta`$ with residues $`n_v`$ at the points of $`D`$. Such an
$`\eta`$ exists because the only obstruction to prescribing residues is that their sum,
$`\deg D`$, must vanish; this is Riemann–Roch plus the residue theorem.

The bilinear relation gives

$$\langle\Omega(\eta),\Omega(\omega)\rangle
= 2\pi i\\,\mathrm{AJ}(D)(\omega)
= \langle v,\Omega(\omega)\rangle$$

for all $`\omega \in V`$, so $`\Omega(\eta) - v \in W^\perp = W`$. Hence there exists a
holomorphic differential $`\zeta`$ with

$$\Omega(\eta - \zeta) = v \in 2\pi i\\,\mathbb{Z}^{2g}.$$

Since $`A_1,\dots,B_g`$ generate $`H_1(X,\mathbb{Z})`$, every loop period of $`\eta - \zeta`$
is an integral multiple of $`2\pi i`$. Exponentiating a primitive of $`\eta - \zeta`$ gives a
single-valued meromorphic function

$$f = \exp\Bigl(\int(\eta - \zeta)\Bigr)$$

whose divisor is exactly $`D`$: the simple poles/zeros of the exponent give the coefficients
$`n_v`$, and the periods in $`2\pi i\mathbb{Z}`$ make $`\exp`$ single-valued around every loop.
Therefore $`D`$ is principal. This proves converse Abel.

The same proof can be read through the exponential sequence: the third-kind form defines a
$`\bar\partial`$-closed $`1`$-form / line bundle, the bilinear normalization is the
Hodge-theoretic orthogonal projection onto the Lagrangian subspace $`W`$, and exponentiation is
the boundary map of the exponential sequence. The conclusion is the identification
$`\mathrm{Pic}^0(X) \cong H^1(X,\mathcal{O}_X)/H^1(X,\mathbb{Z})`$.

### 2.4 The trace-of-pullback Hecke argument does not prove converse Abel

Let $`X \overset{\pi_1}{\leftarrow} Y \overset{\pi_2}{\rightarrow} X`$ be finite branched
coverings from a correspondence. For $`\eta \in \Omega^1(Y)`$, the trace
$`\mathrm{Tr}_{\pi_1}(\eta)`$ along $`\pi_1`$ is defined on a disk avoiding the branch locus by
summing the pullbacks along the local inverse branches, and extends holomorphically across
branch points: in local coordinates $`z = w^e`$ and $`\eta = h(w)\,dw`$, the trace is

$$\sum_{\zeta^e=1} h(\zeta z^{1/e})\\,\zeta z^{1/e-1}\\,dz
= \sum_{k\ge 1} a_{ek-1} z^{k-1}\\,dz,$$

if $`h(w) = \sum a_m w^m`$, hence is holomorphic at $`z = 0`$. Define the trace operator

$$T^{\ast}(\omega) = \mathrm{Tr}_{\pi_1}(\pi_2^{\ast}\omega)$$

on $`\Omega^1(X)`$, and let $`T_* = (T^*)^*`$ be its adjoint on $`\Omega^1(X)^*`$.

For a path $`\gamma`$ in $`X`$ avoiding the branch locus, lifting it to the
$`\deg\pi_1`$ paths $`\tilde\gamma_1,\dots,\tilde\gamma_d`$ on $`Y`$ gives

$$\int_\gamma \mathrm{Tr}_{\pi_1}(\eta) = \sum_i \int_{\tilde\gamma_i} \eta.$$

If $`\gamma`$ is closed, the lifts have the same set of endpoints as starting points, so
$`\sum_i \tilde\gamma_i`$ is a closed $`1`$-cycle on $`Y`$, and its pushforward
$`(\pi_2)_*(\sum_i \tilde\gamma_i)`$ is a closed $`1`$-cycle on $`X`$. Applying this to
$`\eta = \pi_2^*\omega`$ shows that $`T_*`$ preserves the period lattice $`\Lambda`$. Applying
it to a path from $`P_0`$ to $`P`$ and a generator $`P - P_0`$ gives

$$\mathrm{AJ}(T(D)) = T_{\ast}(\mathrm{AJ}(D)) \quad \text{in } J(X).$$

This is a proof of Hecke equivariance of $`\mathrm{AJ}`$ by path lifting and trace of
pullbacks. It avoids Hodge theory because it takes $`J(X)`$ and $`\Lambda`$ as already given and
produces an equality in that given torus. It has no statement about $`\mathrm{AJ}(D) = 0`$
implying $`D`$ principal, no third-kind form, no bilinear relation and no positivity. It is
orthogonal to converse Abel.

### 2.5 The modular Riemann bilinear block is the same Hodge content in modular form

On a modular curve $`X = \Gamma_H\backslash\mathbb{H}^*`$, the modular form of converse Abel
can be proved with a Riemann bilinear relation on a tiled fundamental domain of $`\Gamma_H`$.
For cusp forms $`f, g`$ of weight two, integrating over the fundamental set and applying Stokes
to the tiled boundary yields

$$\begin{aligned}
I\cdot\mathrm{pet}(f,g)
&= \frac12 \sum_q \overline{\mathrm{per}(\gamma_T q)(f)}
   \cdot(\text{edge integral of } g \text{ on the ray})\\\\
&\quad + \frac14 \sum_q \overline{\mathrm{per}(\gamma_S q)(f)}
   \cdot(\text{edge integral of } g \text{ on the arc}),
\end{aligned}$$

where $`\mathrm{pet}`$ is the Petersson pairing, $`\gamma_T,\gamma_S`$ are the side-pairing
cocycles at the two sides of the fundamental set, and $`\mathrm{per}`$ denotes segment periods.
This identity is the modular spelling of the bilinear relation
$`\langle\Omega(\eta),\Omega(\omega)\rangle = 2\pi i\cdot\mathrm{AJ}(D)(\omega)`$ on the
general curve. The resulting period-lattice criterion, together with the multiplier/Petersson
construction of a meromorphic function from a divisor, is the modular proof of converse Abel.

Thus:

* the general-curve converse Abel theorem packages the Hodge–Riemann bilinear relation in the
  normalization step of a third-kind form;
* the modular-curve converse Abel proof packages the same bilinear relation as the
  Petersson–period identity on the tiled fundamental set.

The two routes are not one without the other; they are two presentations of the same
Hodge-theoretic core. Building a dictionary and applying the general theorem would reuse the
general Hodge theorem; it does not eliminate Hodge theory from converse Abel, but it removes the
need to re-prove the modular Riemann bilinear block for that criterion.

## 3. The two presentations of a modular curve and the bridge problem

### 3.1 The analytic presentation

Let $`\Gamma = \Gamma_H(M) \le \mathrm{SL}_2(\mathbb{Z})`$ be a finite-index congruence
subgroup of the modular family, and $`X = \Gamma\backslash\mathbb{H}^*`$ the compactified
quotient. Let $`S_2(\Gamma)`$ be the space of weight-two cusp forms. A cusp form $`f`$ defines
a holomorphic $`1`$-form $`f(\tau)\,d\tau`$ on $`\mathbb{H}`$, invariant under $`\Gamma`$
because of weight two; cuspidality means it descends holomorphically to the cusps. Write
$`\mathrm{segment}(\tau_0,\tau_1)`$ for the geodesic segment in $`\mathbb{H}`$ from
$`\tau_0`$ to $`\tau_1`$. The modular **segment period** is

$$\mathrm{per}(\tau_0,\tau_1)(f) = \int_{\tau_0}^{\tau_1} f(\tau)\\,d\tau,$$

where the integral is along $`\mathrm{segment}(\tau_0,\tau_1)`$. The modular period lattice
is

$$\Lambda_\Gamma = \langle \mathrm{per}(I,\gamma\cdot I) :
\gamma \in \Gamma \rangle_{\mathbb{Z}} \subset S_2(\Gamma)^{\ast}.$$

The analytic presentation is therefore

$$X^{\mathrm{an}} = \Gamma\backslash\mathbb{H}^{\ast}, \qquad
H^0(X^{\mathrm{an}},\Omega^1) \cong S_2(\Gamma) \text{ via } f \mapsto f\\,d\tau,
\qquad \Lambda_\Gamma \subset S_2(\Gamma)^{\ast}.$$

### 3.2 The algebraic presentation

On the other hand, the modular curve has a function field

$$F = \mathbb{C}(F_0) \subset \mathbb{C}((q)),$$

where $`F_0`$ consists of the ratios of integral $`q`$-expansions of modular forms on
$`\Gamma`$. A place $`v`$ of $`F`$ is a valuation subring of $`F`$ over $`\mathbb{C}`$; the set
of places is a compact connected Riemann surface $`X_{\mathrm{alg}}`$, and its points include
cusps (the places where the modular invariant $`j`$ has a pole) and ordinary points in
$`\mathbb{H}`$. The algebraic presentation is

$$F = \mathbb{C}(X_{\mathrm{alg}}), \qquad
\mathrm{Div}^0(F), \qquad
\mathrm{Pic}^0(\mathbb{C},F).$$

There is a place map on the upper half-plane,

$$\pi : \mathbb{H} \longrightarrow X_{\mathrm{alg}}, \qquad
\tau \longmapsto \pi(\tau),$$

where $`\pi(\tau)`$ is the place corresponding to $`\tau`$. In the analytic model, $`\pi`$ is
induced by $`\tau \mapsto \Gamma\cdot\tau`$; in the algebraic model it is characterized by the
order law described below. The map is $`\Gamma`$-invariant, its fibres on $`\mathbb{H}`$ are
the $`\Gamma`$-orbits (modulo the stabilizer), and it is **not onto all places** until it is
extended to the cusps: the cusps are the places where $`j`$ has a pole.

### 3.3 What the bridge must supply

A full dictionary between the analytic and algebraic presentations consists of the following
data and identities.

**(D1) Differential dictionary.**

$$\Phi : S_2(\Gamma) \\;\cong\\; H^0(X_{\mathrm{alg}},\Omega^1),$$

a $`\mathbb{C}`$-linear isomorphism sending a cusp form $`f`$ to a holomorphic differential on
the algebraic curve, with the property that along the place map $`\pi`$ it pulls back to
$`f\,d\tau`$:

$$\pi^{\ast}(\Phi(f)) = f(\tau)\\,d\tau \qquad \text{on } \mathbb{H}.$$

**(D2) Place map, values and orders.** For the place map
$`\pi : \mathbb{H} \to X_{\mathrm{alg}}`$:

* $`\pi(\gamma\cdot\tau) = \pi(\tau)`$ for $`\gamma \in \Gamma`$;
* for a modular function $`x \in F`$ and $`\tau \in \mathbb{H}`$,
  $`\mathrm{ord}_\tau(x^{\mathrm{an}}) = e_\tau\cdot \mathrm{ord}_{\pi(\tau)}(x)`$, where
  $`e_\tau = \lvert\mathrm{Stab}_\Gamma(\tau)\rvert/2`$ is the ramification index of the
  quotient map at $`\tau`$ (so $`e_\tau = 1`$ off elliptic points, and $`e_\tau = 2`$ or $`3`$
  at elliptic points, since $`-1 \in \Gamma`$);
* for $`x`$ regular at $`\pi(\tau)`$, the value $`x^{\mathrm{an}}(\tau)`$ equals the evaluation
  of $`x`$ at the place $`\pi(\tau)`$; more generally, the local reading of $`x`$ at
  $`\pi(\tau)`$ and its analytic value agree where the place evaluation is finite;
* $`\pi`$ is holomorphic from $`\mathbb{H}`$ into the compact Riemann surface
  $`X_{\mathrm{alg}}`$: for a place $`v = \pi(\tau_0)`$ and a local parameter $`t_v`$ at
  $`v`$ ($`\mathrm{ord}_v t_v = 1`$, $`t_v(v) = 0`$), the chart coordinate
  $`\tau \mapsto t_v(\pi(\tau)) = \mathrm{ev}_{\pi(\tau)}(t_v)`$ is analytic near $`\tau_0`$,
  vanishes at $`\tau_0`$, and has zero of order $`e_{\tau_0}`$. Equivalently, the chart of
  $`X_{\mathrm{alg}}`$ centred at $`v`$ composes with $`\pi`$ to a holomorphic function, and
  $`\pi`$ is a local biholomorphism off elliptic points and has local model
  $`z \mapsto z^{e_\tau}`$ at an elliptic point.

**(D3) Path/period identity.** For every $`\tau_0, \tau_1 \in \mathbb{H}`$, the path

$$\sigma = \pi\circ\mathrm{segment}(\tau_0,\tau_1)$$

is a path in $`X_{\mathrm{alg}}`$ from $`\pi(\tau_0)`$ to $`\pi(\tau_1)`$, and

$$\int_\sigma \Phi(f) = \int_{\tau_0}^{\tau_1} f(\tau)\\,d\tau
\qquad \text{for every } f \in S_2(\Gamma).$$

For the basepoint $`I`$, this gives

$$\int_{\pi\circ\mathrm{segment}(I,\tau)} \Phi(f) = \mathrm{per}(I,\tau)(f).$$

The identity is **exact**, with no period correction.

A **minimal bridge** sufficient for the modular converse Abel theorem needs only (D1) with
$`\Phi`$ an isomorphism, (D2) enough to make $`\pi`$ and the paths well-defined (holomorphy
on $`\mathbb{H}`$, fibres equal to $`\Gamma`$-orbits, ramification indices), and (D3) for
segments from the basepoint $`I`$. A **full bridge** additionally identifies the full period
lattices,

$$\Phi^{\ast}(\Lambda_{\mathrm{alg}}) = \Lambda_\Gamma,$$

and controls arbitrary paths and loops; that is not needed for the criterion.

### 3.4 The difficulties encountered in the bridge search

The bridge search ran into several structural and local obstacles. They are mathematical and
must be distinguished from one another.

#### 3.4.1 Valuation-level versus analytic-level data

The algebraic dictionary initially supplies only valuation-level data:

* the place $`\pi(\tau)`$ is characterized by its valuation ring, its order function and the
  boundedness of modular-function realizations near $`\tau`$;
* for every nonzero modular function $`x`$, the meromorphic order of its analytic realization
  on $`\mathbb{H}`$ is $`e_\tau\cdot\mathrm{ord}_{\pi(\tau)}(x)`$.

This gives orders, but not a continuous map into charts, not derivatives, not paths, and not
the actual values of functions at points of the place surface. A value-level theorem
(GAGA-type identification of invariant meromorphic functions with elements of $`F`$) identifies
functions and their orders or values, but it does not by itself identify charts, derivatives,
or paths of the place surface with the upper half-plane and its segment paths. The analytic
charts of the place surface come from local uniformizers in the function field, not from the
coordinate $`\tau`$ on $`\mathbb{H}`$.

#### 3.4.2 The naive chart identity is false

A natural first guess is that a chart at the place $`\pi(\tau_0)`$ should send $`\pi(\tau)`$
to $`\tau`$ itself:

$$\mathrm{chart}_{\pi(\tau_0)}(\pi(\tau)) = \tau.$$

This is false in several ways:

* a chart centred at a point $`v`$ sends $`v`$ itself to $`0`$, not to a nonzero point. At
  $`\tau = \tau_0`$ the left side would be $`0`$ while the right side is
  $`\tau_0 \in \mathbb{H}`$;
* at an elliptic point $`\tau_0`$, the local coordinate of $`\pi(\tau)`$ has a zero of order
  $`e_{\tau_0} \gt 1`$. It behaves like
  $`c\cdot(\tau - \tau_0)^{e_{\tau_0}}`$ times an analytic unit, not like
  $`\tau - \tau_0`$;
* even away from elliptic points, the relation between the chart coordinate at $`v`$ and the
  upper-half-plane coordinate $`\tau`$ is an analytic change of coordinate, not the identity
  $`\tau - \tau_0`$; only at $`\tau_0`$ do they match up to a nonvanishing derivative.

The correct statement is not an equality with the segment parameter, but an analyticity and
vanishing-order statement for the local parameter pulled back along $`\pi`$, exactly as in
(D2).

#### 3.4.3 The naive chart reading of a differential is false

A second natural guess is that the chart reading of $`\Phi(f)`$ at $`\pi(\tau)`$ evaluated at a
complex number $`z`$ near $`\tau`$ equals $`f(\tau)`$ (or $`f(z)`$). This is also false:

* a chart centred at a place $`v`$ has its coordinate origin at $`v`$; to read a differential at
  $`v`$ one evaluates its chart coefficient at $`0`$ (or near the image of $`v`$), not at the
  absolute number $`\tau`$;
* a $`1`$-form transforms by the derivative of the coordinate change. The pullback relation
  $`\pi^*(\Phi(f)) = f\,d\tau`$ involves the derivative of $`t_v\circ\pi`$. At an elliptic
  point this derivative vanishes (the local model is $`z \mapsto z^e`$), so no equality of
  coefficients with $`f`$ can hold without the chain-rule factor;
* the correct statement is the differential pullback
  $`\pi^*(\Phi(f)) = f\,d\tau`$, which is a statement about $`1`$-forms and their chart
  readings with Jacobians, not a pointwise equality of functions on a neighbourhood of
  $`\tau`$.

#### 3.4.4 Missing value compatibility between evaluation and analytic realization

The order law gives $`\mathrm{ord}_\tau(x) = e_\tau\,\mathrm{ord}_{\pi(\tau)}(x)`$, but to
prove that the chart coordinate $`\tau \mapsto t_v(\pi(\tau))`$ is analytic one needs to know
that the place evaluation of $`t_v`$ at $`\pi(\tau)`$ agrees with the analytic value of the
corresponding modular function $`t_v`$ at $`\tau`$ (where it is defined). This value-level
compatibility is not a consequence of the order law alone. It requires the uniqueness of the
$`\mathbb{C}`$-algebra evaluation map on the valuation ring of a rational place and the fact
that the analytic realization of modular functions is compatible with addition, multiplication
and constants. Only after this identification can the order law be applied to the chart
coordinate and conclude that $`\tau \mapsto t_v(\pi(\tau))`$ is analytic of order $`e_\tau`$.

#### 3.4.5 Local branch and chart-source membership

Even with the chart coordinate analytic, one must show that $`\pi(\tau)`$ actually lies in the
chart neighbourhood of $`v = \pi(\tau_0)`$ and equals the local inverse branch of the chart:

$$\pi(\tau) = \mathrm{chart}_v^{-1}\bigl(t_v(\pi(\tau))\bigr)$$

for $`\tau`$ near $`\tau_0`$. This is a local identity of places, and it uses the uniqueness of
the place with a given value of a local uniformizer (local branch uniqueness). Without it, the
composite of $`\pi`$ with a chart is merely a function on $`\mathbb{H}`$; to prove $`\pi`$ is
holomorphic into $`X_{\mathrm{alg}}`$ one must also know that this function is the chart
reading of $`\pi(\tau)`$ and that $`\pi(\tau)`$ remains in the chart source. This is a genuine
local analytic step, not a formal consequence of the order law.

#### 3.4.6 Scope inflation of the full bridge

The full bridge asks for compatibility along all paths, membership of all loop periods in
$`\Lambda_\Gamma`$, the reverse inclusion of the period lattices, and cusp behavior. Most of
this is unnecessary for the Abel criterion. In particular:

* The modular converse Abel criterion for divisors supported on $`\pi(\mathbb{H})`$ needs only
  the exact projected segments from the base point $`I`$ to $`\pi(\tau)`$. The period lattice
  of the algebraic curve absorbs differences of paths; one does not need arbitrary-path
  compatibility modulo $`\Lambda_\Gamma`$.
* Loop periods and the full lattice identification are only needed if one wants a full
  comparison of the two Abel–Jacobi maps as maps on the same torus, or the operator/Hecke
  functoriality in the curve's own period lattice.
* The cusps are not in the image of $`\pi : \mathbb{H} \to X_{\mathrm{alg}}`$. For the
  criterion on divisors $`D = \sum_{\tau \in \mathbb{H}} c(\tau)\pi(\tau)`$ of degree zero, no
  cusp extension is needed. A cusp extension is needed for the full comparison or for a map on
  the compactification.

#### 3.4.7 What went wrong in the earlier bridge formulation

The earlier bridge formulation made four mistakes:

1. **It stated a chart equality with the segment parameter that is false.** Requiring the chart
   at $`\pi(\tau(t_0))`$ to send $`\pi(\tau(t))`$ to the upper-half-plane point $`\tau(t)`$
   contradicts the chart centre and fails at elliptic points, where the chart coordinate has
   order $`e \gt 1`$.
2. **It stated a chart-reading formula for $`\Phi(f)`$ that used the wrong chart coordinate and
   omitted the chain rule.** $`\Phi(f)`$ is a $`1`$-form; its chart reading is the coefficient
   against a local coordinate, and the pullback along $`\pi`$ involves the derivative of the
   coordinate, which vanishes at elliptic points.
3. **It did not establish value compatibility between place evaluation and analytic
   realization.** The order law alone cannot yield holomorphy of the chart coordinate; the
   missing step is the identification of the place's residue evaluation with the analytic value
   of a modular function on its valuation ring, and the local branch/source membership of
   $`\pi`$.
4. **It aimed at the full comparison and assumed its dictionary predicates as hypotheses
   instead of proving them.** The full comparison includes arbitrary paths, loop periods,
   cusps and both lattice inclusions; the criterion needs much less, and the false predicates
   made the conditional reductions vacuous as a route to the criterion.

The positive lesson is that the place surface already is a compact Riemann surface with
function-field charts. The corrected formulation is local and chart-intrinsic: holomorphy of
$`\pi`$ into the existing charts, value compatibility, and the pullback/path identity of
$`\Phi`$.

## 4. The mathematical plan

### 4.1 Goal A: the differential dictionary $`\Phi`$

**Statement.** There is a $`\mathbb{C}`$-linear isomorphism

$$\Phi : S_2(\Gamma) \longrightarrow H^0(X_{\mathrm{alg}},\Omega^1)$$

such that, for the place map $`\pi : \mathbb{H} \to X_{\mathrm{alg}}`$, the pullback of the
holomorphic $`1`$-form $`\Phi(f)`$ along $`\pi`$ is $`f(\tau)\,d\tau`$:

$$\pi^{\ast}(\Phi(f)) = f(\tau)\\,d\tau \qquad \text{on } \mathbb{H}.$$

In particular $`\Phi`$ is injective (since $`f\,d\tau = 0`$ implies $`f = 0`$) and, if the
dimensions agree ($`\dim S_2(\Gamma) = g(X_{\mathrm{alg}})`$), surjective.

**Construction.** Choose a nonconstant modular function $`t \in F`$. The module of Kähler
differentials $`\Omega^1(F/\mathbb{C})`$ is free of rank one over $`F`$, generated by
$`dt`$. Define

$$\Phi(f) = \frac{f}{dt/d\tau}\\,dt,$$

or equivalently, in the $`q`$-coordinate,

$$q\\,\frac{dt}{dq} = \frac{\theta A\cdot B - A\cdot \theta B}{B^2}$$

for a presentation $`t = A/B`$ as a ratio of modular forms $`A, B`$ of the same weight, where
$`\theta = q\,d/dq`$. The numerator $`\theta A\cdot B - A\cdot \theta B`$ is a holomorphic
modular form of weight $`2k+2`$ (the first Rankin–Cohen bracket). Weight bookkeeping shows that
$`f/(dt/d\tau)`$ is a modular function; cuspidal vanishing of $`f`$ at the cusps, together with
sufficient vanishing of the denominator, clears the cuspidal poles of the resulting
differential. One then obtains a regular differential at every place of
$`X_{\mathrm{alg}}`$, and the pullback relation follows from the chain rule
$`dt = (dt/d\tau)\,d\tau`$.

**Work items.**

1. Prove the general nonconstant-$`t`$ identity expressing $`dt/d\tau`$ in terms of the
   $`q`$-Euler derivative and the Rankin–Cohen bracket, with the correct weight and
   $`q`$-expansion.
2. Generalize the construction from level $`\Gamma_1(N)`$ to the intermediate congruence
   subgroup $`\Gamma_H(M)`$ (the same $`q`$-expansion/function-field construction applies
   whenever $`\Gamma_1(N) \le \Gamma_H(M) \le \Gamma_0(N)`$).
3. Check that $`\Phi(f)`$ is regular at all places, including the cusps, and that the
   assignment is bijective (or at least surjective; injectivity is immediate from
   $`f\,d\tau = 0`$).
4. Record the pullback identity $`\pi^*(\Phi(f)) = f\,d\tau`$ as the bridge to the analytic
   model.

This goal is algebraic $`q`$-expansion work; it uses no uniformization of the quotient and no
analytic chart dictionary.

### 4.2 Goal B: value compatibility and holomorphy of the place map

**B1. Value compatibility.** For every place $`v = \pi(\tau)`$ with
$`\tau \in \mathbb{H}`$ and every modular function $`x \in F`$ that is regular at $`v`$ (i.e.
$`x \in \mathcal{O}_v`$), the analytic value of $`x`$ at $`\tau`$ equals the residue value of
$`x`$ at the place $`v`$:

$$x^{\mathrm{an}}(\tau) = \mathrm{ev}_v(x) \qquad (x \in \mathcal{O}_v).$$

More generally, near $`\tau_0`$, the equality holds for all places $`\pi(\tau)`$ in a
neighbourhood in which $`x`$ remains integral, and extends meromorphically where $`x`$ has a
pole. The proof uses:

* the uniqueness of a $`\mathbb{C}`$-algebra map from the valuation ring $`\mathcal{O}_v`$ to
  $`\mathbb{C}`$ (the residue field is $`\mathbb{C}`$ for a rational place), and
* the fact that the analytic realization of modular functions is compatible with constants,
  addition and multiplication.

**B2. Chart holomorphy.** Fix $`\tau_0 \in \mathbb{H}`$, $`v = \pi(\tau_0)`$, and choose a
local parameter $`t_v`$ at $`v`$ with $`\mathrm{ord}_v(t_v) = 1`$, $`t_v(v) = 0`$. Consider
the chart coordinate

$$c(\tau) = t_v(\pi(\tau)) = \mathrm{ev}_{\pi(\tau)}(t_v).$$

Prove:

1. $`c`$ is analytic near $`\tau_0`$, $`c(\tau_0) = 0`$, and its zero order at $`\tau_0`$ is
   $`e_{\tau_0} = \lvert\mathrm{Stab}_\Gamma(\tau_0)\rvert/2`$ (the ramification index of the
   quotient map; $`e = 1`$ off elliptic points, $`e = 2`$ or $`3`$ at elliptic points).
2. For $`\tau`$ near $`\tau_0`$, $`\pi(\tau)`$ lies in the chart source at $`v`$ and equals the
   local inverse branch of the chart:
   $`\pi(\tau) = \mathrm{chart}_v^{-1}(c(\tau))`$.
3. Consequently $`\pi : \mathbb{H} \to X_{\mathrm{alg}}`$ is holomorphic into the existing
   compact Riemann surface structure on the place space. Away from elliptic points it is a
   local biholomorphism; at an elliptic point it has local model
   $`z \mapsto z^{e_{\tau_0}}`$ (up to an analytic unit).
4. The fibres of $`\pi`$ on $`\mathbb{H}`$ are the $`\Gamma`$-orbits, and $`\pi`$ is
   continuous, so the images of segments $`\mathrm{segment}(\tau_0,\tau_1)`$ are paths in
   $`X_{\mathrm{alg}}`$.

This goal is the local analytic core of the bridge. Its only global input about the target
manifold is the existence of the compact Riemann surface structure and of the function-field
charts on its places; no second manifold or second atlas is introduced.

### 4.3 Goal C: pullback and the exact projected-segment identity

**C1. Pullback of differentials.** For every $`f \in S_2(\Gamma)`$:

$$\pi^{\ast}(\Phi(f)) = f(\tau)\\,d\tau
\qquad \text{as holomorphic } 1\text{-forms on } \mathbb{H}.$$

In local chart coordinates this is the chain-rule identity: if $`u = t_v(\pi(\tau))`$ is the
chart coordinate, then the chart reading $`g(u)`$ of $`\Phi(f)`$ satisfies

$$g(u)\\,\frac{du}{d\tau} = f(\tau),$$

and at a branch point $`du/d\tau`$ vanishes to order $`e_{\tau_0} - 1`$ while $`g`$ has a
compensating zero; as a statement about $`1`$-forms the pullback is well defined and
holomorphic at elliptic points.

**C2. Projected-segment identity.** For every $`\tau_0, \tau_1 \in \mathbb{H}`$, the path
$`\sigma = \pi \circ \mathrm{segment}(\tau_0, \tau_1)`$ is a path from $`\pi(\tau_0)`$ to
$`\pi(\tau_1)`$ in $`X_{\mathrm{alg}}`$, and for every $`f \in S_2(\Gamma)`$:

$$\int_\sigma \Phi(f) = \int_{\tau_0}^{\tau_1} f(\tau)\\,d\tau.$$

In particular, from the basepoint $`I`$:

$$\int_{\pi \circ \mathrm{segment}(I,\tau)} \Phi(f) = \mathrm{per}(I,\tau)(f).$$

**Proof idea.** Use C1 and the change-of-variables formula for path integrals of holomorphic
$`1`$-forms under the holomorphic map $`\pi`$. On a charted piece of the path, both sides are
the integral of $`f(\tau)\,d\tau`$ over a subinterval of
$`\mathrm{segment}(\tau_0,\tau_1)`$; at elliptic points the path can be split at the isolated
branch points, where the differential identity still holds. The exactness (no period
correction) is the essential feature: it gives a canonical representative of the Abel–Jacobi
functional at each $`\tau`$.

**Work items.**

1. Prove the local chain-rule identity for the chart reading of $`\Phi(f)`$ under $`\pi`$.
2. Prove the path-integral change of variables for a holomorphic map between Riemann surfaces,
   in the charted-space language of the place surface and the $`\mathbb{H}`$-segments.
3. Handle the elliptic branch points by passing to $`1`$-forms or by splitting the path.
4. Define the projected paths $`\sigma_\tau`$ from $`I`$, and establish the exact segment
   identity.

### 4.4 Goal D: the modular converse Abel theorem from the dictionary

Assume Goals A–C. Let $`c : \mathbb{H} \to \mathbb{Z}`$ be finitely supported and let

$$D = \sum_{\tau \in \mathbb{H}} c(\tau)\cdot \pi(\tau)
\in \mathrm{Div}^0(X_{\mathrm{alg}}),$$

with $`\deg D = 0`$. Let $`\mathrm{per}_D \in S_2(\Gamma)^*`$ be the period functional

$$\mathrm{per}_D(f) = \sum_{\tau \in \mathbb{H}} c(\tau)\cdot
\mathrm{per}(I,\tau)(f),$$

and suppose $`\mathrm{per}_D \in \Lambda_\Gamma`$, where

$$\Lambda_\Gamma = \langle \mathrm{per}(I,\gamma\cdot I) :
\gamma \in \Gamma \rangle_{\mathbb{Z}}.$$

Then $`D \in \mathrm{Prin}(F)`$, i.e. $`D`$ is the divisor of a modular function.

**Proof.**

1. For each $`\tau`$, let
   $`\sigma_\tau = \pi \circ \mathrm{segment}(I,\tau)`$ be the projected path from
   $`P_0 = \pi(I)`$ to $`\pi(\tau)`$. By the projected-segment identity (Goal C),
   $`\mathrm{AJ}_{X_{\mathrm{alg}}}(D)(\Phi(f)) = \sum_\tau c(\tau)
   \int_{\sigma_\tau} \Phi(f) = \mathrm{per}_D(f)`$. Therefore, under the dual map
   $`\Phi^* : H^0(X_{\mathrm{alg}},\Omega^1)^* \to S_2(\Gamma)^*`$, the Abel–Jacobi
   functional of $`D`$ is represented by $`\mathrm{per}_D`$.
2. Write $`\mathrm{per}_D = \sum_\gamma n_\gamma
   \mathrm{per}(I,\gamma\cdot I)`$ (finite sum, $`n_\gamma \in \mathbb{Z}`$). For each
   $`\gamma \in \Gamma`$, the projected path $`\sigma_{\gamma\cdot I}`$ is a loop at
   $`P_0`$ because $`\pi(\gamma\cdot I) = \pi(I)`$. Its period against $`\Phi(f)`$ is
   $`\mathrm{per}(I,\gamma\cdot I)(f)`$. Hence the functional
   $`u' = \sum_\gamma n_\gamma (f \mapsto \int_{\sigma_{\gamma\cdot I}} \Phi(f))`$ is a
   $`\mathbb{Z}`$-linear combination of loop integrals on $`X_{\mathrm{alg}}`$, i.e. lies in
   the period lattice $`\Lambda_{\mathrm{alg}}`$ of $`X_{\mathrm{alg}}`$ (under the
   identification $`\Omega^1(X_{\mathrm{alg}}) = H^0`$). Since $`\Phi`$ is an isomorphism,
   $`\Phi^*`$ is injective (and in fact an isomorphism), so the functional of $`D`$ equals
   $`u'`$.
3. Therefore $`\mathrm{AJ}_{X_{\mathrm{alg}}}(D) \in \Lambda_{\mathrm{alg}}`$. By the
   general converse Abel theorem on the compact Riemann surface $`X_{\mathrm{alg}}`$
   (Section 2: third-kind form + Riemann bilinear relation/Lagrangian normalization +
   exponentiation), $`D`$ is principal.

This proves the modular converse Abel theorem from the dictionary and the general converse Abel
theorem. It avoids a separate modular Riemann bilinear/Petersson block and a multiplier chain;
the Hodge input is supplied by the general theorem. No cusp extension, no full loop-period
comparison, and no reverse lattice inclusion is needed.

### 4.5 Goal E (optional): the full dictionary

The following additional statements complete the full bridge; they are not required for Goal D.

**E1. Cusp extension.** Compactify $`\mathbb{H}`$ to
$`\mathbb{H}^* = \mathbb{H} \cup \mathbb{P}^1(\mathbb{Q})`$. For a cusp $`c`$ of width
$`w`$ and the corresponding cusp place $`v_c`$ of $`F`$, the local parameter

$$q_w(\tau) = \exp(2\pi i\\,\tau/w)$$

after translating $`c`$ to $`\infty`$ gives a punctured disk chart. Extend $`\pi`$ to the cusps
by setting $`\pi(c) = v_c`$ and prove that the local chart coordinate
$`t_{v_c}(\pi(\tau))`$ is a power of $`q_w`$ times an analytic unit, so that
$`\pi : \mathbb{H}^* \to X_{\mathrm{alg}}`$ is holomorphic at the cusps as well.

**E2. Covering and full lattice comparison.** Remove the finite branch/cusp locus $`S`$ in
$`X_{\mathrm{alg}}`$. On the complement of $`\pi^{-1}(S)`$, the map $`\pi`$ is a covering
onto its image with fibres the $`\Gamma`$-orbits. Path lifting and the identification of the
fibres give the full loop-period comparison

$$\Phi^{\ast}(\Lambda_{\mathrm{alg}}) = \Lambda_\Gamma,$$

and the full segment compatibility for arbitrary paths $`\tau_0 \to \tau_1`$ (not only those
from $`I`$). This yields the statement that the two period data and the two Abel–Jacobi maps
agree in the strong sense (map-level and lattice-level), which is what a full dictionary or
functoriality statement on the curve's period lattice would require.

**E3. Cusps and divisors.** Extend the divisor/place dictionary to cusps and prove the
corresponding Abel–Jacobi criterion for divisors on the compactified curve. This is not needed
for the criterion on divisors supported on $`\mathbb{H}`$.

## 5. Order of work and what is uncertain

1. **The differential dictionary (Goal A) is the first piece.** It is algebraic
   $`q`$-expansion work and is useful independently of the chart/path dictionary: it
   identifies the Hodge summand $`H^0(X_{\mathrm{alg}},\Omega^1)`$ with cusp forms.
2. **The chart/path dictionary (Goals B and C) is the second and load-bearing piece.** The
   first concrete questions are:
   * the exact value-compatibility statement
     $`x^{\mathrm{an}}(\tau) = \mathrm{ev}_{\pi(\tau)}(x)`$ for regular functions, and its
     proof from the uniqueness of the evaluation map on the valuation ring;
   * the analyticity and vanishing order of $`\tau \mapsto t_v(\pi(\tau))`$ and the
     local-branch equality $`\pi(\tau) = \mathrm{chart}_v^{-1}(c(\tau))`$ near $`\tau_0`$;
   * the pullback identity $`\pi^*(\Phi(f)) = f\,d\tau`$ and the path-integral change of
     variables.
   These are mathematically local but were not proved in the earlier bridge attempt; they are
   where the uncertain cost lies.
3. **Goal D follows once A–C hold.** It gives the modular converse Abel theorem via the general
   converse Abel theorem and the dictionary. It is the validation and reuse goal of the bridge.
4. **Goal E is optional and later.** Cusp extension, covering map, full loop/lattice comparison
   and compactified divisors are extra for a full dictionary; they are not needed for the
   converse criterion on divisors supported on $`\mathbb{H}`$.

### 5.1 What the bridge does and does not remove

* It **does not remove Hodge theory** from converse Abel. The general converse Abel theorem is
  Hodge-theoretic (third-kind form, Riemann bilinear relation, Lagrangian period subspace,
  positivity, exponential sequence). The modular Riemann bilinear/Petersson identity is a
  presentation of the same Hodge content on the modular curve.
* It **does remove the need to reprove the modular Riemann bilinear block** for the modular
  criterion if one builds the dictionary and invokes the general converse Abel theorem.
* It **does add the dictionary problem**: a differential dictionary $`\Phi`$, value/chart
  compatibility of the place map $`\pi`$, and the pullback/projected-segment identity. The
  differential dictionary is algebraic; the value/chart compatibility and projected-segment
  identity are the analytic bridge.
* The trace-of-pullback proof of Hecke equivariance is independent of all of this: it proves
  functoriality of $`\mathrm{AJ}`$ under correspondences but neither converse Abel nor the
  dictionary.

### 5.2 Summary of the mathematical obstacles

| obstacle | mathematical nature | corrected formulation |
|---|---|---|
| place map has only valuation/order data | algebraic vs analytic presentation | prove value compatibility $`x^{\mathrm{an}}(\tau) = \mathrm{ev}_{\pi(\tau)}(x)`$ for regular $`x`$ |
| chart centred at $`v`$ vs upper-half-plane coordinate | local analytic coordinate change | $`\tau \mapsto t_v(\pi(\tau))`$ analytic of order $`e_\tau`$; no equality with $`\tau`$ |
| ramification at elliptic points | quotient by a group containing $`-1`$ | local model $`z \mapsto z^{e_\tau}`$, $`2e_\tau = \lvert\mathrm{Stab}_\Gamma(\tau)\rvert`$ |
| $`1`$-form reading | chart coefficient vs pullback | prove $`\pi^*(\Phi(f)) = f\,d\tau`$ with chain-rule factor |
| local chart source | uniqueness of place from local parameter | prove $`\pi(\tau) = \mathrm{chart}_v^{-1}(t_v(\pi(\tau)))`$ near $`\tau_0`$ |
| full comparison vs minimal criterion | scope | exact projected segments from $`I`$ suffice; loops/cusps/lattice comparison optional |
| earlier bridge hypotheses | several are false as stated | replace by the intrinsic value/chart pullback statements above |

The plan is therefore a local analytic dictionary plus an algebraic differential dictionary,
with the global Hodge theorem supplied by the general converse Abel theorem. The place surface
already has its compact Riemann surface charts; the bridge is the holomorphy of $`\pi`$ into
those charts and the pullback identity of $`\Phi`$, not a second uniformization of the curve.

## 6. Confirmation of the plan

The constructions and identities of §4 are valid as stated, with one normalization adjustment in
Goal A/C. The bridge route of §3.3 therefore works mathematically, and §2.5's expectation is
confirmed: the modular converse Abel theorem follows from the dictionary and the general
converse Abel theorem without reproving a modular Riemann bilinear/Petersson relation or a
multiplier chain. The Hodge-theoretic input is still the general converse Abel theorem; what is
removed is its modular re-derivation.

### 6.1 Goal A: the differential dictionary

The dictionary
$`\Phi : S_2(\Gamma_H(M)) \cong H^0(X_H(M),\Omega^1)`$ exists as planned. Its construction is
by the $`q`$-expansion dictionary at level $`\Gamma_H(M)`$: a weight-two cusp form is matched
to a holomorphic differential of the $`X_H(M)`$ function field by its $`q`$-expansion, using the
$`\Gamma_1(M)`$ basis and the $`\Gamma_H(M)`$ regularity step over
$`\overline{\mathbb{Q}}`$, together with the constant-field-extension theorem for regular
differentials. No dimension equality or Riemann–Roch count is needed for the dictionary itself.
The explicit description in the $`t = j`$ coordinate holds:

$$\Phi(f) = x\cdot Dj, \qquad x\cdot\theta(j) = q(f), \qquad
\theta = q\\,\frac{d}{dq}.$$

The general nonconstant-$`t`$ Rankin–Cohen formula of §4.1 is not needed for the dictionary;
the $`t = j`$ description above is sufficient and agrees with the construction.

**Normalization correction.** The $`q`$-expanded dictionary above is normalized so that its
$`q`$-expansion coordinate is $`f`$. Since
$`d/d\tau = 2\pi i\,q\,d/dq = 2\pi i\,\theta`$, its pullback along $`\pi`$ is

$$\pi^{\ast}(\Phi(f)) = 2\pi i \cdot f\\,d\tau,$$

not $`f\,d\tau`$. The period-normalized dictionary is the scalar multiple

$$\Phi_{\mathrm{per}}(f) = (2\pi i)^{-1}\cdot\Phi(f),$$

and it satisfies the pullback identity of §3.3 (D1) exactly:

$$\pi^{\ast}(\Phi_{\mathrm{per}}(f)) = f\\,d\tau.$$

The factor $`2\pi i`$ is the only adjustment to the original plan; it is forced by the
convention $`\theta = q\,d/dq`$ in the algebraic function field versus $`d/d\tau`$ in the
analytic model.

### 6.2 Goal B: value compatibility and holomorphy of $`\pi`$

The value-level compatibility of §3.4.4 is valid. For $`v = \pi(\tau)`$ and $`x`$ regular at
$`v`$,

$$x^{\mathrm{an}}(\tau) = \mathrm{ev}_v(x).$$

Mathematically, the proof is the local-ring argument at the valuation ring: the integral closure
of the modular-forms ring in the function field is a Dedekind domain with fraction field
$`F`$; localizing at the centre prime of $`v`$ writes $`x`$ as a quotient of integral elements
with denominator a unit at $`v`$; every integral element is a modular form divided by a power of
the discriminant, whose denominator is non-vanishing on $`\mathbb{H}`$. Combining the
numerators and denominators gives a quotient with denominator non-vanishing at $`\tau`$, and the
uniqueness of the $`\mathbb{C}`$-algebra residue map on the valuation ring identifies the place
value with the analytic value.

Consequently the local-parameter chart coordinate

$$\tau \mapsto t_v(\pi(\tau)) = \mathrm{ev}_{\pi(\tau)}(t_v)$$

is analytic near $`\tau_0`$, vanishes at $`\tau_0`$, and has zero of order $`e_{\tau_0}`$. The
chart-source membership and local branch identity
$`\pi(\tau) = \mathrm{chart}_v^{-1}(t_v(\pi(\tau)))`$ follow near $`\tau_0`$, so $`\pi`$ is
holomorphic into the existing compact Riemann surface $`X_{\mathrm{alg}}`$; away from elliptic
points it is a local biholomorphism, and at an elliptic point it has local model
$`z \mapsto z^{e_{\tau_0}}`$ up to an analytic unit. The fibres of $`\pi`$ on $`\mathbb{H}`$
are the $`\Gamma`$-orbits as expected, and projected segments are paths. This resolves the
obstacles recorded in §3.4.4 and §3.4.5.

### 6.3 Goal C: the pullback and projected-segment identity

For the period-normalized dictionary $`\Phi_{\mathrm{per}}`$, the local pullback law

$$\pi^{\ast}(\Phi_{\mathrm{per}}(f)) = f\\,d\tau$$

holds on $`\mathbb{H}`$, in the intrinsic chart-centred form of §3.3 (D1) with the chain-rule
factor $`d(t_v \circ \pi)/d\tau`$. At an elliptic point this factor vanishes to order
$`e_{\tau_0} - 1`$, and the chart coefficient of $`\Phi_{\mathrm{per}}(f)`$ compensates; the
differential statement needs no division by a vanishing derivative. Equivalently, the
unnormalized $`q`$-expansion dictionary satisfies the same law with $`2\pi i\,f\,d\tau`$.

The change-of-variables/path-integral identity then gives, for the projected path
$`\sigma = \pi \circ \mathrm{segment}(\tau_0, \tau_1)`$,

$$\int_\sigma \Phi_{\mathrm{per}}(f)
= \int_{\tau_0}^{\tau_1} f(\tau)\\,d\tau$$

for every weight-two cusp form $`f`$, with no period correction and no cusp extension. In
particular the basepoint segment identity ($`\tau_0 = I`$) holds exactly. The exactness is what
the minimal converse-Abel argument needs.

### 6.4 Goal D: the modular converse Abel theorem

The minimal bridge of §3.3 suffices, as planned. Let $`c : \mathbb{H} \to \mathbb{Z}`$ be
finitely supported with $`\deg\bigl(\sum_\tau c(\tau)\pi(\tau)\bigr) = 0`$ and

$$\mathrm{per}_c(f) = \sum_\tau c(\tau)\cdot \mathrm{per}(I,\tau)(f)
\in \Lambda_\Gamma.$$

Using the exact projected segments from $`I`$, the curve Abel–Jacobi functional of the divisor
maps under $`\Phi_{\mathrm{per}}`$ to $`\mathrm{per}_c`$. Writing
$`\mathrm{per}_c = \sum_\gamma n_\gamma\,\mathrm{per}(I,\gamma\cdot I)`$ with
$`n_\gamma \in \mathbb{Z}`$, each $`\sigma_{\gamma\cdot I}`$ is a loop at $`\pi(I)`$ because
$`\pi(\gamma\cdot I) = \pi(I)`$; the resulting $`\mathbb{Z}`$-linear combination of loop
periods lies in the curve's period lattice, and injectivity of $`\Phi_{\mathrm{per}}`$
identifies it with the Abel–Jacobi functional of the divisor. The general converse Abel theorem
then makes the divisor principal.

Thus the modular converse Abel theorem is proved from the dictionary and the general converse
Abel theorem alone. No loop-period comparison, no reverse lattice inclusion, no cusp extension,
and no modular Riemann bilinear/Petersson or multiplier chain is needed for this criterion. The
optional full-dictionary items of §4.5 (cusp extension, covering/full lattice comparison,
compactified divisors) remain separate and are not required for Goal D.
