# HOL Light Fermat: Deligne–Serre, Abel–Jacobi, and the comparison

**Status: research note, read-only survey.** Target: the downloaded HOL Light / simple-type-theory FLT refactor
clone at `hol-light-family/Fermat`, commit `c44f3106b58b270b3ce4e68f5df5a6f3082aa85a` (short `c44f310`).
The proof repository is pruned: many file heads say "Pruned for this repository: k of n theorems are
kept", and [doc/ABSENT.tsv](https://github.com/hol-light-family/Fermat/blob/c44f3106b58b270b3ce4e68f5df5a6f3082aa85a/doc/ABSENT.tsv)
records absences. The README reports about 2,834 files and 4.06 million lines; this survey is bounded
(file layout, filenames, heads, theorem-name greps, selected statements), not a full read.

**Terminology point.** In this note **Deligne–Serre means weight-one modularity lifting**, as used in
the Langlands–Tunnell part of the proof. It does **not** mean level lowering. Ribet level lowering is a
separate track and is reported separately in §1.2.

## 1. Deligne–Serre and level lowering

### 1.1 Deligne–Serre weight-one modularity lifting: present

The Deligne–Serre material is split between residual Hecke-eigenvalue lifting, raising weight one to
weight two, and the Euler-factor/tame-level comparison. It is used in the form needed by
Langlands–Tunnell; there is no single standalone theorem called "Deligne–Serre level lowering".

* `FLT/dsresidualrep.ml` (2,287 lines):
  [link](https://github.com/hol-light-family/Fermat/blob/c44f3106b58b270b3ce4e68f5df5a6f3082aa85a/FLT/dsresidualrep.ml).
  Brauer–Nesbitt for absolutely irreducible representations, descent over finite fields, bases over
  subfields. Key theorem `BRAUER_NESBITT_ABSOLUTELY_IRREDUCIBLE`.
* `FLT/dssemisimplerep.ml` (1,600 lines):
  [link](https://github.com/hol-light-family/Fermat/blob/c44f3106b58b270b3ce4e68f5df5a6f3082aa85a/FLT/dssemisimplerep.ml).
  Semisimple representations over finite fields; 2 x 2 matrix and Frobenius lemmas.
* `FLT/dsreseigen.ml` (1,619 lines):
  [link](https://github.com/hol-light-family/Fermat/blob/c44f3106b58b270b3ce4e68f5df5a6f3082aa85a/FLT/dsreseigen.ml).
  Residual Deligne–Serre lifting of Hecke eigenvalues; main theorem
  `EXISTS_HECKE_EIGEN_REDUCTION_EQ_OF_QCOEFF_HECKE_CONGR`.
* `FLT/eigenchar.ml` (807 lines):
  [link](https://github.com/hol-light-family/Fermat/blob/c44f3106b58b270b3ce4e68f5df5a6f3082aa85a/FLT/eigenchar.ml).
  The four algebraic lemmas of the weight-one argument: minimal-prime eigenvector, algebraic-integer
  eigencharacter, reduction modulo a prime, base-change eigenvector.
* `FLT/mf_heckemodp.ml` (207), `FLT/mf_heckealgred.ml` (569), `FLT/mf_heckealgeigen.ml` (759):
  [mf_heckemodp](https://github.com/hol-light-family/Fermat/blob/c44f3106b58b270b3ce4e68f5df5a6f3082aa85a/FLT/mf_heckemodp.ml),
  [mf_heckealgred](https://github.com/hol-light-family/Fermat/blob/c44f3106b58b270b3ce4e68f5df5a6f3082aa85a/FLT/mf_heckealgred.ml),
  [mf_heckealgeigen](https://github.com/hol-light-family/Fermat/blob/c44f3106b58b270b3ce4e68f5df5a6f3082aa85a/FLT/mf_heckealgeigen.ml).
  Deligne–Serre lifting lemma for Hecke rings and algebras:
  `GAMMA0_HECKE_RING_DELIGNE_SERRE`, `GAMMA0_HECKE_ALGEBRA_DELIGNE_SERRE`,
  `GAMMA0_HECKE_ALGEBRA_NORMALIZED_DELIGNE_SERRE`.
* `FLT/rds_weightraise.ml` (1,912 lines):
  [link](https://github.com/hol-light-family/Fermat/blob/c44f3106b58b270b3ce4e68f5df5a6f3082aa85a/FLT/rds_weightraise.ml).
  `DS_WEIGHT_TWO_EIGENFORM_OF_WEIGHT_ONE`, the weight-one-to-weight-two raising lemma.
* `FLT/rds_residual.ml` (1,185 lines):
  [link](https://github.com/hol-light-family/Fermat/blob/c44f3106b58b270b3ce4e68f5df5a6f3082aa85a/FLT/rds_residual.ml).
  `DS_RESIDUAL_REP_OF_WEIGHT_TWO_EIGENFORM`, the residual representation from the Galois
  representations of weight-two eigenforms. `FLT/rds_ltresidual.ml` (202 lines) joins the two
  halves as `LT_RESIDUAL_DS_OF_EIGENFORM_GALOIS_REP`; support is in `rds_algebra.ml` (996),
  `rds_integral.ml` (1,383), `rds_descent.ml` (1,146).
* `FLT/dstamefam.ml` (374 lines) and `FLT/dstamelevel.ml` (4,548 lines):
  [dstamefam](https://github.com/hol-light-family/Fermat/blob/c44f3106b58b270b3ce4e68f5df5a6f3082aa85a/FLT/dstamefam.ml),
  [dstamelevel](https://github.com/hol-light-family/Fermat/blob/c44f3106b58b270b3ce4e68f5df5a6f3082aa85a/FLT/dstamelevel.ml).
  The tame conductor family and the Euler-factor/tame-level theorem
  `DS_EULER_FACTOR_TAME_LEVEL_LIFT48`. `FLT/dseulerfe.ml` (2,876 lines) has the strong
  multiplicity-one comparison of Euler products with functional equations; `FLT/dsgalimage.ml` (76)
  supplies Frobenius elements over Qbar.
* The Langlands–Tunnell side (`lt*`, 22 files / 27,777 lines per `doc/LAYOUT.md`): e.g.
  `FLT/ltresidual.ml` (6,133), `FLT/ltdihedralgalois.ml` (2,602), `FLT/ltcond.ml` (1,696),
  `FLT/ltclassicalform.ml` (1,206), `FLT/ltweightoneform.ml` (904), `FLT/ltwt1assembly.ml` (352),
  `FLT/lte3rep.ml` (357), `FLT/ltdihedralform.ml` (587).
  See [ltresidual.ml](https://github.com/hol-light-family/Fermat/blob/c44f3106b58b270b3ce4e68f5df5a6f3082aa85a/FLT/ltresidual.ml)
  for the pinning of the residual Deligne–Serre representation.
* Step 6, from weight one to weight two modulo 3, is `mg_s_*` (23 files / 37,105 lines):
  `FLT/mg_s_ltjoin.ml` (1,478; `MG_S_DS_TAME_NEW`, `MG_S_LT_WT1`, `MG_S_LT_DATA`),
  `FLT/mg_s_ltdata.ml` (1,544; `MGSL_LEVEL_AT_Q`), `FLT/mg_s_f0.ml`, `FLT/mg_s_typea.ml`
  (`MG_S_PROP_A`), `FLT/mg_s_rational.ml` (`MG_S_PROP_C`), `FLT/mg_s_propd.ml` (`MG_S_PROP_D`),
  `FLT/mg_s_excl2.ml`, `FLT/mg_s_excl3.ml`, `FLT/mg_s_theoremt.ml` (`MG_S_THEOREM_T`),
  `FLT/mg_s_an.ml`, `FLT/mg_s_rmjoin.ml` (`MG_S_RM`).
  [mg_s_ltjoin.ml](https://github.com/hol-light-family/Fermat/blob/c44f3106b58b270b3ce4e68f5df5a6f3082aa85a/FLT/mg_s_ltjoin.ml).

Two naming traps: `FLT/mf_serre.ml` (387 lines) is the **Serre derivative**
`serre k f = q d/dq f - (k/12) E2 f`, not the Deligne–Serre theorem; `FLT/mf_taurec.ml` is
Ramanujan's tau recursion.

**Scope caveat.** The DS material is implemented in residual/Hecke-lifting and weight-one-to-two
congruence form, plus the tame Euler-factor comparison. I did not find a standalone general theorem
"every weight-one eigenform arises from an Artin representation" beyond those forms. That is an
inference from the file heads and theorem lists, not a proved absence.

### 1.2 Ribet level lowering: present, but separate and Frey-specific

Level lowering is not Deligne–Serre. It is Ribet's theorem in the proof, stated for the Frey curve and
not as general level lowering.

* `FLT/mg_ribet_join.ml` (322 lines):
  [link](https://github.com/hol-light-family/Fermat/blob/c44f3106b58b270b3ce4e68f5df5a6f3082aa85a/FLT/mg_ribet_join.ml).
  Main theorem `MG_H_RIBET`: a Frey package with irreducible p-torsion and residual modularity of a
  squarefree conductor level N implies a nonzero weight-two cusp form on Gamma_0(2). Also
  `MG_RIBET_STRIP`, `MG_RIBET_MAIN`.
* `FLT/mg_ribet_stepp.ml` (677 lines): the step at p; `MG_SPF`, `MG_EC_FLAT_QBAR`,
  `MG_STEPP_ENGINE`.
* `FLT/ml_q_llq.ml` (467 lines): `ML_LL_Q`, descent at a prime q other than p (Mazur's principle via
  `MG_G8`, plus Taylor–Wiles patching in `ml_q_iacurve.ml` and `ml_q_iahead.ml`).
* `FLT/mg_rb_real.ml` (499 lines): `MG_RB_REAL`, realization of the p-torsion in the Hecke
  maximal-ideal torsion of J_0(M); `FLT/mg_rb_jzero.ml` (554 lines).
* `doc/PROOF.md` §8 summarizes level lowering as 32 files / about 30,000 lines; the named group
  `mg_ribet_*`, `mg_rb_*`, `mg_g8_*` is 13 files / 5,759 lines. No Shimura curve, no quaternion
  algebra, and no Neron model of the Jacobian occur.

## 2. Abel–Jacobi on the modular side

**Verdict: period functionals and period lattices of cusp forms are extensively developed; X_1(M)
over C is run through the generic Abel–Jacobi theorem; there is no analytic uniformization H/Gamma
and no general-X_H period or Abel–Jacobi development.**

### 2.1 Modular curves as function fields

* `FLT/modcurve_x0.ml` (318 lines):
  [link](https://github.com/hol-light-family/Fermat/blob/c44f3106b58b270b3ce4e68f5df5a6f3082aa85a/FLT/modcurve_x0.ml).
  `x0_function_field`, `x0_function_field_full`, the subfield of k((q)) generated by j(q^d) for d
  dividing n.
* `FLT/jzerohecke.ml` (347 lines):
  [link](https://github.com/hol-light-family/Fermat/blob/c44f3106b58b270b3ce4e68f5df5a6f3082aa85a/FLT/jzerohecke.ml).
  `jzero` is J_0(n) as the group of degree-zero divisor classes of that function field.
* `FLT/jonehecke.ml` (409 lines): `jone` for J_1(M).
* `FLT/modcurve_x1.ml` (681), `FLT/modcurve_x1curve.ml` (316), `FLT/modcurve_curve.ml` (2,390):
  X_1 and X_0 function fields and curve statements.

### 2.2 X_H is Gamma_H(M), not an arbitrary open-compact modular curve in this clone

* `FLT/mf_levelhgauss.ml` (36 lines):
  [link](https://github.com/hol-light-family/Fermat/blob/c44f3106b58b270b3ce4e68f5df5a6f3082aa85a/FLT/mf_levelhgauss.ml).
  `xh_function_field_c` and `xh_function_field` for Gamma_H(M), where H is a set of integers modulo
  M read as a subgroup of the units.
* `FLT/xhoperators.ml` (381 lines):
  [link](https://github.com/hol-light-family/Fermat/blob/c44f3106b58b270b3ce4e68f5df5a6f3082aa85a/FLT/xhoperators.ml).
  `jacobian_xh_c`, the degree-zero Picard group of the X_H function field, and the Tate/diamond
  operators.
* `FLT/xhhecke.ml` (1,845), `FLT/mg_ops_inputs_h.ml` (479): Hecke/diamond correspondences for
  X_H; `FLT/mg_bridge_field_l.ml` (66) has `CB1_XH_UNITS_C`, identifying the H = all units case
  with X_0 and `jzero_c`.
* No period lattice or Abel–Jacobi map was found for general X_H. Only the special cases X_0(N)
  and X_1(M) carry that machinery. In the Lean port's sense, X_H here is Gamma_H(M), not an
  arbitrary open compact level; the correspondence between the two notions is not established by
  this clone.

### 2.3 Cusp-form periods and period functionals

* `FLT/mf_periods.ml` (491 lines):
  [link](https://github.com/hol-light-family/Fermat/blob/c44f3106b58b270b3ce4e68f5df5a6f3082aa85a/FLT/mf_periods.ml).
  `cprim` (primitive on the upper half plane) and `eperiod f A = cprim f (A i) - cprim f i`;
  `EPERIOD_PRIMITIVE`, `EPERIOD_HECKE`, `EPERIOD_UOP`, linearity.
* `FLT/cohperiodlattice.ml` (586 lines):
  [link](https://github.com/hol-light-family/Fermat/blob/c44f3106b58b270b3ce4e68f5df5a6f3082aa85a/FLT/cohperiodlattice.ml).
  `gamma0_period_lattice N`, the Z-span of the `eperiod` functionals at Gamma_0(N);
  `HECKEGEN_PERIOD_LATTICE_STABLE`, `gamma0_period_lattice_group`,
  `gamma0_period_lattice_hecke_end`.
* `FLT/mg_period_lattice_hecke.ml` (427 lines):
  [link](https://github.com/hol-light-family/Fermat/blob/c44f3106b58b270b3ce4e68f5df5a6f3082aa85a/FLT/mg_period_lattice_hecke.ml).
  Free finite-rank Z-module, faithful Hecke action
  (`GAMMA0_PERIOD_LATTICE_HECKE_END_EQ_ZERO`), base change to Z_p.
* `FLT/modcurve_periodbasis.ml` (1,502 lines): a Z-basis of the Gamma_0(N) period lattice is an
  R-basis of the C-linear functionals on weight-two cusp forms
  (`MODULAR_EXISTS_BASIS_PERIOD_LATTICE_LINEAR_INDEPENDENT_REAL_SPAN_EQ_TOP`).
* `FLT/modcurve_periodlatticefree.ml` (2,757 lines): rank two over the Hecke algebra up to a nonzero
  multiple (`GAMMA0_PERIOD_LATTICE_HECKE_PAIR_EXISTS`).
* `FLT/modcurve_periodalong.ml` (140 lines): `EPERIOD_EQ_PATH_INTEGRAL_LINEPATH`, the period on
  the upper half plane as a path integral along the segment from i to A(i).
* `FLT/cohperiodmap.ml` (175 lines): period homs of weight-two cusp forms are parabolic homomorphisms
  (`PERIOD_MAP_OF_IN_PARABOLIC_HOMS`). `FLT/cohperiodbasis.ml` (925) and `FLT/mf_parhoms.ml` (2,332)
  give parabolic-hom bases and the hom interface.
* `FLT/modcurve_abelfibre.ml` (150 lines) contains only closure lemmas for `gamma0_period_lattice`
  (`GAMMA0_PERIOD_LATTICE_EPERIOD`, etc.), not an Abel–Jacobi map.

### 2.4 Generic Abel–Jacobi instantiated for X_1(M)

* `FLT/mg_lat_xone.ml` (371 lines):
  [link](https://github.com/hol-light-family/Fermat/blob/c44f3106b58b270b3ce4e68f5df5a6f3082aa85a/FLT/mg_lat_xone.ml).
  `X1_COMPLEX_FUNCTION_FIELD_CURVE` supplies the curve hypotheses for the X_1(M) function field over
  C; `X1_COMPLEX_PIC0_REAL_TORUS` gives J_1(M)(C) as a real torus.
* `FLT/mg_lat_module.ml`: `JONE_COMPLEX_HECKE_REAL_TORUS`, J_1(M)(C) with the Hecke algebra acting
  by integer matrices.
* `FLT/mg_lat_hecke.ml`, `FLT/mg_lat_diamond.ml`, `FLT/mg_lat_oper.ml`, `FLT/mg_lat_corr.ml`:
  Hecke and diamond correspondences act on the torus by integer matrices through the generic
  correspondence theorem.
* `FLT/mg_lat_rank.ml` (874 lines): rational Tate module of J_1(M) has rank two over the rational
  Hecke algebra, using the real torus and `X1_COMPLEX_PIC0_TORSION_SIZE`.

**Not present.** No theorem identifies X_0(C) or X_H(C) with H/Gamma (upper-half-plane
uniformization). General X_H has no period lattice or Abel–Jacobi map. The only "uniformization" is
the algebraic/analytic torus C^g/Lambda of Pic^0 or J via the generic Abel–Jacobi theorem. No file
mentions both `gamma0_period_lattice` and `curve_period_lattice` (verified by intersecting the grep
hit lists).

## 3. Abel–Jacobi on the generic-curve side

**Verdict: fully developed for complex algebraic curves as function fields.** There are no schemes
or sheaves. A curve is a function field of transcendence degree one over C, with places, charts and
Kahler differentials.

* `FLT/curvedivisor.ml` (690 lines):
  [link](https://github.com/hol-light-family/Fermat/blob/c44f3106b58b270b3ce4e68f5df5a6f3082aa85a/FLT/curvedivisor.ml).
  Divisors as the free abelian group on places, `curve_divisor_degree`, `curve_principal_divisors`,
  `curve_pic`, `curve_pic0`, torsion, divisor evaluation.
* `FLT/curvecomplex.ml` (8,247 lines):
  [link](https://github.com/hol-light-family/Fermat/blob/c44f3106b58b270b3ce4e68f5df5a6f3082aa85a/FLT/curvecomplex.ml).
  Complex charts on the places of a complex algebraic curve, `curve_complex_charts`, read
  differentials, orders and residues, `CURVE_COMPLEX_CHARTS_EXIST`.
* `FLT/mg_g1_defs.ml` (299 lines):
  [link](https://github.com/hol-light-family/Fermat/blob/c44f3106b58b270b3ce4e68f5df5a6f3082aa85a/FLT/mg_g1_defs.ml).
  `curve_regular_differentials`: Kahler differentials integral at every place.
* `FLT/curvepathintegral.ml` (1,858 lines):
  [link](https://github.com/hol-light-family/Fermat/blob/c44f3106b58b270b3ce4e68f5df5a6f3082aa85a/FLT/curvepathintegral.ml).
  `curve_primitive_along`, `curve_path_integral`; `CURVE_PRIMITIVE_ALONG_EXISTS_UNIQUE`,
  `CURVE_PRIMITIVE_ALONG_REGULAR`, `CURVE_PATH_INTEGRAL_GROUP_SUM`,
  `CURVE_PRIMITIVE_ALONG_COMPOSE_CHART`.
* `FLT/curveperiods.ml` (9,069 lines):
  [link](https://github.com/hol-light-family/Fermat/blob/c44f3106b58b270b3ce4e68f5df5a6f3082aa85a/FLT/curveperiods.ml).
  Definitions `curve_period_lattice`, `curve_abel_jacobi_vec`, `curve_abel_jacobi_div`;
  `CURVE_PERIOD_LATTICE_REAL_SPAN`, `CURVE_ABEL_JACOBI_DIV_LINEAR`,
  `CURVE_ABEL_JACOBI_DIV_SURJECTIVE`.
* `FLT/curvelocalabel.ml` (1,744 lines): the local Abel theorem for a fibre of simple zeros
  (`CURVE_SIMPLE_FIBRE_LOCAL_ABEL`), chart balls and comparison of primitives.
* `FLT/curveabelinverse.ml` (2,273 lines): the local inverse of the Abel–Jacobi map;
  `CURVE_ABEL_POLYDISC`, `CURVE_SIMPLE_ZEROS_MOVE`, `CURVE_ABEL_POLYDISC_NO_PENCIL`,
  `CURVE_ABEL_POLYDISC_ONE_POINT`.
* `FLT/curveabeladditive.ml` (3,097 lines): extension of the local inverse to a homomorphism
  C^n to Pic^0; `CURVE_ABEL_INVERSE_LOCAL`, `CURVE_ABEL_INVERSE_SECTION`,
  `CURVE_ABEL_INVERSE`.
* `FLT/curveabelperiods.ml` (1,554 lines):
  [link](https://github.com/hol-light-family/Fermat/blob/c44f3106b58b270b3ce4e68f5df5a6f3082aa85a/FLT/curveabelperiods.ml).
  Abel's theorem and its converse from the inverse: `CURVE_ABEL_INVERSE_KERNEL`,
  `CURVE_PERIOD_LATTICE_DISCRETE`, `CURVE_ABEL_JACOBI_DIV_LATTICE_IMP_PRINCIPAL` (the converse of
  Abel), `CURVE_PIC0_ISOMORPHIC_PERIOD_LATTICE_QUOTIENT` (Pic^0 is C^n modulo the period lattice),
  `CURVE_PERIOD_LATTICE_REAL_BASIS`.
  The file head names `CURVE_ABEL_THEOREM`, but this title is not present as a top-level theorem in
  the pruned file (16 of 17 theorems kept); the converse above is the available theorem.
* `FLT/curveabelthm.ml` (2,065 lines): `CURVE_DIVISOR_PRINCIPAL_OF_ABEL_JACOBI_DIV_LATTICE`,
  regular-differential basis, torsion cardinality `CURVE_PIC0_TORSION_CARD`,
  `CURVE_PIC0_ISOMORPHIC_PERIOD_QUOTIENT`.
* `FLT/curvecorrabel.ml` (7,483 lines):
  [link](https://github.com/hol-light-family/Fermat/blob/c44f3106b58b270b3ce4e68f5df5a6f3082aa85a/FLT/curvecorrabel.ml).
  `CURVE_ABEL_JACOBI_DIV_CORRESPONDENCE_LOCAL` and
  `CURVE_ABEL_JACOBI_DIV_CORRESPONDENCE_MATRIX`: the matrix of the differential correspondence
  preserves the period lattice and computes the Abel–Jacobi image of the divisor correspondence.
  This is the engine behind the modular Hecke and diamond torus matrices.
* `FLT/mg_lat_abel.ml` (797 lines): `CURVE_PIC0_PERIOD_ISOMORPHISM`,
  `CURVE_PIC0_REAL_TORUS`, the generic Pic^0 as a real torus with kernel Z^(2g).
* `FLT/mg_lat_torus.ml` (727 lines): Tate vectors of a group uniformized by a real vector space;
  rank-two Tate module from period data.

The converse of Abel is proved through the local inverse and the polydisc, not through a dissection of
the curve into cells. `doc/ABSENT.tsv` row A25 records that no dissection theorem occurs here and that
the files `FLT/curveabeldissect.ml` and `FLT/curvecellperiods.ml`, named in a comment in
`curveabelthm.ml`, are absent from this clone.

## 4. Comparison, bridges, and absent items

### 4.1 What exists

* **Differential dictionary at X_1(M).** `FLT/mg_tie_diffcusp.ml` (475 lines):
  [link](https://github.com/hol-light-family/Fermat/blob/c44f3106b58b270b3ce4e68f5df5a6f3082aa85a/FLT/mg_tie_diffcusp.ml).
  `REGULAR_DIFFERENTIALS_X1_COMPLEX_CUSP_FORMS`: the q-expansion map
  `om = x dj |-> x theta(j)` identifies regular differentials of X_1(M) over C with weight-two cusp
  forms on Gamma_1(M). `FLT/mg_lat_diff_basis.ml` (768) has the real-basis and conjugation structure
  (`REGULAR_DIFFERENTIALS_X1_REAL_BASIS`); `FLT/mg_lat_diff_coeff.ml` (919) and
  `FLT/mg_lat_diff_real.ml` (603) give Hecke q-expansion formulas and real matrices.
* **Basis-level tie.** `FLT/mg_tie_matrices.ml` (1,229 lines):
  [link](https://github.com/hol-light-family/Fermat/blob/c44f3106b58b270b3ce4e68f5df5a6f3082aa85a/FLT/mg_tie_matrices.ml).
  `X1_HECKE_MATRICES_ON_CUSP_FORMS_LATTICE`: from a real basis of regular differentials it
  constructs cusp forms with the corresponding q-expansions, and the period-lattice rows from the
  generic Abel–Jacobi theorem; so at X_1(M) the geometric period lattice is expressed against cusp
  forms in matching bases. This is the strongest explicit bridge in the clone.
* **Tate-module to cusp-form period lattice.** `FLT/mg_jzero_period_isogeny.ml` (2,701 lines):
  [link](https://github.com/hol-light-family/Fermat/blob/c44f3106b58b270b3ce4e68f5df5a6f3082aa85a/FLT/mg_jzero_period_isogeny.ml).
  `JZERO_TATE_MODULE_PERIOD_LATTICE_ISOGENY`: an injective Hecke-equivariant map from the Tate
  module of J_0(N) at p to the base change to Z_p of `gamma0_period_lattice_group N`, whose cokernel
  is killed by p^m. This is a p-power isogeny, not an equality. `FLT/mg_jzero_period_exchange.ml`
  (1,887 lines) has the consequences, including `JZERO_TORSION_KILLER_LATTICE_DECOMPOSITION`, used
  in Ribet.
* **Arithmetic-complex comparison.** `FLT/mg_lat_compare.ml` (919 lines):
  [link](https://github.com/hol-light-family/Fermat/blob/c44f3106b58b270b3ce4e68f5df5a6f3082aa85a/FLT/mg_lat_compare.ml).
  `JONE_COMPLEX_COMPARISON_HECKE_EQUIVARIANT`: an injective Hecke-equivariant map from J_1 over an
  algebraic closure of Q into J_1 over C, onto the torsion, via constant-field extension and conorm.
  This is not a GAGA theorem.

### 4.2 What is absent or only partial

* **No period-lattice equality or identification between the geometric `curve_period_lattice` of
  X_0(N)(C) or X_H(C) and `gamma0_period_lattice`.** No file mentions both names. The available
  bridge is the p-power-isogeny statement to the Tate module, plus the X_1 differential dictionary.
* **No path comparison.** Modular periods are path integrals in the upper half plane
  (`EPERIOD_EQ_PATH_INTEGRAL_LINEPATH`); generic curve periods are `curve_path_integral` along
  paths of places of the function field. No theorem relates H-paths or Gamma-orbits to curve loops,
  and there is no H/Gamma uniformization theorem.
* **No analytic Riemann bilinear relation.** Searches for "Riemann bilinear", "bilinear relation",
  "period matrix" and "GAGA" found none in FLT or the docs. The closest structure is the
  Manin-symbol intersection form in `FLT/manin_form.ml` (4,548 lines) and `FLT/manin_pairing.ml`
  (4,013 lines):
  [manin_form](https://github.com/hol-light-family/Fermat/blob/c44f3106b58b270b3ce4e68f5df5a6f3082aa85a/FLT/manin_form.ml),
  [manin_pairing](https://github.com/hol-light-family/Fermat/blob/c44f3106b58b270b3ce4e68f5df5a6f3082aa85a/FLT/manin_pairing.ml).
  It is bilinear, antisymmetric and unimodular on parabolic homomorphisms (period functionals), but
  it is not connected to `eperiod`, `gamma0_period_lattice` or the curve period lattice, and it is a
  modular-symbols pairing, not the analytic Riemann bilinear identity.
* **No GAGA and no analytic uniformization of the curve.** Uniformization occurs only in the
  Abel–Jacobi torus sense for Pic^0 or J: `CURVE_PIC0_ISOMORPHIC_PERIOD_LATTICE_QUOTIENT`,
  `CURVE_PIC0_REAL_TORUS`, `X1_COMPLEX_PIC0_REAL_TORUS`. General X_H has a function field,
  Jacobian and Tate module but no Abel–Jacobi or period lattice.

## 5. Uncertainties and questions

1. **"Deligne–Serre level lowering" is a conflation.** Deligne–Serre is weight-one modularity lifting
   (present through the DS, `lt*` and `mg_s_*` clusters). Level lowering is Ribet's theorem
   (`MG_H_RIBET`, `ML_LL_Q`, etc.), separately present for the Frey curve. No theorem named
   "Deligne–Serre level lowering" exists.
2. **X_H scope.** Here X_H(M) is `xh_function_field_c` for Gamma_H(M) with H a subgroup of the units
   modulo M. No Abel–Jacobi or period-lattice development for general H was found; only X_0(N) and
   X_1(M) carry it. If the Lean project's X_H is an open-compact-level modular curve, this clone
   gives only an algebraic/function-field and operator-level analogue.
3. **"Modular uniformization" scope.** If it means analytic uniformization X_H(C) = H/Gamma_H, it is
   absent. If it means uniformization of the modular Jacobian or Pic^0 as C^g/Lambda, it is present
   for X_1(M) through the generic theorem, and for J_0 only up to the p-power isogeny with the
   cusp-form period lattice.
4. **Riemann bilinear relations.** Absent in the analytic sense. The Manin intersection form on
   parabolic homomorphisms is the only bilinear pairing found, and it is not tied to the
   Abel–Jacobi period lattice in this clone.
5. **Pruning caveat.** Files keep only a subset of their original theorems and comments sometimes
   name removed theorems or absent files. `CURVE_ABEL_THEOREM` is named in a head but is not
   present; `curveabeldissect.ml` and `curvecellperiods.ml` are absent per `doc/ABSENT.tsv` A25.
   All counts above are for the files as present in this clone.
6. **Bounded effort.** The survey used directory layout, filenames, file heads, theorem-name greps and
   selected theorem statements, not whole-file reads. Search terms included `deligne`, `serre`,
   `abel`/`jacobi`, `period`, `cusp`, `uniformiz`, `gaga`, `riemann`/`bilinear`, `period matrix`,
   `X_H`, and intersections of the hit lists for both period lattices.
