module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Ring

/-! # Formal transpose of the scalar operator in physical coordinates

On the Lebesgue spacetime of the scalar equation, the half-divergence correction
makes the transport skew under integration. The symmetric spatial matrix gives
a symmetric divergence-form operator. Together these identify the two opposite
constant shifts as formal transposes on compactly supported smooth tests.
-/

public section

namespace NLW

open MeasureTheory
open scoped BigOperators ContDiff

/-- Time and Cartesian space for the scalar equation, equipped with Lebesgue volume. -/
abbrev ScalarCoordinates (n : ℕ) := ℝ × (Fin n → ℝ)

/-- The coordinate vector for the spatial derivative in slot `i`. -/
def scalarSpatialDirection {n : ℕ} (i : Fin n) : ScalarCoordinates n :=
  (0, Pi.single i 1)

variable {n : ℕ} {E W : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The symmetrized directional derivative with real coefficient `b`. -/
@[expose] noncomputable def scalarSkewDirection (d : ScalarCoordinates n)
    (b : ScalarCoordinates n → ℝ) (u : ScalarCoordinates n → E) :
    ScalarCoordinates n → E :=
  (1 / 2 : ℝ) • ((b • fun x ↦ fderiv ℝ u x d) + fun x ↦ fderiv ℝ (b • u) x d)

/-- The paper's transport `D`, including half the spatial divergence of the drift. -/
@[expose] noncomputable def scalarTransport (B : Fin n → ScalarCoordinates n → ℝ)
    (u : ScalarCoordinates n → E) : ScalarCoordinates n → E :=
  (fun x ↦ fderiv ℝ u x (1, 0)) +
    ∑ i, scalarSkewDirection (scalarSpatialDirection i) (B i) u

/-- The operator `M = -∂ᵢ(gⁱʲ ∂ⱼ)` in spatial divergence form. -/
@[expose] noncomputable def scalarDivergenceOperator
    (g : Fin n → Fin n → ScalarCoordinates n → ℝ)
    (u : ScalarCoordinates n → E) : ScalarCoordinates n → E :=
  -(∑ i, fun x ↦ fderiv ℝ (∑ j, g i j • fun y ↦
    fderiv ℝ u y (scalarSpatialDirection j)) x (scalarSpatialDirection i))

/-- The scalar operator with constant transport shift `c` and real potential `V`. -/
@[expose] noncomputable def scalarShiftedOperator
    (B : Fin n → ScalarCoordinates n → ℝ)
    (g : Fin n → Fin n → ScalarCoordinates n → ℝ) (V : ScalarCoordinates n → ℝ)
    (c : ℝ) (u : ScalarCoordinates n → E) : ScalarCoordinates n → E :=
  let A := fun w ↦ scalarTransport B w + c • w
  A (A u) + scalarDivergenceOperator g u + V • u

/-- The symmetric directional expression is `b ∂u + (∂b) u / 2`. -/
theorem scalarSkewDirection_apply {d : ScalarCoordinates n} {b : ScalarCoordinates n → ℝ}
    {u : ScalarCoordinates n → E} {x : ScalarCoordinates n}
    (hb : DifferentiableAt ℝ b x) (hu : DifferentiableAt ℝ u x) :
    scalarSkewDirection d b u x =
      b x • fderiv ℝ u x d + (fderiv ℝ b x d / 2) • u x := by
  rw [scalarSkewDirection, Pi.smul_apply, Pi.add_apply, Pi.smul_apply',
    (hb.hasFDerivAt.smul hu.hasFDerivAt).fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, ← add_assoc]
  rw [← add_smul, smul_add, smul_smul, smul_smul]
  congr 1 <;> congr 1 <;> ring

/-- In coordinates, the correction in `D` is multiplication by half the spatial divergence. -/
theorem scalarTransport_apply {B : Fin n → ScalarCoordinates n → ℝ}
    {u : ScalarCoordinates n → E} {x : ScalarCoordinates n}
    (hB : ∀ i, DifferentiableAt ℝ (B i) x) (hu : DifferentiableAt ℝ u x) :
    scalarTransport B u x = fderiv ℝ u x (1, 0) +
      (∑ i, B i x • fderiv ℝ u x (scalarSpatialDirection i)) +
      ((∑ i, fderiv ℝ (B i) x (scalarSpatialDirection i)) / 2) • u x := by
  simp only [scalarTransport, Pi.add_apply, Finset.sum_apply, scalarSkewDirection_apply (hB _) hu,
    Finset.sum_add_distrib, div_eq_mul_inv, Finset.sum_mul, Finset.sum_smul, add_assoc]

private def IsTest (u : ScalarCoordinates n → E) : Prop :=
  ContDiff ℝ ∞ u ∧ HasCompactSupport u

private theorem IsTest.add {u v : ScalarCoordinates n → E}
    (hu : IsTest u) (hv : IsTest v) : IsTest (u + v) :=
  ⟨hu.1.add hv.1, hu.2.add hv.2⟩

private theorem IsTest.neg {u : ScalarCoordinates n → E} (hu : IsTest u) : IsTest (-u) :=
  ⟨hu.1.neg, hu.2.neg⟩

private theorem IsTest.smul {a : ScalarCoordinates n → ℝ} {u : ScalarCoordinates n → E}
    (ha : ContDiff ℝ ∞ a) (hu : IsTest u) : IsTest (a • u) :=
  ⟨ha.smul hu.1, hu.2.smul_left⟩

private theorem IsTest.const_smul {u : ScalarCoordinates n → E} (hu : IsTest u) (a : ℝ) :
    IsTest (a • u) := by
  change IsTest ((fun _ : ScalarCoordinates n ↦ a) • u)
  exact hu.smul contDiff_const

private theorem IsTest.direction {u : ScalarCoordinates n → E} (hu : IsTest u)
    (d : ScalarCoordinates n) : IsTest (fun x ↦ fderiv ℝ u x d) :=
  ⟨(hu.1.fderiv_right (by simp)).clm_apply contDiff_const, hu.2.fderiv_apply ℝ d⟩

private theorem IsTest.sum {ι : Type*} (s : Finset ι) (u : ι → ScalarCoordinates n → E)
    (hu : ∀ i ∈ s, IsTest (u i)) : IsTest (∑ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using
      (show IsTest (0 : ScalarCoordinates n → E) from ⟨contDiff_const, HasCompactSupport.zero⟩)
  | insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact (hu i (Finset.mem_insert_self i s)).add
        (ih fun j hj ↦ hu j (Finset.mem_insert_of_mem hj))

private theorem isTest_skewDirection {b : ScalarCoordinates n → ℝ} {u : ScalarCoordinates n → E}
    (d : ScalarCoordinates n) (hb : ContDiff ℝ ∞ b) (hu : IsTest u) :
    IsTest (scalarSkewDirection d b u) :=
  ((IsTest.smul hb (hu.direction d)).add ((hu.smul hb).direction d)).const_smul _

private theorem isTest_transport {B : Fin n → ScalarCoordinates n → ℝ}
    {u : ScalarCoordinates n → E} (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hu : IsTest u) :
    IsTest (scalarTransport B u) :=
  (hu.direction _).add (IsTest.sum _ _ fun i _ ↦ isTest_skewDirection _ (hB i) hu)

private theorem isTest_divergence {g : Fin n → Fin n → ScalarCoordinates n → ℝ}
    {u : ScalarCoordinates n → E} (hg : ∀ i j, ContDiff ℝ ∞ (g i j)) (hu : IsTest u) :
    IsTest (scalarDivergenceOperator g u) :=
  (IsTest.sum _ _ fun i _ ↦
    (IsTest.sum _ _ fun j _ ↦ (hu.direction _).smul (hg i j)).direction _).neg

variable (Q : E →L[ℝ] E →L[ℝ] W)

private noncomputable def testPairing
    (u v : ScalarCoordinates n → E) : W :=
  ∫ x, Q (u x) (v x)

local notation "⟪" u ", " v "⟫[" Q "]" => testPairing Q u v

private theorem integrable_pairing {u v : ScalarCoordinates n → E}
    (hu : Continuous u) (hv : Continuous v) (huc : HasCompactSupport u) :
    Integrable (fun x ↦ Q (u x) (v x)) :=
  ((Q.continuous.comp hu).clm_apply hv).integrable_of_hasCompactSupport
    (huc.mono fun x hx hz ↦ hx (by simp [hz]))

private theorem pair_add_left {u v w : ScalarCoordinates n → E}
    (hu : IsTest u) (hv : IsTest v) (hw : IsTest w) :
    ⟪u + v, w⟫[Q] = ⟪u, w⟫[Q] + ⟪v, w⟫[Q] := by
  simp only [testPairing, Pi.add_apply, map_add, add_apply]
  exact integral_add (integrable_pairing Q hu.1.continuous hw.1.continuous hu.2)
    (integrable_pairing Q hv.1.continuous hw.1.continuous hv.2)

private theorem pair_add_right {u v w : ScalarCoordinates n → E}
    (hu : IsTest u) (hv : IsTest v) (hw : IsTest w) :
    ⟪u, v + w⟫[Q] = ⟪u, v⟫[Q] + ⟪u, w⟫[Q] :=
  pair_add_left Q.flip hv hw hu

private theorem pair_sum_left {ι : Type*} (s : Finset ι)
    (u : ι → ScalarCoordinates n → E) {v : ScalarCoordinates n → E}
    (hu : ∀ i ∈ s, IsTest (u i)) (hv : IsTest v) :
    ⟪∑ i ∈ s, u i, v⟫[Q] = ∑ i ∈ s, ⟪u i, v⟫[Q] := by
  simp only [testPairing, Finset.sum_apply, map_sum, _root_.sum_apply]
  exact integral_finsetSum _ fun i hi ↦ integrable_pairing Q (hu i hi).1.continuous
    hv.1.continuous (hu i hi).2

private theorem pair_sum_right {ι : Type*} (s : Finset ι)
    (v : ι → ScalarCoordinates n → E) {u : ScalarCoordinates n → E}
    (hu : IsTest u) (hv : ∀ i ∈ s, IsTest (v i)) :
    ⟪u, ∑ i ∈ s, v i⟫[Q] = ∑ i ∈ s, ⟪u, v i⟫[Q] :=
  pair_sum_left Q.flip s v hv hu

private theorem pair_weight {u v : ScalarCoordinates n → E} (a : ScalarCoordinates n → ℝ) :
    ⟪a • u, v⟫[Q] = ⟪u, a • v⟫[Q] := by
  simp only [testPairing, Pi.smul_apply', map_smul, smul_apply]

private theorem pair_const_smul_left (a : ℝ) (u v : ScalarCoordinates n → E) :
    ⟪a • u, v⟫[Q] = a • ⟪u, v⟫[Q] := by
  simp only [testPairing, Pi.smul_apply, map_smul, smul_apply, integral_smul]

private theorem pair_const_smul_right (a : ℝ) (u v : ScalarCoordinates n → E) :
    ⟪u, a • v⟫[Q] = a • ⟪u, v⟫[Q] :=
  pair_const_smul_left Q.flip a v u

private theorem pair_neg_left (u v : ScalarCoordinates n → E) :
    ⟪-u, v⟫[Q] = -⟪u, v⟫[Q] := by
  simp only [testPairing, Pi.neg_apply, map_neg, neg_apply, integral_neg]

private theorem pair_neg_right (u v : ScalarCoordinates n → E) :
    ⟪u, -v⟫[Q] = -⟪u, v⟫[Q] :=
  pair_neg_left Q.flip v u

private theorem pair_direction (d : ScalarCoordinates n)
    {u v : ScalarCoordinates n → E} (hu : IsTest u) (hv : IsTest v) :
    ⟪(fun x ↦ fderiv ℝ u x d), v⟫[Q] = -⟪u, (fun x ↦ fderiv ℝ v x d)⟫[Q] := by
  have : Measure.IsAddHaarMeasure (volume : Measure (ScalarCoordinates n)) := by
    rw [Measure.volume_eq_prod ℝ (Fin n → ℝ)]
    infer_instance
  have h := integral_bilinear_fderiv_right_eq_neg_left_of_integrable (B := Q)
    (integrable_pairing Q (hu.direction d).1.continuous hv.1.continuous (hu.direction d).2)
    (integrable_pairing Q hu.1.continuous (hv.direction d).1.continuous hu.2)
    (integrable_pairing Q hu.1.continuous hv.1.continuous hu.2)
    (fun x _ ↦ hu.1.differentiable (by simp) x)
    (fun x _ ↦ hv.1.differentiable (by simp) x)
  change (∫ x, Q (fderiv ℝ u x d) (v x)) = -∫ x, Q (u x) (fderiv ℝ v x d)
  rw [h, neg_neg]

private theorem pair_skewDirection (d : ScalarCoordinates n)
    {b : ScalarCoordinates n → ℝ} {u v : ScalarCoordinates n → E}
    (hb : ContDiff ℝ ∞ b) (hu : IsTest u) (hv : IsTest v) :
    ⟪scalarSkewDirection d b u, v⟫[Q] = -⟪u, scalarSkewDirection d b v⟫[Q] := by
  rw [scalarSkewDirection, scalarSkewDirection, pair_const_smul_left, pair_const_smul_right,
    pair_add_left Q ((hu.direction d).smul hb) ((hu.smul hb).direction d) hv,
    pair_add_right Q hu ((hv.direction d).smul hb) ((hv.smul hb).direction d)]
  rw [pair_weight Q b, pair_direction Q d hu (hv.smul hb),
    pair_direction Q d (hu.smul hb) hv, pair_weight Q b]
  simp only [← neg_add, smul_neg, add_comm]

private theorem pair_transport {B : Fin n → ScalarCoordinates n → ℝ}
    {u v : ScalarCoordinates n → E} (hB : ∀ i, ContDiff ℝ ∞ (B i))
    (hu : IsTest u) (hv : IsTest v) :
    ⟪scalarTransport B u, v⟫[Q] = -⟪u, scalarTransport B v⟫[Q] := by
  have htest {w : ScalarCoordinates n → E} (hw : IsTest w) (i : Fin n) :
      IsTest (scalarSkewDirection (scalarSpatialDirection i) (B i) w) :=
    isTest_skewDirection _ (hB i) hw
  rw [scalarTransport, scalarTransport,
    pair_add_left Q (hu.direction _) (IsTest.sum _ _ fun i _ ↦ htest hu i) hv,
    pair_add_right Q hu (hv.direction _) (IsTest.sum _ _ fun i _ ↦ htest hv i),
    pair_sum_left Q _ _ (fun i _ ↦ htest hu i) hv,
    pair_sum_right Q _ _ hu (fun i _ ↦ htest hv i), pair_direction Q _ hu hv]
  simp only [pair_skewDirection Q _ (hB _) hu hv, Finset.sum_neg_distrib, neg_add]

private theorem pair_shift {B : Fin n → ScalarCoordinates n → ℝ}
    {u v : ScalarCoordinates n → E} (hB : ∀ i, ContDiff ℝ ∞ (B i))
    (hu : IsTest u) (hv : IsTest v) (c : ℝ) :
    ⟪scalarTransport B u + c • u, v⟫[Q] = -⟪u, scalarTransport B v + (-c) • v⟫[Q] := by
  rw [pair_add_left Q (isTest_transport hB hu) (hu.const_smul c) hv,
    pair_add_right Q hu (isTest_transport hB hv) (hv.const_smul (-c)),
    pair_transport Q hB hu hv, pair_const_smul_left, pair_const_smul_right]
  simp only [neg_smul, neg_add, neg_neg]

private theorem pair_divergence {g : Fin n → Fin n → ScalarCoordinates n → ℝ}
    {u v : ScalarCoordinates n → E} (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (hsym : ∀ i j, g i j = g j i) (hu : IsTest u) (hv : IsTest v) :
    ⟪scalarDivergenceOperator g u, v⟫[Q] = ⟪u, scalarDivergenceOperator g v⟫[Q] := by
  let d := @scalarSpatialDirection n
  let flux (w : ScalarCoordinates n → E) (i : Fin n) :=
    ∑ j, g i j • fun x ↦ fderiv ℝ w x (d j)
  have hterm {w : ScalarCoordinates n → E} (hw : IsTest w) (i j : Fin n) :
      IsTest (g i j • fun x ↦ fderiv ℝ w x (d j)) :=
    (hw.direction _).smul (hg i j)
  have hflux {w : ScalarCoordinates n → E} (hw : IsTest w) (i : Fin n) :
      IsTest (flux w i) := IsTest.sum _ _ fun j _ ↦ hterm hw i j
  change ⟪-(∑ i, fun x ↦ fderiv ℝ (flux u i) x (d i)), v⟫[Q] =
    ⟪u, -(∑ i, fun x ↦ fderiv ℝ (flux v i) x (d i))⟫[Q]
  rw [pair_neg_left, pair_neg_right,
    pair_sum_left Q _ _ (fun i _ ↦ (hflux hu i).direction _) hv,
    pair_sum_right Q _ _ hu (fun i _ ↦ (hflux hv i).direction _)]
  have hright (i : Fin n) :
      ⟪u, (fun x ↦ fderiv ℝ (flux v i) x (d i))⟫[Q] =
        -⟪(fun x ↦ fderiv ℝ u x (d i)), flux v i⟫[Q] :=
    pair_direction Q.flip (d i) (hflux hv i) hu
  simp only [pair_direction Q (d _) (hflux hu _) hv, hright, Finset.sum_neg_distrib, neg_neg]
  simp only [flux, pair_sum_left Q _ _ (fun j _ ↦ hterm hu _ j) (hv.direction _),
    pair_sum_right Q _ _ (hu.direction _) (fun j _ ↦ hterm hv _ j), pair_weight Q]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hsym j i]

/-- The half-divergence transport is skew in the spacetime Lebesgue pairing. -/
theorem integral_scalarTransport_pair_eq_neg {B : Fin n → ScalarCoordinates n → ℝ}
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) {u v : ScalarCoordinates n → E}
    (hu : ContDiff ℝ ∞ u) (huc : HasCompactSupport u)
    (hv : ContDiff ℝ ∞ v) (hvc : HasCompactSupport v) :
    (∫ x, Q (scalarTransport B u x) (v x)) =
      -(∫ x, Q (u x) (scalarTransport B v x)) :=
  pair_transport Q hB ⟨hu, huc⟩ ⟨hv, hvc⟩

/-- The spatial divergence operator for a symmetric matrix is symmetric in the
spacetime Lebesgue pairing. -/
theorem integral_scalarDivergenceOperator_pair_eq
    {g : Fin n → Fin n → ScalarCoordinates n → ℝ}
    (hg : ∀ i j, ContDiff ℝ ∞ (g i j)) (hsym : ∀ i j, g i j = g j i)
    {u v : ScalarCoordinates n → E} (hu : ContDiff ℝ ∞ u) (huc : HasCompactSupport u)
    (hv : ContDiff ℝ ∞ v) (hvc : HasCompactSupport v) :
    (∫ x, Q (scalarDivergenceOperator g u x) (v x)) =
      ∫ x, Q (u x) (scalarDivergenceOperator g v x) :=
  pair_divergence Q hg hsym ⟨hu, huc⟩ ⟨hv, hvc⟩

/-- The opposite constant shifts are formal transposes against every continuous
real-bilinear pairing. All integrals use spacetime Lebesgue measure. -/
theorem integral_scalarShiftedOperator_pair_eq
    {B : Fin n → ScalarCoordinates n → ℝ}
    {g : Fin n → Fin n → ScalarCoordinates n → ℝ} (V : ScalarCoordinates n → ℝ)
    (hV : Continuous V) (hB : ∀ i, ContDiff ℝ ∞ (B i))
    (hg : ∀ i j, ContDiff ℝ ∞ (g i j)) (hsym : ∀ i j, g i j = g j i)
    {u v : ScalarCoordinates n → E} (hu : ContDiff ℝ ∞ u) (huc : HasCompactSupport u)
    (hv : ContDiff ℝ ∞ v) (hvc : HasCompactSupport v) (c : ℝ) :
    (∫ x, Q (scalarShiftedOperator B g V c u x) (v x)) =
      ∫ x, Q (u x) (scalarShiftedOperator B g V (-c) v x) := by
  let A (s : ℝ) (w : ScalarCoordinates n → E) := scalarTransport B w + s • w
  have tu : IsTest u := ⟨hu, huc⟩
  have tv : IsTest v := ⟨hv, hvc⟩
  have hA {w : ScalarCoordinates n → E} (hw : IsTest w) (s : ℝ) : IsTest (A s w) :=
    (isTest_transport hB hw).add (hw.const_smul s)
  have hsquare : ⟪A c (A c u), v⟫[Q] = ⟪u, A (-c) (A (-c) v)⟫[Q] := by
    change ⟪scalarTransport B (A c u) + c • A c u, v⟫[Q] = _
    rw [pair_shift Q hB (hA tu c) tv c]
    change -⟪scalarTransport B u + c • u, A (-c) v⟫[Q] = _
    rw [pair_shift Q hB tu (hA tv (-c)) c, neg_neg]
  have hleft := (hA (hA tu c) c).add (isTest_divergence hg tu)
  have hright := (hA (hA tv (-c)) (-c)).add (isTest_divergence hg tv)
  change ⟪(A c (A c u) + scalarDivergenceOperator g u) + V • u, v⟫[Q] =
    ⟪u, (A (-c) (A (-c) v) + scalarDivergenceOperator g v) + V • v⟫[Q]
  have hVu : Continuous (V • u) := hV.smul hu.continuous
  have hVv : Continuous (V • v) := hV.smul hv.continuous
  have hl : ⟪(A c (A c u) + scalarDivergenceOperator g u) + V • u, v⟫[Q] =
      ⟪A c (A c u) + scalarDivergenceOperator g u, v⟫[Q] + ⟪V • u, v⟫[Q] := by
    simpa only [testPairing, Pi.add_apply, map_add, add_apply] using
      integral_add (integrable_pairing Q hleft.1.continuous hv.continuous hleft.2)
        (integrable_pairing Q hVu hv.continuous huc.smul_left)
  have hr : ⟪u, (A (-c) (A (-c) v) + scalarDivergenceOperator g v) + V • v⟫[Q] =
      ⟪u, A (-c) (A (-c) v) + scalarDivergenceOperator g v⟫[Q] + ⟪u, V • v⟫[Q] := by
    simpa only [testPairing, Pi.add_apply, map_add] using
      integral_add (integrable_pairing Q hu.continuous hright.1.continuous huc)
        (integrable_pairing Q hu.continuous hVv huc)
  rw [hl, hr, pair_add_left Q (hA (hA tu c) c) (isTest_divergence hg tu) tv,
    pair_add_right Q tu (hA (hA tv (-c)) (-c)) (isTest_divergence hg tv),
    hsquare, pair_divergence Q hg hsym tu tv, pair_weight Q V]

/-- The Lebesgue transpose identity for real compactly supported smooth tests. -/
theorem integral_scalarShiftedOperator_mul_eq
    {B : Fin n → ScalarCoordinates n → ℝ}
    {g : Fin n → Fin n → ScalarCoordinates n → ℝ} (V : ScalarCoordinates n → ℝ)
    (hV : Continuous V) (hB : ∀ i, ContDiff ℝ ∞ (B i))
    (hg : ∀ i j, ContDiff ℝ ∞ (g i j)) (hsym : ∀ i j, g i j = g j i)
    {u v : ScalarCoordinates n → ℝ} (hu : ContDiff ℝ ∞ u) (huc : HasCompactSupport u)
    (hv : ContDiff ℝ ∞ v) (hvc : HasCompactSupport v) (c : ℝ) :
    (∫ x, scalarShiftedOperator B g V c u x * v x) =
      ∫ x, u x * scalarShiftedOperator B g V (-c) v x :=
  integral_scalarShiftedOperator_pair_eq (ContinuousLinearMap.mul ℝ ℝ)
    V hV hB hg hsym hu huc hv hvc c

/-- The Lebesgue adjoint identity for complex compactly supported smooth tests,
with the pairing linear in the first test. For the unweighted scalar equation
use `c = bδ` and `V = H⁻² p P(θ)^(p-1) + W₀`. -/
theorem integral_scalarShiftedOperator_mul_conj_eq
    {B : Fin n → ScalarCoordinates n → ℝ}
    {g : Fin n → Fin n → ScalarCoordinates n → ℝ} (V : ScalarCoordinates n → ℝ)
    (hV : Continuous V) (hB : ∀ i, ContDiff ℝ ∞ (B i))
    (hg : ∀ i j, ContDiff ℝ ∞ (g i j)) (hsym : ∀ i j, g i j = g j i)
    {u v : ScalarCoordinates n → ℂ} (hu : ContDiff ℝ ∞ u) (huc : HasCompactSupport u)
    (hv : ContDiff ℝ ∞ v) (hvc : HasCompactSupport v) (c : ℝ) :
    (∫ x, scalarShiftedOperator B g V c u x * star (v x)) =
      ∫ x, u x * star (scalarShiftedOperator B g V (-c) v x) :=
  integral_scalarShiftedOperator_pair_eq
    (((ContinuousLinearMap.mul ℝ ℂ).flip.comp (Complex.conjCLE : ℂ →L[ℝ] ℂ)).flip)
    V hV hB hg hsym hu huc hv hvc c

end NLW
