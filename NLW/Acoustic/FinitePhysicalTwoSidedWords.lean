module

public import NLW.Acoustic.FinitePhysicalReversedLocal
public import NLW.Acoustic.FinitePhysicalRightContinuity
import all NLW.Acoustic.FiniteNonlinearUniqueness
import all NLW.Acoustic.FinitePhysicalReversedLocal

/-! # Two-sided continuity of the words of a finite physical evolution (Section 6.2)

Left traces. The reversed nonlinear local solution of
`FinitePhysicalReversedLocal` starts from the trace `G [] s` of a finite
physical evolution, has its own (nonlinear) coefficients, and its words are
strongly continuous at the reflected endpoint. We prove that it agrees with
the reflected original evolution on the overlap: in physical time both solve
the same nonlinear equation with the same terminal section, and the
nonlinear difference energy, run backwards from the terminal time, vanishes.
The residual of the difference is bounded by the difference through the
Lipschitz dependence of the coefficient matrices on the state. Left
continuity of the words follows, given that all words of order at most `m`
exist throughout `[a, b]` (hypothesis `hy`); continuity itself is not assumed.
Together with right continuity we get continuity at every interior time. -/

public section

namespace NLW

open Filter MeasureTheory Metric Set
open scoped BigOperators ContDiff InnerProductSpace Matrix NNReal Topology

local notation "X" => OuterTorus × UnitSphere
local notation "H" => L2Array (Fin 6) outerTransverseMeasure
local notation "Letter" => ShiftedAcousticTangentialLetter
local notation "Vec" => Fin 6 → ℝ
local notation "lift" => shiftedAcousticArrayToL2
local notation "act" => acousticContinuousMatrixAction
local notation "flow" => finiteAcousticTangentialFlow

private theorem clm_neg_apply' (S : H →L[ℝ] H) (x : H) : (-S) x = -(S x) := rfl

private theorem pullback_neg' (θ : OuterTorus) (Q : Space ≃ₗᵢ[ℝ] Space) (x : H) :
    shiftedAcousticPullback θ Q (-x) = -shiftedAcousticPullback θ Q x := by
  unfold shiftedAcousticPullback
  apply PiLp.ext
  intro i
  simp [map_neg]

private theorem hasShiftedCoefficientDeriv_neg' {J : ℝ} {j : Letter} {S S' : H →L[ℝ] H}
    (h : HasShiftedCoefficientDeriv J j S S') : HasShiftedCoefficientDeriv J j (-S) (-S') := by
  obtain ⟨a, ha0, ha, hx⟩ := h
  refine ⟨fun r => -a r, by simp only [ha0], ha.neg, fun x => (hx x).mono fun r hr => ?_⟩
  simp only [clm_neg_apply', pullback_neg'] at hr ⊢
  rw [hr]

private theorem isSymmetric_neg_clm' {S : H →L[ℝ] H} (h : (S : H →ₗ[ℝ] H).IsSymmetric) :
    ((-S : H →L[ℝ] H) : H →ₗ[ℝ] H).IsSymmetric := fun x y => by
  simpa only [ContinuousLinearMap.coe_coe, clm_neg_apply', inner_neg_left,
    inner_neg_right, neg_inj] using h x y

/-- Terminal version of the acoustic difference energy: a difference
vanishing at the right endpoint vanishes on the whole interval. Proved by
reflecting time and applying the forward difference energy. -/
theorem shifted_acoustic_difference_eq_zero_on_Icc_of_right
    {a b c K B L J : ℝ} {w v r : ℝ → H} {d : Letter → ℝ → H}
    {A A' : ℝ → H →L[ℝ] H} {S S' : Letter → ℝ → H →L[ℝ] H}
    (hs : a ≤ b) (hc : 0 < c) (hK : 0 ≤ K) (hB : 0 ≤ B)
    (hw : ContinuousOn w (Icc a b)) (hA : ContinuousOn A (Icc a b))
    (hwd : ∀ t ∈ Ioo a b, HasDerivAt w (v t) t)
    (hAd : ∀ t ∈ Ioo a b, HasDerivAt A (A' t) t)
    (hcoer : ∀ t ∈ Icc a b, ∀ z, c * ‖z‖ ^ 2 ≤ inner ℝ z (A t z))
    (hAs : ∀ t ∈ Ioo a b, (A t : H →ₗ[ℝ] H).IsSymmetric)
    (hSs : ∀ t ∈ Ioo a b, ∀ j, (S j t : H →ₗ[ℝ] H).IsSymmetric)
    (hSd : ∀ t ∈ Ioo a b, ∀ j, HasShiftedCoefficientDeriv J j (S j t) (S' j t))
    (hwdx : ∀ t ∈ Ioo a b, ∀ j, HasShiftedAcousticTangentialDeriv J j (w t) (d j t))
    (heq : ∀ t ∈ Ioo a b, A t (v t) + ∑ j, S j t (d j t) = r t)
    (hAb : ∀ t ∈ Ioo a b, ‖A' t‖ ≤ K)
    (hSb : ∀ t ∈ Ioo a b, ∀ j, ‖S' j t‖ ≤ B)
    (hr : ∀ t ∈ Ioo a b, ‖r t‖ ≤ L * ‖w t‖)
    (hzero : w b = 0) : EqOn w 0 (Icc a b) := by
  have hm : ∀ τ ∈ Icc 0 (b - a), b - τ ∈ Icc a b := fun τ hτ =>
    ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
  have ho : ∀ τ ∈ Ioo 0 (b - a), b - τ ∈ Ioo a b := fun τ hτ =>
    ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
  have h := shifted_acoustic_difference_eq_zero_on_Icc (a := 0) (b := b - a)
    (w := fun τ => w (b - τ)) (v := fun τ => -v (b - τ)) (r := fun τ => -r (b - τ))
    (d := fun j τ => d j (b - τ)) (A := fun τ => A (b - τ)) (A' := fun τ => -A' (b - τ))
    (S := fun j τ => -S j (b - τ)) (S' := fun j τ => -S' j (b - τ)) (L := L)
    (sub_nonneg.mpr hs) hc hK hB
    (hw.comp (continuous_sub_left b).continuousOn (fun τ hτ => hm τ hτ))
    (hA.comp (continuous_sub_left b).continuousOn (fun τ hτ => hm τ hτ))
    (fun τ hτ => (hwd _ (ho τ hτ)).comp_const_sub b τ)
    (fun τ hτ => (hAd _ (ho τ hτ)).comp_const_sub b τ)
    (fun τ hτ => hcoer _ (hm τ hτ))
    (fun τ hτ => hAs _ (ho τ hτ))
    (fun τ hτ j => isSymmetric_neg_clm' (hSs _ (ho τ hτ) j))
    (fun τ hτ j => hasShiftedCoefficientDeriv_neg' (hSd _ (ho τ hτ) j))
    (fun τ hτ j => hwdx _ (ho τ hτ) j)
    (fun τ hτ => by
      simp only [map_neg, clm_neg_apply', Finset.sum_neg_distrib]
      rw [← neg_add, heq _ (ho τ hτ)])
    (fun τ hτ => (norm_neg _).trans_le (hAb _ (ho τ hτ)))
    (fun τ hτ j => (norm_neg _).trans_le (hSb _ (ho τ hτ) j))
    (fun τ hτ => (norm_neg _).trans_le (hr _ (ho τ hτ)))
    (by simp only [sub_zero, hzero])
  intro t ht
  have h' := h (show b - t ∈ Icc 0 (b - a) from ⟨by linarith [ht.2], by linarith [ht.1]⟩)
  simpa only [sub_sub_cancel, Pi.zero_apply] using h'

/-- Two admissible pointwise finite acoustic solutions with equal terminal
sections agree throughout their common compact interval (backward
uniqueness). Same hypotheses as `finite_acoustic_nonlinear_eqOn_of_same_initial`,
with the initial section replaced by the terminal one. -/
theorem finite_acoustic_nonlinear_eqOn_of_same_terminal
    (mode : FiniteGraphNormalization) {ε : ℝ} (hε : ε ≠ 0) (α ℓ δ γ : ℝ) (Ω : ℝ × ℝ)
    {a b J c : ℝ} (hab : a ≤ b) (hc : 0 < c)
    {B : ℝ → C(X, FiniteAcousticBackground)} (hB : ContDiff ℝ 1 B)
    {Bx : Letter → ℝ → C(X, FiniteAcousticBackground)}
    (hBxc : ∀ j, ContinuousOn (Bx j) (Icc a b))
    (hBx : ∀ t ∈ Icc a b, ∀ j, HasDerivAt (fun s => (B t).comp (flow J j s)) (Bx j t) 0)
    {u v ut vt : ℝ → C(X, Vec)} {ux vx : Letter → ℝ → C(X, Vec)}
    (hutc : ContinuousOn ut (Icc a b)) (hvtc : ContinuousOn vt (Icc a b))
    (huxc : ∀ j, ContinuousOn (ux j) (Icc a b))
    (hvxc : ∀ j, ContinuousOn (vx j) (Icc a b))
    (hut : ∀ t ∈ Icc a b, HasDerivWithinAt u (ut t) (Icc a b) t)
    (hvt : ∀ t ∈ Icc a b, HasDerivWithinAt v (vt t) (Icc a b) t)
    (hux : ∀ t ∈ Icc a b, ∀ j, HasDerivAt (fun s => (u t).comp (flow J j s)) (ux j t) 0)
    (hvx : ∀ t ∈ Icc a b, ∀ j, HasDerivAt (fun s => (v t).comp (flow J j s)) (vx j t) 0)
    (hpu : ∀ t ∈ Icc a b, ∀ x, (B t x, u t x) ∈ finiteAcousticPointDomain mode ε α ℓ γ)
    (hpv : ∀ t ∈ Icc a b, ∀ x, (B t x, v t x) ∈ finiteAcousticPointDomain mode ε α ℓ γ)
    (hm : ∀ t ∈ Icc a b, ∀ x z,
      let C := finiteAcousticSectionCoefficientsOfPoint mode hε α ℓ δ γ ((B t).prodMk (u t))
      c * (∑ i, z i ^ 2) ≤ z ⬝ᵥ (Matrix.of (C.1 x) *ᵥ z))
    (heu : ∀ t ∈ Icc a b, ∀ x,
      let C := finiteAcousticSectionCoefficientsOfPoint mode hε α ℓ δ γ ((B t).prodMk (u t))
      Matrix.of (C.1 x) *ᵥ ut t x +
        (∑ j, Matrix.of (C.2.1 j x) *ᵥ finiteAcousticClockDirections Ω (fun i => ux i t x) j) =
          Matrix.of (C.2.2.1 x) *ᵥ u t x + C.2.2.2 x)
    (hev : ∀ t ∈ Icc a b, ∀ x,
      let C := finiteAcousticSectionCoefficientsOfPoint mode hε α ℓ δ γ ((B t).prodMk (v t))
      Matrix.of (C.1 x) *ᵥ vt t x +
        (∑ j, Matrix.of (C.2.1 j x) *ᵥ finiteAcousticClockDirections Ω (fun i => vx i t x) j) =
          Matrix.of (C.2.2.1 x) *ᵥ v t x + C.2.2.2 x)
    (hterm : u b = v b) : EqOn u v (Icc a b) := by
  let I := Icc a b
  let P (w : ℝ → C(X, Vec)) (t : ℝ) := (B t).prodMk (w t)
  let C (w : ℝ → C(X, Vec)) (t : ℝ) :=
    finiteAcousticSectionCoefficientsOfPoint mode hε α ℓ δ γ (P w t)
  have hu : ContinuousOn u I := fun t ht => (hut t ht).continuousWithinAt
  have hv : ContinuousOn v I := fun t ht => (hvt t ht).continuousWithinAt
  have hPc (w : ℝ → C(X, Vec)) (hw : ContinuousOn w I) : ContinuousOn (P w) I :=
    section_pair_continuousOn hB.continuous.continuousOn hw
  obtain ⟨F₀, hF₀, hFu₀, hFv₀⟩ := extend_actual_coefficients mode hε α ℓ δ γ
    (hPc u hu) (hPc v hv) hpu hpv
  let F := expandAcousticPointCoefficients Ω ∘ F₀
  have hF : ContDiff ℝ 1 F := (contDiff_expandAcousticPointCoefficients Ω).comp hF₀
  have hFu (t : ℝ) (ht : t ∈ I) (x : X) :
      F (P u t x) = ((C u t).1 x, fun j => finiteAcousticGeneratorFlux Ω (C u t).2.1 j x,
        (C u t).2.2.1 x, (C u t).2.2.2 x) := by
    change expandAcousticPointCoefficients Ω (F₀ (P u t x)) = _
    rw [hFu₀ t ht x]
    exact expandAcousticPointCoefficients_readback Ω (C u t) x
  have hFv (t : ℝ) (ht : t ∈ I) (x : X) :
      F (P v t x) = ((C v t).1 x, fun j => finiteAcousticGeneratorFlux Ω (C v t).2.1 j x,
        (C v t).2.2.1 x, (C v t).2.2.2 x) := by
    change expandAcousticPointCoefficients Ω (F₀ (P v t x)) = _
    rw [hFv₀ t ht x]
    exact expandAcousticPointCoefficients_readback Ω (C v t) x
  let pt (t : ℝ) := (deriv B t).prodMk (ut t)
  let px (j : Letter) (t : ℝ) := (Bx j t).prodMk (ux j t)
  have hpt (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt (P u) (pt t) t :=
    section_pair_derivative (hB.differentiable one_ne_zero t).hasDerivAt
      ((hut t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
  have hpx (t : ℝ) (ht : t ∈ I) (j : Letter) :
      HasDerivAt (fun s => (P u t).comp (flow J j s)) (px j t) 0 :=
    section_pair_derivative (hBx t ht j) (hux t ht j)
  obtain ⟨A, A', S, S', M, N₀, hA, hS, hAc, hAd, hSd, hM, hN₀, hAb, hSb₀⟩ :=
    coefficient_operators hF (hPc u hu) hpt hpx
      (section_pair_continuousOn (hB.continuous_deriv le_rfl).continuousOn hutc)
      (fun j => section_pair_continuousOn (hBxc j) (huxc j))
      (fun t ht x => congrArg Prod.fst (hFu t ht x))
      (fun t ht j x => congrArg (fun z : GeneratorCoefficients => z.2.1 j) (hFu t ht x))
  let r (t : ℝ) := act (C u t).2.2.1 (u t) + (C u t).2.2.2 -
    (act (C u t).1 (vt t) + ∑ j, act (finiteAcousticGeneratorFlux Ω (C u t).2.1 j) (vx j t))
  have hru (t : ℝ) (ht : t ∈ I) (x : X) :
      r t x = point_residual F ((B t x, u t x), vt t x, fun j => vx j t x) := by
    unfold point_residual
    rw [show (B t x, u t x) = P u t x from rfl, hFu t ht x]
    simp only [r, sub_apply, add_apply, sum_apply,
      acousticContinuousMatrixAction, ContinuousMap.coe_mk]
    rfl
  have hrv (t : ℝ) (ht : t ∈ I) (x : X) :
      point_residual F ((B t x, v t x), vt t x, fun j => vx j t x) = 0 := by
    unfold point_residual
    rw [show (B t x, v t x) = P v t x from rfl, hFv t ht x]
    have h := hev t ht x
    dsimp only at h
    rw [sum_physicalFlux_eq_generator Ω _ (fun i => vx i t x) x] at h
    exact sub_eq_zero.mpr h.symm
  obtain ⟨L, hL⟩ := residual_bound hF hB.continuous.continuousOn hu hv
    hvtc (fun j => hvxc j) hru hrv
  have hcoer (t : ℝ) (ht : t ∈ I) (z : H) : c * ‖z‖ ^ 2 ≤ inner ℝ z (A t z) := by
    rw [hA t ht]
    apply finiteAcousticSectionCoefficientsOfPoint_coercive mode hε α ℓ δ γ (P u t) (hpu t ht)
    intro x y
    rw [← congrArg Prod.fst (finiteAcousticSectionCoefficientsOfPoint_apply mode hε α ℓ δ γ
      (P u t) (hpu t ht) x)]
    exact hm t ht x y
  have hsym (t : ℝ) (ht : t ∈ I) :
      (A t : H →ₗ[ℝ] H).IsSymmetric ∧ ∀ j, (S j t : H →ₗ[ℝ] H).IsSymmetric := by
    have h := actual_section_symmetry mode hε α ℓ δ γ Ω (P u t) (hpu t ht)
    exact ⟨(hA t ht).symm ▸ h.1, fun j => (hS t ht j).symm ▸ h.2 j⟩
  let w (t : ℝ) := lift (u t - v t)
  have hw : ContinuousOn w I := shiftedAcousticArrayToL2.continuous.comp_continuousOn (hu.sub hv)
  have hwd (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt w (lift (ut t - vt t)) t :=
    shiftedAcousticArrayToL2.hasFDerivAt.comp_hasDerivAt t
      (((hut t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)).sub
        ((hvt t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)))
  have hwdx (t : ℝ) (ht : t ∈ I) (j : Letter) :
      HasShiftedAcousticTangentialDeriv J j (w t) (lift (ux j t - vx j t)) := by
    apply strong_flow_derivative
    exact (hux t ht j).sub (hvx t ht j)
  have he (t : ℝ) (ht : t ∈ I) :
      A t (lift (ut t - vt t)) + (∑ j, S j t (lift (ux j t - vx j t))) =
        lift (r t) := by
    simp only [hA t ht, hS t ht]
    apply actual_pointwise_equation_difference (C := C u t) Ω
    intro x
    have h := heu t ht x
    dsimp only at h
    rw [sum_physicalFlux_eq_generator Ω _ (fun i => ux i t x) x] at h
    exact h
  have hz := shifted_acoustic_difference_eq_zero_on_Icc_of_right hab hc hM hN₀ hw hAc hwd hAd
    hcoer (fun t ht => (hsym t (Ioo_subset_Icc_self ht)).1)
    (fun t ht => (hsym t (Ioo_subset_Icc_self ht)).2)
    (fun t ht => hSd t (Ioo_subset_Icc_self ht))
    (fun t ht => hwdx t (Ioo_subset_Icc_self ht))
    (fun t ht => he t (Ioo_subset_Icc_self ht))
    (fun t ht => hAb t (Ioo_subset_Icc_self ht))
    (fun t ht => hSb₀ t (Ioo_subset_Icc_self ht))
    (fun t ht => hL t (Ioo_subset_Icc_self ht))
    (show w b = 0 by simp only [w, hterm, sub_self, map_zero])
  intro t ht
  apply sub_eq_zero.mp
  apply shiftedAcousticArrayToL2_injective
  rw [map_zero]
  exact hz ht

/-- **The system (6.6), left traces: agreement with the reversed nonlinear solution.** Let `Gr` be
the reversed nonlinear local solution on `[0, T]` started from the trace `G [] s` (with its own
reversed coefficients evaluated along `Gr`). Then `Gr [] r = G [] (s - r)` on the overlap. -/
theorem FiniteAcousticLocalEvolution.eqOn_reversed
    {mode : FiniteGraphNormalization} {ε : ℝ} {hε : ε ≠ 0}
    {α ℓ δ γ J a b c s T c' : ℝ} {Ω : ℝ × ℝ} {k : ℕ} (hk : 1 ≤ k)
    {B : ℝ → C(X, FiniteAcousticBackground)}
    (F : ℝ × ((ℝ × ℝ) × Space) → FiniteAcousticBackground) (hF : ContDiff ℝ ∞ F)
    (hB : ∀ (t : ℝ) (θ : ℝ × ℝ) (z : UnitSphere),
      B t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), z) = F (t, (θ, z)))
    {g : C(X, Vec)} {G : List Letter → ℝ → C(X, Vec)} {V : ℝ → C(X, Vec)}
    (h : FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B a b c k g G V)
    (hc : 0 < c) (has : a ≤ s) (hsb : s ≤ b) (hT : 0 ≤ T)
    {Gr : List Letter → ℝ → C(X, Vec)} {Vr : ℝ → C(X, Vec)}
    (hGr0 : Gr [] 0 = G [] s) (hVrc : ContinuousOn Vr (Icc 0 T))
    (hGrc : ∀ w : List Letter, w.length ≤ k → ContinuousOn (Gr w) (Icc 0 T))
    (hGrflow : ∀ r ∈ Icc 0 T, ∀ w : List Letter, w.length < k → ∀ (j : Letter) (p : ℝ),
      HasDerivAt (fun q => (Gr w r).comp (finiteAcousticTangentialFlow J j q))
        ((Gr (j :: w) r).comp (finiteAcousticTangentialFlow J j p)) p)
    (hGrev : ∀ r ∈ Icc 0 T, HasDerivWithinAt (Gr []) (Vr r) (Icc 0 T) r ∧
      ∀ x, (B (s - r) x, Gr [] r x) ∈ finiteAcousticPointDomain mode ε α ℓ γ ∧
        let C := finiteAcousticReversedSectionCoefficients mode hε α ℓ δ γ s B r (Gr [] r)
        (∀ z : Fin 6 → ℝ, c' * (∑ i, z i ^ 2) ≤ z ⬝ᵥ (Matrix.of (C.1 x) *ᵥ z)) ∧
        Matrix.of (C.1 x) *ᵥ Vr r x +
          (∑ j, Matrix.of (C.2.1 j x) *ᵥ
            finiteAcousticClockDirections Ω (fun i => Gr [i] r x) j) =
          Matrix.of (C.2.2.1 x) *ᵥ Gr [] r x + C.2.2.2 x) :
    ∀ r ∈ Icc 0 (min T (s - a)), Gr [] r = G [] (s - r) := by
  have hdata := h
  unfold FiniteAcousticLocalEvolution at hdata
  let δ' := min T (s - a)
  have hδ : 0 ≤ δ' := le_min hT (sub_nonneg.mpr has)
  have hsub : Icc (s - δ') s ⊆ Icc a b := fun t ht =>
    ⟨by linarith [ht.1, min_le_right T (s - a)], ht.2.trans hsb⟩
  have hρ : MapsTo (fun t => s - t) (Icc (s - δ') s) (Icc 0 T) := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1, min_le_left T (s - a)]⟩
  have hnil : ([] : List Letter).length < k := hk
  have hBreg : ContDiff ℝ 1 B := (finiteAcousticBackground_regular_of_ambient J B F hF hB).1.of_le
    (by simp : (1 : ℕ∞ω) ≤ ∞)
  obtain ⟨Bx, hBxc, hBx⟩ := exists_finiteAcousticBackground_flow_words J B F hF hB
  have hagree : EqOn (G []) (fun t => Gr [] (s - t)) (Icc (s - δ') s) :=
    finite_acoustic_nonlinear_eqOn_of_same_terminal mode hε α ℓ δ γ Ω (J := J)
      (by linarith) hc hBreg (Bx := Bx)
      (fun j => (hBxc j).continuousOn) (fun t _ j => hBx t j)
      (u := G []) (v := fun t => Gr [] (s - t)) (ut := V) (vt := fun t => -Vr (s - t))
      (ux := fun j => G [j]) (vx := fun j t => Gr [j] (s - t))
      (hdata.2.1.mono hsub)
      ((hVrc.comp (continuous_sub_left s).continuousOn hρ).neg)
      (fun j => (hdata.2.2.1 [j] hk).mono hsub)
      (fun j => (hGrc [j] hk).comp (continuous_sub_left s).continuousOn hρ)
      (fun t ht => ((hdata.2.2.2.2 t (hsub ht)).1).mono hsub)
      (fun t ht => by
        have hder := (hGrev (s - t) (hρ ht)).1
        simpa only [Function.comp_def, neg_one_smul] using
          hder.scomp t ((hasDerivAt_id t).const_sub s).hasDerivWithinAt hρ)
      (fun t ht j => by
        simpa only [finiteAcousticTangentialFlow_zero, ContinuousMap.comp_id] using
          hdata.2.2.2.1 t (hsub ht) [] hnil j 0)
      (fun t ht j => by
        simpa only [finiteAcousticTangentialFlow_zero, ContinuousMap.comp_id] using
          hGrflow (s - t) (hρ ht) [] hnil j 0)
      (fun t ht x => ((hdata.2.2.2.2 t (hsub ht)).2 x).1)
      (fun t ht x => by
        simpa only [sub_sub_cancel] using ((hGrev (s - t) (hρ ht)).2 x).1)
      (fun t ht x => ((hdata.2.2.2.2 t (hsub ht)).2 x).2.1)
      (fun t ht x => ((hdata.2.2.2.2 t (hsub ht)).2 x).2.2)
      (fun t ht x => by
        have he := ((hGrev (s - t) (hρ ht)).2 x).2.2
        have key := (finiteAcoustic_pointEquation_reverse_iff
          (finiteAcousticSectionCoefficientsOfPoint mode hε α ℓ δ γ
            ((B (s - (s - t))).prodMk (Gr [] (s - t)))) x (Gr [] (s - t) x)
          ((-Vr (s - t)) x)
          (fun j => finiteAcousticClockDirections Ω (fun i => Gr [i] (s - t) x) j)).mp
          (by
            simp only [FunLike.coe_neg, Pi.neg_apply, neg_neg]
            exact he)
        rw [sub_sub_cancel] at key
        exact key)
      (by show G [] s = Gr [] (s - s); rw [sub_self, hGr0])
  intro r hr
  have ht : s - r ∈ Icc (s - δ') s := ⟨by linarith [hr.2], by linarith [hr.1]⟩
  have h₁ := hagree ht
  simp only [sub_sub_cancel] at h₁
  exact h₁.symm

/-- **The system (6.6), left traces: left continuity of the words.** For a finite physical evolution
on `[a, b]` and `s ∈ (a, b]` with a top-order word bound at `s`, and assuming (hypothesis `hy`) that
words `y t w` of order at most `m` exist for every `t ∈ [a, b]`, not only at the trace, every such
word is continuous at `s` from the left. Continuity is not assumed. The reversed nonlinear solution
from the trace `G [] s` is constructed, identified with the reflected evolution, and its words are
right continuous at the reflected endpoint. -/
theorem FiniteAcousticLocalEvolution.continuousWithinAt_left_words
    {mode : FiniteGraphNormalization} {ε : ℝ} {hε : ε ≠ 0}
    {α ℓ δ γ J a b c s Q : ℝ} {Ω : ℝ × ℝ} (hJ : 4 ≤ J)
    {B : ℝ → C(X, FiniteAcousticBackground)}
    (F : ℝ × ((ℝ × ℝ) × Space) → FiniteAcousticBackground) (hF : ContDiff ℝ ∞ F)
    (hB : ∀ (t : ℝ) (θ : ℝ × ℝ) (z : UnitSphere),
      B t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), z) = F (t, (θ, z)))
    {m : ℕ} (hm : 10 ≤ m)
    {g : C(X, Vec)} {G : List Letter → ℝ → C(X, Vec)} {V : ℝ → C(X, Vec)}
    (h : FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B a b c (m - 5) g G V)
    (hc : 0 < c) (hs : s ∈ Ioc a b)
    (hword : FiniteAcousticWordBound J m (shiftedAcousticArrayToL2 (G [] s)) Q)
    {y : ℝ → List Letter → H}
    (hy : ∀ t ∈ Icc a b, ∀ w : List Letter, w.length ≤ m →
      HasShiftedAcousticTangentialWord J w (shiftedAcousticArrayToL2 (G [] t)) (y t w)) :
    ∀ w : List Letter, w.length ≤ m →
      ContinuousWithinAt (fun t => y t w) (Icc a s) s := by
  have hsI : s ∈ Icc a b := ⟨hs.1.le, hs.2⟩
  have hdata := h
  unfold FiniteAcousticLocalEvolution at hdata
  have hpoint := (hdata.2.2.2.2 s hsI).2
  have hD : ∀ x : X, (B s x, G [] s x) ∈ finiteAcousticPointDomain mode ε α ℓ γ :=
    fun x => (hpoint x).1
  have hM : ∀ x : X, ∀ z : Vec, c * (∑ i, z i ^ 2) ≤
      z ⬝ᵥ (Matrix.of (finiteAcousticPointCoefficients mode ε α ℓ δ γ
        (B s x, G [] s x)).1 *ᵥ z) := by
    intro x z
    have hp : ∀ u : X,
        ((B s).prodMk (G [] s)) u ∈ finiteAcousticPointDomain mode ε α ℓ γ := hD
    have hcoeff :
        (finiteAcousticSectionCoefficientsOfPoint mode hε α ℓ δ γ
          ((B s).prodMk (G [] s))).1 x =
        (finiteAcousticPointCoefficients mode ε α ℓ δ γ (B s x, G [] s x)).1 :=
      congrArg Prod.fst
        (finiteAcousticSectionCoefficientsOfPoint_apply mode hε α ℓ δ γ
          ((B s).prodMk (G [] s)) hp x)
    rw [← hcoeff]
    exact (hpoint x).2.1 z
  obtain ⟨T, hT, R, _hR, Gr, Vr, hGr0, hVrc, hGrc, hGrflow, _hbd, hGrev, y', hy', hcont⟩ :=
    exists_finiteAcousticReversedLocal_of_wordBound m hm mode hε α ℓ δ γ hJ Ω s B F hF hB
      (G [] s) hword hD hc hM
  have hk : 1 ≤ m - 5 := by omega
  have hagree := h.eqOn_reversed hk F hF hB hc hs.1.le hs.2 hT.le hGr0 hVrc hGrc hGrflow hGrev
  let δ' := min T (s - a)
  have hδ : 0 < δ' := lt_min hT (sub_pos.mpr hs.1)
  have hρ : MapsTo (fun t => s - t) (Icc (s - δ') s) (Icc 0 T) := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1, min_le_left T (s - a)]⟩
  intro w hw
  have hword' : EqOn (fun t => y t w) (fun t => y' (s - t) w) (Icc (s - δ') s) := by
    intro t ht
    have hr : s - t ∈ Icc 0 δ' := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hta : t ∈ Icc a b :=
      ⟨by linarith [ht.1, min_le_right T (s - a)], ht.2.trans hs.2⟩
    have h₁ := hy t hta w hw
    have h₂ := hy' (s - t) (hρ ht) w hw
    rw [hagree (s - t) hr, sub_sub_cancel] at h₂
    exact HasShiftedAcousticTangentialWord.unique h₁ h₂
  have hc0 : ContinuousWithinAt (fun r => y' r w) (Icc 0 T) (s - s) := by
    rw [sub_self]
    exact hcont w hw
  have hcomp : ContinuousWithinAt (fun t => y' (s - t) w) (Icc (s - δ') s) s :=
    hc0.comp (continuous_sub_left s).continuousWithinAt hρ
  have hs' : s ∈ Icc (s - δ') s := ⟨by linarith, le_rfl⟩
  have hlocal := hcomp.congr hword' (hword' hs')
  have hnear : Icc (s - δ') s ∈ 𝓝[Icc a s] s := by
    have hlt : s - δ' < s := by linarith
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hlt)]
      with t ht hgt
    exact ⟨(show s - δ' < t from hgt).le, ht.2⟩
  exact hlocal.mono_of_mem_nhdsWithin hnear

/-- **The system (6.6), two-sided continuity of the words.** For every finite physical evolution on
`[a, b]` and every interior time `s ∈ (a, b)` at which the trace has a top-order word bound, and
assuming (hypothesis `hy`) that words `y t w` of order at most `m` exist for all `t ∈ [a, b]`, not
only at the trace, all such words are continuous at `s`. Continuity is not assumed. Left continuity
comes from the reversed nonlinear local solution (`continuousWithinAt_left_words`), right continuity
from the forward restart (`continuousWithinAt_right_words`). -/
theorem FiniteAcousticLocalEvolution.continuousAt_words
    {mode : FiniteGraphNormalization} {ε : ℝ} {hε : ε ≠ 0}
    {α ℓ δ γ J a b c s Q : ℝ} {Ω : ℝ × ℝ} (hJ : 4 ≤ J)
    {B : ℝ → C(X, FiniteAcousticBackground)}
    (F : ℝ × ((ℝ × ℝ) × Space) → FiniteAcousticBackground) (hF : ContDiff ℝ ∞ F)
    (hB : ∀ (t : ℝ) (θ : ℝ × ℝ) (z : UnitSphere),
      B t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), z) = F (t, (θ, z)))
    {m : ℕ} (hm : 10 ≤ m)
    {g : C(X, Vec)} {G : List Letter → ℝ → C(X, Vec)} {V : ℝ → C(X, Vec)}
    (h : FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B a b c (m - 5) g G V)
    (hc : 0 < c) (hs : s ∈ Ioo a b)
    (hword : FiniteAcousticWordBound J m (shiftedAcousticArrayToL2 (G [] s)) Q)
    {y : ℝ → List Letter → H}
    (hy : ∀ t ∈ Icc a b, ∀ w : List Letter, w.length ≤ m →
      HasShiftedAcousticTangentialWord J w (shiftedAcousticArrayToL2 (G [] t)) (y t w)) :
    ∀ w : List Letter, w.length ≤ m → ContinuousAt (fun t => y t w) s := by
  intro w hw
  have hl := h.continuousWithinAt_left_words hJ F hF hB hm hc ⟨hs.1, hs.2.le⟩ hword hy w hw
  have hr := h.continuousWithinAt_right_words hJ F hF hB hm hc ⟨hs.1.le, hs.2⟩ hword hy w hw
  apply (hl.union hr).continuousAt
  refine mem_of_superset (Icc_mem_nhds hs.1 hs.2) fun t ht => ?_
  rcases le_total t s with hts | hts
  · exact Or.inl ⟨ht.1, hts⟩
  · exact Or.inr ⟨hts, ht.2⟩

end NLW
