module

public import NLW.Acoustic.TimeLineClosePerturbed
public import NLW.Acoustic.TimeLineOutwardInteriorComposition

import all NLW.Acoustic.TimeLineClosePerturbed
import Mathlib.Tactic.FunProp

/-! # Smallness of the time-line coefficient changes in `C⁴⁴`

Theorem 3(ii): the changes of coefficients from the small difference in graphs and the shift are
small in bounded `C^{n+4}` by the smooth dependence on the graph derivatives and positivity of the
denominators, at order `n = 40`. The reference graph is close in `C⁴⁸`.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "Q" => TubeJetIndex (Fin 4)
local notation "UnitJet" => Space × (Fin 4 → ℝ) × (Fin 4 → Fin 4 → ℝ)
local notation "Ω[" R "]" => SProd.sprod (Set.univ : Set ℝ) (Metric.ball (0 : Space) R)

private def timeLineOutwardInteriorFirst : (ST →L[ℝ] ℝ) →L[ℝ] (Fin 4 → ℝ) :=
  ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.apply ℝ ℝ (spacetimeBasisDirection i)

private def timeLineOutwardInteriorSecond :
    (ST →L[ℝ] (Fin 4 → ℝ)) →L[ℝ] (Fin 4 → Fin 4 → ℝ) :=
  ContinuousLinearMap.pi fun i ↦
    ContinuousLinearMap.apply ℝ (Fin 4 → ℝ) (spacetimeBasisDirection i)

private theorem norm_timeLineOutwardInteriorFirst_le : ‖timeLineOutwardInteriorFirst‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L ↦ ?_
  rw [one_mul]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ ?_
  refine (L.le_opNorm (spacetimeBasisDirection i)).trans_eq ?_
  rw [norm_spacetimeBasisDirection, mul_one]

private theorem norm_timeLineOutwardInteriorSecond_le : ‖timeLineOutwardInteriorSecond‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L ↦ ?_
  rw [one_mul]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ ?_
  refine (L.le_opNorm (spacetimeBasisDirection i)).trans_eq ?_
  rw [norm_spacetimeBasisDirection, mul_one]

/-- The scale-free jet written through the first and second derivatives. -/
private def timeLineOutwardInteriorJet (f : ST → ℝ) (z : ST) : UnitJet :=
  (z.2, timeLineOutwardInteriorFirst (fderiv ℝ f z),
    timeLineOutwardInteriorSecond
      (fderiv ℝ (fun w ↦ timeLineOutwardInteriorFirst (fderiv ℝ f w)) z))

private theorem timeLineUnitJet_eq_outwardInteriorJet (δ : ℝ) {f : ST → ℝ} {z : ST}
    (hf : ContDiffAt ℝ 2 f z) :
    timeLineUnitJet δ f z = timeLineOutwardInteriorJet f z := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right_succ (n := 1)).differentiableAt_one
  refine Prod.ext rfl (Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ funext fun j ↦ ?_))
  · change (trialDegreeJet δ (fun i ↦ Prod.fst (spacetimeBasisDirection i))
      trialChartDirection 0 f z).2.1 i = fderiv ℝ f z (spacetimeBasisDirection i)
    exact trialDegreeJet_zero_fst_eq_fderiv δ f z i
  · change (trialDegreeJet δ (fun i ↦ Prod.fst (spacetimeBasisDirection i))
      trialChartDirection 0 f z).2.2 i j =
      fderiv ℝ (fun w ↦ timeLineOutwardInteriorFirst (fderiv ℝ f w)) z
        (spacetimeBasisDirection i) j
    have hL : fderiv ℝ (fun w ↦ timeLineOutwardInteriorFirst (fderiv ℝ f w)) z =
        timeLineOutwardInteriorFirst.comp (fderiv ℝ (fderiv ℝ f) z) :=
      (timeLineOutwardInteriorFirst.hasFDerivAt.comp z hd.hasFDerivAt).fderiv
    rw [hL]
    change _ = fderiv ℝ (fderiv ℝ f) z (spacetimeBasisDirection i) (spacetimeBasisDirection j)
    rw [trialDegreeJet_zero_snd_eq_fderiv,
      fderiv_clm_apply hd (differentiableAt_const _)]
    simp

private theorem norm_iteratedFDeriv_prodMk_le_add {A B : Type*} [NormedAddCommGroup A]
    [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B] {a : ST → A} {b : ST → B}
    {z : ST} {j : ℕ} (ha : ContDiffAt ℝ j a z) (hb : ContDiffAt ℝ j b z) :
    ‖iteratedFDeriv ℝ j (fun w ↦ (a w, b w)) z‖ ≤
      ‖iteratedFDeriv ℝ j a z‖ + ‖iteratedFDeriv ℝ j b z‖ := by
  have h : (fun w ↦ (a w, b w)) =
      (ContinuousLinearMap.inl ℝ A B ∘ a) + (ContinuousLinearMap.inr ℝ A B ∘ b) := by
    funext w
    simp
  rw [h, iteratedFDeriv_add_apply
    ((ContinuousLinearMap.inl ℝ A B).contDiff.contDiffAt.comp z ha)
    ((ContinuousLinearMap.inr ℝ A B).contDiff.contDiffAt.comp z hb)]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine ((ContinuousLinearMap.inl ℝ A B).norm_iteratedFDeriv_comp_left ha le_rfl).trans ?_
    exact mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.norm_inl_le_one _ _ _)
  · refine ((ContinuousLinearMap.inr ℝ A B).norm_iteratedFDeriv_comp_left hb le_rfl).trans ?_
    exact mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.norm_inr_le_one _ _ _)

private theorem contDiffAt_outwardInterior_derivatives_of_le {f : ST → ℝ} {z : ST} {j : ℕ}
    (hf : ContDiffAt ℝ (48 : ℕ) f z) (hj : j ≤ 46) :
    ContDiffAt ℝ j (fun w ↦ timeLineOutwardInteriorFirst (fderiv ℝ f w)) z ∧
      ContDiffAt ℝ j
        (fderiv ℝ fun w ↦ timeLineOutwardInteriorFirst (fderiv ℝ f w)) z := by
  have h1 : ContDiffAt ℝ (47 : ℕ) (fderiv ℝ f) z :=
    hf.fderiv_right (by exact_mod_cast le_rfl)
  have h2 : ContDiffAt ℝ (47 : ℕ) (fun w ↦ timeLineOutwardInteriorFirst (fderiv ℝ f w)) z :=
    timeLineOutwardInteriorFirst.contDiff.contDiffAt.comp z h1
  have h3 : ContDiffAt ℝ (46 : ℕ)
      (fderiv ℝ fun w ↦ timeLineOutwardInteriorFirst (fderiv ℝ f w)) z :=
    h2.fderiv_right (by exact_mod_cast le_rfl)
  exact ⟨h2.of_le (by exact_mod_cast (show j ≤ 47 by omega)), h3.of_le (by exact_mod_cast hj)⟩

private theorem norm_iteratedFDeriv_outwardInterior_derivatives_le {f : ST → ℝ} {z : ST}
    {j : ℕ} (hf : ContDiffAt ℝ (48 : ℕ) f z) (hj : j ≤ 46) :
    ‖iteratedFDeriv ℝ j (fun w ↦ timeLineOutwardInteriorFirst (fderiv ℝ f w)) z‖ ≤
        ‖iteratedFDeriv ℝ (j + 1) f z‖ ∧
      ‖iteratedFDeriv ℝ j
          (fun w ↦ timeLineOutwardInteriorSecond
            (fderiv ℝ (fun y ↦ timeLineOutwardInteriorFirst (fderiv ℝ f y)) w)) z‖ ≤
        ‖iteratedFDeriv ℝ (j + 2) f z‖ := by
  have hfirst : ∀ i ≤ 47,
      ‖iteratedFDeriv ℝ i (fun w ↦ timeLineOutwardInteriorFirst (fderiv ℝ f w)) z‖ ≤
        ‖iteratedFDeriv ℝ (i + 1) f z‖ := by
    intro i hi
    have h1 : ContDiffAt ℝ (47 : ℕ) (fderiv ℝ f) z :=
      hf.fderiv_right (by exact_mod_cast le_rfl)
    refine (timeLineOutwardInteriorFirst.norm_iteratedFDeriv_comp_left h1
      (by exact_mod_cast hi)).trans ?_
    rw [norm_iteratedFDeriv_fderiv]
    exact mul_le_of_le_one_left (norm_nonneg _) norm_timeLineOutwardInteriorFirst_le
  obtain ⟨-, h2⟩ := contDiffAt_outwardInterior_derivatives_of_le hf hj
  refine ⟨hfirst j (by omega), ?_⟩
  refine (timeLineOutwardInteriorSecond.norm_iteratedFDeriv_comp_left h2 le_rfl).trans ?_
  rw [norm_iteratedFDeriv_fderiv]
  exact (mul_le_of_le_one_left (norm_nonneg _) norm_timeLineOutwardInteriorSecond_le).trans
    (hfirst (j + 1) (by omega))

private theorem contDiffAt_outwardInteriorJet {f : ST → ℝ} {z : ST} {j : ℕ}
    (hf : ContDiffAt ℝ (48 : ℕ) f z) (hj : j ≤ 46) :
    ContDiffAt ℝ j (fun w : ST ↦ w.2) z ∧
      ContDiffAt ℝ j (fun w ↦ timeLineOutwardInteriorFirst (fderiv ℝ f w)) z ∧
      ContDiffAt ℝ j
        (fun w ↦ timeLineOutwardInteriorSecond
          (fderiv ℝ (fun y ↦ timeLineOutwardInteriorFirst (fderiv ℝ f y)) w)) z := by
  obtain ⟨h1, h2⟩ := contDiffAt_outwardInterior_derivatives_of_le hf hj
  exact ⟨contDiffAt_snd, h1, timeLineOutwardInteriorSecond.contDiff.contDiffAt.comp z h2⟩

private theorem norm_iteratedFDeriv_outwardInterior_const_le {A : Type*} [NormedAddCommGroup A]
    [NormedSpace ℝ A] (c : A) (j : ℕ) (z : ST) :
    ‖iteratedFDeriv ℝ j (fun _ : ST ↦ c) z‖ ≤ ‖c‖ := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [norm_iteratedFDeriv_zero]
  · rw [iteratedFDeriv_const_of_ne (Nat.pos_iff_ne_zero.mp hj), Pi.zero_apply, norm_zero]
    exact norm_nonneg _

private theorem norm_iteratedFDeriv_outwardInterior_space_le {R : ℝ} {z : ST} (hz : z ∈ Ω[R])
    (j : ℕ) : ‖iteratedFDeriv ℝ j (fun w : ST ↦ w.2) z‖ ≤ max R 1 := by
  have hcomp : (fun w : ST ↦ w.2) = ⇑(ContinuousLinearMap.snd ℝ ℝ Space) := rfl
  match j with
  | 0 =>
    rw [norm_iteratedFDeriv_zero]
    have h : ‖z.2‖ < R := by simpa using hz.2
    exact h.le.trans (le_max_left _ _)
  | 1 =>
    rw [norm_iteratedFDeriv_one, hcomp, ContinuousLinearMap.fderiv]
    refine le_trans (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q ↦ ?_)
      (le_max_right _ _)
    change ‖q.2‖ ≤ 1 * ‖q‖
    rw [one_mul]
    exact norm_snd_le q
  | j + 2 =>
    have h1 : fderiv ℝ (fun w : ST ↦ w.2) = fun _ ↦ ContinuousLinearMap.snd ℝ ℝ Space := by
      funext q
      rw [hcomp, ContinuousLinearMap.fderiv]
    rw [← norm_iteratedFDeriv_fderiv, h1, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j)]
    simp

private theorem fderiv_unitAcousticJetMap_eq_zero_shift (α δ : ℝ) (x : UnitJet) :
    fderiv ℝ (unitAcousticJetMap α δ) x = fderiv ℝ (unitAcousticJetMap α 0) x := by
  have h : unitAcousticJetMap α δ =
      fun y ↦ unitAcousticJetMap α 0 y + (1 + 2 * α) * δ := by
    funext y
    simp only [unitAcousticJetMap, mul_zero, add_zero]
  rw [h, fderiv_add_const]

private theorem contDiff_timeLineUnitDirection (q : Q) :
    ContDiff ℝ ∞ fun γ : ℝ ↦ timeLineUnitDirection γ q := by
  rcases q with _ | k | ⟨k, l⟩
  all_goals
    refine contDiff_const.prodMk (ContDiff.prodMk ?_ ?_)
    all_goals
      simp only [shiftedAcousticTubeJetBasis]
      refine contDiff_pi.mpr fun i ↦ ?_
      try refine contDiff_pi.mpr fun j ↦ ?_
      fun_prop

/-- The coefficient family as a smooth function of the scale-free jet and the
time shift. -/
private def timeLineOutwardInteriorSymbol (α : ℝ) (x : UnitJet × ℝ) (q : Q) : ℝ :=
  fderiv ℝ (unitAcousticJetMap α 0) x.1 (timeLineUnitDirection x.2 q)

private theorem graphTrialTimeLineCoefficient_eq_outwardInteriorSymbol (α δ γ : ℝ)
    {ψ : ST → ℝ} {z : ST} (hψ : ContDiffAt ℝ 2 ψ z)
    (hs : 1 + (timeLineOutwardInteriorJet ψ z).2.1 0 ≠ 0)
    (hm : unitAcousticMassSq
      (z.2, (timeLineOutwardInteriorJet ψ z).2.1) ≠ 0) (q : Q) :
    graphTrialTimeLineCoefficient α δ γ ψ q z =
      timeLineOutwardInteriorSymbol α (timeLineOutwardInteriorJet ψ z, γ) q := by
  have hj := timeLineUnitJet_eq_outwardInteriorJet δ hψ
  rw [← hj] at hs hm
  rw [graphTrialTimeLineCoefficient_eq_unit α δ γ ψ q z hs hm,
    fderiv_unitAcousticJetMap_eq_zero_shift, hj]
  rfl

/-- Theorem 3(ii): at order 40 the coefficient changes from a small difference of graphs and a small
shift are small in bounded `C⁴⁴`, uniformly on the cylinder. The changes are those of
`graphTrialTimeLineCoefficient α δ γ ψ` from the unshifted reference `graphTrialTimeLineCoefficient
α 0 0 φ`; they are independent of `δ`. -/
theorem exists_timeLineOutwardInterior_coefficient_close
    (α : ℝ) {R M m₁ m₂ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) {φ : ST → ℝ}
    (hφ : ContDiffOn ℝ (48 : ℕ) φ (Ω[R]))
    (hφM : ∀ j ≤ (48 : ℕ), ∀ z ∈ Ω[R], ‖iteratedFDeriv ℝ j φ z‖ ≤ M)
    (hslope : ∀ z ∈ Ω[R], m₁ ≤ |1 + fderiv ℝ φ z (spacetimeBasisDirection 0)|)
    (hmass : ∀ z ∈ Ω[R],
      m₂ ≤ |unitAcousticMassSq (z.2, fun i ↦ fderiv ℝ φ z (spacetimeBasisDirection i))|)
    {η : ℝ} (hη : 0 < η) :
    ∃ ε > (0 : ℝ), ∀ δ γ : ℝ, |γ| ≤ ε → ∀ ψ : ST → ℝ,
      ContDiffOn ℝ (48 : ℕ) ψ (Ω[R]) →
      (∀ j ≤ (48 : ℕ), ∀ z ∈ Ω[R], ‖iteratedFDeriv ℝ j (fun w ↦ ψ w - φ w) z‖ ≤ ε) →
      ∀ q : Q,
        ContDiffOn ℝ (44 : ℕ) (fun z ↦ graphTrialTimeLineCoefficient α δ γ ψ q z -
          graphTrialTimeLineCoefficient α 0 0 φ q z) (Ω[R]) ∧
        ∀ j ≤ (44 : ℕ), ∀ z ∈ Ω[R],
          ‖iteratedFDeriv ℝ j (fun z ↦ graphTrialTimeLineCoefficient α δ γ ψ q z -
            graphTrialTimeLineCoefficient α 0 0 φ q z) z‖ ≤ η := by
  classical
  have hΩ : IsOpen (Ω[R]) := isOpen_univ.prod Metric.isOpen_ball
  set N : Set UnitJet := {x | 1 + x.2.1 0 ≠ 0 ∧ unitAcousticMassSq (x.1, x.2.1) ≠ 0}
    with hN
  set W : Set (UnitJet × ℝ) := Prod.fst ⁻¹' N with hW
  have hslopeo : IsOpen {x : UnitJet | 1 + x.2.1 0 ≠ 0} :=
    isOpen_ne_fun (continuous_const.add
      ((continuous_apply 0).comp (continuous_fst.comp continuous_snd))) continuous_const
  have hmc : ContinuousOn (fun x : UnitJet ↦ unitAcousticMassSq (x.1, x.2.1))
      {x : UnitJet | 1 + x.2.1 0 ≠ 0} := fun x hx ↦
    ((continuousAt_unitAcousticMassSq (yp := (x.1, x.2.1)) hx).comp
      (f := fun y : UnitJet ↦ (y.1, y.2.1))
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousAt).continuousWithinAt
  have hNo : IsOpen N :=
    hmc.isOpen_inter_preimage hslopeo (isOpen_compl_singleton (x := (0 : ℝ)))
  have hWo : IsOpen W := hNo.preimage continuous_fst
  have hG : ContDiffOn ℝ ∞ (timeLineOutwardInteriorSymbol α) W := by
    refine contDiffOn_pi.mpr fun q x hx ↦ ContDiffAt.contDiffWithinAt ?_
    have h1 : ContDiffAt ℝ ∞ (fderiv ℝ (unitAcousticJetMap α 0)) x.1 :=
      (analyticAt_unitAcousticJetMap α 0 hx.1 hx.2).fderiv.contDiffAt
    exact (h1.comp x contDiffAt_fst).clm_apply
      ((contDiff_timeLineUnitDirection q).contDiffAt.comp x contDiffAt_snd)
  set K₁ : Set UnitJet :=
    (Metric.closedBall (0 : Space) R ×ˢ
      Metric.closedBall (0 : Fin 4 → ℝ) M ×ˢ
      Metric.closedBall (0 : Fin 4 → Fin 4 → ℝ) M) ∩ {x | m₁ ≤ |1 + x.2.1 0|} with hK₁
  have hK₁c : IsCompact K₁ :=
    ((isCompact_closedBall _ _).prod
      ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))).inter_right
      (isClosed_le continuous_const (continuous_abs.comp (continuous_const.add
        ((continuous_apply 0).comp (continuous_fst.comp continuous_snd)))))
  have hK₁ne : ∀ x ∈ K₁, 1 + x.2.1 0 ≠ 0 := by
    intro x hx h0
    have h : m₁ ≤ |1 + x.2.1 0| := hx.2
    rw [h0, abs_zero] at h
    linarith
  set K₂ : Set UnitJet := K₁ ∩ (fun x ↦ unitAcousticMassSq (x.1, x.2.1)) ⁻¹' {y | m₂ ≤ |y|}
    with hK₂
  have hK₂c : IsCompact K₂ :=
    hK₁c.of_isClosed_subset
      ((hmc.mono hK₁ne).preimage_isClosed_of_isClosed hK₁c.isClosed
        (isClosed_le continuous_const continuous_abs)) inter_subset_left
  set K : Set (UnitJet × ℝ) := K₂ ×ˢ {(0 : ℝ)} with hK
  have hKc : IsCompact K := hK₂c.prod isCompact_singleton
  have hKW : K ⊆ W := by
    intro x hx
    refine ⟨hK₁ne _ hx.1.1, fun h0 ↦ ?_⟩
    have h : m₂ ≤ |unitAcousticMassSq (x.1.1, x.1.2.1)| := hx.1.2
    rw [h0, abs_zero] at h
    linarith
  obtain ⟨ε, hε, hcomp⟩ := exists_timeLineOutwardInterior_comp_close (X := ST) hWo hG hKc hKW 44
    (max R 1 + M + M) hη
  refine ⟨ε / 3, by positivity, fun δ γ hγ ψ hψ hclose q ↦ ?_⟩
  set f : ST → UnitJet × ℝ := fun z ↦ (timeLineOutwardInteriorJet ψ z, γ) with hf
  set g : ST → UnitJet × ℝ := fun z ↦ (timeLineOutwardInteriorJet φ z, 0) with hg
  have hψat : ∀ z ∈ Ω[R], ContDiffAt ℝ (48 : ℕ) ψ z := fun z hz ↦
    hψ.contDiffAt (hΩ.mem_nhds hz)
  have hφat : ∀ z ∈ Ω[R], ContDiffAt ℝ (48 : ℕ) φ z := fun z hz ↦
    hφ.contDiffAt (hΩ.mem_nhds hz)
  have hfcd : ContDiffOn ℝ ((44 + 1 : ℕ) : WithTop ℕ∞) f (Ω[R]) := by
    intro z hz
    obtain ⟨h0, h1, h2⟩ := contDiffAt_outwardInteriorJet (hψat z hz)
      (show 44 + 1 ≤ 46 by norm_num)
    exact ((h0.prodMk (h1.prodMk h2)).prodMk contDiffAt_const).contDiffWithinAt
  have hgcd : ContDiffOn ℝ ((44 + 1 : ℕ) : WithTop ℕ∞) g (Ω[R]) := by
    intro z hz
    obtain ⟨h0, h1, h2⟩ := contDiffAt_outwardInteriorJet (hφat z hz)
      (show 44 + 1 ≤ 46 by norm_num)
    exact ((h0.prodMk (h1.prodMk h2)).prodMk contDiffAt_const).contDiffWithinAt
  have hsnd : ∀ z ∈ Ω[R], ∀ i, (timeLineOutwardInteriorJet φ z).2.1 i =
      fderiv ℝ φ z (spacetimeBasisDirection i) := fun _ _ _ ↦ rfl
  have hgK : ∀ z ∈ Ω[R], g z ∈ K := by
    intro z hz
    have h1 : ‖fderiv ℝ φ z‖ ≤ M := by
      rw [← norm_iteratedFDeriv_one]; exact hφM 1 (by norm_num) z hz
    have h2 : ‖fderiv ℝ (fun w ↦ timeLineOutwardInteriorFirst (fderiv ℝ φ w)) z‖ ≤ M := by
      rw [← norm_iteratedFDeriv_one]
      have h := (norm_iteratedFDeriv_outwardInterior_derivatives_le (hφat z hz)
        (show 1 ≤ 46 by norm_num)).1
      exact h.trans (hφM 2 (by norm_num) z hz)
    refine ⟨⟨⟨⟨?_, ?_, ?_⟩, hslope z hz⟩, hmass z hz⟩, rfl⟩
    · exact Metric.ball_subset_closedBall hz.2
    · rw [mem_closedBall_zero_iff]
      refine (timeLineOutwardInteriorFirst.le_of_opNorm_le
        norm_timeLineOutwardInteriorFirst_le _).trans ?_
      rwa [one_mul]
    · rw [mem_closedBall_zero_iff]
      refine (timeLineOutwardInteriorSecond.le_of_opNorm_le
        norm_timeLineOutwardInteriorSecond_le _).trans ?_
      rwa [one_mul]
  have hgM : ∀ j ≤ 44 + 1, ∀ z ∈ Ω[R], ‖iteratedFDeriv ℝ j g z‖ ≤ max R 1 + M + M := by
    intro j hj z hz
    have hj46 : j ≤ 46 := by omega
    obtain ⟨h0, h1, h2⟩ := contDiffAt_outwardInteriorJet (hφat z hz) hj46
    obtain ⟨hb1, hb2⟩ := norm_iteratedFDeriv_outwardInterior_derivatives_le (hφat z hz) hj46
    have h := norm_iteratedFDeriv_prodMk_le_add (a := timeLineOutwardInteriorJet φ)
      (b := fun _ : ST ↦ (0 : ℝ)) (z := z) (h0.prodMk (h1.prodMk h2)) contDiffAt_const
    have hz0 : ‖iteratedFDeriv ℝ j (fun _ : ST ↦ (0 : ℝ)) z‖ = 0 :=
      le_antisymm ((norm_iteratedFDeriv_outwardInterior_const_le (0 : ℝ) j z).trans_eq
        norm_zero) (norm_nonneg _)
    rw [hz0, add_zero] at h
    refine h.trans ?_
    refine (norm_iteratedFDeriv_prodMk_le_add h0 (h1.prodMk h2)).trans ?_
    rw [add_assoc]
    refine add_le_add (norm_iteratedFDeriv_outwardInterior_space_le hz j) ?_
    exact (norm_iteratedFDeriv_prodMk_le_add h1 h2).trans (add_le_add
      (hb1.trans (hφM _ (by omega) z hz)) (hb2.trans (hφM _ (by omega) z hz)))
  have hfg : ∀ j ≤ 44 + 1, ∀ z ∈ Ω[R],
      ‖iteratedFDeriv ℝ j (fun w ↦ f w - g w) z‖ ≤ ε := by
    intro j hj z hz
    have hj46 : j ≤ 46 := by omega
    have hdiff : ∀ w ∈ Ω[R], ContDiffAt ℝ (48 : ℕ) (fun y ↦ ψ y - φ y) w := fun w hw ↦
      (hψat w hw).sub (hφat w hw)
    have heq : (fun w ↦ f w - g w) =ᶠ[𝓝 z] fun w ↦
        (((0 : Space),
          timeLineOutwardInteriorFirst (fderiv ℝ (fun y ↦ ψ y - φ y) w),
          timeLineOutwardInteriorSecond (fderiv ℝ (fun x ↦
            timeLineOutwardInteriorFirst (fderiv ℝ (fun y ↦ ψ y - φ y) x)) w)), γ) := by
      filter_upwards [hΩ.mem_nhds hz] with w hw
      have hfd : ∀ y ∈ Ω[R], timeLineOutwardInteriorFirst (fderiv ℝ (fun y ↦ ψ y - φ y) y) =
          timeLineOutwardInteriorFirst (fderiv ℝ ψ y) -
            timeLineOutwardInteriorFirst (fderiv ℝ φ y) := fun y hy ↦ by
        rw [fderiv_fun_sub ((hψat y hy).differentiableAt (by norm_num))
          ((hφat y hy).differentiableAt (by norm_num)), map_sub]
      have hfd2 : fderiv ℝ (fun x ↦
            timeLineOutwardInteriorFirst (fderiv ℝ (fun y ↦ ψ y - φ y) x)) w =
          fderiv ℝ (fun x ↦ timeLineOutwardInteriorFirst (fderiv ℝ ψ x)) w -
            fderiv ℝ (fun x ↦ timeLineOutwardInteriorFirst (fderiv ℝ φ x)) w := by
        have he : (fun x ↦ timeLineOutwardInteriorFirst (fderiv ℝ (fun y ↦ ψ y - φ y) x))
            =ᶠ[𝓝 w] fun x ↦ timeLineOutwardInteriorFirst (fderiv ℝ ψ x) -
              timeLineOutwardInteriorFirst (fderiv ℝ φ x) := by
          filter_upwards [hΩ.mem_nhds hw] with y hy
          exact hfd y hy
        rw [he.fderiv_eq]
        exact fderiv_fun_sub
          (((contDiffAt_outwardInterior_derivatives_of_le (hψat w hw)
            (le_refl 46)).1).differentiableAt (by norm_num))
          (((contDiffAt_outwardInterior_derivatives_of_le (hφat w hw)
            (le_refl 46)).1).differentiableAt (by norm_num))
      refine Prod.ext (Prod.ext (sub_self _) (Prod.ext ?_ ?_)) (sub_zero _)
      · exact (hfd w hw).symm
      · change timeLineOutwardInteriorSecond
              (fderiv ℝ (fun x ↦ timeLineOutwardInteriorFirst (fderiv ℝ ψ x)) w) -
            timeLineOutwardInteriorSecond
              (fderiv ℝ (fun x ↦ timeLineOutwardInteriorFirst (fderiv ℝ φ x)) w) =
          timeLineOutwardInteriorSecond (fderiv ℝ (fun x ↦
            timeLineOutwardInteriorFirst (fderiv ℝ (fun y ↦ ψ y - φ y) x)) w)
        rw [hfd2, map_sub]
    rw [(heq.iteratedFDeriv ℝ j).eq_of_nhds]
    obtain ⟨-, h1, h2⟩ := contDiffAt_outwardInteriorJet (hdiff z hz) hj46
    obtain ⟨hb1, hb2⟩ := norm_iteratedFDeriv_outwardInterior_derivatives_le (hdiff z hz) hj46
    have h0 : ContDiffAt ℝ j (fun _ : ST ↦ (0 : Space)) z := contDiffAt_const
    have hz0 : ‖iteratedFDeriv ℝ j (fun _ : ST ↦ (0 : Space)) z‖ = 0 :=
      le_antisymm ((norm_iteratedFDeriv_outwardInterior_const_le (0 : Space) j z).trans_eq
        norm_zero) (norm_nonneg _)
    have hγj : ‖iteratedFDeriv ℝ j (fun _ : ST ↦ γ) z‖ ≤ ε / 3 :=
      (norm_iteratedFDeriv_outwardInterior_const_le γ j z).trans
        ((Real.norm_eq_abs γ).le.trans hγ)
    refine (norm_iteratedFDeriv_prodMk_le_add (h0.prodMk (h1.prodMk h2))
      contDiffAt_const).trans ?_
    have h3 : ‖iteratedFDeriv ℝ j (fun w ↦
        ((0 : Space), timeLineOutwardInteriorFirst (fderiv ℝ (fun y ↦ ψ y - φ y) w),
          timeLineOutwardInteriorSecond (fderiv ℝ (fun x ↦
            timeLineOutwardInteriorFirst (fderiv ℝ (fun y ↦ ψ y - φ y) x)) w))) z‖ ≤
        ε / 3 + ε / 3 := by
      refine (norm_iteratedFDeriv_prodMk_le_add h0 (h1.prodMk h2)).trans ?_
      rw [hz0, zero_add]
      exact (norm_iteratedFDeriv_prodMk_le_add h1 h2).trans (add_le_add
        (hb1.trans (hclose _ (by omega) z hz)) (hb2.trans (hclose _ (by omega) z hz)))
    linarith
  have hmain := hcomp (Ω[R]) hΩ f g hfcd hgcd hgK hgM hfg
  have hfW : MapsTo f (Ω[R]) W := fun z hz ↦ (hmain z hz).1
  have hgW : MapsTo g (Ω[R]) W := fun z hz ↦ hKW (hgK z hz)
  have hcoef : ∀ z ∈ Ω[R], ∀ q,
      graphTrialTimeLineCoefficient α δ γ ψ q z -
          graphTrialTimeLineCoefficient α 0 0 φ q z =
        timeLineOutwardInteriorSymbol α (f z) q -
          timeLineOutwardInteriorSymbol α (g z) q := by
    intro z hz q
    have h2 : (2 : WithTop ℕ∞) ≤ ((48 : ℕ) : WithTop ℕ∞) := by
      exact_mod_cast (show 2 ≤ 48 by norm_num)
    rw [graphTrialTimeLineCoefficient_eq_outwardInteriorSymbol α δ γ
        ((hψat z hz).of_le h2) (hfW hz).1 (hfW hz).2,
      graphTrialTimeLineCoefficient_eq_outwardInteriorSymbol α 0 0
        ((hφat z hz).of_le h2) (hgW hz).1 (hgW hz).2]
  have h44 : ((44 : ℕ) : WithTop ℕ∞) ≤ ((44 + 1 : ℕ) : WithTop ℕ∞) := by
    exact_mod_cast Nat.le_succ 44
  have hGf : ContDiffOn ℝ (44 : ℕ) (fun z ↦ timeLineOutwardInteriorSymbol α (f z)) (Ω[R]) :=
    (hG.of_le (WithTop.coe_le_coe.mpr (le_top : (44 : ℕ∞) ≤ ⊤))).comp (hfcd.of_le h44) hfW
  have hGg : ContDiffOn ℝ (44 : ℕ) (fun z ↦ timeLineOutwardInteriorSymbol α (g z)) (Ω[R]) :=
    (hG.of_le (WithTop.coe_le_coe.mpr (le_top : (44 : ℕ∞) ≤ ⊤))).comp (hgcd.of_le h44) hgW
  have hGd : ContDiffOn ℝ (44 : ℕ) (fun z ↦ timeLineOutwardInteriorSymbol α (f z) -
      timeLineOutwardInteriorSymbol α (g z)) (Ω[R]) := hGf.sub hGg
  have hcd : ContDiffOn ℝ (44 : ℕ) (fun z ↦ graphTrialTimeLineCoefficient α δ γ ψ q z -
      graphTrialTimeLineCoefficient α 0 0 φ q z) (Ω[R]) :=
    (contDiffOn_pi.mp hGd q).congr fun z hz ↦ hcoef z hz q
  refine ⟨hcd, fun j hj z hz ↦ ?_⟩
  set P : (Q → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Q ↦ ℝ) q with hP
  have hPn : ‖P‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [one_mul]
    exact norm_le_pi_norm x q
  have heq : (fun z ↦ graphTrialTimeLineCoefficient α δ γ ψ q z -
      graphTrialTimeLineCoefficient α 0 0 φ q z) =ᶠ[𝓝 z]
      P ∘ fun z ↦ timeLineOutwardInteriorSymbol α (f z) -
        timeLineOutwardInteriorSymbol α (g z) := by
    filter_upwards [hΩ.mem_nhds hz] with w hw
    exact hcoef w hw q
  rw [(heq.iteratedFDeriv ℝ j).eq_of_nhds]
  refine (P.norm_iteratedFDeriv_comp_left (hGd.contDiffAt (hΩ.mem_nhds hz))
    (by exact_mod_cast hj)).trans ?_
  exact (mul_le_of_le_one_left (norm_nonneg _) hPn).trans ((hmain z hz).2 j hj)

end NLW
