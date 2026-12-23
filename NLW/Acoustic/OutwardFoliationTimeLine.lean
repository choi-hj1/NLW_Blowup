module

public import NLW.Acoustic.OutwardFoliationLorentz
public import NLW.Acoustic.OutwardFoliationRadial
public import NLW.Acoustic.OutwardFoliationWeak
public import NLW.Acoustic.TimeLineOutwardContCoefficient
import all NLW.Acoustic.OutwardFoliationRadial
import all NLW.Acoustic.OutwardFoliationSymbol
import all NLW.Acoustic.TimeLineClosePerturbed
import all NLW.Acoustic.TimeLineOutwardContCoefficient
import all NLW.Acoustic.TimeLineOutwardContForward
import all NLW.Acoustic.TimeLineTransference
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The forward solve of the time line

Lemma 6.5 and Theorem 3(ii), continuation across the light cone; Section 6.2, (6.6). The
coefficients of the actual linearized operator satisfy the hypotheses of the outward Cauchy problem
of `OutwardFoliationWeak`: the derivatives are bounded, the spheres are spacelike (the radial
covector is timelike) by assumption, and the energy form is uniformly positive because the jets of
the admissible graphs lie in a compact set of nondegenerate jets. This gives the forward solve on
the foliation by spheres, and a conditional lemma which glues it along round spheres to an interior
solve assumed on a ball reaching into the spacelike collar. The actual interior solve does not reach
the spacelike round spheres. The crossing of the light cone for Theorem 3(ii) uses
`graphCarrierTimeLineRightInverse_baseZero_of_tiltedExtension` of `NLW.Acoustic.TiltedLineInverse`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "Slow" => (ℝ × ℝ) × Space
local notation "Q" => TubeJetIndex (Fin 4)
local notation "UnitJet" => Space × (Fin 4 → ℝ) × (Fin 4 → Fin 4 → ℝ)
local notation "D" => timeLineOutwardContWordDeriv
local notation "Ω[" B "]" => SProd.sprod (Set.univ : Set ℝ) B
local notation "μ[" B "]" => volume.restrict (SProd.sprod (Set.univ : Set ℝ) B)

section Energy

private def outwardFoliationJetDirection (i j : Fin 4) : UnitJet :=
  (0, 0, fun k l ↦ Pi.single (M := fun _ : Fin 4 ↦ ℝ) i 1 k *
    Pi.single (M := fun _ : Fin 4 ↦ ℝ) j 1 l)

/-- The symmetrized second order coefficients at a jet. -/
private def outwardFoliationJetForm (α : ℝ) (x : UnitJet) (i j : Fin 4) : ℝ :=
  1 / 2 * (fderiv ℝ (unitAcousticJetMap α 0) x (outwardFoliationJetDirection i j) +
    fderiv ℝ (unitAcousticJetMap α 0) x (outwardFoliationJetDirection j i))

private def outwardFoliationPointCovector (y : Space) (i : Fin 4) : ℝ :=
  2 * ⟪y, (spacetimeBasisDirection i).2⟫_ℝ

private theorem outwardFoliationJetForm_quadratic (α : ℝ) (x : UnitJet) (ξ : Fin 4 → ℝ) :
    ∑ i, ∑ j, outwardFoliationJetForm α x i j * ξ i * ξ j =
      fderiv ℝ (unitAcousticJetMap α 0) x (0, 0, fun i j ↦ ξ i * ξ j) := by
  have hdir : ((0, 0, fun i j ↦ ξ i * ξ j) : UnitJet) =
      ∑ i, ∑ j, (ξ i * ξ j) • outwardFoliationJetDirection i j := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp [Prod.fst_sum, outwardFoliationJetDirection]
    · simp [Prod.fst_sum, Prod.snd_sum, outwardFoliationJetDirection]
    · funext k l
      simp [Prod.snd_sum, outwardFoliationJetDirection, Finset.sum_apply, Pi.single_apply]
  rw [hdir, map_sum]
  simp only [map_sum, map_smul, smul_eq_mul, outwardFoliationJetForm]
  generalize fderiv ℝ (unitAcousticJetMap α 0) x = F
  simp only [Fin.sum_univ_four]
  ring

private theorem outwardFoliation_isCompact_inter {X Y : Type*} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace Y] {K : Set X} (hK : IsCompact K) {f : X → Y} (hf : ContinuousOn f K)
    {C : Set Y} (hC : IsClosed C) : IsCompact (K ∩ f ⁻¹' C) :=
  hK.of_isClosed_subset (hf.preimage_isClosed_of_isClosed hK.isClosed hC) inter_subset_left

/-- The compact set of nondegenerate jets used for the uniform constants. -/
private def outwardFoliationJets (R P m₁ m₂ : ℝ) : Set UnitJet :=
  {x : UnitJet | (x.1 ∈ Metric.closedBall (0 : Space) R ∧
    x.2.1 ∈ Metric.closedBall (0 : Fin 4 → ℝ) P ∧
    x.2.2 ∈ Metric.closedBall (0 : Fin 4 → Fin 4 → ℝ) P) ∧
    m₁ ≤ |1 + x.2.1 0| ∧ m₂ ≤ |unitAcousticMassSq (x.1, x.2.1)|}

/-- Section 6.2, (6.6): the energy form is uniformly positive on a compact set of nondegenerate jets
for which the spheres are uniformly spacelike. -/
private theorem exists_outwardFoliation_energy_constant (α R P : ℝ) {m₁ m₂ μ₀ : ℝ}
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hμ₀ : 0 < μ₀) :
    ∃ μ > (0 : ℝ), ∀ x ∈ outwardFoliationJets R P m₁ m₂, m₁ ≤ 1 + x.2.1 0 →
      m₂ ≤ unitAcousticMassSq (x.1, x.2.1) →
      ∑ i, ∑ j, outwardFoliationJetForm α x i j * outwardFoliationPointCovector x.1 i *
        outwardFoliationPointCovector x.1 j ≤ -μ₀ →
      ∀ p : Fin 4 → ℝ, μ * ∑ i, p i ^ 2 ≤
        2 * (∑ i, ∑ j, outwardFoliationJetForm α x i j * outwardFoliationPointCovector x.1 i *
          p j) ^ 2 -
        (∑ i, ∑ j, outwardFoliationJetForm α x i j * outwardFoliationPointCovector x.1 i *
          outwardFoliationPointCovector x.1 j) *
            ∑ i, ∑ j, outwardFoliationJetForm α x i j * p i * p j := by
  set K := outwardFoliationJets R P m₁ m₂ with hKdef
  have hK : IsCompact K := isCompact_timeLineOutwardContJets R P m₁ m₂ hm₁
  have hne {x : UnitJet} (hx : x ∈ K) :
      1 + x.2.1 0 ≠ 0 ∧ unitAcousticMassSq (x.1, x.2.1) ≠ 0 := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have h' : m₁ ≤ |1 + x.2.1 0| := hx.2.1
      rw [h, abs_zero] at h'
      linarith
    · have h' : m₂ ≤ |unitAcousticMassSq (x.1, x.2.1)| := hx.2.2
      rw [h, abs_zero] at h'
      linarith
  have hS (i j : Fin 4) : ContinuousOn (fun x ↦ outwardFoliationJetForm α x i j) K := by
    intro x hx
    have h (w : UnitJet) := continuousAt_fderiv_unitAcousticJetMap_apply α 0 (ypK := x)
      (hne hx).1 (hne hx).2 w
    exact (continuousAt_const.mul ((h _).add (h _))).continuousWithinAt
  have hν (i : Fin 4) : Continuous fun y : Space ↦ outwardFoliationPointCovector y i := by
    unfold outwardFoliationPointCovector
    fun_prop
  have hslope : Continuous fun x : UnitJet ↦ 1 + x.2.1 0 :=
    continuous_const.add ((continuous_apply 0).comp (continuous_fst.comp continuous_snd))
  have hmass : ContinuousOn (fun x : UnitJet ↦ unitAcousticMassSq (x.1, x.2.1)) K := fun x hx ↦
    ((continuousAt_unitAcousticMassSq (yp := (x.1, x.2.1)) (hne hx).1).comp
      (f := fun y : UnitJet ↦ (y.1, y.2.1))
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousAt).continuousWithinAt
  have hN : ContinuousOn (fun x : UnitJet ↦ ∑ i, ∑ j, outwardFoliationJetForm α x i j *
      outwardFoliationPointCovector x.1 i * outwardFoliationPointCovector x.1 j) K :=
    continuousOn_finsetSum _ fun i _ ↦ continuousOn_finsetSum _ fun j _ ↦
      ((hS i j).mul ((hν i).comp continuous_fst).continuousOn).mul
        ((hν j).comp continuous_fst).continuousOn
  set K₁ := K ∩ (fun x : UnitJet ↦ 1 + x.2.1 0) ⁻¹' Ici m₁
  set K₂ := K₁ ∩ (fun x : UnitJet ↦ unitAcousticMassSq (x.1, x.2.1)) ⁻¹' Ici m₂
  set K₃ := K₂ ∩ (fun x : UnitJet ↦ ∑ i, ∑ j, outwardFoliationJetForm α x i j *
      outwardFoliationPointCovector x.1 i * outwardFoliationPointCovector x.1 j) ⁻¹' Iic (-μ₀)
  have hK₃K : K₃ ⊆ K := fun x hx ↦ hx.1.1.1
  have hK₁ : IsCompact K₁ := outwardFoliation_isCompact_inter hK hslope.continuousOn isClosed_Ici
  have hK₂ : IsCompact K₂ := outwardFoliation_isCompact_inter hK₁
    (hmass.mono inter_subset_left) isClosed_Ici
  have hK₃ : IsCompact K₃ := outwardFoliation_isCompact_inter hK₂
    (hN.mono fun x hx ↦ hx.1.1) isClosed_Iic
  let Sp : Set (Fin 4 → ℝ) := {p | ∑ i, p i ^ 2 = 1}
  have hSp : IsCompact Sp := by
    refine (isCompact_closedBall (0 : Fin 4 → ℝ) 1).of_isClosed_subset
      (isClosed_eq (by fun_prop) continuous_const) fun p hp ↦ ?_
    refine mem_closedBall_zero_iff.mpr ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_)
    have h : p i ^ 2 ≤ 1 := (Finset.single_le_sum (f := fun i ↦ p i ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)).trans_eq hp
    exact abs_le_one_iff_mul_self_le_one.mpr (by rwa [← sq])
  let E : UnitJet × (Fin 4 → ℝ) → ℝ := fun xp ↦
    2 * (∑ i, ∑ j, outwardFoliationJetForm α xp.1 i j *
      outwardFoliationPointCovector xp.1.1 i * xp.2 j) ^ 2 -
      (∑ i, ∑ j, outwardFoliationJetForm α xp.1 i j * outwardFoliationPointCovector xp.1.1 i *
        outwardFoliationPointCovector xp.1.1 j) *
          ∑ i, ∑ j, outwardFoliationJetForm α xp.1 i j * xp.2 i * xp.2 j
  have hfst : MapsTo (Prod.fst : UnitJet × (Fin 4 → ℝ) → UnitJet) (K₃ ×ˢ Sp) K₃ :=
    fun xp h ↦ (mem_prod.mp h).1
  have hsum (f g : Fin 4 → UnitJet × (Fin 4 → ℝ) → ℝ) (hf : ∀ i, Continuous (f i))
      (hg : ∀ i, Continuous (g i)) : ContinuousOn (fun xp : UnitJet × (Fin 4 → ℝ) ↦
        ∑ i, ∑ j, outwardFoliationJetForm α xp.1 i j * f i xp * g j xp) (K₃ ×ˢ Sp) :=
    continuousOn_finsetSum _ fun i _ ↦ continuousOn_finsetSum _ fun j _ ↦
      ((((hS i j).mono hK₃K).comp continuousOn_fst hfst).mul (hf i).continuousOn).mul
        (hg j).continuousOn
  have hc₁ (i : Fin 4) : Continuous fun xp : UnitJet × (Fin 4 → ℝ) ↦
      outwardFoliationPointCovector xp.1.1 i :=
    (hν i).comp (continuous_fst.comp continuous_fst)
  have hc₂ (i : Fin 4) : Continuous fun xp : UnitJet × (Fin 4 → ℝ) ↦ xp.2 i :=
    (continuous_apply i).comp continuous_snd
  have hE : ContinuousOn E (K₃ ×ˢ Sp) :=
    (continuousOn_const.mul ((hsum _ _ hc₁ hc₂).pow 2)).sub
      ((hsum _ _ hc₁ hc₁).mul (hsum _ _ hc₂ hc₂))
  have hEpos : ∀ xp ∈ K₃ ×ˢ Sp, 0 < E xp := by
    rintro ⟨x, p⟩ ⟨hx, hp⟩
    have hs : 0 < 1 + x.2.1 0 := hm₁.trans_le hx.1.1.2
    have hm : 0 < outwardFoliationMass x.1 x.2.1 := hm₂.trans_le hx.1.2
    refine outwardFoliation_energy_pos (α := α) (δ := 0) (y := x.1) (p := x.2.1) (K := x.2.2) hs hm
      (fun i j ↦ by simp only [outwardFoliationJetForm]; ring)
      (outwardFoliationJetForm_quadratic α x) (lt_of_le_of_lt hx.2 (neg_lt_zero.mpr hμ₀)) ?_
    rintro rfl
    have hp' : ∑ i : Fin 4, (0 : Fin 4 → ℝ) i ^ 2 = 1 := hp
    simp at hp'
  obtain ⟨μ, hμ, hmin⟩ : ∃ μ > (0 : ℝ), ∀ xp ∈ K₃ ×ˢ Sp, μ ≤ E xp := by
    rcases (K₃ ×ˢ Sp).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun xp hxp ↦ absurd (h ▸ hxp) (notMem_empty _)⟩
    · obtain ⟨xp, hxp, h₁⟩ := (hK₃.prod hSp).exists_isMinOn h hE
      exact ⟨E xp, hEpos xp hxp, fun yp hyp ↦ h₁ hyp⟩
  refine ⟨μ, hμ, fun x hx h₁ h₂ h₃ p ↦ ?_⟩
  have hx₃ : x ∈ K₃ := ⟨⟨⟨hx, h₁⟩, h₂⟩, h₃⟩
  have hp0 : 0 ≤ ∑ i, p i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rcases hp0.eq_or_lt with h0 | h0
  · have hp : p = 0 := funext fun i ↦ pow_eq_zero_iff two_ne_zero |>.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp h0.symm i (Finset.mem_univ i))
    subst hp
    simp
  · set t := Real.sqrt (∑ i, p i ^ 2) with ht
    have ht0 : 0 < t := Real.sqrt_pos.mpr h0
    have ht2 : t ^ 2 = ∑ i, p i ^ 2 := Real.sq_sqrt hp0
    let q : Fin 4 → ℝ := fun i ↦ t⁻¹ * p i
    have hpq (i : Fin 4) : p i = t * q i := (mul_inv_cancel_left₀ ht0.ne' _).symm
    have hq : q ∈ Sp := by
      change ∑ i, (t⁻¹ * p i) ^ 2 = 1
      simp only [mul_pow]
      rw [← Finset.mul_sum, ← ht2, ← mul_pow, inv_mul_cancel₀ ht0.ne', one_pow]
    have h := mul_le_mul_of_nonneg_left (hmin (x, q) ⟨hx₃, hq⟩) (sq_nonneg t)
    have eY : ∑ i, ∑ j, outwardFoliationJetForm α x i j * outwardFoliationPointCovector x.1 i *
        p j = t * ∑ i, ∑ j, outwardFoliationJetForm α x i j *
          outwardFoliationPointCovector x.1 i * q j := by
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hpq j]; ring
    have eZ : ∑ i, ∑ j, outwardFoliationJetForm α x i j * p i * p j =
        t ^ 2 * ∑ i, ∑ j, outwardFoliationJetForm α x i j * q i * q j := by
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        rw [hpq i, hpq j]; ring
    rw [← ht2, eY, eZ, mul_comm μ]
    refine h.trans_eq ?_
    simp only [E]
    ring

end Energy

private theorem outwardFoliation_symbol_eq (α δ γ : ℝ) (ψ : ST → ℝ) (z : ST) :
    ∑ i, ∑ j, outwardFoliationSymmetrized (graphTrialTimeLineCoefficient α δ γ ψ) i j z *
      outwardFoliationCovector i z * outwardFoliationCovector j z =
        timeLineOutwardContSymbol α δ γ ψ outwardFoliationRadius z := by
  have hτ (i : Fin 4) : spacetimeBasisPartial i outwardFoliationRadius z =
      outwardFoliationCovector i z := fderiv_outwardFoliationRadius z _
  unfold timeLineOutwardContSymbol
  simp only [hτ, outwardFoliationSymmetrized, Fin.sum_univ_four]
  ring

/-- The solve on the ball gives the solve on an annulus for sources vanishing
near the inner sphere. -/
private theorem outwardFoliation_solve_annulus {r₀ a R C : ℝ} (hr₀ : 0 ≤ r₀) (hr₀a : r₀ ^ 2 < a)
    (haR : a < R ^ 2) (hR : 0 < R) (hC : 0 ≤ C) {c : Q → ST → ℝ}
    (hsol : ∀ G : AcousticSegmentJet 40 univ (Metric.ball (0 : Space) R),
      (∀ (a b : AcousticMultiIndex 40) (i : Fin 4), a.IsSuccessor b i →
        AcousticSegmentIBP (Ω[Metric.ball (0 : Space) R]) i (G a) (G b)) →
      (∀ᵐ z ∂μ[Metric.ball (0 : Space) R], ‖z.2‖ < √a → G (AcousticMultiIndex.zero 40) z = 0) →
      ∃ V : AcousticSegmentJet 41 univ (Metric.ball (0 : Space) R),
        (∀ (a b : AcousticMultiIndex 41) (i : Fin 4), a.IsSuccessor b i →
          AcousticSegmentIBP (Ω[Metric.ball (0 : Space) R]) i (V a) (V b)) ∧
        (∀ᵐ z ∂μ[Metric.ball (0 : Space) R],
          ∑ q, c q z * V (acousticTubeJetMultiIndex (k := 41) (by decide) q) z =
            G (AcousticMultiIndex.zero 40) z) ∧
        (∀ b, ∀ᵐ z ∂μ[Metric.ball (0 : Space) R], ‖z.2‖ < √a → V b z = 0) ∧ ‖V‖ ≤ C * ‖G‖)
    (G : AcousticSegmentJet 40 univ (timeLineOutwardAnnulus r₀ R))
    (hG : ∀ (b c : AcousticMultiIndex 40) (i : Fin 4), b.IsSuccessor c i →
      AcousticSegmentIBP (Ω[timeLineOutwardAnnulus r₀ R]) i (G b) (G c))
    (hG0 : ∀ b, ∀ᵐ z ∂μ[timeLineOutwardAnnulus r₀ R],
      outwardFoliationRadius z < a → G b z = 0) :
    ∃ V : AcousticSegmentJet 41 univ (timeLineOutwardAnnulus r₀ R),
      (∀ (b c : AcousticMultiIndex 41) (i : Fin 4), b.IsSuccessor c i →
        AcousticSegmentIBP (Ω[timeLineOutwardAnnulus r₀ R]) i (V b) (V c)) ∧
      (∀ᵐ z ∂μ[timeLineOutwardAnnulus r₀ R],
        ∑ q, c q z * V (acousticTubeJetMultiIndex (k := 41) (by decide) q) z =
          G (AcousticMultiIndex.zero 40) z) ∧
      (∀ b, ∀ᵐ z ∂μ[timeLineOutwardAnnulus r₀ R], outwardFoliationRadius z < a → V b z = 0) ∧
      ‖V‖ ≤ C * ‖G‖ := by
  have hr₀t : r₀ < √a := (Real.lt_sqrt hr₀).mpr hr₀a
  have htR : √a ≤ R := (Real.sqrt_le_left hR.le).mpr haR.le
  have hiff (z : ST) : ‖z.2‖ < √a ↔ outwardFoliationRadius z < a := Real.lt_sqrt (norm_nonneg _)
  have hAB := timeLineOutwardAnnulus_subset_ball r₀ R
  have hle : μ[timeLineOutwardAnnulus r₀ R] ≤ μ[Metric.ball (0 : Space) R] :=
    Measure.restrict_mono_set _ (prod_mono Subset.rfl hAB)
  have hA : MeasurableSet (timeLineOutwardAnnulus r₀ R) :=
    (isOpen_timeLineOutwardAnnulus r₀ R).measurableSet
  have hz₀ (k : ℕ) (b : AcousticMultiIndex k) :
      ((0 : AcousticSegmentJet k univ (Metric.ball (0 : Space) √a)) b : ST → ℝ)
        =ᵐ[μ[Metric.ball (0 : Space) √a]] 0 := Lp.coeFn_zero ℝ 2 _
  obtain ⟨H, hH, hH0, hHG, hHn⟩ := exists_timeLineOutward_glued_jet hr₀ hr₀t htR
    (0 : AcousticSegmentJet 40 univ (Metric.ball (0 : Space) √a)) G
    (fun b c i _ ↦ by simpa using acousticSegmentIBP_zero) hG fun b ↦ by
      have hsub : Ω[Metric.ball (0 : Space) √a ∩ timeLineOutwardAnnulus r₀ R] ⊆
          Ω[Metric.ball (0 : Space) √a] := prod_mono Subset.rfl inter_subset_left
      have hsub' : Ω[Metric.ball (0 : Space) √a ∩ timeLineOutwardAnnulus r₀ R] ⊆
          Ω[timeLineOutwardAnnulus r₀ R] := prod_mono Subset.rfl inter_subset_right
      filter_upwards [ae_mono (Measure.restrict_mono_set _ hsub) (hz₀ 40 b),
        ae_mono (Measure.restrict_mono_set _ hsub') (hG0 b),
        ae_restrict_mem (MeasurableSet.univ.prod
          (Metric.isOpen_ball.measurableSet.inter hA))] with z hz hz' hmem
      rw [hz, hz' ((hiff z).mp (mem_ball_zero_iff.mp hmem.2.1)), Pi.zero_apply]
  rw [norm_zero, zero_add] at hHn
  obtain ⟨V, hV, hVeq, hV0, hVn⟩ := hsol H hH (by
    have hB (r : ℝ) : MeasurableSet (Ω[Metric.ball (0 : Space) r]) :=
      MeasurableSet.univ.prod Metric.isOpen_ball.measurableSet
    have h := (hH0 (AcousticMultiIndex.zero 40)).trans (hz₀ 40 _)
    rw [Filter.EventuallyEq, ae_restrict_iff' (hB _)] at h
    rw [ae_restrict_iff' (hB _)]
    filter_upwards [h] with z hz _ hzt
    exact hz ⟨mem_univ _, mem_ball_zero_iff.mpr hzt⟩)
  refine ⟨timeLineOutwardRestrictJet hAB V, fun b c i h ↦
    acousticSegmentIBP_timeLineOutwardRestrictJet hA hAB V (hV b c i h), ?_, fun b ↦ ?_, ?_⟩
  · filter_upwards [ae_mono hle hVeq, hHG (AcousticMultiIndex.zero 40),
      ae_all_iff.mpr fun q ↦ timeLineOutwardRestrictJet_apply_ae hAB V
        (acousticTubeJetMultiIndex (k := 41) (by decide) q)] with z h₁ h₂ h₃
    rw [← h₂, ← h₁]
    exact Finset.sum_congr rfl fun q _ ↦ by rw [h₃ q]
  · filter_upwards [ae_mono hle (hV0 b), timeLineOutwardRestrictJet_apply_ae hAB V b]
      with z h₁ h₂ hz
    rw [h₂, h₁ ((hiff z).mpr hz)]
  · exact (norm_timeLineOutwardRestrictJet_le hAB V).trans
      (hVn.trans (mul_le_mul_of_nonneg_left hHn hC))

/-- Lemma 6.5 and Theorem 3(ii), continuation across the light cone, and Section 6.2, (6.6): the
forward Cauchy problem on the foliation by spheres for graphs near a nondegenerate profile
satisfying the graph condition. The solution has one derivative more than the source. -/
theorem timeLineOutwardForwardSolve_of_profile {α r₀ a R μ₀ P₁ P₂ m₁ m₂ s₀ e δ₀ : ℝ}
    {profile : ℝ → ST → ℝ} (hr₀ : 0 ≤ r₀) (hr₀a : r₀ ^ 2 < a) (haR : a < R ^ 2) (hR : 0 < R)
    (hμ₀ : 0 < μ₀) (hδ₀ : 0 < δ₀) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hs₀ : 0 < s₀) (he : 0 < e)
    (hreg : ∀ δ ∈ Icc 0 δ₀, ContDiffOn ℝ (2 : ℕ) (profile δ) (Ω[Metric.ball (0 : Space) R]))
    (hd₁ : ∀ δ ∈ Icc 0 δ₀, ∀ z ∈ Ω[Metric.ball (0 : Space) R], ‖fderiv ℝ (profile δ) z‖ ≤ P₁)
    (hd₂ : ∀ δ ∈ Icc 0 δ₀, ∀ z ∈ Ω[Metric.ball (0 : Space) R],
      ‖iteratedFDeriv ℝ 2 (profile δ) z‖ ≤ P₂)
    (hslope : ∀ δ ∈ Icc 0 δ₀, ∀ z ∈ Ω[Metric.ball (0 : Space) R],
      m₁ ≤ |1 + fderiv ℝ (profile δ) z (spacetimeBasisDirection 0)|)
    (hmass : ∀ δ ∈ Icc 0 δ₀, ∀ z ∈ Ω[Metric.ball (0 : Space) R],
      m₂ ≤ |unitAcousticMassSq (z.2, fun i ↦ fderiv ℝ (profile δ) z (spacetimeBasisDirection i))|)
    (hcone : ∀ δ ∈ Icc 0 δ₀, ∀ z ∈ Ω[Metric.ball (0 : Space) R],
      OutwardFoliationCone (fderiv ℝ (profile δ) z) z.2 s₀ e)
    (hcoef : TimeLineOutwardContCoefficientBounds α R profile) :
    TimeLineOutwardForwardSolve α r₀ a R μ₀ outwardFoliationRadius profile := by
  have ha0 : 0 < a := (sq_nonneg r₀).trans_lt hr₀a
  have ht₀ : 0 < √a := Real.sqrt_pos.mpr ha0
  have htR : √a < R := (Real.sqrt_lt' hR).mpr haR
  have hΩ : IsOpen (Ω[Metric.ball (0 : Space) R]) := isOpen_univ.prod Metric.isOpen_ball
  obtain ⟨ε₀, hε₀, hper⟩ := exists_eps_perturbed_timeLine_coefficient_bounds (α := α) (γmax := 1)
    hm₁ hm₂ hreg hd₁ hd₂ hslope hmass
  obtain ⟨δ₁, hδ₁, γ₁, hγ₁, ε₁, hε₁, M₀, hM₀, hco⟩ := hcoef
  set d : ℝ := min (s₀ / 2) (e / (2 * (1 + R))) with hd
  have hd0 : 0 < d := lt_min (by positivity) (by positivity)
  have hds : d ≤ s₀ / 2 := min_le_left _ _
  have hde : d * (1 + R) ≤ e / 2 := by
    calc d * (1 + R) ≤ e / (2 * (1 + R)) * (1 + R) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = e / 2 := by field_simp
  set P : ℝ := max P₁ P₂ + 1 with hP
  obtain ⟨μE, hμE, hE⟩ := exists_outwardFoliation_energy_constant α R P (half_pos hm₁)
    (half_pos hm₂) hμ₀
  set μ : ℝ := min μ₀ μE with hμdef
  have hμ : 0 < μ := lt_min hμ₀ hμE
  set M : ℝ := max 1 M₀ with hM
  obtain ⟨C, hC, hsol⟩ := exists_outwardFoliation_weak_solution (m := 40) (by norm_num)
    (by norm_num) (M := M) (le_max_left _ _) hR hμ
  set ε : ℝ := min (ε₀ / 2) (min ε₁ (min d 1)) with hε
  have hε0 : 0 < ε := lt_min (by positivity) (lt_min hε₁ (lt_min hd0 one_pos))
  have hεε₀ : ε ∈ Ioo 0 ε₀ := ⟨hε0, (min_le_left _ _).trans_lt (by linarith)⟩
  have hεε₁ : ε ≤ ε₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hεd : ε ≤ d := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hε1 : ε ≤ 1 := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, min 1 γ₁, lt_min one_pos hγ₁, ε, hε0, C, hC, ?_⟩
  intro δ hδ γ hγ ψ hψ hclose hsym
  have hδ0 : δ ∈ Icc 0 δ₀ := ⟨hδ.1, hδ.2.trans (min_le_left _ _)⟩
  have hnd := (hper ε hεε₀ δ hδ0 γ (hγ.trans (min_le_left _ _)) ψ hψ hclose).2.2.2.2.2
  have hco' := hco δ ⟨hδ.1, hδ.2.trans (min_le_right _ _)⟩ γ (hγ.trans (min_le_right _ _)) ψ hψ
    fun j hj z hz ↦ (hclose j hj z hz).trans hεε₁
  refine outwardFoliation_solve_annulus hr₀ hr₀a haR hR hC
    (hsol (√a) ht₀ htR (graphTrialTimeLineCoefficient α δ γ ψ)
      (fun q ↦ (hco' q).1.of_le (by norm_num)) (fun q v hv z hz ↦ ?_) (fun q z hz ↦ ?_)
      fun z hz hzt ↦ ?_)
  · rw [← Real.norm_eq_abs]
    exact (norm_timeLineOutwardContWordDeriv_le hΩ (hco' q).1 v (hv.trans (by norm_num)) hz).trans
      (((hco' q).2 _ hv z hz).trans (le_max_right _ _))
  · rw [← norm_iteratedFDeriv_one]
    exact ((hco' q).2 1 (by norm_num) z hz).trans (le_max_right _ _)
  -- the jet of the graph
  have hzR : ‖z.2‖ ≤ R := (mem_ball_zero_iff.mp hz.2).le
  have hdiff := norm_fderiv_sub_le_of_iteratedFDerivWithin hψ (hreg δ hδ0) hclose hz
  have hdiff₂ := norm_iteratedFDeriv_two_sub_le_of_iteratedFDerivWithin hψ (hreg δ hδ0) hclose hz
  have hn₁ : ‖fderiv ℝ ψ z‖ ≤ P := by
    have h := norm_le_norm_sub_add (fderiv ℝ ψ z) (fderiv ℝ (profile δ) z)
    linarith [hd₁ δ hδ0 z hz, le_max_left P₁ P₂]
  have hn₂ : ‖iteratedFDeriv ℝ 2 ψ z‖ ≤ P := by
    have h := norm_le_norm_sub_add (iteratedFDeriv ℝ 2 ψ z) (iteratedFDeriv ℝ 2 (profile δ) z)
    linarith [hd₂ δ hδ0 z hz, le_max_right P₁ P₂]
  have hψ₂ : ContDiffAt ℝ (2 : ℕ) ψ z :=
    (hψ.contDiffAt (hΩ.mem_nhds hz)).of_le (by exact_mod_cast (show 2 ≤ 48 by norm_num))
  have hcψ : OutwardFoliationCone (fderiv ℝ ψ z) z.2 (s₀ / 2) (e / 2) := by
    have h := (hcone δ hδ0 z hz).of_norm_sub_le (hdiff.trans hεd) hzR
    exact ⟨by linarith [h.1], fun w hw ↦ by linarith [h.2 w hw]⟩
  let x : UnitJet := timeLineUnitJet δ ψ z
  have hx₁ (i : Fin 4) : x.2.1 i = fderiv ℝ ψ z (spacetimeBasisDirection i) :=
    trialDegreeJet_zero_fst_eq_fderiv δ ψ z i
  have hxK : x ∈ outwardFoliationJets R P (m₁ / 2) (m₂ / 2) :=
    ⟨⟨mem_closedBall_zero_iff.mpr hzR,
      mem_closedBall_zero_iff.mpr ((norm_trialDegreeJet_fst_le δ ψ z).trans hn₁),
      mem_closedBall_zero_iff.mpr ((norm_trialDegreeJet_snd_le δ hψ₂).trans hn₂)⟩, hnd z hz⟩
  have hs : 0 < 1 + x.2.1 0 := by
    rw [hx₁, spacetimeBasisDirection_zero]
    linarith [hcψ.1]
  have hmx : unitAcousticMassSq (x.1, x.2.1) = outwardFoliationMass x.1 x.2.1 := rfl
  have hm : 0 < unitAcousticMassSq (x.1, x.2.1) := by
    rw [hmx, outwardFoliationMass_eq]
    refine div_pos ?_ (pow_pos hs 2)
    simp only [hx₁, outwardFoliation_sum_apply]
    exact (hcψ.radicand_pos (half_pos he)).2
  have hs' : m₁ / 2 ≤ 1 + x.2.1 0 := by
    have h : m₁ / 2 ≤ |1 + x.2.1 0| := (hnd z hz).1
    rwa [abs_of_pos hs] at h
  have hm' : m₂ / 2 ≤ unitAcousticMassSq (x.1, x.2.1) := by
    have h : m₂ / 2 ≤ |unitAcousticMassSq (x.1, x.2.1)| := (hnd z hz).2
    rwa [abs_of_pos hm] at h
  -- the coefficients at the jet
  have hshift : unitAcousticJetMap α δ = fun y ↦ unitAcousticJetMap α 0 y + (1 + 2 * α) * δ := by
    funext y
    simp only [unitAcousticJetMap, mul_zero, add_zero]
  have hcx (i j : Fin 4) : graphTrialTimeLineCoefficient α δ γ ψ (some (.inr (i, j))) z =
      fderiv ℝ (unitAcousticJetMap α 0) x (outwardFoliationJetDirection i j) := by
    rw [graphTrialTimeLineCoefficient_eq_unit α δ γ ψ _ z hs.ne' hm.ne', hshift, fderiv_add_const]
    rfl
  have hSx (i j : Fin 4) : outwardFoliationSymmetrized (graphTrialTimeLineCoefficient α δ γ ψ)
      i j z = outwardFoliationJetForm α x i j := by
    rw [outwardFoliationSymmetrized, hcx, hcx, outwardFoliationJetForm]
  have hν (i : Fin 4) : outwardFoliationCovector i z = outwardFoliationPointCovector x.1 i := rfl
  have haz : a ≤ outwardFoliationRadius z := by
    have h := pow_le_pow_left₀ ht₀.le hzt 2
    rwa [Real.sq_sqrt ha0.le] at h
  have hN := (outwardFoliation_symbol_eq α δ γ ψ z).trans_le (hsym z hz haz)
  refine ⟨hN.trans (neg_le_neg (min_le_left _ _)), fun p ↦ ?_⟩
  simp only [hSx, hν] at hN ⊢
  exact (mul_le_mul_of_nonneg_right (min_le_right _ _)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans (hE x hxK hs' hm' hN p)

/-- Section 6.5, Theorem 3(ii): the forward solve on the foliation by spheres for the undamped base
profile. -/
theorem timeLineOutwardForwardSolve_baseZero {p : ℕ} {rate : ℝ × ℝ} {L₁ L₂ R ε α r₀ a μ₀ : ℝ}
    {base : ℝ → Slow → ℝ} (hR : 1 < R)
    (hlim : GraphJoinBaseFamilyC48Limit rate (conditionalBlowupRadius R) base)
    (hbase : ∃ δ₁ > (0 : ℝ), ∀ δ ∈ Ioc 0 δ₁, GraphJoinBaseInputs p rate L₁ L₂ δ R ε (base δ))
    (hr₀ : 0 ≤ r₀) (hr₀a : r₀ ^ 2 < a) (haR : a < conditionalBlowupRadius R ^ 2) (hμ₀ : 0 < μ₀) :
    TimeLineOutwardForwardSolve α r₀ a (conditionalBlowupRadius R) μ₀ outwardFoliationRadius
      (fun _ z ↦ base 0 (z.1 • rate, z.2)) := by
  obtain ⟨P₁, P₂, m₂, hm₂, hψ, hb⟩ := exists_baseZero_timeLine_profile_bounds hR hlim hbase
  have hε : 0 < ε := by
    obtain ⟨δ₁, hδ₁, hin⟩ := hbase
    exact (hin δ₁ ⟨hδ₁, le_rfl⟩).2.2.2.2.1
  have hcone (z : ST) (hz : z ∈ Ω[Metric.ball (0 : Space) (conditionalBlowupRadius R)]) :=
    outwardFoliationCone_baseZero hR hlim hbase hz
  have hcoef := timeLineOutwardContCoefficientBounds_baseZero (α := α) hR hlim hbase
  have hR' : 0 < conditionalBlowupRadius R :=
    zero_lt_one.trans (one_lt_conditionalBlowupRadius hR)
  generalize conditionalBlowupRadius R = R' at *
  generalize (fun z : ST ↦ base 0 (z.1 • rate, z.2)) = ψ at *
  have hψ₂ : ContDiffOn ℝ (2 : ℕ) ψ (Ω[Metric.ball (0 : Space) R']) :=
    (hψ.of_le (by exact_mod_cast (show 2 ≤ 48 by norm_num))).contDiffOn
  have hmass (z : ST) (hz : z ∈ Ω[Metric.ball (0 : Space) R']) :
      m₂ ≤ |unitAcousticMassSq (z.2, fun i ↦ fderiv ℝ ψ z (spacetimeBasisDirection i))| := by
    have h := (hb z hz).2.2.2
    refine le_trans ?_ (le_abs_self _)
    rw [unitAcousticMassSq_eq, graphWaveTrace_unitVelocity_sq]
    exact h
  exact timeLineOutwardForwardSolve_of_profile (profile := fun _ ↦ ψ) (δ₀ := 1) hr₀ hr₀a haR hR'
    hμ₀ one_pos (by norm_num : (0 : ℝ) < 1 / 4) hm₂ one_half_pos hε (fun _ _ ↦ hψ₂)
    (fun _ _ z hz ↦ (hb z hz).1) (fun _ _ z hz ↦ (hb z hz).2.1)
    (fun _ _ z hz ↦ (hb z hz).2.2.1) (fun _ _ z hz ↦ hmass z hz) (fun _ _ z hz ↦ hcone z hz) hcoef

/-- A conditional round-collar gluing lemma for the undamped base profile. There is `ρ < 1`
depending on the profile such that the right inverse on the time line follows if the interior solve
is given on a ball of radius `r₁ > ρ`. The actual interior solve does not reach the spacelike round
spheres, so the crossing of the light cone for Theorem 3(ii) uses
`graphCarrierTimeLineRightInverse_baseZero_of_tiltedExtension` instead. -/
theorem exists_graphCarrierTimeLineRightInverse_baseZero {p : ℕ} {rate : ℝ × ℝ}
    {L₁ L₂ R ε α : ℝ} {base : ℝ → Slow → ℝ} (hα : 0 < α) (hR : 1 < R)
    (hlim : GraphJoinBaseFamilyC48Limit rate (conditionalBlowupRadius R) base)
    (hbase : ∃ δ₁ > (0 : ℝ), ∀ δ ∈ Ioc 0 δ₁, GraphJoinBaseInputs p rate L₁ L₂ δ R ε (base δ)) :
    ∃ ρ ∈ Ioo (0 : ℝ) 1, ∀ r₁, ρ < r₁ → r₁ ≤ conditionalBlowupRadius R →
      TimeLineOutwardInteriorSolve α r₁ (conditionalBlowupRadius R)
        (fun _ z ↦ base 0 (z.1 • rate, z.2)) →
      GraphCarrierTimeLineRightInverse α (conditionalBlowupRadius R)
        (fun _ z ↦ base 0 (z.1 • rate, z.2)) := by
  obtain ⟨η, hη, μ₀, hμ₀, hspace⟩ :=
    exists_timeLineOutwardContSpacelike_baseZero hα hR hlim hbase
  have hc2 : √(1 - η) ^ 2 = 1 - η := Real.sq_sqrt (by linarith [hη.2])
  have hc0 : 0 < √(1 - η) := Real.sqrt_pos.mpr (by linarith [hη.2])
  have hc1 : √(1 - η) < 1 := by nlinarith [hη.1]
  refine ⟨√(1 - η), ⟨hc0, hc1⟩, fun r₁ hr₁ hr₁R hint ↦ ?_⟩
  obtain ⟨ρ₀, hρ₀, hρ₀r⟩ := exists_between hr₁
  obtain ⟨ρ₁, hρ₁, hρ₁r⟩ := exists_between hρ₀r
  have hρ₀0 : 0 < ρ₀ := hc0.trans hρ₀
  have hρ₁0 : 0 < ρ₁ := hρ₀0.trans hρ₁
  obtain ⟨a, ha, ha'⟩ := exists_between (pow_lt_pow_left₀ hρ₁ hρ₀0.le two_ne_zero)
  obtain ⟨b, hab, hb⟩ := exists_between ha'
  have hca : 1 - η ≤ a := by
    rw [← hc2]
    exact ((pow_lt_pow_left₀ hρ₀ hc0.le two_ne_zero).trans ha).le
  have haR : a < conditionalBlowupRadius R ^ 2 :=
    ha'.trans (pow_lt_pow_left₀ (hρ₁r.trans_le hr₁R) hρ₁0.le two_ne_zero)
  obtain ⟨Mτ, hMτ⟩ := exists_bound_iteratedFDeriv_outwardFoliationRadius (E := ℝ) 43
    (conditionalBlowupRadius R)
  refine graphCarrierTimeLineRightInverse_of_interior_and_forward le_rfl hρ₀0 hρ₁ hρ₁r hr₁R hab hμ₀
    contDiff_outwardFoliationRadius (fun j _ hj z hz ↦ hMτ j hj z (mem_ball_zero_iff.mp hz.2).le)
    (fun z hz ↦ outwardFoliationRadius_lt ha hz.le)
    (fun z hz _ ↦ lt_outwardFoliationRadius hρ₁0.le hb hz.le) hint
    (timeLineOutwardContCoefficientBounds_baseZero hR hlim hbase) (hspace a hca)
    (timeLineOutwardForwardSolve_baseZero hR hlim hbase le_rfl ?_ haR hμ₀)
  rw [zero_pow two_ne_zero]
  exact (pow_pos hρ₀0 2).trans ha

end NLW
