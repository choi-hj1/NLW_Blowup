module

public import NLW.Acoustic.OutwardFoliationTimeLine
import all NLW.Acoustic.OutwardFoliationSymbol
import all NLW.Acoustic.OutwardFoliationTimeLine
import all NLW.Acoustic.TimeLineClosePerturbed
import all NLW.Acoustic.TimeLineOutwardContCoefficient
import all NLW.Acoustic.TimeLineOutwardContForward
import all NLW.Acoustic.TimeLineTransference
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The energy form for bounded spacelike covectors

Section 6.2, (6.6), and Lemma 6.5. For the graphs near a nondegenerate profile, the energy form of
every covector of bounded length on which the principal part is uniformly negative is uniformly
positive. The version for the covector of the spheres is in `OutwardFoliationTimeLine`; for tilted
graphs the covector depends on the point and on the time angles.
-/

public section

noncomputable section

open Filter Function Set
open scoped ContDiff Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "UnitJet" => Space × (Fin 4 → ℝ) × (Fin 4 → Fin 4 → ℝ)
local notation "Ω[" B "]" => SProd.sprod (Set.univ : Set ℝ) B

/-- The energy form is homogeneous of degree two in the test covector. -/
private theorem tiltedLine_energy_scale {S : Fin 4 → Fin 4 → ℝ} {ν : Fin 4 → ℝ} {μ : ℝ}
    (h : ∀ q : Fin 4 → ℝ, ∑ i, q i ^ 2 = 1 → μ ≤ 2 * (∑ i, ∑ j, S i j * ν i * q j) ^ 2 -
      (∑ i, ∑ j, S i j * ν i * ν j) * ∑ i, ∑ j, S i j * q i * q j) (p : Fin 4 → ℝ) :
    μ * ∑ i, p i ^ 2 ≤ 2 * (∑ i, ∑ j, S i j * ν i * p j) ^ 2 -
      (∑ i, ∑ j, S i j * ν i * ν j) * ∑ i, ∑ j, S i j * p i * p j := by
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
    have hq : ∑ i, q i ^ 2 = 1 := by
      change ∑ i, (t⁻¹ * p i) ^ 2 = 1
      simp only [mul_pow]
      rw [← Finset.mul_sum, ← ht2, ← mul_pow, inv_mul_cancel₀ ht0.ne', one_pow]
    have h' := mul_le_mul_of_nonneg_left (h q hq) (sq_nonneg t)
    have eY : ∑ i, ∑ j, S i j * ν i * p j = t * ∑ i, ∑ j, S i j * ν i * q j := by
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hpq j]; ring
    have eZ : ∑ i, ∑ j, S i j * p i * p j = t ^ 2 * ∑ i, ∑ j, S i j * q i * q j := by
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        rw [hpq i, hpq j]; ring
    rw [← ht2, eY, eZ, mul_comm μ]
    refine h'.trans_eq ?_
    ring

/-- The jets with positive slope and mass bounded below form a compact set on
which the principal coefficients are continuous. -/
private theorem tiltedLine_jets_compact (α R P : ℝ) {m₁ m₂ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) :
    ∃ K : Set UnitJet, IsCompact K ∧
      (∀ x ∈ outwardFoliationJets R P m₁ m₂, m₁ ≤ 1 + x.2.1 0 →
        m₂ ≤ unitAcousticMassSq (x.1, x.2.1) → x ∈ K) ∧
      (∀ x ∈ K, 0 < 1 + x.2.1 0 ∧ 0 < outwardFoliationMass x.1 x.2.1) ∧
      ∀ i j, ContinuousOn (fun x ↦ outwardFoliationJetForm α x i j) K := by
  set K₀ := outwardFoliationJets R P m₁ m₂
  have hK₀ : IsCompact K₀ := isCompact_timeLineOutwardContJets R P m₁ m₂ hm₁
  have hne {x : UnitJet} (hx : x ∈ K₀) :
      1 + x.2.1 0 ≠ 0 ∧ unitAcousticMassSq (x.1, x.2.1) ≠ 0 := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have h' : m₁ ≤ |1 + x.2.1 0| := hx.2.1
      rw [h, abs_zero] at h'
      linarith
    · have h' : m₂ ≤ |unitAcousticMassSq (x.1, x.2.1)| := hx.2.2
      rw [h, abs_zero] at h'
      linarith
  have hS (i j : Fin 4) : ContinuousOn (fun x ↦ outwardFoliationJetForm α x i j) K₀ := by
    intro x hx
    have h (w : UnitJet) := continuousAt_fderiv_unitAcousticJetMap_apply α 0 (ypK := x)
      (hne hx).1 (hne hx).2 w
    exact (continuousAt_const.mul ((h _).add (h _))).continuousWithinAt
  have hslope : Continuous fun x : UnitJet ↦ 1 + x.2.1 0 :=
    continuous_const.add ((continuous_apply 0).comp (continuous_fst.comp continuous_snd))
  have hmass : ContinuousOn (fun x : UnitJet ↦ unitAcousticMassSq (x.1, x.2.1)) K₀ := fun x hx ↦
    ((continuousAt_unitAcousticMassSq (yp := (x.1, x.2.1)) (hne hx).1).comp
      (f := fun y : UnitJet ↦ (y.1, y.2.1))
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousAt).continuousWithinAt
  set K₁ := K₀ ∩ (fun x : UnitJet ↦ 1 + x.2.1 0) ⁻¹' Ici m₁
  set K₂ := K₁ ∩ (fun x : UnitJet ↦ unitAcousticMassSq (x.1, x.2.1)) ⁻¹' Ici m₂
  have hK₁ : IsCompact K₁ := outwardFoliation_isCompact_inter hK₀ hslope.continuousOn isClosed_Ici
  have hK₂ : IsCompact K₂ := outwardFoliation_isCompact_inter hK₁
    (hmass.mono inter_subset_left) isClosed_Ici
  exact ⟨K₂, hK₂, fun x hx h₁ h₂ ↦ ⟨⟨hx, h₁⟩, h₂⟩,
    fun x hx ↦ ⟨hm₁.trans_le hx.1.2, hm₂.trans_le hx.2⟩, fun i j ↦ (hS i j).mono fun x hx ↦ hx.1.1⟩

/-- Section 6.2, (6.6): the energy form is uniformly positive on a compact set of nondegenerate jets
and covectors of bounded length on which the principal part is at most `-μ₀`. -/
private theorem exists_tiltedLine_energy_constant (α R P L : ℝ) {m₁ m₂ μ₀ : ℝ}
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hμ₀ : 0 < μ₀) :
    ∃ μ > (0 : ℝ), ∀ x ∈ outwardFoliationJets R P m₁ m₂, m₁ ≤ 1 + x.2.1 0 →
      m₂ ≤ unitAcousticMassSq (x.1, x.2.1) → ∀ ν : Fin 4 → ℝ, ‖ν‖ ≤ L →
      ∑ i, ∑ j, outwardFoliationJetForm α x i j * ν i * ν j ≤ -μ₀ →
      ∀ p : Fin 4 → ℝ, μ * ∑ i, p i ^ 2 ≤
        2 * (∑ i, ∑ j, outwardFoliationJetForm α x i j * ν i * p j) ^ 2 -
        (∑ i, ∑ j, outwardFoliationJetForm α x i j * ν i * ν j) *
          ∑ i, ∑ j, outwardFoliationJetForm α x i j * p i * p j := by
  obtain ⟨K, hK, hKmem, hKpos, hS⟩ := tiltedLine_jets_compact α R P hm₁ hm₂
  let Bν : Set (Fin 4 → ℝ) := Metric.closedBall 0 L
  have hBν : IsCompact Bν := isCompact_closedBall _ _
  have hS' (i j : Fin 4) : ContinuousOn (fun y : UnitJet × (Fin 4 → ℝ) ↦
      outwardFoliationJetForm α y.1 i j) (K ×ˢ Bν) :=
    (hS i j).comp continuousOn_fst fun y hy ↦ hy.1
  have hN : ContinuousOn (fun y : UnitJet × (Fin 4 → ℝ) ↦
      ∑ i, ∑ j, outwardFoliationJetForm α y.1 i j * y.2 i * y.2 j) (K ×ˢ Bν) :=
    continuousOn_finsetSum _ fun i _ ↦ continuousOn_finsetSum _ fun j _ ↦
      ((hS' i j).mul ((continuous_apply i).comp continuous_snd).continuousOn).mul
        ((continuous_apply j).comp continuous_snd).continuousOn
  set K₃ := (K ×ˢ Bν) ∩ (fun y : UnitJet × (Fin 4 → ℝ) ↦
      ∑ i, ∑ j, outwardFoliationJetForm α y.1 i j * y.2 i * y.2 j) ⁻¹' Iic (-μ₀)
  have hK₃ : IsCompact K₃ := outwardFoliation_isCompact_inter (hK.prod hBν) hN isClosed_Iic
  let Sp : Set (Fin 4 → ℝ) := {p | ∑ i, p i ^ 2 = 1}
  have hSp : IsCompact Sp := by
    refine (isCompact_closedBall (0 : Fin 4 → ℝ) 1).of_isClosed_subset
      (isClosed_eq (by fun_prop) continuous_const) fun p hp ↦ ?_
    refine mem_closedBall_zero_iff.mpr ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_)
    have h : p i ^ 2 ≤ 1 := (Finset.single_le_sum (f := fun i ↦ p i ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)).trans_eq hp
    exact abs_le_one_iff_mul_self_le_one.mpr (by rwa [← sq])
  let E : (UnitJet × (Fin 4 → ℝ)) × (Fin 4 → ℝ) → ℝ := fun yp ↦
    2 * (∑ i, ∑ j, outwardFoliationJetForm α yp.1.1 i j * yp.1.2 i * yp.2 j) ^ 2 -
      (∑ i, ∑ j, outwardFoliationJetForm α yp.1.1 i j * yp.1.2 i * yp.1.2 j) *
          ∑ i, ∑ j, outwardFoliationJetForm α yp.1.1 i j * yp.2 i * yp.2 j
  have hsum (f g : Fin 4 → (UnitJet × (Fin 4 → ℝ)) × (Fin 4 → ℝ) → ℝ) (hf : ∀ i, Continuous (f i))
      (hg : ∀ i, Continuous (g i)) : ContinuousOn (fun yp : (UnitJet × (Fin 4 → ℝ)) × (Fin 4 → ℝ) ↦
        ∑ i, ∑ j, outwardFoliationJetForm α yp.1.1 i j * f i yp * g j yp) (K₃ ×ˢ Sp) :=
    continuousOn_finsetSum _ fun i _ ↦ continuousOn_finsetSum _ fun j _ ↦
      (((hS' i j).comp continuousOn_fst (show MapsTo Prod.fst (K₃ ×ˢ Sp) (K ×ˢ Bν) from
        fun yp hyp ↦ hyp.1.1)).mul (hf i).continuousOn).mul
        (hg j).continuousOn
  have hc₁ (i : Fin 4) : Continuous fun yp : (UnitJet × (Fin 4 → ℝ)) × (Fin 4 → ℝ) ↦ yp.1.2 i :=
    (continuous_apply i).comp (continuous_snd.comp continuous_fst)
  have hc₂ (i : Fin 4) : Continuous fun yp : (UnitJet × (Fin 4 → ℝ)) × (Fin 4 → ℝ) ↦ yp.2 i :=
    (continuous_apply i).comp continuous_snd
  have hE : ContinuousOn E (K₃ ×ˢ Sp) :=
    (continuousOn_const.mul ((hsum _ _ hc₁ hc₂).pow 2)).sub
      ((hsum _ _ hc₁ hc₁).mul (hsum _ _ hc₂ hc₂))
  have hEpos : ∀ yp ∈ K₃ ×ˢ Sp, 0 < E yp := by
    rintro ⟨⟨x, ν⟩, p⟩ ⟨hy, hp⟩
    obtain ⟨hs, hm⟩ := hKpos x hy.1.1
    refine outwardFoliation_energy_pos (α := α) (δ := 0) (y := x.1) (p := x.2.1) (K := x.2.2) hs hm
      (fun i j ↦ by simp only [outwardFoliationJetForm]; ring)
      (outwardFoliationJetForm_quadratic α x) (lt_of_le_of_lt hy.2 (neg_lt_zero.mpr hμ₀)) ?_
    rintro rfl
    have hp' : ∑ i : Fin 4, (0 : Fin 4 → ℝ) i ^ 2 = 1 := hp
    simp at hp'
  obtain ⟨μ, hμ, hmin⟩ : ∃ μ > (0 : ℝ), ∀ yp ∈ K₃ ×ˢ Sp, μ ≤ E yp := by
    rcases (K₃ ×ˢ Sp).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun yp hyp ↦ absurd (h ▸ hyp) (notMem_empty _)⟩
    · obtain ⟨yp, hyp, h₁⟩ := (hK₃.prod hSp).exists_isMinOn h hE
      exact ⟨E yp, hEpos yp hyp, fun zp hzp ↦ h₁ hzp⟩
  refine ⟨μ, hμ, fun x hx h₁ h₂ ν hν h₃ ↦ tiltedLine_energy_scale fun q hq ↦ ?_⟩
  exact hmin ((x, ν), q) ⟨⟨⟨hKmem x hx h₁ h₂, mem_closedBall_zero_iff.mpr hν⟩, h₃⟩, hq⟩

/-- Lemma 6.5, and Section 6.2, (6.6): for graphs near a nondegenerate profile satisfying the graph
condition, the energy form of every covector `ν` with `‖ν‖ ≤ L` on which the principal part of the
operator is at most `-μ₀` is at least a constant `μ > 0` times the square length. The constant does
not depend on the graph, on the point, or on the covector. -/
theorem exists_tiltedLine_energy_of_profile {α R μ₀ P₁ P₂ m₁ m₂ s₀ e δ₀ : ℝ}
    {profile : ℝ → ST → ℝ} (hR : 0 < R) (hμ₀ : 0 < μ₀) (hm₁ : 0 < m₁)
    (hm₂ : 0 < m₂) (hs₀ : 0 < s₀) (he : 0 < e)
    (hreg : ∀ δ ∈ Icc 0 δ₀, ContDiffOn ℝ (2 : ℕ) (profile δ) (Ω[Metric.ball (0 : Space) R]))
    (hd₁ : ∀ δ ∈ Icc 0 δ₀, ∀ z ∈ Ω[Metric.ball (0 : Space) R], ‖fderiv ℝ (profile δ) z‖ ≤ P₁)
    (hd₂ : ∀ δ ∈ Icc 0 δ₀, ∀ z ∈ Ω[Metric.ball (0 : Space) R],
      ‖iteratedFDeriv ℝ 2 (profile δ) z‖ ≤ P₂)
    (hslope : ∀ δ ∈ Icc 0 δ₀, ∀ z ∈ Ω[Metric.ball (0 : Space) R],
      m₁ ≤ |1 + fderiv ℝ (profile δ) z (spacetimeBasisDirection 0)|)
    (hmass : ∀ δ ∈ Icc 0 δ₀, ∀ z ∈ Ω[Metric.ball (0 : Space) R],
      m₂ ≤ |unitAcousticMassSq (z.2, fun i ↦ fderiv ℝ (profile δ) z (spacetimeBasisDirection i))|)
    (hcone : ∀ δ ∈ Icc 0 δ₀, ∀ z ∈ Ω[Metric.ball (0 : Space) R],
      OutwardFoliationCone (fderiv ℝ (profile δ) z) z.2 s₀ e) (L : ℝ) :
    ∃ ε > (0 : ℝ), ∃ μ > (0 : ℝ), ∀ δ ∈ Icc 0 δ₀, ∀ γ : ℝ, |γ| ≤ 1 → ∀ ψ : ST → ℝ,
      ContDiffOn ℝ (48 : ℕ) ψ (Ω[Metric.ball (0 : Space) R]) →
      (∀ j ≤ (48 : ℕ), ∀ z ∈ Ω[Metric.ball (0 : Space) R],
        ‖iteratedFDerivWithin ℝ j (ψ - profile δ) (Ω[Metric.ball (0 : Space) R]) z‖ ≤ ε) →
      ∀ z ∈ Ω[Metric.ball (0 : Space) R], ∀ ν : Fin 4 → ℝ, ‖ν‖ ≤ L →
        ∑ i, ∑ j, outwardFoliationSymmetrized (graphTrialTimeLineCoefficient α δ γ ψ) i j z *
          ν i * ν j ≤ -μ₀ →
        ∀ p : Fin 4 → ℝ, μ * ∑ i, p i ^ 2 ≤
          2 * (∑ i, ∑ j, outwardFoliationSymmetrized (graphTrialTimeLineCoefficient α δ γ ψ) i j z *
            ν i * p j) ^ 2 -
          (∑ i, ∑ j, outwardFoliationSymmetrized (graphTrialTimeLineCoefficient α δ γ ψ) i j z *
            ν i * ν j) *
            ∑ i, ∑ j, outwardFoliationSymmetrized (graphTrialTimeLineCoefficient α δ γ ψ) i j z *
              p i * p j := by
  have hΩ : IsOpen (Ω[Metric.ball (0 : Space) R]) := isOpen_univ.prod Metric.isOpen_ball
  obtain ⟨ε₀, hε₀, hper⟩ := exists_eps_perturbed_timeLine_coefficient_bounds (α := α) (γmax := 1)
    hm₁ hm₂ hreg hd₁ hd₂ hslope hmass
  set d : ℝ := min (s₀ / 2) (e / (2 * (1 + R))) with hd
  have hd0 : 0 < d := lt_min (by positivity) (by positivity)
  have hds : d ≤ s₀ / 2 := min_le_left _ _
  have hde : d * (1 + R) ≤ e / 2 := by
    calc d * (1 + R) ≤ e / (2 * (1 + R)) * (1 + R) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = e / 2 := by field_simp
  set P : ℝ := max P₁ P₂ + 1 with hP
  obtain ⟨μ, hμ, hE⟩ := exists_tiltedLine_energy_constant α R P L (half_pos hm₁)
    (half_pos hm₂) hμ₀
  set ε : ℝ := min (ε₀ / 2) (min d 1) with hε
  have hε0 : 0 < ε := lt_min (by positivity) (lt_min hd0 one_pos)
  have hεε₀ : ε ∈ Ioo 0 ε₀ := ⟨hε0, (min_le_left _ _).trans_lt (by linarith)⟩
  have hεd : ε ≤ d := (min_le_right _ _).trans (min_le_left _ _)
  have hε1 : ε ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ε, hε0, μ, hμ, ?_⟩
  intro δ hδ0 γ hγ ψ hψ hclose z hz ν hν hN p
  have hnd := (hper ε hεε₀ δ hδ0 γ hγ ψ hψ hclose).2.2.2.2.2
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
  simp only [hSx] at hN ⊢
  exact hE x hxK hs' hm' ν hν hN p

end NLW
