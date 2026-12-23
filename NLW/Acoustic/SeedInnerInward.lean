module

public import NLW.Acoustic.SeedTaperSlab
public import NLW.Acoustic.SeedTaperNear
public import NLW.Acoustic.SeedInnerJet
public import NLW.Acoustic.SeedInnerExtend
import all NLW.Acoustic.SeedTaperSlab
import all NLW.Acoustic.FinitePhysicalTensorSolution
import NLW.Angular.InwardHistoryStart
import all NLW.Angular.InwardGraphJetBudget
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The inward potential on the section

Section 3.4, (3.30) and Section 4.2. The inward potential of a history, multiplied by a cutoff in
the null height near the left end of its interval, is a smooth function on the section with angles
of period one. Over the sphere its words through order `n` in the letters of Section 6.2 are at most
a constant times `ε⁻ⁿ` for `|κ - 1| ≤ ε` and small `ε`, uniformly in the exponent, although the
radius of the sphere is exponentially large. -/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Phys" => AcousticPhysicalSectionPoint
local notation "MixedLetter" => AcousticMixedLetter

namespace SeedTaperHistory

variable {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d : ℝ} {r : ℕ} (H : SeedTaperHistory hN hΛ aStar d r)

/-- The cutoff in the null height near the left end of the inward interval: zero for
`κ ≤ start + (1 - start) / 4`, one for `κ ≥ (1 + start) / 2`. -/
@[expose] def seedInnerStep (u : H.Index) (κ : ℝ) : ℝ :=
  Real.smoothTransition (4 * ((κ - u.start) / (1 - u.start)) - 1)

/-- The inward potential on the section with angles of period one, with the cutoff in the null
height. The direction is not normalized. -/
@[expose] def seedInnerInward (u : H.Index) (z : Phys) : ℝ :=
  H.seedInnerStep u z.1 * H.slabPotential u (z.1, u.radius • z.2.2, (2 * Real.pi) • z.2.1)

private theorem start_lt (u : H.Index) : u.start < 1 := (H.start_mem u).2

private theorem step_eq_one {u : H.Index} {κ : ℝ} (hκ : (1 + u.start) / 2 ≤ κ) : H.seedInnerStep u κ = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  have h₁ : 0 < 1 - u.start := sub_pos.mpr (H.start_lt u)
  have h₂ : 1 / 2 ≤ (κ - u.start) / (1 - u.start) := by
    rw [le_div_iff₀ h₁]
    linarith only [hκ]
  linarith only [h₂]

private theorem contDiff_step (u : H.Index) : ContDiff ℝ ∞ (H.seedInnerStep u) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul ((contDiff_id.sub contDiff_const).div_const _)).sub
    contDiff_const)

private theorem contDiff_inward_aux (hℓ : 0 < seedTaperEll N Λ aStar) (u : H.Index) :
    ContDiff ℝ ∞ fun z : Phys ↦ H.seedInnerStep u z.1 * H.slabPotential u (z.1, z.2.2, (2 * Real.pi) • z.2.1) := by
  have h₁ : 0 < 1 - u.start := sub_pos.mpr (H.start_lt u)
  refine contDiff_iff_contDiffAt.mpr fun z ↦ ?_
  by_cases hz : z.1 ≤ u.start
  · have hc : ContinuousAt (fun x : Phys ↦ 4 * ((x.1 - u.start) / (1 - u.start)) - 1) z := by fun_prop
    have h₀ : 4 * ((z.1 - u.start) / (1 - u.start)) - 1 < 0 := by
      have : (z.1 - u.start) / (1 - u.start) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith only [hz]) h₁.le
      linarith only [this]
    exact contDiffAt_const.congr_of_eventuallyEq ((hc.eventually (gt_mem_nhds h₀)).mono fun x hx ↦
      (mul_eq_zero_of_left (Real.smoothTransition.zero_of_nonpos (le_of_lt hx)) _ :
        H.seedInnerStep u x.1 * _ = 0))
  · rw [not_le] at hz
    refine ((H.contDiff_step u).contDiffAt.comp z contDiffAt_fst).mul ?_
    have h₂ : ContDiffAt ℝ ∞ (H.slabPotential u) (z.1, z.2.2, (2 * Real.pi) • z.2.1) := by
      refine (H.slabPotential_contDiffOn hℓ u).contDiffAt ?_
      exact prod_mem_nhds (Ici_mem_nhds hz) univ_mem
    exact h₂.comp z (contDiffAt_fst.prodMk (contDiffAt_snd.snd.prodMk (contDiffAt_snd.fst.const_smul _)))

theorem contDiff_seedInnerInward (hℓ : 0 < seedTaperEll N Λ aStar) (u : H.Index) :
    ContDiff ℝ ∞ (H.seedInnerInward u) :=
  (H.contDiff_inward_aux hℓ u).comp (contDiff_fst.prodMk (contDiff_snd.fst.prodMk (contDiff_snd.snd.const_smul u.radius)))

theorem seedInnerInward_periodic (u : H.Index) : AcousticPhysicalPeriodic (H.seedInnerInward u) := by
  intro j z
  have h₁ : (z + acousticPhysicalAnglePeriod j).1 = z.1 := add_zero _
  have h₂ : (z + acousticPhysicalAnglePeriod j).2.2 = z.2.2 := add_zero _
  change H.seedInnerStep u (z + acousticPhysicalAnglePeriod j).1 * H.slabPotential u
    ((z + acousticPhysicalAnglePeriod j).1, u.radius • (z + acousticPhysicalAnglePeriod j).2.2,
      (2 * Real.pi) • (z + acousticPhysicalAnglePeriod j).2.1) = _
  rw [h₁, h₂]
  refine congrArg (fun t : ℝ ↦ H.seedInnerStep u z.1 * t) ?_
  have p₁ := (H.stage u r).physicalPotential_periodic_fst (H.packet u) (incidentLabels hN hΛ) r u.eps
    (radialCut u.eps) (H.radialPotential u) z.1 (u.radius • z.2.2) (2 * Real.pi * z.2.1.2) (2 * Real.pi * z.2.1.1)
  have p₂ := (H.stage u r).physicalPotential_periodic_snd (H.packet u) (incidentLabels hN hΛ) r u.eps
    (radialCut u.eps) (H.radialPotential u) z.1 (u.radius • z.2.2) (2 * Real.pi * z.2.1.1) (2 * Real.pi * z.2.1.2)
  refine Fin.cases ?_ (fun j ↦ ?_) j
  · refine Eq.trans (congrArg (fun α : Angles ↦ H.slabPotential u (z.1, u.radius • z.2.2, α)) (Prod.ext ?_ ?_)) p₁
    · change 2 * Real.pi * (z.2.1.1 + 1) = 2 * Real.pi * z.2.1.1 + 2 * Real.pi
      ring
    · change 2 * Real.pi * (z.2.1.2 + 0) = 2 * Real.pi * z.2.1.2
      rw [add_zero]
  · refine Eq.trans (congrArg (fun α : Angles ↦ H.slabPotential u (z.1, u.radius • z.2.2, α)) (Prod.ext ?_ ?_)) p₂
    · change 2 * Real.pi * (z.2.1.1 + 0) = 2 * Real.pi * z.2.1.1
      rw [add_zero]
    · change 2 * Real.pi * (z.2.1.2 + 1) = 2 * Real.pi * z.2.1.2 + 2 * Real.pi
      ring

/-- For `(1 + start) / 2 ≤ κ < K / 4` the function is the inward potential of the history. -/
theorem seedInnerInward_eq {u : H.Index} {z : Phys} (h₁ : (1 + u.start) / 2 ≤ z.1) (h₂ : z.1 < radialCut u.eps / 4) :
    H.seedInnerInward u z = H.inward u ((2 * Real.pi) • z.2.1, z.1, z.2.2) := by
  have hK : 0 < radialCut u.eps := radialCut_pos u.eps_pos
  have h₃ : inwardRadialCutoff (z.1 / radialCut u.eps) = 1 := by
    refine inwardRadialCutoff_eq_one ?_
    rw [div_le_iff₀ hK]
    linarith only [h₂]
  change H.seedInnerStep u z.1 * _ = _
  rw [H.step_eq_one h₁, one_mul]
  symm
  change _ = _ + _ * _
  rw [h₃, one_mul]
  rfl

/-- Over the sphere the function is the inward potential in the charts, for
`(1 + start) / 2 < κ < K / 4`. -/
theorem seedInnerInward_eq_potential {k : H.family.ChartIndex} {z : Phys}
    (hz : z ∈ H.family.atlas.seedInnerDom k (Ioo ((1 + k.1.start) / 2) (radialCut k.1.eps / 4))) (hz₁ : ‖z.2.2‖ = 1) :
    H.seedInnerInward k.1 z = H.potential k (H.family.atlas.seedInnerChart k z) := by
  rw [H.seedInnerInward_eq hz.1.1.le hz.1.2]
  have h₁ : H.family.atlas.point k (H.family.atlas.seedInnerChart k z).1.2 = sphereNormalize z.2.2 :=
    SeedTaperAtlas.point_seedInnerChart hz
  have h₂ : (sphereNormalize z.2.2 : Space) = z.2.2 := by
    rw [coe_sphereNormalize_of_ne_zero hz.2.1, hz₁, inv_one, one_smul]
  change _ = H.inward _ (((2 * Real.pi) • z.2.1 + _) - _, z.1,
    (H.family.atlas.point k (H.family.atlas.seedInnerChart k z).1.2 : Space))
  rw [h₁, h₂]
  refine congrArg (H.inward _) (Prod.ext ?_ rfl)
  exact (add_sub_cancel_right _ _).symm

/-- The heights within `ε` of one are in the range where the cutoffs of the inward potential are
one, for small `ε`. -/
theorem exists_seedInner_range : ∃ ε₁ > (0 : ℝ), ∀ u : H.Index, u.eps ≤ ε₁ →
    (1 + u.start) / 2 < 1 - u.eps ∧ 1 + u.eps < radialCut u.eps / 4 := by
  have h₁ : ∀ᶠ ε : ℝ in 𝓝[>] 0, 2 * ε < ε ^ (1 / 8 : ℝ) := by
    have h : Tendsto (fun ε : ℝ ↦ ε ^ (7 / 8 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
      have := (Real.continuousAt_rpow_const 0 (7 / 8 : ℝ) (Or.inr (by norm_num))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      rwa [Real.zero_rpow (by norm_num)] at this
    filter_upwards [h.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)), self_mem_nhdsWithin] with ε h₂ hε
    have hε₀ : 0 < ε := hε
    have h₃ : ε = ε ^ (1 / 8 : ℝ) * ε ^ (7 / 8 : ℝ) := by
      rw [← Real.rpow_add hε₀]
      norm_num
    have h₄ : 0 < ε ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hε₀ _
    calc 2 * ε = ε ^ (1 / 8 : ℝ) * (2 * ε ^ (7 / 8 : ℝ)) := by
          conv_lhs => rw [h₃]
          ring
      _ < ε ^ (1 / 8 : ℝ) * 1 := mul_lt_mul_of_pos_left (by linarith only [h₂]) h₄
      _ = _ := mul_one _
  have h₂ : ∀ᶠ ε : ℝ in 𝓝[>] 0, 8 < radialCut ε := tendsto_radialCut_atTop.eventually (eventually_gt_atTop 8)
  obtain ⟨ε₁, hε₁, h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (h₁.and h₂)
  refine ⟨ε₁ / 2, half_pos hε₁, fun u hu ↦ ?_⟩
  obtain ⟨h₃, h₄⟩ := h ⟨u.eps_pos, by linarith only [hu, show (0 : ℝ) < ε₁ from hε₁]⟩
  have h₅ : u.start = 1 - u.eps ^ (1 / 8 : ℝ) := rfl
  constructor
  · rw [h₅]
    linarith only [h₃]
  · have h₆ := (H.scales u).eps_le_one
    linarith only [h₄, h₆]

/-- Section 3.4, (3.30): the words of the inward potential on the section through order `n` are at
most `C ε⁻ⁿ` for `|κ - 1| ≤ ε` and small `ε`, over the sphere, uniformly in the exponent.
-/
theorem exists_seedInnerInward_word_le (hℓ : 0 < seedTaperEll N Λ aStar) (n : ℕ) : ∃ C ≥ (0 : ℝ), ∃ η > (0 : ℝ),
    ∀ (u : H.Index) (J : ℝ), u.eps ≤ η → u.eps * J = u.radius → ∀ w : List MixedLetter, w.length ≤ n →
      ∀ κ : ℝ, |κ - 1| ≤ u.eps → ∀ (θ : Angles) (y : UnitSphere),
        |dampingAmbientWord J (H.seedInnerInward u) w (κ, (θ, (y : Space)))| ≤ C * (u.eps ^ n)⁻¹ := by
  obtain ⟨C, hC, hword⟩ := H.exists_seedInnerNear_word_le hℓ n
  obtain ⟨η, hη, hrange⟩ := H.exists_seedInner_range
  refine ⟨C, hC, η, hη, fun u J hu hJ w hw κ hκ θ y ↦ ?_⟩
  have hra := hrange u hu
  have hκ₂ := abs_le.mp hκ
  have hy₁ := mem_sphere_zero_iff_norm.mp y.2
  have hr : κ ∈ Ioo ((1 + u.start) / 2) (radialCut u.eps / 4) :=
    ⟨by linarith only [hra.1, hκ₂.1], by linarith only [hra.2, hκ₂.2]⟩
  obtain ⟨k, hk, hz⟩ := SeedTaperAtlas.exists_mem_seedInnerDom (A := H.family.atlas) u hr θ
    (norm_ne_zero_iff.mp (hy₁.trans_ne one_ne_zero))
  have hk' : k.1 = u := hk
  subst hk'
  have hst : k.1.start < (1 + k.1.start) / 2 := by linarith only [H.start_lt k.1]
  let z : Phys := (κ, (θ, (y : Space)))
  have hs : ContDiff ℝ ∞ (H.seedInnerInward k.1) := H.contDiff_seedInnerInward hℓ k.1
  have hG : ∀ z ∈ H.family.atlas.seedInnerDom k (Ioo ((1 + k.1.start) / 2) (radialCut k.1.eps / 4)),
      ContDiffAt ℝ ∞ (H.potential k) (H.family.atlas.seedInnerChart k z) := fun z hz ↦
    H.potential_contDiffAt hℓ hz.2.2.2 (hst.trans hz.1.1)
  have h₁ : dampingAmbientWord J (H.seedInnerInward k.1) w z =
      H.family.atlas.seedInnerWord H.potential w k (H.family.atlas.seedInnerChart k z) :=
    SeedTaperAtlas.seedInner_word_of_sphere hs (H.seedInnerInward_periodic k.1) isOpen_Ioo hG
      (fun z hz hz₁ ↦ H.seedInnerInward_eq_potential hz hz₁) hJ w z hz hy₁
  have h₂ := hword k (H.family.atlas.seedInnerChart k z) hz.2.2.2 hκ w hw
  exact (congrArg abs h₁).trans_le h₂

end SeedTaperHistory

end NLW
