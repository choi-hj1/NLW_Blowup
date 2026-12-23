module

public import NLW.Acoustic.OuterSlowModel
public import NLW.Acoustic.OuterDampingBudget
import NLW.Acoustic.OuterPhaseRotation
import NLW.Acoustic.OuterSlowGlue
import NLW.Acoustic.OuterPhysicalPhaseBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The signs and sizes of the slow solution along the graphs

Theorem 2, the first derivatives in the slow region in the form `DampingBudget`: the radial
derivative is close to one, the gradient on the sphere is at most `ε`, and the derivative along the
clock vanishes. A gap `ς ≤ 1 / 8` is available, so in particular twice any gap at most `1 / 16`.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Phys" => AcousticPhysicalSectionPoint
local notation "Profile" => ℝ × ℝ × Space

/-- The budget of a function `F` which near the point `(κ, θ, y)` is the slow potential of Lemma 4.7
on `[ε² R₁, 3 / 2 + ε²]`, in terms of a constant `C₀` of the bounds of the lemma, `R₁ ≥ 1` and `c₀`,
for small `ε`. The point has `y` in the open set `D`, a slow time inside the interval and a velocity
within `1 / 8` of one. The bounds are used for one derivative on the sphere (`1 ≤ m`), and the
velocity has at least one derivative (`1 ≤ k`). The numbers satisfy `cb ≤ 3 / 4`, `Cb ≥ 3`, `ς ≤ 1 /
8` and `ε + ς ≤ A`, and the radius of the null sphere is `ε J`. -/
theorem eventually_outerSlow_budget {C₀ R₁ : ℝ} (c₀ : ℝ) (hC₀ : 0 ≤ C₀) (hR₁ : 1 ≤ R₁) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {Γ ℓ J α L cb Cb A ς : ℝ} {Ω θ : Angles} {k m : ℕ} {D : Set UnitSphere}
      {Ri Gi : Space → ℝ} {V P : ℝ × Space → ℝ} {F : Phys → ℝ} {κ : ℝ} {y : UnitSphere},
      nullSphereRadius (α * L) = ε * J → 0 < J →
      OuterSlowSolution ε c₀ ℓ (ε * J) (ε ^ 2 * R₁) (3 / 2 + ε ^ 2) k D Ri Gi V P →
      OuterSlowBounds ε Γ c₀ C₀ R₁ (ε * J) (ε ^ 2 * R₁) (3 / 2 + ε ^ 2) m D V P →
      1 ≤ k → 1 ≤ m → IsOpen D → y ∈ D →
      roundSlowPacketTime ε c₀ κ ∈ Ioo (ε ^ 2 * R₁) (3 / 2 + ε ^ 2) →
      |V (roundSlowPacketTime ε c₀ κ, (y : Space)) - 1| ≤ 1 / 8 →
      (∀ᶠ z : Phys in 𝓝 (κ, (θ, (y : Space))), F z = P (roundSlowPacketTime ε c₀ z.1, z.2.2)) →
      cb ≤ 3 / 4 → 3 ≤ Cb → ς ≤ 1 / 8 → ε + ς ≤ A →
      DampingBudget ε α L cb Cb A ς Ω F θ κ y := by
  have hs₁ : ∀ᶠ ε : ℝ in 𝓝[>] 0, 3 * C₀ * ε ^ (63 / 64 : ℝ) < 1 := by
    have h : Tendsto (fun ε : ℝ ↦ 3 * C₀ * ε ^ (63 / 64 : ℝ)) (𝓝[>] 0)
        (𝓝 (3 * C₀ * (0 : ℝ) ^ (63 / 64 : ℝ))) :=
      (continuousAt_const.mul (Real.continuousAt_rpow_const 0 (63 / 64)
        (Or.inr (by norm_num)))).tendsto.mono_left nhdsWithin_le_nhds
    exact h.eventually_lt_const (by rw [Real.zero_rpow (by norm_num), mul_zero]; exact one_pos)
  have hs₂ : ∀ᶠ ε : ℝ in 𝓝[>] 0, |c₀| * ε < 1 / 4 := by
    have h : Tendsto (fun ε : ℝ ↦ |c₀| * ε) (𝓝[>] 0) (𝓝 (|c₀| * 0)) :=
      (continuous_const.mul continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    exact h.eventually_lt_const (by rw [mul_zero]; norm_num)
  filter_upwards [hs₁, hs₂, Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with ε e₁ e₂ hε
  intro Γ ℓ J α L cb Cb A ς Ω θ k m D Ri Gi V P F κ y hrad hJ h hb hk hm hD hy hκ hV hF hcb hCb hς hA
  have hε₀ := hε.1
  have hQ : 0 < ε * J := mul_pos hε₀ hJ
  set s := roundSlowPacketTime ε c₀ κ with hs
  set p : Profile := (0, κ, (y : Space)) with hp
  let G : Profile → ℝ := fun q ↦ F (dampingOrbit ε Ω θ q)
  -- The profile is the graph of the slow potential.
  have hGF : G =ᶠ[𝓝 p] outerSlowGraph ε c₀ P := by
    have hs₀ : ContDiff ℝ ∞ (dampingOrbit ε Ω θ) := contDiff_dampingOrbit ε Ω θ
    have hc := hs₀.continuous.tendsto p
    rw [hp, dampingOrbit_zero] at hc
    exact (hc.eventually hF).mono fun q hq ↦ hq
  have hslab : Icc (ε ^ 2 * R₁) (3 / 2 + ε ^ 2) ×ˢ outerSlowCone D ∈ 𝓝 (s, (y : Space)) :=
    mem_of_superset ((isOpen_Ioo.prod (isOpen_outerSlowCone hD)).mem_nhds
      ⟨hκ, coe_mem_outerSlowCone hy⟩) (prod_mono Ioo_subset_Icc_self le_rfl)
  have hσ : ContDiff ℝ ∞ (fun q : Profile ↦ (roundSlowPacketTime ε c₀ q.2.1, q.2.2)) :=
    (contDiff_const.sub contDiff_snd.fst).prodMk contDiff_snd.snd
  have hP : DifferentiableAt ℝ P (s, (y : Space)) :=
    (h.potential_smooth.contDiffAt hslab).differentiableAt (by simp)
  have hgraph : DifferentiableAt ℝ (outerSlowGraph ε c₀ P) p :=
    hP.comp p (hσ.differentiable (by simp) p)
  have hd : DifferentiableAt ℝ G p := hgraph.congr_of_eventuallyEq hGF
  have hfd : fderiv ℝ G p = fderiv ℝ (outerSlowGraph ε c₀ P) p := hGF.fderiv_eq
  have hradial : phaseGraphRadial G p = V (s, (y : Space)) := by
    rw [phaseGraphRadial, hfd]
    exact (h.modelGraphRhs_eq_zero hk hD hκ hy 0).1
  have htime : fderiv ℝ G p (1, 0, 0) = 0 := by
    rw [hfd]
    have hl : HasDerivAt (fun x : ℝ ↦ ((x, κ, (y : Space)) : Profile)) (1, 0, 0) 0 :=
      (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) _)
    have h₁ : HasDerivAt (fun x : ℝ ↦ outerSlowGraph ε c₀ P (x, κ, (y : Space)))
        (fderiv ℝ (outerSlowGraph ε c₀ P) p (1, 0, 0)) 0 :=
      HasFDerivAt.comp_hasDerivAt (0 : ℝ) (l := outerSlowGraph ε c₀ P) hgraph.hasFDerivAt hl
    exact h₁.unique (hasDerivAt_const (0 : ℝ) (P (s, (y : Space))))
  -- The gradient on the sphere.
  have hB : 3 * (C₀ * ε ^ 2 * (ε ^ (-1 / 128 : ℝ)) ^ 2) ≤ ε := by
    have h₁ : ε ^ 2 * (ε ^ (-1 / 128 : ℝ)) ^ 2 = ε ^ (63 / 64 : ℝ) * ε := by
      have h₂ : (ε ^ (-1 / 128 : ℝ)) ^ 2 = ε ^ (-1 / 64 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hε₀.le]
        norm_num
      have h₃ : ε ^ (63 / 64 : ℝ) = ε * ε ^ (-1 / 64 : ℝ) := by
        rw [← Real.rpow_one_add' hε₀.le (by norm_num)]
        norm_num
      rw [h₂, h₃]
      ring
    calc _ = 3 * C₀ * (ε ^ 2 * (ε ^ (-1 / 128 : ℝ)) ^ 2) := by ring
      _ = 3 * C₀ * ε ^ (63 / 64 : ℝ) * ε := by rw [h₁]; ring
      _ ≤ 1 * ε := mul_le_mul_of_nonneg_right e₁.le hε₀.le
      _ = ε := one_mul ε
  have hgrad : ‖phaseGraphAngularGradient (nullSphereRadius (α * L)) G 0 κ y‖ ≤ ε := by
    rw [hrad]
    refine norm_phaseGraphAngularGradient_le_of_tangent hε₀.le hd fun v hv ↦ ?_
    refine (abs_fderiv_outerPhase_tangent_le (J := ε * J)
      (B := C₀ * ε ^ 2 * (ε ^ (-1 / 128 : ℝ)) ^ 2) hd (fun i ↦ ?_) hv).trans
        (mul_le_mul_of_nonneg_right hB (norm_nonneg v))
    have hc : ContinuousAt (fun z : UnitSphere ↦ ((0, κ, (z : Space)) : Profile)) y := by fun_prop
    have hev : (fun z : UnitSphere ↦ G (0, κ, (z : Space))) =ᶠ[𝓝 y] fun z ↦ P (s, (z : Space)) :=
      (hc.eventually hGF).mono fun z hz ↦ hz
    rw [(scaledSphereWord_congr_nhds hev _ _).eq_of_nhds]
    exact hb.potential_word_le _ (by simp) (by simpa using hm) s (Ioo_subset_Icc_self hκ) y hy
  obtain ⟨v₁, v₂⟩ := abs_le.mp hV
  have hκ₁ : max 1 κ ≤ 5 / 4 := by
    refine max_le (by norm_num) ?_
    have h₁ : κ = 1 + ε ^ 2 * c₀ - s := by
      rw [hs, roundSlowPacketTime]
      ring
    have h₂ : ε ^ 2 * c₀ ≤ |c₀| * ε := by
      calc ε ^ 2 * c₀ ≤ ε ^ 2 * |c₀| := mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg ε)
        _ ≤ ε * |c₀| := mul_le_mul_of_nonneg_right (pow_le_of_le_one hε₀.le hε.2.le two_ne_zero)
            (abs_nonneg _)
        _ = _ := mul_comm _ _
    have h₃ : 0 ≤ s := (mul_nonneg (sq_nonneg ε) (zero_le_one.trans hR₁)).trans hκ.1.le
    linarith only [h₁, h₂, h₃, e₂]
  have hκ₀ : 1 ≤ max 1 κ := le_max_left _ _
  have hκp : 0 < max 1 κ := one_pos.trans_le hκ₀
  change cb / max 1 κ + ς ≤ phaseGraphRadial G p ∧ phaseGraphRadial G p + ς ≤ Cb / max 1 κ ∧
    ‖phaseGraphAngularGradient (nullSphereRadius (α * L)) G 0 κ y‖ + ς ≤ A ∧
      α * |fderiv ℝ G p (1, 0, 0)| + ς ≤ 1 / 2
  rw [hradial, htime, abs_zero, mul_zero, zero_add]
  refine ⟨?_, ?_, (add_le_add hgrad le_rfl).trans hA, by linarith only [hς]⟩
  · have h₁ : cb / max 1 κ ≤ 3 / 4 := by
      rw [div_le_iff₀ hκp]
      linarith only [hcb, hκ₀]
    linarith only [h₁, hς, v₁]
  · have h₁ : 5 / 4 ≤ Cb / max 1 κ := by
      rw [le_div_iff₀ hκp]
      linarith only [hCb, hκ₁]
    linarith only [h₁, hς, v₂]

end NLW
