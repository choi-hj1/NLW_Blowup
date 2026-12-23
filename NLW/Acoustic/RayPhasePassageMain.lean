module

public import NLW.Acoustic.RayPhasePassageNear

import NLW.Acoustic.OuterDampingCaps
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The phase bounds of the damped profiles

Theorem 2 and Corollary 6.4, the limit `δ → 0`. The bounds (2.7), (2.8), (2.9) and (2.11) of one
profile, with strict bounds of `R_κ` in (2.8), pass to every family of profiles which converges to
it at unit directions with two derivatives. The constants `C`, `c` and `C₁` become `2 C`, `c / 2`
and `C₁ + 1`, and `η` becomes any larger number. The damping is chosen after `ε`, so the smallness
of the damping may depend on all parameters of the undamped profile.
-/

public section

noncomputable section

open Filter Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Profile" => ℝ × ℝ × Space
local notation "Seed" => Angles × ℝ × Space

variable {ι : Type*} {J K ε Λ d C c η η' C₁ C₂ L₁ L₂ cap : ℝ} {rate : Angles}
  {center : ι → Metric.sphere (0 : Space) J} {G₀ Zs : Seed → ℝ}

/-- **The margin in (2.8).** Let `G₀` be `C²` at the points with `2 ≤ κ ≤ K` and unit direction and
have the period one in both time angles, and let `-(2 / κ²) < R_κ < -(1 / (2 κ²))` for `2 ≤ κ ≤ K`.
Then these inequalities hold with one margin `m > 0` at all angles, all `2 ≤ κ ≤ K` and all
directions. -/
theorem exists_rayPhasePassage_margin
    (hreg : ∀ θ : Angles, ∀ κ ∈ Icc (2 : ℝ) K, ∀ n : UnitSphere,
      ContDiffAt ℝ 2 G₀ (θ, κ, (n : Space)))
    (hp₁ : ∀ q : Seed, G₀ (q + ((1, 0), 0)) = G₀ q) (hp₂ : ∀ q : Seed, G₀ (q + ((0, 1), 0)) = G₀ q)
    (hfar : ∀ θ : Angles, ∀ κ ∈ Icc (2 : ℝ) K, ∀ n : UnitSphere,
      let R := phaseGraphRadial (rayGeomSlice rate θ G₀)
      let q : Profile := (0, κ, (n : Space))
      (-(2 / κ ^ 2) : ℝ) < fderiv ℝ R q (0, 1, 0) ∧ fderiv ℝ R q (0, 1, 0) < -(1 / (2 * κ ^ 2))) :
    ∃ m > (0 : ℝ), ∀ θ : Angles, ∀ κ ∈ Icc (2 : ℝ) K, ∀ n : UnitSphere,
      let R := phaseGraphRadial (rayGeomSlice rate θ G₀)
      let q : Profile := (0, κ, (n : Space))
      m ≤ fderiv ℝ R q (0, 1, 0) + 2 / κ ^ 2 ∧
        fderiv ℝ R q (0, 1, 0) + 1 / (2 * κ ^ 2) ≤ -m := by
  let f : Seed → ℝ := fun p ↦ 2 * fderiv ℝ (fderiv ℝ G₀) p (0, 1, 0) (0, 1, 0)
  have hf (θ : Angles) {κ : ℝ} (hκ : κ ∈ Icc (2 : ℝ) K) (n : UnitSphere) :
      fderiv ℝ (phaseGraphRadial (rayGeomSlice rate θ G₀)) (0, κ, (n : Space)) (0, 1, 0) =
        f (θ, κ, (n : Space)) := rayPhasePassage_radial_deriv (hreg θ κ hκ n)
  have hper {c : Seed} (hc : ∀ q : Seed, G₀ (q + c) = G₀ q) (q : Seed) : f (q + c) = f q := by
    have h₁ : (fun x ↦ fderiv ℝ G₀ (x + c)) = fderiv ℝ G₀ := by
      funext x
      rw [← fderiv_comp_add_right c]
      exact congrArg (fun F : Seed → ℝ ↦ fderiv ℝ F x) (funext hc)
    have h₂ : fderiv ℝ (fderiv ℝ G₀) (q + c) = fderiv ℝ (fderiv ℝ G₀) q := by
      rw [← fderiv_comp_add_right c, h₁]
    simp only [f, h₂]
  let T : Set Seed := (Icc 0 1 ×ˢ Icc 0 1) ×ˢ (Icc 2 K ×ˢ sphere (0 : Space) 1)
  have hT : IsCompact T :=
    (isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod (isCompact_sphere _ _))
  have hfc : ContinuousOn f T := by
    intro p hp
    have h₁ : ContDiffAt ℝ 2 G₀ p := hreg p.1 p.2.1 hp.2.1 ⟨p.2.2, hp.2.2⟩
    have h₂ : ContinuousAt (fderiv ℝ (fderiv ℝ G₀)) p :=
      ((h₁.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuousAt
    exact (continuousAt_const.mul
      ((h₂.clm_apply continuousAt_const).clm_apply continuousAt_const)).continuousWithinAt
  have hpos {p : Seed} (hp : p ∈ T) : p.2.1 ≠ 0 := (two_pos.trans_le hp.2.1.1).ne'
  have hκc : ContinuousOn (fun p : Seed ↦ p.2.1) T := continuous_snd.fst.continuousOn
  obtain ⟨m₁, hm₁, h₁⟩ := hT.exists_forall_le' (f := fun p ↦ f p + 2 / p.2.1 ^ 2) (a := 0)
    (hfc.add (continuousOn_const.div (hκc.pow 2) fun p hp ↦ pow_ne_zero 2 (hpos hp)))
    (fun p hp ↦ by
      have h := (hfar p.1 p.2.1 hp.2.1 ⟨p.2.2, hp.2.2⟩).1
      rw [hf p.1 hp.2.1 ⟨p.2.2, hp.2.2⟩] at h
      change 0 < f (p.1, p.2.1, p.2.2) + 2 / p.2.1 ^ 2
      linarith only [h])
  obtain ⟨m₂, hm₂, h₂⟩ := hT.exists_forall_le' (f := fun p ↦ -(f p + 1 / (2 * p.2.1 ^ 2))) (a := 0)
    ((hfc.add (continuousOn_const.div (continuousOn_const.mul (hκc.pow 2)) fun p hp ↦
      mul_ne_zero two_ne_zero (pow_ne_zero 2 (hpos hp)))).neg)
    (fun p hp ↦ by
      have h := (hfar p.1 p.2.1 hp.2.1 ⟨p.2.2, hp.2.2⟩).2
      rw [hf p.1 hp.2.1 ⟨p.2.2, hp.2.2⟩] at h
      change 0 < -(f (p.1, p.2.1, p.2.2) + 1 / (2 * p.2.1 ^ 2))
      linarith only [h])
  refine ⟨min m₁ m₂, lt_min hm₁ hm₂, fun θ κ hκ n ↦ ?_⟩
  obtain ⟨θ', hθ', he⟩ := exists_angle_representative (g := fun θ : Angles ↦ f (θ, κ, (n : Space)))
    (fun s r ↦ by
      have := hper hp₁ ((r, s), κ, (n : Space))
      simpa only [Prod.mk_add_mk, add_zero] using this)
    (fun r s ↦ by
      have := hper hp₂ ((r, s), κ, (n : Space))
      simpa only [Prod.mk_add_mk, add_zero] using this) θ
  have hin : ((θ', κ, (n : Space)) : Seed) ∈ T := ⟨hθ', hκ, n.property⟩
  have k₁ := (min_le_left m₁ m₂).trans (h₁ _ hin)
  have k₂ := (min_le_right m₁ m₂).trans (h₂ _ hin)
  have he' : f (θ, κ, (n : Space)) = f (θ', κ, (n : Space)) := he
  dsimp only at k₁ k₂ ⊢
  rw [hf θ hκ n, he']
  exact ⟨k₁, by linarith only [k₂]⟩

/-- **The passage of the phase bounds to a converging family.** Let the profile `G₀`, with the
period one in both time angles, satisfy `RayPhaseBounds` with constants `C ≥ 1` and `c > 0`, with
`Λ ≥ 1`, `ε > 0` and `K ≥ 2`, and let `-(2 / κ²) < R_κ < -(1 / (2 κ²))` for `2 ≤ κ ≤ K`. Let `G₀`
satisfy `RayPhasePrimitive` with a function `Zs`, the constants `C₂`, `C₁` and the number `η`. Let
the profiles `Gc δ`, `0 ≤ δ ≤ cap`, be `C²` at the points with `-1/4 ≤ κ ≤ K` and unit direction,
and let them converge to `G₀` as `δ → 0` in the sense of `RayPhaseNear`. Then for every `η' > η`
there is `δ₁ > 0` such that for `0 ≤ δ ≤ δ₁` the profile `Gc δ` satisfies `RayPhaseBounds` with the
constants `2 C` and `c / 2`, and `RayPhasePrimitive` with the same function `Zs`, the constants
`C₂`, `C₁ + 1` and the number `η'`. The number `δ₁` depends on all these data. -/
theorem exists_rayPhasePassage {Gc : ℝ → Seed → ℝ} (h : RayPhaseBounds J K ε Λ d C c rate center G₀)
    (hC : 1 ≤ C) (hΛ : 1 ≤ Λ) (hε : 0 < ε) (hc : 0 < c) (hK : 2 ≤ K)
    (hp₁ : ∀ q : Seed, G₀ (q + ((1, 0), 0)) = G₀ q) (hp₂ : ∀ q : Seed, G₀ (q + ((0, 1), 0)) = G₀ q)
    (hfar : ∀ θ : Angles, ∀ κ ∈ Icc (2 : ℝ) K, ∀ n : UnitSphere,
      let R := phaseGraphRadial (rayGeomSlice rate θ G₀)
      let q : Profile := (0, κ, (n : Space))
      (-(2 / κ ^ 2) : ℝ) < fderiv ℝ R q (0, 1, 0) ∧ fderiv ℝ R q (0, 1, 0) < -(1 / (2 * κ ^ 2)))
    (hZ : RayPhasePrimitive J K ε η C₂ C₁ L₁ L₂ rate G₀ Zs) (hη : η < η') (hcap : 0 < cap)
    (hreg : ∀ δ ∈ Icc 0 cap, ∀ θ : Angles, ∀ κ ∈ Icc (-(1 / 4 : ℝ)) K, ∀ n : UnitSphere,
      ContDiffAt ℝ 2 (Gc δ) (θ, κ, (n : Space)))
    (hlim : ∀ τ > (0 : ℝ), ∃ δ₀ > (0 : ℝ), ∀ δ ∈ Icc 0 (min δ₀ cap), RayPhaseNear K τ (Gc δ) G₀) :
    ∃ δ₁ > (0 : ℝ), δ₁ ≤ cap ∧ ∀ δ ∈ Icc 0 δ₁,
      RayPhaseBounds J K ε Λ d (2 * C) (c / 2) rate center (Gc δ) ∧
        RayPhasePrimitive J K ε η' C₂ (C₁ + 1) L₁ L₂ rate (Gc δ) Zs := by
  have h₂ {κ : ℝ} (hκ : κ ∈ Icc (2 : ℝ) K) : κ ∈ Icc (-(1 / 4 : ℝ)) K :=
    ⟨by linarith only [hκ.1], hκ.2⟩
  obtain ⟨m, hm, hmar⟩ := exists_rayPhasePassage_margin (rate := rate)
    (fun θ κ hκ n ↦ h.regular θ κ (h₂ hκ) n) hp₁ hp₂ hfar
  obtain ⟨ρ, ⟨hb, hz⟩, hρ⟩ := (((eventually_rayPhaseBounds_of_close h hC hΛ hε hc hK hm hmar).and
    (eventually_rayPhasePrimitive_of_close h hZ hC hΛ hε hK hη)).and self_mem_nhdsWithin).exists
  have hA := rayPhaseNearConstant_pos J rate
  obtain ⟨δ₀, hδ₀, hnear⟩ := hlim (ρ / rayPhaseNearConstant J rate) (div_pos hρ hA)
  refine ⟨min δ₀ cap, lt_min hδ₀ hcap, min_le_right _ _, fun δ hδ ↦ ?_⟩
  have hδ' : δ ∈ Icc 0 cap := ⟨hδ.1, hδ.2.trans (min_le_right _ _)⟩
  have hcl := (hnear δ hδ).close (J := J) (rate := rate) (hreg δ hδ') h.regular
  rw [mul_div_cancel₀ ρ hA.ne'] at hcl
  exact ⟨hb (Gc δ) (hreg δ hδ') hcl, hz (Gc δ) hcl⟩

/-- Let the profiles `G` and `G₀` be `C²` at the points with `-1/4 ≤ κ ≤ K` and unit direction, and
let them agree near every such point at unit directions. Then the bounds `RayPhaseBounds` of `G₀`
hold for `G` with the same constants. Here `K ≥ 2`. -/
theorem RayPhaseBounds.congr_unit {G : Seed → ℝ} (h : RayPhaseBounds J K ε Λ d C c rate center G₀)
    (hK : 2 ≤ K) (hreg : ∀ θ : Angles, ∀ κ ∈ Icc (-(1 / 4 : ℝ)) K, ∀ n : UnitSphere,
      ContDiffAt ℝ 2 G (θ, κ, (n : Space)))
    (hag : ∀ θ : Angles, ∀ κ ∈ Icc (-(1 / 4 : ℝ)) K, ∀ n : UnitSphere,
      ∀ᶠ q : Seed in 𝓝 (θ, κ, (n : Space)), ‖q.2.2‖ = 1 → G q = G₀ q) :
    RayPhaseBounds J K ε Λ d C c rate center G := by
  have hz : RayPhaseNear K 0 G G₀ := by
    intro θ κ hκ n
    refine ⟨G₀, G₀, h.regular θ κ hκ n, h.regular θ κ hκ n,
      (hag θ κ hκ n).mono fun q hq hn ↦ ⟨hq hn, rfl⟩, ?_, ?_⟩
    · exact (norm_eq_zero.mpr (sub_self (fderiv ℝ G₀ (θ, κ, (n : Space))))).le
    · refine ContinuousLinearMap.opNorm_le_bound _ le_rfl fun v ↦ ?_
      rw [zero_mul]
      exact (norm_eq_zero.mpr (sub_self (fderiv ℝ (fderiv ℝ G₀) (θ, κ, (n : Space)) v))).le
  have hcl := hz.close (J := J) (rate := rate) hreg h.regular
  rw [mul_zero] at hcl
  have h₂ {κ : ℝ} (hκ : κ ∈ Icc (-(1 / 4 : ℝ)) 2) : κ ∈ Icc (-(1 / 4 : ℝ)) K :=
    ⟨hκ.1, hκ.2.trans hK⟩
  have eqR {x y : ℝ} (hxy : |x - y| ≤ 0) : x = y := sub_eq_zero.mp (abs_nonpos_iff.mp hxy)
  have eqV {x y : Space} (hxy : ‖x - y‖ ≤ 0) : x = y := sub_eq_zero.mp (norm_le_zero_iff.mp hxy)
  refine ⟨hreg, fun θ κ hκ n ↦ ?_, fun θ κ hκ n y hy hO ↦ ?_, fun θ κ hκ n ↦ ?_, fun θ κ hκ n ↦ ?_⟩
  · obtain ⟨r₁, r₂, r₃, r₄⟩ := hcl.radial θ κ (h₂ hκ) n
    dsimp only
    rw [eqR r₁, eqR r₂, eqR r₃, eqV r₄]
    exact h.near θ κ hκ n
  · obtain ⟨-, r₂, -, -⟩ := hcl.radial θ κ (h₂ hκ) n
    rw [eqR r₂]
    exact h.near_sign θ κ hκ n y hy hO
  · obtain ⟨r₁, r₂, r₃, r₄⟩ := hcl.radial θ κ ⟨by linarith only [hκ.1], hκ.2⟩ n
    dsimp only
    rw [eqR r₁, eqR r₂, eqR r₃, eqV r₄]
    exact h.far θ κ hκ n
  · obtain ⟨r₁, -, r₃, -⟩ := hcl.radial θ κ hκ n
    obtain ⟨s₁, s₂, s₃, s₄, s₅⟩ := hcl.slow θ κ hκ n
    obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆⟩ := h.slow θ κ hκ n
    dsimp only at s₁ s₃ s₄ b₁ b₂ b₃ b₄ b₅ b₆ ⊢
    refine ⟨by rwa [eqR s₁], by rwa [eqV s₂], by rwa [eqR s₃], by rwa [eqV s₄], fun Y e hY he ↦ ?_,
      by rwa [eqR r₁, eqR r₃]⟩
    have := s₅ Y e hY he
    rw [zero_mul, zero_mul] at this
    rw [eqR this]
    exact b₅ Y e hY he

end NLW
