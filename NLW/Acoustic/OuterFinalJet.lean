module

public import NLW.Acoustic.OuterFinalClose
public import NLW.Acoustic.OuterExactSphere
public import NLW.Acoustic.OuterExactWords
public import NLW.Acoustic.OuterExactGerm
import all NLW.Acoustic.OuterDampingAmbient
import all NLW.Acoustic.OuterExactReadout
import all NLW.Acoustic.FiniteFlowCharts
import NLW.Acoustic.OuterFinalVelocity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The second jet of a graph close to its comparison function

Section 6.2. A function which is on the sphere near a point an exact phase with a small solution
array relative to a comparison function has first and second derivatives close to those of the
comparison function there. The powers of `ε` lost by the equation, by the height and by the passage
to fixed height are counted.
-/

public section

open Filter Metric Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "X" => OuterTorus × UnitSphere
local notation "Vec" => Fin 6 → ℝ
local notation "Letter" => ShiftedAcousticTangentialLetter
local notation "MixedLetter" => AcousticMixedLetter
local notation "Phys" => AcousticPhysicalSectionPoint

/-- The words with the rotations divided by `ε J` are powers of `ε⁻¹` times those with the rotations divided by `J`. -/
theorem exists_outerFinal_word_rescale {ε J : ℝ} {F : Phys → ℝ} {n : ℕ} (hF : ContDiff ℝ n F) :
    ∀ w : List MixedLetter, w.length ≤ n → ∃ k ≤ w.length, dampingAmbientWord (ε * J) F w =
      fun z ↦ (ε⁻¹) ^ k * dampingAmbientWord J F w z := by
  intro w
  induction w with
  | nil => exact fun _ ↦ ⟨0, le_rfl, funext fun z ↦ by rw [pow_zero, one_mul]; rfl⟩
  | cons j w ih =>
    intro hw
    rw [List.length_cons] at hw
    obtain ⟨k, hk, h⟩ := ih (by omega)
    have hd (z v : Phys) : fderiv ℝ (fun z ↦ (ε⁻¹) ^ k * dampingAmbientWord J F w z) z v =
        (ε⁻¹) ^ k * fderiv ℝ (dampingAmbientWord J F w) z v := by
      rw [fderiv_const_mul ((contDiff_dampingAmbientWord J hF w (n := 1) (by omega)).differentiable (by simp) z)]
      rfl
    rcases j with _ | j | i
    · exact ⟨k, hk.trans (by simp), funext fun z ↦ by simp only [dampingAmbientWord, h, hd]; rfl⟩
    · exact ⟨k, hk.trans (by simp), funext fun z ↦ by simp only [dampingAmbientWord, h, hd]; rfl⟩
    · refine ⟨k + 1, by simpa using hk, funext fun z ↦ ?_⟩
      have h₁ : dampingVelocity (ε * J) (some (.inr i)) z = ε⁻¹ • dampingVelocity J (some (.inr i)) z := by
        refine Prod.ext (by simp [dampingVelocity]) (Prod.ext (by simp [dampingVelocity, flowVelocity]) ?_)
        change (ε * J)⁻¹ • _ = ε⁻¹ • J⁻¹ • _
        rw [smul_smul, mul_inv]
      simp only [dampingAmbientWord, h, hd, h₁, map_smul, smul_eq_mul]
      ring

/-- In particular the words of length at most two become at most `ε ^ (-2)` times larger. -/
theorem outerFinal_word_rescale_le {ε J : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) {F : Phys → ℝ} (hF : ContDiff ℝ 2 F)
    {w : List MixedLetter} (hw : w.length ≤ 2) {z : Phys} {B : ℝ} (h : ‖dampingAmbientWord J F w z‖ ≤ B) :
    ‖dampingAmbientWord (ε * J) F w z‖ ≤ (ε ^ 2)⁻¹ * B := by
  obtain ⟨k, hk, h₁⟩ := exists_outerFinal_word_rescale hF w hw
  rw [h₁]
  change ‖(ε⁻¹) ^ k * dampingAmbientWord J F w z‖ ≤ _
  rw [norm_mul, Real.norm_of_nonneg (by positivity), inv_pow]
  refine mul_le_mul (inv_anti₀ (pow_pos hε 2) (pow_le_pow_of_le_one hε.le hε₁ (hk.trans hw))) h (norm_nonneg _) (by positivity)

variable {mode : FiniteGraphNormalization} {M p k : ℕ} {C : ℝ} {m₀ : ℝ → ℝ} {lam tau w σ ε α L J : ℝ} {Ω : Angles}
  {F ref U graph : Phys → ℝ} {a b a' b' c s₀ Ctr μ : ℝ} {n : ℕ} {pole : Fin n → UnitSphere} {ρ : Fin n → Space → UnitSphere}
  {G : List Letter → ℝ → C(X, Vec)} {V : ℝ → C(X, Vec)}

/-- A profile of the solution which is equal to a given function near a point, if the two agree at the unit directions near the point. -/
private theorem exists_patch (hU : OuterExactProfile mode ε F ref a' b' G U) {P : Phys}
    (hgU : ∀ᶠ q in 𝓝 P, ‖q.2.2‖ = 1 → graph q = U q) :
    ∃ U' : Phys → ℝ, OuterExactProfile mode ε F ref a' b' G U' ∧ U' =ᶠ[𝓝 P] graph := by
  classical
  let N : Set Phys := interior {q : Phys | ‖q.2.2‖ = 1 → graph q = U q}
  have hPN : P ∈ N := mem_interior_iff_mem_nhds.mpr hgU
  refine ⟨fun q ↦ if q ∈ N then graph q else U q, fun s hs θ y ↦ ?_, ?_⟩
  · refine Eq.trans ?_ (hU s hs θ y)
    beta_reduce
    by_cases h : (F (s, (θ, (y : Space))), (θ, (y : Space))) ∈ N
    · exact (ite_eq_left h).trans (interior_subset h (mem_sphere_zero_iff_norm.mp y.2))
    · exact ite_eq_right h
  · filter_upwards [isOpen_interior.mem_nhds hPN] with q hq
    exact ite_eq_left hq

/-- The size of the time derivative after division by the lower bound of the time matrix. -/
private theorem velocity_size {v : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (hv : 0 ≤ v) (hc : ε ^ p ≤ c) (hσ : σ ≤ ε ^ (4 * p + 40))
    (h : c * v ≤ 6 * (σ + 37 * ((ε ^ p)⁻¹ * ε ^ (4 * p + 40)))) : v ≤ 228 * ε ^ (2 * p + 40) := by
  have hp : 0 < ε ^ p := pow_pos hε p
  have h₁ : (ε ^ p)⁻¹ * ε ^ (4 * p + 40) = ε ^ p * ε ^ (2 * p + 40) := by
    rw [inv_mul_eq_iff_eq_mul₀ hp.ne']
    ring
  have h₂ : ε ^ (4 * p + 40) ≤ ε ^ p * ε ^ (2 * p + 40) := by
    rw [← pow_add]
    exact pow_le_pow_of_le_one hε.le hε₁ (by omega)
  rw [h₁] at h
  have h₃ : ε ^ p * v ≤ ε ^ p * (228 * ε ^ (2 * p + 40)) :=
    (mul_le_mul_of_nonneg_right hc hv).trans (h.trans (by linarith only [h₂, hσ]))
  exact le_of_mul_le_mul_left h₃ hp

/-- The final count of the powers. -/
private theorem final_size (hε : 0 < ε) (hε₁ : ε ≤ 1 / 3000) :
    5 * (ε ^ p)⁻¹ ^ 2 * (228 * ε ^ (2 * p + 40)) / (ε ^ 2 / 2) ≤ ε ^ 37 := by
  have h₁ : 5 * (ε ^ p)⁻¹ ^ 2 * (228 * ε ^ (2 * p + 40)) / (ε ^ 2 / 2) = 2280 * ε * ε ^ 37 := by
    field_simp
    ring
  rw [h₁]
  exact mul_le_of_le_one_left (by positivity) (by linarith only [hε₁])

/-- **Closeness of the second jet.** Let an exact solution on the graphs `F` have words through order seven at most `ε ^ (4 p + 40)` relative to a comparison function `ref` with the exponent `p` and the residual at
most `ε ^ (4 p + 40)`, for `ε ≤ 1 / 3000`. Let `graph` be twice differentiable and equal to the profile `U` of the solution at the unit directions near the point of the graph over `(t, θ, y)`. The rate of `F` is at least
`ε² / 2` in absolute value and its tangential words of length one and two are at most `ε ^ (-p)` there. Then the words of length one and two of `graph - ref` at fixed height are at most `ε ^ 37`. -/
theorem OuterExactSolution.outerFinal_jet_close (hS : OuterExactSolution mode ε α L 0 J Ω F ref a' b' μ k G V) (hk : 2 ≤ k) (hμ : 0 < μ)
    (h : OuterExactComparison mode M C m₀ lam tau w p σ ε α L J Ω F ref a b c s₀ Ctr pole ρ) (hnet : OuterExactNet pole ρ)
    (hε : 0 < ε) (hε₁ : ε ≤ 1 / 3000) (hJ : J ≠ 0) (hc : ε ^ p ≤ c) (hσ : σ ≤ ε ^ (4 * p + 40)) {t : ℝ} (ht : t ∈ Ioo a b)
    (ht' : t ∈ Ioo a' b') (θ : Angles) (y : UnitSphere) (hG : ∀ v : List Letter, v.length ≤ 7 → ‖G v t‖ ≤ ε ^ (4 * p + 40))
    (hU : OuterExactProfile mode ε F ref a' b' G U) (hg : ContDiff ℝ 2 graph)
    (hgU : ∀ᶠ q in 𝓝 ((F (t, (θ, (y : Space))), (θ, (y : Space))) : Phys), ‖q.2.2‖ = 1 → graph q = U q)
    (hrate : ε ^ 2 / 2 ≤ |fderiv ℝ F (t, (θ, (y : Space))) (1, (0, 0), 0)|)
    (hF : ∀ v : List MixedLetter, OuterExactTangential v → 0 < v.length → v.length ≤ 2 →
      |dampingAmbientWord J F v (t, (θ, (y : Space)))| ≤ (ε ^ p)⁻¹)
    (q : List MixedLetter) (hq₀ : 0 < q.length) (hq : q.length ≤ 2) :
    ‖dampingAmbientWord J (fun z ↦ graph z - ref z) q (F (t, (θ, (y : Space))), (θ, (y : Space)))‖ ≤ ε ^ 37 := by
  have hε₂ : ε ≤ 1 := hε₁.trans (by norm_num)
  have hp : 0 < ε ^ p := pow_pos hε p
  have hpow {i j : ℕ} (h : i ≤ j) : ε ^ j ≤ ε ^ i := pow_le_pow_of_le_one hε.le hε₂ h
  let P : Phys := (F (t, (θ, (y : Space))), (θ, (y : Space)))
  obtain ⟨U', hprof, hU'⟩ := exists_patch hU (P := P) hgU
  have hU₂ : ContDiffAt ℝ 2 U' P := hg.contDiffAt.congr_of_eventuallyEq hU'
  have hword : dampingAmbientWord J (fun z ↦ graph z - ref z) q P = dampingAmbientWord J (fun z ↦ U' z - ref z) q P := by
    have h₁ : (fun z ↦ graph z - ref z) =ᶠ[𝓝 P] fun z ↦ U' z - ref z := hU'.mono fun z hz ↦ by
      beta_reduce
      rw [hz]
    exact (outerExactWord_congr h₁ q).self_of_nhds
  let ξ : X := (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y)
  have hGp (v : List Letter) (hv : v.length ≤ 7) : ‖G v t ξ‖ ≤ ε ^ (4 * p + 40) := ((G v t).norm_coe_le_norm ξ).trans (hG v hv)
  have hV := hS.outerFinal_velocity_le h hnet hε (hp.trans_le hc) (pow_nonneg hε.le _) (hpow (by omega : p ≤ 4 * p + 40)) ht
    (Ioo_subset_Icc_self ht') θ y fun v hv ↦ hGp v (by omega)
  have hγ : ‖V t ξ‖ ≤ 228 * ε ^ (2 * p + 40) := velocity_size hε hε₂ (norm_nonneg _) hc hσ hV
  have hle : ε ^ (4 * p + 40) ≤ 228 * ε ^ (2 * p + 40) := by
    have h₁ : ε ^ (4 * p + 40) ≤ ε ^ (2 * p + 40) := hpow (by omega)
    have h₂ : 0 ≤ ε ^ (2 * p + 40) := by positivity
    linarith only [h₁, h₂]
  have hρ₁ : ε ^ 2 / 2 ≤ 1 := by
    have := pow_le_one₀ (n := 2) hε.le hε₂
    linarith only [this]
  have hF₁ (l : Letter) : |dampingAmbientWord J F [some l] (t, (θ, (y : Space)))| ≤ (ε ^ p)⁻¹ :=
    hF [some l] (fun j hj ↦ ⟨l, List.mem_singleton.mp hj⟩) one_pos one_le_two
  have hF₂ (l m : Letter) : |dampingAmbientWord J F [some l, some m] (t, (θ, (y : Space)))| ≤ (ε ^ p)⁻¹ :=
    hF [some l, some m] (fun j hj ↦ by
      rcases List.mem_cons.mp hj with h | h
      · exact ⟨l, h⟩
      · exact ⟨m, List.mem_singleton.mp h⟩) two_pos le_rfl
  have hmain := hS.outerFinal_words_le hε hε₂ hJ hk hμ h.height_smooth h.reference_smooth h.height_rate hprof ht' θ y hU₂
    (ρ := ε ^ 2 / 2) (H := (ε ^ p)⁻¹) (γ := 228 * ε ^ (2 * p + 40)) (by positivity) hρ₁
    ((one_le_inv₀ hp).mpr (pow_le_one₀ hε.le hε₂)) (fun v hv ↦ (hGp v (by omega)).trans hle) hγ hrate hF₁ hF₂ q hq₀ hq
  change ‖dampingAmbientWord J (fun z ↦ graph z - ref z) q P‖ ≤ _
  rw [hword]
  exact hmain.trans (final_size hε hε₁)

end NLW
