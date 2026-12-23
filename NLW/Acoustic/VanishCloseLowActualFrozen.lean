module

public import NLW.Acoustic.VanishCloseLowActualModel
public import NLW.Acoustic.VanishCloseLowActualUniform

import all NLW.Acoustic.VanishCloseLowPreMetricSymbol
import all NLW.Acoustic.VanishCloseLowActualUniform
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Symbols of the frozen metric and of the member of the sequence

(8.8) and Lemma 8.11. The extracted measures test the fields with a function of the slow parameter,
the position, the direction and the magnitude of the frozen metric at cycle frequencies. The low
system produces the same function at the metric of the member and at angular frequencies. The two
symbols have six bounded spatial jets, and their difference has small jets at large frequencies.

* `VanishCloseLowActualParameter`: the slow parameters, which may depend on the position.
* `vanishCloseLowFrozenSymbol`, `vanishCloseLowMemberSymbol`: the symbols.
* `exists_vanishCloseLow_symbol_close`: their jets.
-/

public section

noncomputable section

open Asymptotics Filter Function Set Metric
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "J" => japaneseBracket
local notation "Mat" => (Space →L[ℝ] Space)
local notation "Metric₃" => (WeylPhaseAmbient × Space → Space →L[ℝ] Space)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Two families of slow parameters with values in the set `T`, six bounded spatial jets, and the
same jets in the limit, uniformly for nonnegative times. -/
structure VanishCloseLowActualParameter (outer : ℝ) (T : Set E) (w₁ w₂ : ℕ → ℝ → Space → E) :
    Prop where
  smooth₁ : ∀ k t, ContDiff ℝ 6 (w₁ k t)
  smooth₂ : ∀ k t, ContDiff ℝ 6 (w₂ k t)
  mem₁ : ∀ k t, ∀ y ∈ closedBall (0 : Space) (outer + 1), w₁ k t y ∈ T
  mem₂ : ∀ k t, ∀ y ∈ closedBall (0 : Space) (outer + 1), w₂ k t y ∈ T
  jets : ∃ N : ℝ, ∀ j ≤ 6, ∀ k t, ∀ y ∈ closedBall (0 : Space) (outer + 1),
    ‖iteratedFDeriv ℝ j (w₁ k t) y‖ ≤ N ∧ ‖iteratedFDeriv ℝ j (w₂ k t) y‖ ≤ N
  close : ∀ j ≤ 6, ∀ ε > 0, ∀ᶠ k in atTop, ∀ t ≥ 0, ∀ y ∈ closedBall (0 : Space) (outer + 1),
    ‖iteratedFDeriv ℝ j (w₁ k t) y - iteratedFDeriv ℝ j (w₂ k t) y‖ ≤ ε

/-- Parameters which do not depend on the position. -/
theorem vanishCloseLowActualParameter_const {outer : ℝ} {T : Set E} (hT : IsCompact T)
    {φ : ℕ → ℝ → E} (hφ : ∀ k t, φ k t ∈ T) :
    VanishCloseLowActualParameter outer T (fun k t _ ↦ φ k t) fun k t _ ↦ φ k t := by
  obtain ⟨N, hN⟩ := hT.isBounded.exists_norm_le
  have hj (j : ℕ) (k : ℕ) (t : ℝ) (y : Space) :
      ‖iteratedFDeriv ℝ j (fun _ : Space ↦ φ k t) y‖ ≤ N := by
    have h₀ : 0 ≤ N := (norm_nonneg _).trans (hN _ (hφ k t))
    rcases j with _ | j
    · rw [norm_iteratedFDeriv_zero]
      exact hN _ (hφ k t)
    · rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j), Pi.zero_apply, norm_zero]
      exact h₀
  exact ⟨fun _ _ ↦ contDiff_const, fun _ _ ↦ contDiff_const, fun k t _ _ ↦ hφ k t,
    fun k t _ _ ↦ hφ k t, ⟨N, fun j _ k t y _ ↦ ⟨hj j k t y, hj j k t y⟩⟩,
    fun j _ ε hε ↦ .of_forall fun k t _ y _ ↦ by rw [sub_self, norm_zero]; exact hε.le⟩

/-- The symbol of the frozen metric `B` at the angular frequency `η`, with a cutoff `ρ` of the
frequency. The magnitude is `2 π` times the magnitude at the cycle frequency `η / 2π`. -/
@[expose] def vanishCloseLowFrozenSymbol (F : E × Space × Space × ℝ → ℂ) (ρ : Space → ℂ)
    (B : Metric₃) (phase : ℕ → ℝ → WeylPhaseAmbient) (H : ℕ → ℝ → ℝ) (w : ℕ → ℝ → Space → E)
    (k : ℕ) (t : ℝ) (η y : Space) : ℂ :=
  ρ η * F (w k t y, y, ‖η‖⁻¹ • η,
    H k t * √((2 * Real.pi) ^ 2 + ⟪η, B (phase k t, y) η⟫_ℝ))

/-- The symbol of the metric `A k t` of the member. -/
@[expose] def vanishCloseLowMemberSymbol (F : E × Space × Space × ℝ → ℂ)
    (A : ℕ → ℝ → Space → Mat) (H : ℕ → ℝ → ℝ) (w : ℕ → ℝ → Space → E) (k : ℕ) (t : ℝ)
    (η y : Space) : ℂ :=
  F (w k t y, y, (J η)⁻¹ • η, H k t * vanishCloseLowActualRoot (A k t y) η)

section Reduction

variable {F : E × Space × Space × ℝ → ℂ} {Λ Λ' lo c : ℝ}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- The symbol is the model at a truncated scaled frequency. -/
private theorem scaled_eq (hFΛ : ∀ x : E × Space × Space × ℝ, Λ < x.2.2.2 → F x = 0)
    (hΛ : Λ < Λ' * √lo) (hΛ' : 0 ≤ Λ') {s σ q h j : ℝ} (hj : 0 < j) (hs : s = j ^ 2 * (σ + q))
    (hlo : lo ≤ σ + q) (e : E) (y d : Space) :
    F (e, y, d, h * √s) = F (e, y, d, min (h * j) Λ' * √(σ + q)) := by
  have hr : √s = j * √(σ + q) := by rw [hs, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hj.le]
  rw [hr, ← mul_assoc]
  rcases le_total (h * j) Λ' with hm | hm
  · rw [min_eq_left hm]
  · rw [min_eq_right hm]
    have h₁ : Λ < Λ' * √(σ + q) :=
      hΛ.trans_le (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hlo) hΛ')
    rw [hFΛ _ (h₁.trans_le (mul_le_mul_of_nonneg_right hm (Real.sqrt_nonneg _))), hFΛ _ h₁]

private theorem bracket_sq (η : Space) : J η ^ 2 = 1 + ‖η‖ ^ 2 := Real.sq_sqrt (by positivity)

private theorem form_scaled (M : Mat) (η : Space) :
    J η ^ 2 * ⟪(J η)⁻¹ • η, M ((J η)⁻¹ • η)⟫_ℝ = ⟪η, M η⟫_ℝ := by
  have hj := (japaneseBracket_pos η).ne'
  rw [map_smul, real_inner_smul_left, real_inner_smul_right]
  field_simp

private theorem lower_le {a : ℝ} (ha : 1 ≤ a) {M : Mat} (hM : ∀ v, c * ‖v‖ ^ 2 ≤ ⟪v, M v⟫_ℝ)
    (η : Space) : min 1 c ≤ a * (J η ^ 2)⁻¹ + ⟪(J η)⁻¹ • η, M ((J η)⁻¹ • η)⟫_ℝ := by
  have hj := japaneseBracket_pos η
  have hj2 : 0 < J η ^ 2 := pow_pos hj 2
  refine le_of_mul_le_mul_left ?_ hj2
  rw [mul_add, form_scaled, mul_left_comm, mul_inv_cancel₀ hj2.ne', mul_one, bracket_sq]
  have h₁ := hM η
  have h₂ := mul_le_mul_of_nonneg_right (min_le_right 1 c) (sq_nonneg ‖η‖)
  have h₃ := min_le_left 1 c
  nlinarith only [h₁, h₂, h₃, ha]

private theorem covector_le (η : Space) : ‖(J η)⁻¹ • η‖ ≤ 1 := by
  have hj := japaneseBracket_pos η
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hj.le, inv_mul_le_iff₀ hj, mul_one]
  exact Real.le_sqrt_of_sq_le (by linarith only)

private theorem direction_close (η : Space) : ‖‖η‖⁻¹ • η - (J η)⁻¹ • η‖ ≤ (J η)⁻¹ := by
  have hj := japaneseBracket_pos η
  rcases eq_or_ne η 0 with rfl | hη
  · simp only [smul_zero, sub_self, norm_zero]
    exact (inv_pos.2 hj).le
  have hn : 0 < ‖η‖ := norm_pos_iff.2 hη
  have h₁ : ‖η‖ ≤ J η := Real.le_sqrt_of_sq_le (by linarith only)
  have h₂ : J η ≤ 1 + ‖η‖ := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    nlinarith only [hn]
  rw [← sub_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 (inv_anti₀ hn h₁))]
  have h₃ : (‖η‖⁻¹ - (J η)⁻¹) * ‖η‖ = (J η - ‖η‖) * (J η)⁻¹ := by
    field_simp
  rw [h₃]
  exact mul_le_of_le_one_left (inv_pos.2 hj).le (by linarith only [h₂])

end Reduction

section Jets

variable {outer c D Λ Λρ : ℝ} {B : Metric₃} {phase : ℕ → ℝ → WeylPhaseAmbient}
  {A : ℕ → ℝ → Space → Mat} {H : ℕ → ℝ → ℝ} {T : Set E} {w₁ w₂ : ℕ → ℝ → Space → E}
  {F : E × Space × Space × ℝ → ℂ} {ρ : Space → ℂ}

local notation "K₁" => closedBall (0 : Space) (outer + 1)

private theorem jet_eq_zero {f : Space → ℂ} (hf : ∀ y ∉ K₁, f y = 0) {y : Space} (hy : y ∉ K₁)
    (j : ℕ) : iteratedFDeriv ℝ j f y = 0 := by
  by_contra hne
  have h₁ : support f ⊆ K₁ := fun x hx ↦ by_contra fun h ↦ hx (hf x h)
  exact hy (closure_minimal h₁ isClosed_closedBall
    (support_iteratedFDeriv_subset (𝕜 := ℝ) j hne))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem args_comp {I I' : Type*} {r Λ S lo D : ℝ} {y d o : I → Space} {w : I → Space → E}
    {l σ : I → ℝ} {M : I → Space → Mat} (h : VanishCloseLowModelArgs T r Λ S lo D y w d l σ o M)
    (φ : I' → I) : VanishCloseLowModelArgs T r Λ S lo D (fun a ↦ y (φ a)) (fun a ↦ w (φ a))
      (fun a ↦ d (φ a)) (fun a ↦ l (φ a)) (fun a ↦ σ (φ a)) (fun a ↦ o (φ a)) fun a ↦ M (φ a) :=
  ⟨fun _ ↦ h.param _, fun _ ↦ h.base _, fun _ ↦ h.direction _, fun _ ↦ h.scale _,
    fun _ ↦ h.offset _, fun _ ↦ h.covector _, fun _ ↦ h.metric _, fun _ ↦ h.lower _⟩

private theorem self_close {I G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {L : Filter I}
    {m : ℕ} {y : I → Space} {f : I → Space → G} {N : ℝ} (hf : ∀ a, ContDiff ℝ m (f a))
    (hN : ∀ j ≤ m, ∀ a, ‖iteratedFDeriv ℝ j (f a) (y a)‖ ≤ N) : LowPreJetClose L m y f f :=
  .refl (fun a ↦ (hf a).contDiffAt) fun j hj ↦ IsBigO.of_bound N (.of_forall fun a ↦ by
    simpa only [norm_one, mul_one] using hN j hj a)

private theorem exists_common_bound {I : Type*} {g : ℕ → I → ℝ}
    (h : ∀ j ≤ 6, g j =O[⊤] fun _ ↦ (1 : ℝ)) : ∃ C : ℝ, 0 ≤ C ∧ ∀ j ≤ 6, ∀ a, |g j a| ≤ C := by
  choose C hC using fun j : Fin 7 ↦ isBigO_top.1 (h j (Nat.le_of_lt_succ j.2))
  have hC₀ (j : Fin 7) : 0 ≤ max (C j) 0 := le_max_right _ _
  refine ⟨∑ j, max (C j) 0, Finset.sum_nonneg fun j _ ↦ hC₀ j, fun j hj a ↦ ?_⟩
  have h₁ := hC ⟨j, Nat.lt_succ_of_le hj⟩ a
  rw [norm_one, mul_one, Real.norm_eq_abs] at h₁
  exact h₁.trans ((le_max_left _ _).trans
    (Finset.single_le_sum (f := fun j ↦ max (C j) 0) (fun j _ ↦ hC₀ j) (Finset.mem_univ _)))

/-- (8.8) and Lemma 8.11. Let `F` have six derivatives and vanish for positions outside the ball and
for scaled frequencies beyond `Λ`. The symbols of `F` in the frozen metric and in the metrics of the
members have six uniformly bounded spatial jets, and the jets of their difference are small at large
frequencies, for late members and nonnegative times. The frozen metric has six derivatives, and the
frequency cutoff is one at large frequencies. -/
theorem exists_vanishCloseLow_symbol_close [FiniteDimensional ℝ E]
    (hA : VanishCloseLowActualMetric outer c D B phase A) (hc : 0 < c) (hB : ContDiff ℝ 6 B)
    (hEll : ∀ p ∈ weylPhaseTorus, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B (p, y) v⟫_ℝ)
    (hp : ∀ k t, phase k t ∈ weylPhaseTorus) (hH : ∀ k t, 0 < H k t) (hT : IsCompact T)
    (hw : VanishCloseLowActualParameter outer T w₁ w₂) (hF : ContDiff ℝ 6 F)
    (hFK : ∀ x : E × Space × Space × ℝ, x.2.1 ∉ K₁ → F x = 0)
    (hFΛ : ∀ x : E × Space × Space × ℝ, Λ < x.2.2.2 → F x = 0)
    (hρ : ∀ η, ‖ρ η‖ ≤ 1) (hρ₁ : ∀ η, Λρ ≤ J η → ρ η = 1) :
    let S₁ := vanishCloseLowFrozenSymbol F ρ B phase H w₁
    let S₂ := vanishCloseLowMemberSymbol F A H w₂
    (∀ k t η, ContDiff ℝ 6 (S₁ k t η) ∧ tsupport (S₁ k t η) ⊆ K₁) ∧
    (∀ k t η, ContDiff ℝ 6 (S₂ k t η) ∧ tsupport (S₂ k t η) ⊆ K₁) ∧
    ∃ D' : ℝ, (∀ k t η, ∀ j ≤ 6, ∀ y, ‖iteratedFDeriv ℝ j (S₁ k t η) y‖ ≤ D') ∧
      (∀ k t η, ∀ j ≤ 6, ∀ y, ‖iteratedFDeriv ℝ j (S₂ k t η) y‖ ≤ D') ∧
      ∀ ε > 0, ∃ Λ' : ℝ, ∀ᶠ k in atTop, ∀ t ≥ 0, ∀ η, Λ' ≤ J η → ∀ j ≤ 6, ∀ y,
        ‖iteratedFDeriv ℝ j (S₁ k t η) y - iteratedFDeriv ℝ j (S₂ k t η) y‖ ≤ ε := by
  intro S₁ S₂
  have hπ : (1 : ℝ) ≤ (2 * Real.pi) ^ 2 := one_le_pow₀ (by linarith only [Real.two_le_pi])
  have hlo : 0 < min 1 c := lt_min one_pos hc
  have hslo : 0 < √(min 1 c) := Real.sqrt_pos.2 hlo
  -- the truncation level
  let Λ₁ : ℝ := (|Λ| + 1) / √(min 1 c)
  have hΛ₁₀ : 0 ≤ Λ₁ := by positivity
  have hΛ₁ : Λ < Λ₁ * √(min 1 c) := by
    simp only [Λ₁]
    rw [div_mul_cancel₀ _ hslo.ne']
    linarith only [le_abs_self Λ]
  -- the models
  let l (k : ℕ) (t : ℝ) (η : Space) : ℝ := min (H k t * J η) Λ₁
  let G₁ (k : ℕ) (t : ℝ) (η : Space) : Space → ℂ := vanishCloseLowModel F (w₁ k t) (‖η‖⁻¹ • η)
    (l k t η) ((2 * Real.pi) ^ 2 * (J η ^ 2)⁻¹) ((J η)⁻¹ • η) fun x ↦ B (phase k t, x)
  let G₂ (k : ℕ) (t : ℝ) (η : Space) : Space → ℂ := vanishCloseLowModel F (w₂ k t) ((J η)⁻¹ • η)
    (l k t η) (1 * (J η ^ 2)⁻¹) ((J η)⁻¹ • η) (A k t)
  have hj2 (η : Space) : 0 < J η ^ 2 := pow_pos (japaneseBracket_pos η) 2
  have hS₁ (k : ℕ) (t : ℝ) (η : Space) : S₁ k t η = fun y ↦ ρ η * G₁ k t η y := by
    funext y
    refine congrArg (ρ η * ·) (scaled_eq hFΛ hΛ₁ hΛ₁₀ (japaneseBracket_pos η) ?_
      (lower_le hπ (hEll _ (hp k t) y) η) _ _ _)
    rw [mul_add, form_scaled, mul_left_comm, mul_inv_cancel₀ (hj2 η).ne', mul_one]
  have hS₂ (k : ℕ) (t : ℝ) (η : Space) : S₂ k t η = G₂ k t η := by
    funext y
    refine scaled_eq hFΛ hΛ₁ hΛ₁₀ (japaneseBracket_pos η) ?_
      (lower_le le_rfl (hA.elliptic k t y) η) _ _ _
    rw [mul_add, form_scaled, mul_left_comm, mul_inv_cancel₀ (hj2 η).ne', mul_one]
  have hz₁ (k : ℕ) (t : ℝ) (η : Space) : ∀ y ∉ K₁, S₁ k t η y = 0 := fun y hy ↦
    mul_eq_zero_of_right _ (hFK _ hy)
  have hz₂ (k : ℕ) (t : ℝ) (η : Space) : ∀ y ∉ K₁, S₂ k t η y = 0 := fun y hy ↦ hFK _ hy
  have hsup {f : Space → ℂ} (hf : ∀ y ∉ K₁, f y = 0) : tsupport f ⊆ K₁ :=
    closure_minimal (fun x hx ↦ by_contra fun h ↦ hx (hf x h)) isClosed_closedBall
  -- the bound of the frozen metric
  have hBs (k : ℕ) (t : ℝ) : ContDiff ℝ 6 fun x ↦ B (phase k t, x) :=
    hB.comp (contDiff_const.prodMk contDiff_id)
  have hAs (k : ℕ) (t : ℝ) : ContDiff ℝ 6 (A k t) := (hA.smooth k t).of_le (by simp)
  have hform {M : Mat} (hM : ∀ v, c * ‖v‖ ^ 2 ≤ ⟪v, M v⟫_ℝ) (v : Space) : 0 ≤ ⟪v, M v⟫_ℝ :=
    (mul_nonneg hc.le (sq_nonneg _)).trans (hM v)
  have hsm {M : Space → Mat} (hM : ContDiff ℝ 6 M) (hMe : ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, M y v⟫_ℝ)
      {a : ℝ} (ha : 0 < a) (h : ℝ) (η : Space) :
      ContDiff ℝ 6 fun y ↦ h * √(a + ⟪η, M y η⟫_ℝ) := by
    refine contDiff_const.mul (ContDiff.sqrt (contDiff_const.add ?_) fun y ↦
      (add_pos_of_pos_of_nonneg ha (hform (hMe y) η)).ne')
    exact contDiff_const.inner ℝ (hM.clm_apply contDiff_const)
  have hc₁ (k : ℕ) (t : ℝ) (η : Space) : ContDiff ℝ 6 (S₁ k t η) :=
    contDiff_const.mul (hF.comp ((hw.smooth₁ k t).prodMk (contDiff_id.prodMk (contDiff_const.prodMk
      (hsm (hBs k t) (hEll _ (hp k t)) (zero_lt_one.trans_le hπ) (H k t) η)))))
  have hc₂ (k : ℕ) (t : ℝ) (η : Space) : ContDiff ℝ 6 (S₂ k t η) :=
    hF.comp ((hw.smooth₂ k t).prodMk (contDiff_id.prodMk (contDiff_const.prodMk
      (hsm (hAs k t) (hA.elliptic k t) one_pos (H k t) η))))
  refine ⟨fun k t η ↦ ⟨hc₁ k t η, hsup (hz₁ k t η)⟩, fun k t η ↦ ⟨hc₂ k t η, hsup (hz₂ k t η)⟩, ?_⟩
  -- the arguments of the models
  obtain ⟨D₀, hD₀₁, hD₀⟩ := exists_lowPre_metric_bound hB.continuous (outer + 1)
  have hA₀ (k : ℕ) (t : ℝ) {y : Space} (hy : y ∈ K₁) : ‖A k t y‖ ≤ D := by
    simpa only [norm_iteratedFDeriv_zero] using hA.jets 0 (Nat.zero_le _) k t y hy
  let I := ℕ × ℝ × Space × closedBall (0 : Space) (outer + 1)
  have hinv (η : Space) : (J η ^ 2)⁻¹ ∈ Icc (0 : ℝ) 1 :=
    ⟨(inv_pos.2 (hj2 η)).le, inv_le_one_of_one_le₀ (one_le_pow₀ (one_le_japaneseBracket η))⟩
  have hl (k : ℕ) (t : ℝ) (η : Space) : l k t η ∈ Icc (0 : ℝ) Λ₁ :=
    ⟨le_min (mul_pos (hH k t) (japaneseBracket_pos η)).le hΛ₁₀, min_le_right _ _⟩
  have ha₁ : VanishCloseLowModelArgs T (outer + 1) Λ₁ ((2 * Real.pi) ^ 2) (min 1 c) (max D D₀)
      (fun a : I ↦ (a.2.2.2 : Space)) (fun a ↦ w₁ a.1 a.2.1) (fun a ↦ ‖a.2.2.1‖⁻¹ • a.2.2.1)
      (fun a ↦ l a.1 a.2.1 a.2.2.1) (fun a ↦ (2 * Real.pi) ^ 2 * (J a.2.2.1 ^ 2)⁻¹)
      (fun a ↦ (J a.2.2.1)⁻¹ • a.2.2.1) (fun a x ↦ B (phase a.1 a.2.1, x)) := {
    param a := hw.mem₁ _ _ _ a.2.2.2.2
    base a := a.2.2.2.2
    direction a := lowPre_direction_le _
    scale a := hl _ _ _
    offset a := ⟨mul_nonneg (by positivity) (hinv _).1,
      mul_le_of_le_one_right (by positivity) (hinv _).2⟩
    covector a := covector_le _
    metric a := (hD₀ _ (hp _ _) _ a.2.2.2.2).trans (le_max_right _ _)
    lower a := lower_le hπ (hEll _ (hp _ _) _) _ }
  have ha₂ : VanishCloseLowModelArgs T (outer + 1) Λ₁ ((2 * Real.pi) ^ 2) (min 1 c) (max D D₀)
      (fun a : I ↦ (a.2.2.2 : Space)) (fun a ↦ w₂ a.1 a.2.1) (fun a ↦ (J a.2.2.1)⁻¹ • a.2.2.1)
      (fun a ↦ l a.1 a.2.1 a.2.2.1) (fun a ↦ 1 * (J a.2.2.1 ^ 2)⁻¹)
      (fun a ↦ (J a.2.2.1)⁻¹ • a.2.2.1) (fun a ↦ A a.1 a.2.1) := {
    param a := hw.mem₂ _ _ _ a.2.2.2.2
    base a := a.2.2.2.2
    direction a := covector_le _
    scale a := hl _ _ _
    offset a := ⟨mul_nonneg one_pos.le (hinv _).1, by
      rw [one_mul]
      exact (hinv _).2.trans hπ⟩
    covector a := covector_le _
    metric a := (hA₀ _ _ a.2.2.2.2).trans (le_max_left _ _)
    lower a := lower_le le_rfl (hA.elliptic _ _ _) _ }
  obtain ⟨N, hN⟩ := hw.jets
  -- the bounds
  have hb₁ (j : ℕ) (hj : j ≤ 6) := isBigO_vanishCloseLowModel (L := (⊤ : Filter I)) (m := 6) hF hT
    hlo ha₁ (self_close (fun a ↦ hw.smooth₁ _ _) fun j hj a ↦ (hN j hj _ _ _ a.2.2.2.2).1)
    (lowGap_slice_jets (m := 6) hB (fun a ↦ hp _ _) fun a ↦ a.2.2.2.2) hj
  have hb₂ (j : ℕ) (hj : j ≤ 6) := isBigO_vanishCloseLowModel (L := (⊤ : Filter I)) (m := 6) hF hT
    hlo ha₂ (self_close (fun a ↦ hw.smooth₂ _ _) fun j hj a ↦ (hN j hj _ _ _ a.2.2.2.2).2)
    (self_close (fun a ↦ hAs _ _) fun j hj a ↦ hA.jets j (hj.trans (by norm_num)) _ _ _ a.2.2.2.2) hj
  obtain ⟨C₁, hC₁, hC₁'⟩ := exists_common_bound fun j hj ↦ (hb₁ j hj).norm_left
  obtain ⟨C₂, hC₂, hC₂'⟩ := exists_common_bound fun j hj ↦ (hb₂ j hj).norm_left
  have hG₁ (k : ℕ) (t : ℝ) (η : Space) {j : ℕ} (hj : j ≤ 6) {y : Space} (hy : y ∈ K₁) :
      ‖iteratedFDeriv ℝ j (G₁ k t η) y‖ ≤ C₁ := by
    have h := hC₁' j hj (k, t, η, ⟨y, hy⟩)
    rwa [abs_norm] at h
  have hG₂ (k : ℕ) (t : ℝ) (η : Space) {j : ℕ} (hj : j ≤ 6) {y : Space} (hy : y ∈ K₁) :
      ‖iteratedFDeriv ℝ j (G₂ k t η) y‖ ≤ C₂ := by
    have h := hC₂' j hj (k, t, η, ⟨y, hy⟩)
    rwa [abs_norm] at h
  have hG₁s (k : ℕ) (t : ℝ) (η y : Space) : ContDiffAt ℝ 6 (G₁ k t η) y := by
    have h : G₁ k t η = fun y ↦ F (w₁ k t y, y, ‖η‖⁻¹ • η,
        H k t * √((2 * Real.pi) ^ 2 + ⟪η, B (phase k t, y) η⟫_ℝ)) := by
      funext y
      refine (scaled_eq hFΛ hΛ₁ hΛ₁₀ (japaneseBracket_pos η) ?_
        (lower_le hπ (hEll _ (hp k t) y) η) _ _ _).symm
      rw [mul_add, form_scaled, mul_left_comm, mul_inv_cancel₀ (hj2 η).ne', mul_one]
    rw [h]
    exact (hF.comp ((hw.smooth₁ k t).prodMk (contDiff_id.prodMk (contDiff_const.prodMk
      (hsm (hBs k t) (hEll _ (hp k t)) (zero_lt_one.trans_le hπ) (H k t) η))))).contDiffAt
  refine ⟨C₁ + C₂, fun k t η j hj y ↦ ?_, fun k t η j hj y ↦ ?_, fun ε hε ↦ ?_⟩
  · by_cases hy : y ∈ K₁
    · have h : iteratedFDeriv ℝ j (fun y ↦ ρ η * G₁ k t η y) y =
          ρ η • iteratedFDeriv ℝ j (G₁ k t η) y :=
        iteratedFDeriv_const_smul_apply (a := ρ η) ((hG₁s k t η y).of_le (by exact_mod_cast hj))
      rw [hS₁, h, norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hρ η)).trans
        ((hG₁ k t η hj hy).trans (le_add_of_nonneg_right hC₂))
    · rw [jet_eq_zero (hz₁ k t η) hy, norm_zero]
      exact add_nonneg hC₁ hC₂
  · by_cases hy : y ∈ K₁
    · rw [hS₂]
      exact (hG₂ k t η hj hy).trans (le_add_of_nonneg_left hC₁)
    · rw [jet_eq_zero (hz₂ k t η) hy, norm_zero]
      exact add_nonneg hC₁ hC₂
  -- the difference
  let I₀ := {a : I // 0 ≤ a.2.1}
  let f (a : I₀) : ℕ × ℝ := (a.1.1, J a.1.2.2.1)
  let L : Filter I₀ := comap f atTop
  have hLk : Tendsto (fun a : I₀ ↦ a.1.1) L atTop := by
    have h : Tendsto f L (atTop ×ˢ atTop) := prod_atTop_atTop_eq (α := ℕ) (β := ℝ) ▸ tendsto_comap
    have h' := tendsto_fst.comp h
    exact h'
  have hLJ : Tendsto (fun a : I₀ ↦ J a.1.2.2.1) L atTop := by
    have h : Tendsto f L (atTop ×ˢ atTop) := prod_atTop_atTop_eq (α := ℕ) (β := ℝ) ▸ tendsto_comap
    have h' := tendsto_snd.comp h
    exact h'
  have hLi : Tendsto (fun a : I₀ ↦ (J a.1.2.2.1 ^ 2)⁻¹) L (𝓝 0) :=
    ((tendsto_pow_atTop two_ne_zero).comp hLJ).inv_tendsto_atTop
  have hself₁ := self_close (L := L) (m := 6) (y := fun a : I₀ ↦ (a.1.2.2.2 : Space))
    (f := fun a ↦ w₂ a.1.1 a.1.2.1) (fun a ↦ hw.smooth₂ _ _)
    fun j hj a ↦ (hN j hj _ _ _ a.1.2.2.2.2).2
  have hself₂ := self_close (L := L) (m := 6) (y := fun a : I₀ ↦ (a.1.2.2.2 : Space))
    (f := fun a ↦ A a.1.1 a.1.2.1) (fun a ↦ hAs _ _)
    fun j hj a ↦ hA.jets j (hj.trans (by norm_num)) _ _ _ a.1.2.2.2.2
  have hcw : LowPreJetClose L 6 (fun a : I₀ ↦ (a.1.2.2.2 : Space)) (fun a ↦ w₁ a.1.1 a.1.2.1)
      fun a ↦ w₂ a.1.1 a.1.2.1 := by
    refine ⟨fun a ↦ (hw.smooth₁ _ _).contDiffAt, hself₁.right, hself₁.bounded, fun j hj ↦ ?_⟩
    refine IsLittleO.of_bound fun e he ↦ ?_
    filter_upwards [hLk.eventually (hw.close j hj e he)] with a ha
    simpa only [norm_one, mul_one] using ha _ a.2 _ a.1.2.2.2.2
  have hcM : LowPreJetClose L 6 (fun a : I₀ ↦ (a.1.2.2.2 : Space))
      (fun a x ↦ B (phase a.1.1 a.1.2.1, x)) fun a ↦ A a.1.1 a.1.2.1 := by
    refine ⟨fun a ↦ (hBs _ _).contDiffAt, hself₂.right, hself₂.bounded, fun j hj ↦ ?_⟩
    refine IsLittleO.of_bound fun e he ↦ ?_
    filter_upwards [hLk.eventually (hA.close j (hj.trans (by norm_num)) e he)] with a ha
    rw [norm_sub_rev]
    simpa only [norm_one, mul_one] using ha _ a.2 _ a.1.2.2.2.2
  have hd : Tendsto (fun a : I₀ ↦ ‖a.1.2.2.1‖⁻¹ • a.1.2.2.1 - (J a.1.2.2.1)⁻¹ • a.1.2.2.1) L
      (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hLJ.inv_tendsto_atTop
    exact .of_forall fun a ↦ direction_close _
  have hσ : Tendsto (fun a : I₀ ↦ (2 * Real.pi) ^ 2 * (J a.1.2.2.1 ^ 2)⁻¹ -
      1 * (J a.1.2.2.1 ^ 2)⁻¹) L (𝓝 0) := by
    simpa only [mul_zero, sub_self] using (hLi.const_mul ((2 * Real.pi) ^ 2)).sub (hLi.const_mul 1)
  have hdiff (j : ℕ) (hj : j ≤ 6) := isLittleO_vanishCloseLowModel (L := L) (m := 6) hF hT hlo
    (args_comp ha₁ fun a : I₀ ↦ a.1) (args_comp ha₂ fun a : I₀ ↦ a.1) hcw hcM hd hσ hj
  have hev : ∀ᶠ a in L, ∀ j : Fin 7, ‖iteratedFDeriv ℝ (j : ℕ) (G₁ a.1.1 a.1.2.1 a.1.2.2.1)
      (a.1.2.2.2 : Space) - iteratedFDeriv ℝ (j : ℕ) (G₂ a.1.1 a.1.2.1 a.1.2.2.1)
        (a.1.2.2.2 : Space)‖ ≤ ε := by
    refine eventually_all.2 fun j ↦ ?_
    filter_upwards [(hdiff j (Nat.le_of_lt_succ j.2)).bound hε] with a ha
    simpa only [norm_one, mul_one] using ha
  obtain ⟨⟨k₀, Λ₀⟩, hk₀⟩ := (eventually_atTop.1 (eventually_comap.1 hev))
  refine ⟨max Λ₀ Λρ, (eventually_ge_atTop k₀).mono fun k hk t ht η hη j hj y ↦ ?_⟩
  by_cases hy : y ∈ K₁
  · have h := hk₀ (k, J η) ⟨hk, (le_max_left _ _).trans hη⟩ ⟨(k, t, η, ⟨y, hy⟩), ht⟩ rfl
      ⟨j, Nat.lt_succ_of_le hj⟩
    have he : S₁ k t η = G₁ k t η := by
      rw [hS₁, hρ₁ η ((le_max_right _ _).trans hη)]
      simp only [one_mul]
    rw [he, hS₂]
    exact h
  · rw [jet_eq_zero (hz₁ k t η) hy, jet_eq_zero (hz₂ k t η) hy, sub_self, norm_zero]
    exact hε.le

end Jets

end NLW
