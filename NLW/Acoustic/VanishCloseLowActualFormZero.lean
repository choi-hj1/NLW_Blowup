module

public import NLW.Acoustic.VanishCloseLowActualSup

import NLW.Acoustic.VanishCloseLowActualCoordinate
import NLW.Acoustic.VanishCloseLowActualEvolve
import NLW.Acoustic.VanishCloseLowActualLocal
import NLW.Acoustic.VanishCloseLowActualResidual
import NLW.Acoustic.VanishCloseLowActualZero
import NLW.Scalar.BackwardSmoothWeight
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Symbols which are small at high frequencies

Lemma 8.11. Take symbols of order zero with a common bound which are at most `η` at high
frequencies, late in the sequence. On forward fields, bounded in `L²`, whose norms in the weight of
order minus one tend to zero, their operators are bounded by `2 η` times the norm of the fields, up
to a small error.

* `eventually_lowActual_op_le`: the bound of the operators.
* `eventually_lowActual_local_form_le`: the forms of localized fields.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff Topology

namespace NLW

local notation "J" => japaneseBracket
local notation "FT" => ℝ × Space
local notation "Sym" => (ℝ → Space → Space → ℂ)
local notation "Op" => vanishCloseLowActualSymbolOp
local notation "Le" => VanishCloseLowActualLe
local notation "⟪" u ", " v "⟫ₗ" => vanishCloseLowActualInner u v

variable {K : Set Space} {y₀ : Space} {M N : ℝ}

private theorem exists_profile : ∃ χ : ℝ → ℝ, VanishCloseLowActualCutoffProfile 1 2 χ ∧
    ∀ x, χ x ∈ Icc (0 : ℝ) 1 :=
  ⟨fun x ↦ Real.smoothTransition (2 - x),
    ⟨Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id),
      fun a ha ↦ Real.smoothTransition.one_of_one_le (by linarith only [ha]),
      fun a ha ↦ Real.smoothTransition.zero_of_nonpos (by linarith only [ha])⟩,
    fun x ↦ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩⟩

/-- The operator bound for symbols which are small at high frequencies. -/
private theorem exists_op_le (hK : IsCompact K) (hy₀ : y₀ ∉ K) (hM : 0 ≤ M) {η Λ : ℝ} (hη : 0 < η)
    (hΛ : 0 < Λ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ {s : Sym} {u : FT → ℂ} {N e : ℝ},
      VanishCloseLowActualSymbol K y₀ 0 M s → (∀ t y ξ, Λ ≤ ‖ξ‖ → ‖s t y ξ‖ ≤ η) →
      VanishCloseLowActualBounded u → Le 0 u N → Le (-1) u e →
      Le 0 (Op y₀ s u) (√(2 * η ^ 2 * N ^ 2 + C * (e * N)) + C * e) := by
  obtain ⟨χ, hχ, hχ₁⟩ := exists_profile
  obtain ⟨M₁, hM₁, hs₁⟩ := exists_lowActual_cutoff_symbol K y₀ hχ
  -- the cutoff at the frequency `Λ + 1`
  let H : ℝ → ℝ := fun _ ↦ (Λ + 1)⁻¹
  have hH : ∀ t, 0 < H t := fun _ ↦ by positivity
  let m : Sym := fun t _ ξ ↦ vanishCloseLowActualBand χ H t ξ
  have hm : VanishCloseLowActualSymbol K y₀ 0 M₁ m := hs₁ hH measurable_const
  let M' := M + M₁ + 2 ^ 14 * (M * M₁)
  have hM' : 0 ≤ M' := by positivity
  let M₂ := M + 1 * (2 ^ 14 * (M * M₁))
  have hM₂ : 0 ≤ M₂ := by positivity
  obtain ⟨C₁, hC₁, h₁⟩ := exists_lowActual_sup_le hK hy₀ hM₂ hη
  obtain ⟨C₂, hC₂, h₂⟩ := exists_lowActual_symbol_comp_bounded_le hK hy₀ (j := 0) (k := 0) (r := 0)
    (r' := -1) hM' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨C₃, hC₃, h₃⟩ := exists_lowActual_symbol_op_le hK hy₀ (j := 0) (r := 0) (r' := 0) hM
    (by norm_num) (by norm_num)
  let D := 2 * (Λ + 1)
  have hD : 0 ≤ D := by positivity
  refine ⟨C₁ + (C₂ + C₃ * D), by positivity, fun {s u N e} hs hsη hub hu hue ↦ ?_⟩
  have he : 0 ≤ e := hue.nonneg
  have hN : 0 ≤ N := hu.nonneg
  have hsm := hs.mul hm
  rw [add_zero] at hsm
  have hsm' := hsm.const_mul (c := fun _ ↦ -1) measurable_const (D := 1) fun _ ↦ by simp
  have hhigh := hs.add hsm'
  have e₁ := h₁ hhigh (fun t y ξ ↦ by
    have h : s t y ξ + -1 * (s t y ξ * m t y ξ) = s t y ξ * ((1 - χ (H t * J ξ) : ℝ) : ℂ) := by
      change _ + -1 * (_ * ((χ (H t * J ξ) : ℝ) : ℂ)) = _
      push_cast
      ring
    rw [h, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.2 (hχ₁ _).2)]
    rcases le_or_gt Λ ‖ξ‖ with hξ | hξ
    · exact (mul_le_mul (hsη t y ξ hξ) (sub_le_self _ (hχ₁ _).1) (sub_nonneg.2 (hχ₁ _).2) hη.le).trans
        (mul_one η).le
    · have hJ : J ξ ≤ Λ + 1 := by
        refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
        have h₁ : ‖ξ‖ ^ 2 ≤ Λ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hξ.le 2
        have h₂ : (Λ + 1) ^ 2 = 1 + Λ ^ 2 + 2 * Λ := by ring
        linarith only [h₁, h₂, hΛ]
      have h₁ : χ (H t * J ξ) = 1 := hχ.one _ (by
        change (Λ + 1)⁻¹ * J ξ ≤ 1
        rw [inv_mul_le_one₀ (by positivity)]
        exact hJ)
      rw [h₁, sub_self, mul_zero]
      exact hη.le) hub hu hue
  -- the part at bounded frequencies
  have e₂ := h₂ (hs.mono (show M ≤ M' by
      have : 0 ≤ 2 ^ 14 * (M * M₁) := by positivity
      dsimp only [M']
      linarith only [this, hM₁]))
    (hm.mono (show M₁ ≤ M' by
      have : 0 ≤ 2 ^ 14 * (M * M₁) := by positivity
      dsimp only [M']
      linarith only [this, hM])) hub hue
  have hmu : Le 0 (Op y₀ m u) (D * e) := by
    have hmm : Measurable fun x : FT ↦ vanishCloseLowActualBand χ H x.1 x.2 :=
      Complex.measurable_ofReal.comp (hχ.smooth.continuous.measurable.comp
        (measurable_const.mul (contDiff_japaneseBracket.continuous.measurable.comp measurable_snd)))
    refine (congrArg (Le 0 · _) (funext fun x ↦ vanishCloseLowActualSymbolOp_multiplier y₀
      (fun t ξ ↦ vanishCloseLowActualBand χ H t ξ) u x)).mpr
        (hue.of_norm_le (hmm.mul hub.measurable) hD fun x ↦ ?_)
    have hJ := japaneseBracket_pos x.2
    rw [Real.rpow_zero, one_mul, norm_mul, Real.rpow_neg_one, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    change ‖((χ (H x.1 * J x.2) : ℝ) : ℂ)‖ ≤ _
    rw [Complex.norm_real, Real.norm_of_nonneg (hχ₁ _).1]
    rcases le_or_gt (J x.2) D with hx | hx
    · refine (hχ₁ _).2.trans ?_
      rw [← div_eq_mul_inv, one_le_div hJ]
      exact hx
    · rw [hχ.zero _ (by
        change 2 ≤ (Λ + 1)⁻¹ * J x.2
        rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
        exact hx.le)]
      positivity
  have e₃ := h₃ hs hmu
  have hmb : VanishCloseLowActualBounded (Op y₀ m u) := by
    refine (congrArg VanishCloseLowActualBounded (funext fun x ↦
      vanishCloseLowActualSymbolOp_multiplier y₀ (fun t ξ ↦ vanishCloseLowActualBand χ H t ξ) u x)).mpr
        ⟨(Complex.measurable_ofReal.comp (hχ.smooth.continuous.measurable.comp
          (measurable_const.mul (contDiff_japaneseBracket.continuous.measurable.comp measurable_snd)))).mul
            hub.measurable, fun t ↦ ?_⟩
    obtain ⟨B, hB⟩ := hub.bound t
    refine ⟨B, fun ξ ↦ ?_⟩
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (hB ξ)
    change ‖((χ (H t * J ξ) : ℝ) : ℂ)‖ ≤ _
    rw [Complex.norm_real, Real.norm_of_nonneg (hχ₁ _).1]
    exact (hχ₁ _).2
  have hsum (x : FT) : Op y₀ (fun t y ξ ↦ s t y ξ + -1 * (s t y ξ * m t y ξ)) u x =
      Op y₀ s u x + -1 * Op y₀ (fun t y ξ ↦ s t y ξ * m t y ξ) u x := by
    rw [show Op y₀ (fun t y ξ ↦ s t y ξ + -1 * (s t y ξ * m t y ξ)) u x = _ from
      vanishCloseLowActualOp_amp_add hs hsm' hK hy₀ (by norm_num) (by norm_num) hub x]
    exact congrArg (Op y₀ s u x + ·) (vanishCloseLowActualOp_amp_smul y₀ (fun _ ↦ -1)
      (fun t y ξ ↦ s t y ξ * m t y ξ) u x)
  refine ((congrArg (Le 0 · _) (funext fun x ↦ ?_)).mp (e₁.add (e₃.sub e₂))).mono ?_
  · rw [hsum]
    ring
  · refine add_le_add (Real.sqrt_le_sqrt (add_le_add_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity)) (mul_nonneg he hN)) _)) ?_
    rw [← mul_assoc, ← add_mul]
    exact mul_le_mul_of_nonneg_right (by linarith only [hC₁]) he

/-- If the symbols `d k` of order zero have a common bound and are at most `η` at high frequencies and
positive times, late in the sequence, the operators on forward fields without mass at bounded
frequencies are bounded by `2 η` times the norm of the fields, up to a small error. -/
theorem eventually_lowActual_op_le (hK : IsCompact K) (hy₀ : y₀ ∉ K) {d : ℕ → Sym}
    (hd : ∀ k, VanishCloseLowActualSymbol K y₀ 0 M (d k)) {η Λ : ℝ} (hη : 0 < η)
    (hsmall : ∀ᶠ k in atTop, ∀ t > 0, ∀ y ξ, Λ ≤ ‖ξ‖ → ‖d k t y ξ‖ ≤ η)
    {u : ℕ → FT → ℂ} {e : ℕ → ℝ} (hub : ∀ k, VanishCloseLowActualBounded (u k))
    (hu₀ : ∀ k, ∀ t ≤ 0, ∀ ξ, u k (t, ξ) = 0) (hu : ∀ k, Le 0 (u k) N) (hue : ∀ k, Le (-1) (u k) (e k))
    (he : Tendsto e atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, Le 0 (Op y₀ (d k) (u k)) (2 * (η * N) + ε) := by
  have hM : 0 ≤ M := (hd 0).nonneg
  have hN : 0 ≤ N := (hu 0).nonneg
  -- the symbols are cut off at negative times
  let c : ℝ → ℂ := (Ioi (0 : ℝ)).indicator fun _ ↦ 1
  have hc : Measurable c := measurable_const.indicator measurableSet_Ioi
  have hc₁ (t : ℝ) : ‖c t‖ ≤ 1 := by
    rcases lt_or_ge 0 t with h | h
    · rw [show c t = 1 from indicator_of_mem (mem_Ioi.2 h) _, norm_one]
    · rw [show c t = 0 from indicator_of_notMem (notMem_Ioi.2 h) _, norm_zero]
      exact zero_le_one
  have hop (k : ℕ) : Op y₀ (fun t y ξ ↦ c t * d k t y ξ) (u k) = Op y₀ (d k) (u k) := by
    funext x
    refine (vanishCloseLowActualOp_amp_smul y₀ c (d k) (u k) x).trans ?_
    rcases lt_or_ge 0 x.1 with h | h
    · rw [show c x.1 = 1 from indicator_of_mem (mem_Ioi.2 h) _, one_mul]
      rfl
    · have h₁ : Op y₀ (d k) (u k) x = 0 :=
        vanishCloseLowActualSymbolOp_eq_zero (d k) (t := x.1) (fun ξ ↦ hu₀ k _ h ξ) x.2
      rw [h₁]
      exact mul_eq_zero_of_right _ h₁
  obtain ⟨C, hC, hbd⟩ := exists_op_le (Λ := max 1 Λ) (M := 1 * M) hK hy₀ (by positivity) hη
    (zero_lt_one.trans_le (le_max_left _ _))
  have hlim : Tendsto (fun k ↦ √(2 * η ^ 2 * N ^ 2 + C * (e k * N)) + C * e k) atTop
      (𝓝 (√(2 * η ^ 2 * N ^ 2 + C * (0 * N)) + C * 0)) :=
    ((tendsto_const_nhds.add ((he.mul_const N).const_mul C)).sqrt).add (he.const_mul C)
  have hlt : √(2 * η ^ 2 * N ^ 2 + C * (0 * N)) + C * 0 < 2 * (η * N) + ε := by
    have h₁ : 2 * η ^ 2 * N ^ 2 + C * (0 * N) ≤ (2 * (η * N)) ^ 2 := by
      have : 0 ≤ η ^ 2 * N ^ 2 := by positivity
      have h₂ : (2 * (η * N)) ^ 2 = 4 * (η ^ 2 * N ^ 2) := by ring
      rw [h₂, zero_mul, mul_zero, add_zero]
      linarith only [this]
    have h₂ : √(2 * η ^ 2 * N ^ 2 + C * (0 * N)) ≤ 2 * (η * N) :=
      Real.sqrt_le_iff.2 ⟨by positivity, h₁⟩
    rw [mul_zero, add_zero]
    linarith only [h₂, hε]
  filter_upwards [hsmall, hlim.eventually_lt_const hlt] with k hk hk'
  rw [← hop k]
  exact (hbd ((hd k).const_mul hc hc₁) (fun t y ξ hξ ↦ by
    rcases lt_or_ge 0 t with h | h
    · rw [show c t = 1 from indicator_of_mem (mem_Ioi.2 h) _, one_mul]
      exact hk t h y ξ ((le_max_right _ _).trans hξ)
    · rw [show c t = 0 from indicator_of_notMem (notMem_Ioi.2 h) _, zero_mul, norm_zero]
      exact hη.le) (hub k) (hu k) (hue k)).mono hk'.le

/-- Lemma 8.11. If the symbols `d k` of order zero have a common bound and are at most `η` at high
frequencies, at positive times and at positions close to the ball of radius `r`, late in the
sequence, their forms are bounded by `2 η` times the squared norms, up to a small error, on forward
fields without mass at bounded frequencies which are localized in the ball. -/
theorem eventually_lowActual_local_form_le (hK : IsCompact K) (hy₀ : y₀ ∉ K) {r : ℝ} (hr : 0 < r)
    (hrK : closedBall (0 : Space) (r + 1) ⊆ K) {d : ℕ → Sym}
    (hd : ∀ k, VanishCloseLowActualSymbol K y₀ 0 M (d k))
    {η : ℝ} (hη : 0 < η) (hsmall : ∃ ρ > 0, ∃ Λ : ℝ, ∀ᶠ k in atTop, ∀ t > 0,
      ∀ y ∈ closedBall (0 : Space) (r + ρ), ∀ ξ, Λ ≤ ‖ξ‖ → ‖d k t y ξ‖ ≤ η)
    {u v : ℕ → FT → ℂ} {e : ℕ → ℝ} (hub : ∀ k, VanishCloseLowActualBounded (u k))
    (hu₀ : ∀ k, ∀ t ≤ 0, ∀ ξ, u k (t, ξ) = 0) (hu : ∀ k, Le 0 (u k) N) (hue : ∀ k, Le (-1) (u k) (e k))
    (he : Tendsto e atTop (𝓝 0))
    (hloc : ∀ φ : Space → ℝ, ContDiff ℝ ∞ φ → (∀ y ∉ K, φ y = 0) →
      (∀ y ∈ closedBall (0 : Space) r, φ y = 1) → ∃ C : ℝ, ∀ k,
        Le 0 (fun x ↦ Op y₀ (fun _ y _ ↦ (φ y : ℂ)) (u k) x - u k x) (C * e k))
    (hv : ∀ k, Le 0 (v k) N) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ‖⟪Op y₀ (d k) (u k), v k⟫ₗ‖ ≤ 2 * (η * N) * N + ε := by
  have hM : 0 ≤ M := (hd 0).nonneg
  have hN : 0 ≤ N := (hu 0).nonneg
  obtain ⟨ρ, hρ, Λ, hk⟩ := hsmall
  have hN₁ : 0 < N + 1 := by linarith only [hN]
  let ε₁ := ε / (2 * (N + 1))
  have hε₁ : 0 < ε₁ := by positivity
  -- the cutoff close to the ball
  let ρ' := min 1 ρ
  have hρ' : r < r + ρ' := lt_add_of_pos_right r (lt_min one_pos hρ)
  obtain ⟨hφs, -, hφ₀, hφ₂, hφ₁⟩ := graph_source_cutoff_spec hr hρ'
  let φ := graphSourceCutoff hr hρ'
  have hφρ {y : Space} (hy : y ∉ closedBall (0 : Space) (r + ρ')) : φ y = 0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦ hy (ball_subset_closedBall (hφ₀ h))
  have hφK (y : Space) (hy : y ∉ K) : φ y = 0 := hφρ fun h ↦ hy (hrK
    (closedBall_subset_closedBall (by linarith only [min_le_left (1 : ℝ) ρ]) h))
  obtain ⟨M₁, hM₁, hφS⟩ := exists_lowActual_position_symbol hK hy₀ hφs hφK
  obtain ⟨C, hC⟩ := hloc φ hφs hφK hφ₁
  let S : Sym := fun _ y _ ↦ (φ y : ℂ)
  have hdS (k : ℕ) : VanishCloseLowActualSymbol K y₀ 0 (2 ^ 14 * (M * M₁))
      fun t y ξ ↦ d k t y ξ * S t y ξ := by
    simpa only [add_zero] using (hd k).mul hφS
  have h₁ := eventually_lowActual_op_le hK hy₀ hdS (Λ := Λ) hη (hk.mono fun k hk t ht y ξ hξ ↦ by
    by_cases hy : y ∈ closedBall (0 : Space) (r + ρ')
    · have h := hk t ht y (closedBall_subset_closedBall
        (by linarith only [min_le_right (1 : ℝ) ρ]) hy) ξ hξ
      rw [norm_mul, Complex.norm_real]
      exact (mul_le_of_le_one_right (norm_nonneg _) (abs_le.2
        ⟨by linarith only [(hφ₂ y).1], (hφ₂ y).2⟩)).trans h
    · change ‖d k t y ξ * (φ y : ℂ)‖ ≤ η
      rw [hφρ hy, Complex.ofReal_zero, mul_zero, norm_zero]
      exact hη.le) hub hu₀ hu hue he (ε := ε₁) hε₁
  obtain ⟨C₂, hC₂, h₂⟩ := exists_lowActual_symbol_comp_bounded_le hK hy₀ (j := 0) (k := 0) (r := 0)
    (r' := -1) (M := M + M₁) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨C₃, hC₃, h₃⟩ := exists_lowActual_symbol_op_le hK hy₀ (j := 0) (r := 0) (r' := 0) hM
    (by norm_num) (by norm_num)
  have hlim : Tendsto (fun k ↦ (C₂ + C₃ * C) * e k) atTop (𝓝 0) := by
    simpa only [mul_zero] using he.const_mul (C₂ + C₃ * C)
  filter_upwards [h₁, hlim.eventually_lt_const hε₁] with k g₁ hk'
  have g₂ := h₂ ((hd k).mono (le_add_of_nonneg_right hM₁)) (hφS.mono (le_add_of_nonneg_left hM))
    (hub k) (hue k)
  have g₃ := h₃ (hd k) (hC k)
  -- the operator is fixed by the cutoff
  have hSb : VanishCloseLowActualBounded (Op y₀ S (u k)) := hφS.op_bounded hK hy₀ le_rfl (hub k)
  obtain ⟨D, -, hD⟩ := exists_lowActual_family hK hy₀ (j := 0) hM
  have hdiff : VanishCloseLowActualBounded fun x ↦ Op y₀ S (u k) x - u k x := by
    refine (congrArg VanishCloseLowActualBounded (funext fun x ↦ ?_)).mp
      (hSb.add ((hub k).smul (c := fun _ ↦ -1) measurable_const))
    ring
  have hadd (x : FT) : Op y₀ (d k) (Op y₀ S (u k)) x =
      Op y₀ (d k) (u k) x + Op y₀ (d k) (fun x ↦ Op y₀ S (u k) x - u k x) x :=
    (congrArg (fun v ↦ Op y₀ (d k) v x) (funext fun x ↦ by ring :
      Op y₀ S (u k) = fun x ↦ u k x + (Op y₀ S (u k) x - u k x))).trans
        (vanishCloseLowActualOp_add (hD (d k) (hd k)) (by norm_num) (hub k) hdiff x)
  have hall : Le 0 (Op y₀ (d k) (u k))
      (2 * (η * N) + ε₁ + C₂ * e k + C₃ * (C * e k)) := by
    refine (congrArg (Le 0 · _) (funext fun x ↦ ?_)).mp ((g₁.add g₂).sub g₃)
    rw [hadd]
    ring
  refine (norm_vanishCloseLowActualInner_le hall (by rw [neg_zero]; exact hv k)).trans ?_
  have h₅ : C₂ * e k + C₃ * (C * e k) = (C₂ + C₃ * C) * e k := by ring
  have h₆ : 2 * (η * N) + ε₁ + C₂ * e k + C₃ * (C * e k) ≤ 2 * (η * N) + 2 * ε₁ := by
    rw [add_assoc, h₅]
    linarith only [hk']
  have h₇ : 2 * ε₁ * N ≤ ε := by
    have h₈ : 2 * ε₁ * (N + 1) = ε := by
      dsimp only [ε₁]
      field_simp
    exact (mul_le_mul_of_nonneg_left (by linarith only) (by positivity)).trans_eq h₈
  refine (mul_le_mul_of_nonneg_right h₆ hN).trans ?_
  rw [add_mul]
  linarith only [h₇]

end NLW
