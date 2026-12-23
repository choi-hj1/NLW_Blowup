module

public import NLW.Acoustic.OuterChartRefClass
public import NLW.Acoustic.OuterChartRefLower
import all NLW.Acoustic.OuterDampingAmbient
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The entries of the outgoing matrices as functions on the slab

Section 6.2, Step 1 of the proof of Proposition 6.3: at the reference the functions `Y₀
- 1 / ε`, `b₁ - 1 / (2 ε)` and `Y_i` for `i ≥ 1` are bounded with their derivatives. The entries of
the fluxes over a general graph are constants of size `ε⁻¹` plus functions with small weighted words
of positive order. -/

public section

open Filter Set Matrix
open scoped ContDiff Topology

namespace NLW

local notation "E" => (ℝ × ℝ) × Space
local notation "MixedLetter" => AcousticMixedLetter
local notation "ω" => mixedWordWeight

/-- A constant of size at most `B` plus a function of the class. -/
@[expose] def OuterChartRefNear (J lam tau η : ℝ) (M : ℕ) (C B : ℝ) (f : ℝ × E → ℝ) (q : ℝ × E) : Prop :=
  ∃ c : ℝ, |c| ≤ B ∧ OuterChartRefTame J lam tau η M C (fun z ↦ f z - c) q

variable {J lam tau η C D B : ℝ} {M : ℕ} {f g : ℝ × E → ℝ} {q : ℝ × E}

theorem OuterChartRefTame.near (h : OuterChartRefTame J lam tau η M C f q) (hB : 0 ≤ B) :
    OuterChartRefNear J lam tau η M C B f q :=
  ⟨0, by rwa [abs_zero], h.congr (Eventually.of_forall fun _ ↦ sub_zero _)⟩

namespace OuterChartRefNear

theorem const (hη : 0 ≤ η) (hC : 0 ≤ C) {c : ℝ} (hc : |c| ≤ B) :
    OuterChartRefNear J lam tau η M C B (fun _ ↦ c) q := by
  refine ⟨c, hc, ?_⟩
  have h := (OuterChartRefTame.const (J := J) (lam := lam) (tau := tau) (M := M) (q := q) hη 0).mono hη
    (by rwa [abs_zero] : |(0 : ℝ)| ≤ C)
  exact h.congr (Eventually.of_forall fun _ ↦ sub_self _)

theorem congr (h : OuterChartRefNear J lam tau η M C B f q) (he : g =ᶠ[𝓝 q] f) :
    OuterChartRefNear J lam tau η M C B g q := by
  obtain ⟨c, hc, h⟩ := h
  exact ⟨c, hc, h.congr (he.mono fun z hz ↦ by simp only [hz])⟩

theorem mono {B' : ℝ} (h : OuterChartRefNear J lam tau η M C B f q) (hη : 0 ≤ η) (hC : C ≤ D) (hB : B ≤ B') :
    OuterChartRefNear J lam tau η M D B' f q := by
  obtain ⟨c, hc, h⟩ := h
  exact ⟨c, hc.trans hB, h.mono hη hC⟩

/-- The value and the words of positive order. -/
theorem bounds (h : OuterChartRefNear J lam tau η M C B f q) :
    |f q| ≤ B + C ∧ ∀ w : List MixedLetter, 0 < w.length → w.length ≤ M →
      ω lam tau w * |dampingAmbientWord J f w q| ≤ C * η := by
  obtain ⟨c, hc, h⟩ := h
  constructor
  · have h₁ := abs_add_le c (f q - c)
    rw [add_sub_cancel] at h₁
    linarith only [h₁, hc, h.value]
  · intro w hw₀ hw
    have e : (fun z ↦ f z) = fun z ↦ c + (f z - c) • (1 : ℝ) := funext fun z ↦ by
      rw [smul_eq_mul, mul_one, add_sub_cancel]
    have h₁ := outerSlowWord_affine (J := J) h.smooth c (1 : ℝ) w
    rw [← e, ite_eq_right (List.ne_nil_of_length_pos hw₀), zero_add, smul_eq_mul, mul_one] at h₁
    rw [h₁]
    exact h.word w hw₀ hw

theorem smooth (h : OuterChartRefNear J lam tau η M C B f q) : ∀ᶠ z in 𝓝 q, ContDiffAt ℝ ∞ f z := by
  obtain ⟨c, -, h⟩ := h
  refine h.smooth.mono fun z hz ↦ ?_
  have h₁ := hz.add (contDiffAt_const (c := c))
  simpa using h₁

theorem add {B' : ℝ} (hf : OuterChartRefNear J lam tau η M C B f q)
    (hg : OuterChartRefNear J lam tau η M D B' g q) (hl : 0 < lam) (ht : 0 < tau) :
    OuterChartRefNear J lam tau η M (C + D) (B + B') (fun z ↦ f z + g z) q := by
  obtain ⟨c, hc, h⟩ := hf
  obtain ⟨c', hc', h'⟩ := hg
  exact ⟨c + c', (abs_add_le _ _).trans (add_le_add hc hc'),
    (h.add h' hl ht).congr (Eventually.of_forall fun z ↦ by ring)⟩

end OuterChartRefNear

/-- The scalar functions of the matrices over a general graph at a point `e`, in normalized form:
the speed is `1 + ε d₁`, the slopes are `ε² g₁`. -/
structure OuterChartRefScalars (J lam tau η : ℝ) (M : ℕ) (ε C : ℝ) (A d : ℝ × E → ℝ)
    (g : ℝ × E → Fin 3 → ℝ) (Yb : ℝ × E → Fin 4 → ℝ) (d₁ : ℝ × E → ℝ) (g₁ : Fin 3 → ℝ × E → ℝ)
    (e : ℝ × E) : Prop where
  time : OuterChartRefTame J lam tau η M C A e
  speed_eq : ∀ᶠ z in 𝓝 e, d z = 1 + ε * d₁ z
  speed : OuterChartRefTame J lam tau η M C d₁ e
  slope_eq : ∀ j, ∀ᶠ z in 𝓝 e, g z j = ε ^ 2 * g₁ j z
  slope : ∀ j, OuterChartRefTame J lam tau η M C (g₁ j) e
  weight : ∀ i, OuterChartRefTame J lam tau η M C (fun z ↦ Yb z i) e

variable {ε : ℝ} {A d : ℝ × E → ℝ} {b : ℝ × E → Fin 3 → ℝ} {Yb : ℝ × E → Fin 4 → ℝ} {d₁ : ℝ × E → ℝ}
  {g₁ : Fin 3 → ℝ × E → ℝ} {e : ℝ × E}

/-- The entries of the modified matrix. -/
theorem OuterChartRefScalars.modified (h : OuterChartRefScalars J lam tau η M ε C A d b Yb d₁ g₁ e)
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hη : 0 ≤ η) (i j : Fin 4) :
    ∃ (c : ℝ) (U : ℝ × E → ℝ), (c = 0 ∨ i = j ∧ c = if i = 0 then 2 else 1) ∧
      OuterChartRefTame J lam tau η M C U e ∧
      ∀ᶠ z in 𝓝 e, outerChartRefModified ε (A z) (b z) i j = c + ε ^ 2 * U z := by
  have hC := h.time.nonneg
  have hz : OuterChartRefTame J lam tau η M C (fun _ ↦ (0 : ℝ)) e :=
    (OuterChartRefTame.const hη 0).mono hη (by rwa [abs_zero])
  have hA : OuterChartRefTame J lam tau η M C (fun z ↦ -ε ^ 2 * A z) e :=
    (h.time.const_mul (-ε ^ 2)).mono hη (by
      rw [abs_neg, abs_of_nonneg (sq_nonneg ε)]
      exact mul_le_of_le_one_left hC (pow_le_one₀ hε.le hε₁))
  have hg (j : Fin 3) : OuterChartRefTame J lam tau η M C (fun z ↦ -(ε / 2) * g₁ j z) e :=
    ((h.slope j).const_mul (-(ε / 2))).mono hη (by
      rw [abs_neg, abs_of_nonneg (by positivity)]
      exact mul_le_of_le_one_left hC (by linarith only [hε₁]))
  have hgz (j : Fin 3) : ∀ᶠ z in 𝓝 e, -(ε * b z j) / 2 = 0 + ε ^ 2 * (-(ε / 2) * g₁ j z) :=
    (h.slope_eq j).mono fun z hz ↦ by rw [hz]; ring
  have h₀ (c : ℝ) : ∀ᶠ _ in 𝓝 e, c = c + ε ^ 2 * 0 := Eventually.of_forall fun _ ↦ by ring
  fin_cases i <;> fin_cases j
  · exact ⟨2, _, Or.inr ⟨rfl, by simp⟩, hA, Eventually.of_forall fun z ↦ by
      change 2 - A z * ε ^ 4 = _
      ring⟩
  · exact ⟨0, _, Or.inl rfl, hg 0, hgz 0⟩
  · exact ⟨0, _, Or.inl rfl, hg 1, hgz 1⟩
  · exact ⟨0, _, Or.inl rfl, hg 2, hgz 2⟩
  · exact ⟨0, _, Or.inl rfl, hg 0, hgz 0⟩
  · exact ⟨1, _, Or.inr ⟨rfl, by simp⟩, hz, h₀ 1⟩
  · exact ⟨0, _, Or.inl rfl, hz, h₀ 0⟩
  · exact ⟨0, _, Or.inl rfl, hz, h₀ 0⟩
  · exact ⟨0, _, Or.inl rfl, hg 1, hgz 1⟩
  · exact ⟨0, _, Or.inl rfl, hz, h₀ 0⟩
  · exact ⟨1, _, Or.inr ⟨rfl, by simp⟩, hz, h₀ 1⟩
  · exact ⟨0, _, Or.inl rfl, hz, h₀ 0⟩
  · exact ⟨0, _, Or.inl rfl, hg 2, hgz 2⟩
  · exact ⟨0, _, Or.inl rfl, hz, h₀ 0⟩
  · exact ⟨0, _, Or.inl rfl, hz, h₀ 0⟩
  · exact ⟨1, _, Or.inr ⟨rfl, by simp⟩, hz, h₀ 1⟩

/-- The speed belongs to the class. -/
theorem OuterChartRefScalars.speed_tame (h : OuterChartRefScalars J lam tau η M ε C A d b Yb d₁ g₁ e)
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hη : 0 ≤ η) (hl : 0 < lam) (ht : 0 < tau) :
    OuterChartRefTame J lam tau η M (1 + C) d e := by
  have h₁ : OuterChartRefTame J lam tau η M C (fun z ↦ ε * d₁ z) e := (h.speed.const_mul ε).mono hη (by
    rw [abs_of_pos hε]
    exact mul_le_of_le_one_left h.speed.nonneg hε₁)
  have h₂ := (OuterChartRefTame.const (J := J) (lam := lam) (tau := tau) (M := M) (q := e) hη 1).add h₁ hl ht
  rw [abs_one] at h₂
  exact h₂.congr h.speed_eq

/-- Section 6.2, Step 1 of the proof of Proposition 6.3: the entries of the fluxes over a general
graph are constants of size `2 ε⁻¹` plus functions of the class. -/
theorem OuterChartRefScalars.flux (h : OuterChartRefScalars J lam tau η M ε C A d b Yb d₁ g₁ e)
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hη : 0 ≤ η) (hη₁ : η ≤ 1) (hl : 0 < lam) (ht : 0 < tau)
    (k : Fin 4) (i j : Fin 6) :
    OuterChartRefNear J lam tau η M (C + 2 ^ M * (2 ^ M * ((1 + C) * C)) + 2 ^ M * ((1 + C) * C)) (2 * ε⁻¹)
      (fun z ↦ finiteGraphPotentialPrincipal ε (ε ^ 4) (A z) (d z / (2 * ε))
        (outerChartRefTransport ε (d z) (b z)) (outerChartRefModified ε (A z) (b z)) k i j) e := by
  have hC := h.time.nonneg
  have hd := h.speed_tame hε hε₁ hη hl ht
  have hεi : 1 ≤ ε⁻¹ := (one_le_inv₀ hε).mpr hε₁
  set K := 2 ^ M * ((1 + C) * C) with hK
  have hK₀ : 0 ≤ K := by positivity
  have h2 : (1 : ℝ) ≤ 2 ^ M := one_le_pow₀ one_le_two
  have hKK : K ≤ 2 ^ M * K := le_mul_of_one_le_left hK₀ h2
  have hzero : OuterChartRefNear J lam tau η M (C + 2 ^ M * K + K) (2 * ε⁻¹) (fun _ ↦ (0 : ℝ)) e :=
    .const hη (by positivity) (by rw [abs_zero]; positivity)
  -- Products with the speed.
  have hprod {U : ℝ × E → ℝ} (hU : OuterChartRefTame J lam tau η M C U e) {c : ℝ} (hc : |c| ≤ 1) :
      OuterChartRefTame J lam tau η M K (fun z ↦ c * (d z * U z)) e :=
    ((hd.mul hU hl ht hη hη₁).const_mul c).mono hη (mul_le_of_le_one_left hK₀ hc)
  -- An entry of the modified matrix times `-b₁` and a weight at most one.
  have hblock (i j : Fin 4) {v : ℝ} (hv : 0 ≤ v) (hv₁ : v ≤ 1) :
      OuterChartRefNear J lam tau η M (C + 2 ^ M * K + K) (2 * ε⁻¹) (fun z ↦
        -(d z / (2 * ε)) * (v * outerChartRefModified ε (A z) (b z) i j)) e := by
    obtain ⟨c, U, hc, hU, he⟩ := h.modified hε hε₁ hη i j
    have hc₂ : |c| ≤ 2 := by
      rcases hc with rfl | ⟨-, rfl⟩
      · norm_num
      · split_ifs <;> norm_num
    have hvc : |v * c| ≤ 2 := by
      rw [abs_mul, abs_of_nonneg hv]
      exact (mul_le_mul hv₁ hc₂ (abs_nonneg _) zero_le_one).trans_eq (one_mul 2)
    have h₁ : OuterChartRefTame J lam tau η M C (fun z ↦ -(v * c / 2) * d₁ z) e :=
      (h.speed.const_mul _).mono hη (mul_le_of_le_one_left hC (by
        rw [abs_neg, abs_div, abs_two]
        linarith only [hvc]))
    have h₂ := hprod hU (c := -(v * ε / 2)) (by
      rw [abs_neg, abs_of_nonneg (by positivity)]
      have := mul_le_mul hv₁ hε₁ hε.le zero_le_one
      linarith only [this])
    refine ⟨-(v * c / (2 * ε)), ?_, ((h₁.add h₂ hl ht).mono hη (by linarith only [hKK, hK₀])).congr ?_⟩
    · rw [abs_neg, abs_div, abs_of_pos (by positivity : 0 < 2 * ε), div_le_iff₀ (by positivity)]
      calc |v * c| ≤ 2 := hvc
        _ ≤ 2 * ε⁻¹ * (2 * ε) := by
          have : 2 * ε⁻¹ * (2 * ε) = 4 := by field_simp; norm_num
          rw [this]
          norm_num
    · filter_upwards [he, h.speed_eq] with z hz hz'
      rw [hz, hz']
      field_simp
      ring
  refine Fin.cases hzero (fun i ↦ Fin.cases ?_ (fun j ↦ ?_) j) i
  · exact hzero.congr (Eventually.of_forall fun z ↦ by
      refine Fin.cases rfl (fun i ↦ rfl) i)
  refine Fin.cases (Fin.cases ?_ (fun j ↦ ?_) j) (fun i ↦ Fin.cases ?_ (fun j ↦ ?_) j) i
  · -- The transport.
    have hA₂ : OuterChartRefTame J lam tau η M K (fun z ↦ -(ε ^ 3 / 2) * (d z * A z)) e :=
      hprod h.time (by
        rw [abs_neg, abs_of_nonneg (by positivity)]
        have := pow_le_one₀ (n := 3) hε.le hε₁
        linarith only [this])
    refine Fin.cases ?_ (fun j ↦ ?_) k
    · refine ⟨ε⁻¹, by rw [abs_of_pos (inv_pos.mpr hε)]; linarith only [hεi],
        ((h.speed.add hA₂ hl ht).mono hη (by linarith only [hKK, hK₀])).congr ?_⟩
      filter_upwards [h.speed_eq] with z hz
      change d z * ε⁻¹ - A z * ε ^ 4 * (d z / (2 * ε)) * finiteGraphE0 0 - ε⁻¹ = _
      rw [show finiteGraphE0 0 = 1 from rfl, hz]
      field_simp
      ring
    · refine ((hprod (h.slope j) (c := -(1 / 2)) (by norm_num)).near (B := 2 * ε⁻¹)
        (by positivity)).mono hη (by linarith only [hC, hKK, hK₀]) le_rfl |>.congr ?_
      filter_upwards [h.slope_eq j] with z hz
      change -(d z * b z j) / (2 * ε ^ 2) - A z * ε ^ 4 * (d z / (2 * ε)) * finiteGraphE0 j.succ = _
      rw [show finiteGraphE0 j.succ = 0 from rfl, hz]
      field_simp
      ring
  · refine (hblock k j (v := finiteGraphWeight ε k) ?_ ?_).congr (Eventually.of_forall fun z ↦ ?_)
    · unfold finiteGraphWeight
      split_ifs <;> positivity
    · unfold finiteGraphWeight
      split_ifs
      · exact pow_le_one₀ hε.le hε₁
      · exact le_rfl
    · change -(d z / (2 * ε)) * (finiteGraphJ ε * outerChartRefModified ε (A z) (b z)) k j = _
      rw [finiteGraphJ, Matrix.diagonal_mul]
  · refine (hblock i k (v := finiteGraphWeight ε k) ?_ ?_).congr (Eventually.of_forall fun z ↦ ?_)
    · unfold finiteGraphWeight
      split_ifs <;> positivity
    · unfold finiteGraphWeight
      split_ifs
      · exact pow_le_one₀ hε.le hε₁
      · exact le_rfl
    · change -(d z / (2 * ε)) * (outerChartRefModified ε (A z) (b z) * finiteGraphJ ε) i k = _
      rw [finiteGraphJ, Matrix.mul_diagonal]
      ring
  · by_cases hk : k = 0
    · subst hk
      obtain ⟨c, U, hc, hU, he⟩ := h.modified hε hε₁ hη i j
      have hc₂ : |c| ≤ 2 := by
        rcases hc with rfl | ⟨-, rfl⟩
        · norm_num
        · split_ifs <;> norm_num
      have hε3 : ε ^ 3 ≤ 1 := pow_le_one₀ hε.le hε₁
      have h₁ : OuterChartRefTame J lam tau η M C (fun z ↦ (ε ^ 4 * c / 2) * d₁ z) e :=
        (h.speed.const_mul _).mono hη (mul_le_of_le_one_left hC (by
          rw [abs_div, abs_two, abs_mul, abs_of_nonneg (by positivity)]
          have := mul_le_mul (pow_le_one₀ (n := 4) hε.le hε₁) hc₂ (abs_nonneg _) zero_le_one
          linarith only [this]))
      have h₂ := hprod hU (c := ε ^ 5 / 2) (by
        rw [abs_of_nonneg (by positivity)]
        have := pow_le_one₀ (n := 5) hε.le hε₁
        linarith only [this])
      refine ⟨ε ^ 3 * c / 2, ?_, ((h₁.add h₂ hl ht).mono hη (by linarith only [hKK, hK₀])).congr ?_⟩
      · rw [abs_div, abs_two, abs_mul, abs_of_nonneg (by positivity)]
        have := mul_le_mul hε3 hc₂ (abs_nonneg _) zero_le_one
        linarith only [this, hεi]
      · filter_upwards [he, h.speed_eq] with z hz hz'
        change ε ^ 4 * (d z / (2 * ε)) * outerChartRefModified ε (A z) (b z) i j - _ = _
        rw [hz, hz']
        field_simp
        ring
    · refine hzero.congr (Eventually.of_forall fun z ↦ ?_)
      change (if k = 0 then _ else (0 : ℝ)) = 0
      rw [ite_eq_right hk]

end NLW
