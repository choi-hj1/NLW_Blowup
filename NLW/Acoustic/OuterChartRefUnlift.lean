module

public import NLW.Acoustic.OuterChartRefControl
public import NLW.Acoustic.OuterChartRefScalar
import all NLW.Acoustic.OuterChartRefControl
import all NLW.Acoustic.OuterChartRefSupply
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Derivatives at fixed height from derivatives along the graphs

Section 4.4 and Section 6.3. The derivatives of a potential on the chart at fixed height, at a point
of a graph, are bounded by the derivatives of its restriction to the graphs, with a loss of `ε⁻²`
for each derivative. The speed of the graphs is at least `1 / 2`. -/

public section

open Set
open scoped BigOperators ContDiff Topology

namespace NLW

variable {ε : ℝ} {O : OuterProfile} {g : OuterChartPoint → ℝ} {ζ : OuterChartPoint}

/-- Words of functions which agree near a point. -/
theorem outerChartRef_word_congr {δ : Option BootLetter → OuterChartPoint} {f f' : OuterChartPoint → ℝ}
    (h : f =ᶠ[𝓝 ζ] f') (u : List (Option BootLetter)) :
    outerChartWord δ u f =ᶠ[𝓝 ζ] outerChartWord δ u f' := by
  induction u with
  | nil => exact h
  | cons l u ih =>
    filter_upwards [ih.fderiv (𝕜 := ℝ)] with z hz
    exact congrArg (fun T : OuterChartPoint →L[ℝ] ℝ ↦ T (δ l)) hz

/-- A speed which is at least `1 / 2` at a point agrees near the point with one which is positive
everywhere. -/
private theorem exists_positive_speed {d : OuterChartPoint → ℝ} (hd : ContDiff ℝ ∞ d) (h : 1 / 2 ≤ d ζ) :
    ∃ d' : OuterChartPoint → ℝ, ContDiff ℝ ∞ d' ∧ (∀ z, d' z ≠ 0) ∧ d' =ᶠ[𝓝 ζ] d := by
  let θ : OuterChartPoint → ℝ := fun z ↦ Real.smoothTransition (8 * (d z - 1 / 4))
  have hθ : ContDiff ℝ ∞ θ :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul (hd.sub contDiff_const))
  refine ⟨fun z ↦ d z * θ z + (1 - θ z), (hd.mul hθ).add (contDiff_const.sub hθ), fun z ↦ ?_, ?_⟩
  · have h₀ : 0 ≤ θ z := Real.smoothTransition.nonneg _
    have h₁ : θ z ≤ 1 := Real.smoothTransition.le_one _
    rcases le_or_gt (d z) (1 / 4) with hz | hz
    · have : θ z = 0 := Real.smoothTransition.zero_of_nonpos (by linarith only [hz])
      change d z * θ z + (1 - θ z) ≠ 0
      rw [this]
      norm_num
    · have h₂ : 0 ≤ (d z - 1 / 4) * θ z := mul_nonneg (by linarith only [hz]) h₀
      have : 0 < d z * θ z + (1 - θ z) := by linarith only [h₂, h₁]
      exact this.ne'
  · have hc : ∀ᶠ z in 𝓝 ζ, 3 / 8 < d z :=
      hd.continuous.continuousAt.eventually_const_lt (by linarith only [h])
    filter_upwards [hc] with z hz
    have : θ z = 1 := Real.smoothTransition.one_of_one_le (by linarith only [hz])
    change d z * θ z + (1 - θ z) = d z
    rw [this]
    ring

private theorem tame_congr {n : ℕ} {C : ℝ} {f f' : OuterChartPoint → ℝ} (h : IsTameAt n ε 1 C f ζ)
    (he : f' =ᶠ[𝓝 ζ] f) : IsTameAt n ε 1 C f' ζ := by
  intro u hu
  rw [(outerChartRef_word_congr he u).self_of_nhds]
  exact h u hu

private theorem tame_const_mul {n : ℕ} {C c : ℝ} {f : OuterChartPoint → ℝ} (hf : ContDiff ℝ ∞ f)
    (h : IsTameAt n ε 1 C f ζ) (hc : |c| ≤ 1) : IsTameAt n ε 1 C (fun z ↦ c * f z) ζ := by
  have key (u : List (Option BootLetter)) (hu : u.length ≤ n) :
      |outerChartWord (outerChartLetter ε) u (fun z ↦ c * f z) ζ| ≤ C := by
    rw [outerChartWord_const_mul c hf, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hc).trans (h u hu).1
  exact fun u hu ↦ ⟨key u hu, fun _ ↦ (key u hu).trans_eq (mul_one C).symm⟩

private theorem weight_one (u : List (Option BootLetter)) : outerChartRefWeight 1 1 u = 1 := by
  induction u with
  | nil => rfl
  | cons j u ih => cases j <;> simp only [outerChartRefWeight, ih, one_mul]

/-- The first derivatives at fixed height on the graphs. -/
private theorem letters_on_graph (hO : O.Smooth) (hg : ContDiff ℝ ∞ g) (z : OuterChartPoint) :
    outerChartTime (fun z ↦ g (O.graphPoint ε z)) z = -O.d ε z * outerChartTime g (O.graphPoint ε z) ∧
      ∀ j, outerChartSpace j (fun z ↦ g (O.graphPoint ε z)) z = outerChartSpace j g (O.graphPoint ε z) +
        ε ^ 2 * outerChartSpace j O.Q z * outerChartTime g (O.graphPoint ε z) := by
  have hH : ContDiff ℝ ∞ (O.height ε) := outerChartRef_contDiff_height hO
  have hgp : HasFDerivAt (O.graphPoint ε) ((fderiv ℝ (O.height ε) z).prod
      (ContinuousLinearMap.snd ℝ ℝ InwardTraceParameters)) z :=
    (hH.differentiable (by simp) z).hasFDerivAt.prodMk hasFDerivAt_snd
  have h₁ := ((hg.differentiable (by simp) (O.graphPoint ε z)).hasFDerivAt.comp z hgp).fderiv
  have h₂ (V : OuterChartPoint) : fderiv ℝ (fun z ↦ g (O.graphPoint ε z)) z V =
      fderiv ℝ g (O.graphPoint ε z) (fderiv ℝ (O.height ε) z V, V.2) :=
    congrArg (fun T : OuterChartPoint →L[ℝ] ℝ ↦ T V) h₁
  have h₃ (a : ℝ) (Y : InwardTraceParameters) : ((a, Y) : OuterChartPoint) =
      a • ((1, 0) : OuterChartPoint) + (0, Y) := Prod.ext (by simp) (by simp)
  constructor
  · change fderiv ℝ (fun z ↦ g (O.graphPoint ε z)) z (1, 0) = _
    have h₄ : fderiv ℝ (O.height ε) z (1, 0) = -O.d ε z := outerChartRef_time_height hO z
    rw [h₂, h₄, h₃, map_add, map_smul, smul_eq_mul]
    change _ + fderiv ℝ g _ (0 : OuterChartPoint) = _
    rw [map_zero, add_zero]
    rfl
  · intro j
    change fderiv ℝ (fun z ↦ g (O.graphPoint ε z)) z (0, outerChartDirection j) = _
    have h₄ : fderiv ℝ (O.height ε) z (0, outerChartDirection j) = ε ^ 2 * outerChartSpace j O.Q z :=
      outerChartRef_dir_height hO (outerChartDirection j) z
    rw [h₂, h₄, h₃, map_add, map_smul, smul_eq_mul, add_comm]
    rfl

/-- Derivatives at fixed height at a point of a graph from derivatives along the graphs. The
constant depends on the order `n` and on the bound `C` of the profile only. -/
theorem exists_outerChartRef_unlift (n : ℕ) {C : ℝ} (hC : 0 ≤ C) : ∃ K ≥ (1 : ℝ), ∀ {ε B : ℝ} {O : OuterProfile}
    {g : OuterChartPoint → ℝ} {ζ : OuterChartPoint}, 0 < ε → ε ≤ 1 → O.Smooth → 1 / 2 ≤ O.d ε ζ →
    IsTameAt n ε 1 C (O.d ε) ζ → (∀ j, IsTameAt n ε 1 C (outerChartSpace j O.Q) ζ) → ContDiff ℝ ∞ g →
    IsTameAt n ε 1 B (fun z ↦ g (O.graphPoint ε z)) ζ →
    OuterChartRefBounded 1 1 n (K * (ε⁻¹ ^ (2 * n) * B)) g (O.graphPoint ε ζ) := by
  induction n with
  | zero =>
    refine ⟨1, le_rfl, ?_⟩
    intro ε B O g ζ _ _ _ _ _ _ hg h
    refine ⟨hg, fun u hu ↦ ?_⟩
    obtain rfl := List.length_eq_zero_iff.mp (Nat.le_zero.mp hu)
    have h₁ := (h [] le_rfl).1
    simpa [outerChartRefWeight] using h₁
  | succ n ih =>
    obtain ⟨K, hK, ih⟩ := ih
    have hK₀ := zero_le_one.trans hK
    let Kd := tameInverse (1 / 2) C n
    have hKd : 0 ≤ Kd := tameInverse_nonneg (by norm_num) hC n
    let a := 2 ^ n * (Kd * 1)
    let b := 1 + 2 ^ n * (C * a)
    have ha : 0 ≤ a := by positivity
    have hb : 0 ≤ b := by positivity
    refine ⟨K * (a + b) + 1, by linarith only [mul_nonneg hK₀ (add_nonneg ha hb)], ?_⟩
    intro ε B O g ζ hε hε₁ hO hd hdC hQC hg h
    have hB : 0 ≤ B := h.nonneg
    have hεi : 1 ≤ ε⁻¹ := (one_le_inv₀ hε).mpr hε₁
    have hεi₀ := zero_le_one.trans hεi
    have hgp : ContDiff ℝ ∞ (O.graphPoint ε) := OuterProfile.contDiff_graphPoint hO.Q
    have hF : ContDiff ℝ ∞ (fun z ↦ g (O.graphPoint ε z)) := hg.comp hgp
    have hds : ContDiff ℝ ∞ (O.d ε) := OuterProfile.Smooth.d hO
    obtain ⟨d', hd's, hd'₀, hd'⟩ := exists_positive_speed hds hd
    have low {f : OuterChartPoint → ℝ} {D : ℝ} (hf : IsTameAt (n + 1) ε 1 D f ζ) : IsTameAt n ε 1 D f ζ :=
      fun u hu ↦ hf u (hu.trans (Nat.le_succ n))
    have t₁ : IsTameAt n ε 1 (ε⁻¹ ^ 2 * B) (outerChartTime fun z ↦ g (O.graphPoint ε z)) ζ := by
      refine isTameAt_time hF hε.ne' fun u hu _ ↦ (h u hu).1.trans (le_of_eq ?_)
      field_simp
    have t₂ : IsTameAt n ε 1 Kd (fun z ↦ (d' z)⁻¹) ζ :=
      (tame_congr (low hdC) hd').inv (by norm_num) hd's hd'₀ (by
        rw [hd'.self_of_nhds]
        exact hd.trans (le_abs_self _)) zero_le_one
    have hT : ContDiff ℝ ∞ (outerChartTime fun z ↦ g (O.graphPoint ε z)) := contDiff_outerChartTime hF
    have hinv : ContDiff ℝ ∞ fun z ↦ (d' z)⁻¹ := hd's.inv hd'₀
    -- The derivative in the height.
    have t₃ : IsTameAt n ε 1 (a * (ε⁻¹ ^ 2 * B)) (fun z ↦ outerChartTime g (O.graphPoint ε z)) ζ := by
      have h₁ := tame_const_mul (c := -1) (hinv.mul hT) (t₂.mul t₁ hinv hT zero_le_one) (by simp)
      refine tame_congr (h₁.mono zero_le_one (le_of_eq (by simp only [a]; ring))) ?_
      filter_upwards [hd'] with z hz
      have h₂ : O.d ε z ≠ 0 := hz ▸ hd'₀ z
      rw [(letters_on_graph (ε := ε) hO hg z).1, hz]
      field_simp
    have hG : ContDiff ℝ ∞ (fun z ↦ outerChartTime g (O.graphPoint ε z)) := (contDiff_outerChartTime hg).comp hgp
    -- The spatial derivatives.
    have t₄ (j : BootLetter) : IsTameAt n ε 1 (b * (ε⁻¹ ^ 2 * B))
        (fun z ↦ outerChartSpace j g (O.graphPoint ε z)) ζ := by
      have h₁ : IsTameAt n ε 1 B (outerChartSpace j fun z ↦ g (O.graphPoint ε z)) ζ := by
        have key (u : List (Option BootLetter)) (hu : u.length ≤ n) :
            |outerChartWord (outerChartLetter ε) u (outerChartSpace j fun z ↦ g (O.graphPoint ε z)) ζ| ≤ B := by
          have h₂ := (h (u ++ [some j]) (by simpa using hu)).1
          rw [outerChartWord_append] at h₂
          exact h₂
        exact fun u hu ↦ ⟨key u hu, fun _ ↦ (key u hu).trans_eq (mul_one B).symm⟩
      have hQ : ContDiff ℝ ∞ (outerChartSpace j O.Q) := contDiff_outerChartSpace hO.Q j
      have hFj : ContDiff ℝ ∞ (outerChartSpace j fun z ↦ g (O.graphPoint ε z)) := contDiff_outerChartSpace hF j
      have h₂ := tame_const_mul (c := -ε ^ 2) (hQ.mul hG) ((low (hQC j)).mul t₃ hQ hG zero_le_one) (by
        rw [abs_neg, abs_of_nonneg (sq_nonneg ε)]
        exact pow_le_one₀ hε.le hε₁)
      have h₃ := h₁.add h₂ hFj (contDiff_const.mul (hQ.mul hG))
      refine tame_congr (h₃.mono zero_le_one ?_) (Filter.Eventually.of_forall fun z ↦ ?_)
      · have : B ≤ ε⁻¹ ^ 2 * B := le_mul_of_one_le_left hB (one_le_pow₀ hεi)
        simp only [b]
        linarith only [this]
      · have h₄ := (letters_on_graph (ε := ε) hO hg z).2 j
        change outerChartSpace j g (O.graphPoint ε z) = outerChartSpace j (fun z ↦ g (O.graphPoint ε z)) z +
          -ε ^ 2 * (outerChartSpace j O.Q z * outerChartTime g (O.graphPoint ε z))
        rw [h₄]
        ring
    have hB' : 0 ≤ ε⁻¹ ^ 2 * B := by positivity
    have total (l : Option BootLetter) : IsTameAt n ε 1 ((a + b) * (ε⁻¹ ^ 2 * B))
        (fun z ↦ inwardTraceDirectional (outerScaledLetter 1 l) g (O.graphPoint ε z)) ζ := by
      rcases l with _ | j
      · exact t₃.mono zero_le_one (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hb) hB')
      · exact (t₄ j).mono zero_le_one (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left ha) hB')
    have hp : 0 ≤ ε⁻¹ ^ (2 * (n + 1)) * B := by positivity
    have hKab : 0 ≤ K * (a + b) := mul_nonneg hK₀ (add_nonneg ha hb)
    refine ⟨hg, fun u hu ↦ ?_⟩
    rw [weight_one, one_mul]
    rcases List.eq_nil_or_concat u with rfl | ⟨v, l, rfl⟩
    · have h₁ : B ≤ ε⁻¹ ^ (2 * (n + 1)) * B := le_mul_of_one_le_left hB (one_le_pow₀ hεi)
      exact ((h [] (Nat.zero_le _)).1.trans h₁).trans (le_mul_of_one_le_left hp (by linarith only [hKab]))
    · rw [List.concat_eq_append] at hu ⊢
      rw [outerChartWord_append]
      have hl : ContDiff ℝ ∞ (inwardTraceDirectional (outerScaledLetter 1 l) g) :=
        contDiff_inwardTraceDirectional hg _
      have h₁ := (ih hε hε₁ hO hd (low hdC) (fun j ↦ low (hQC j)) hl (total l)).word v (by simpa using hu)
      rw [weight_one, one_mul] at h₁
      refine h₁.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hp))
      rw [show 2 * (n + 1) = 2 * n + 2 from by ring, pow_add]
      ring

end NLW
