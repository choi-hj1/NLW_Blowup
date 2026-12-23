module

public import NLW.Acoustic.FinitePhysicalMixedTame
public import NLW.Acoustic.FinitePhysicalCapNorms
public import NLW.Acoustic.OutgoingFullSlab

/-! # Outgoing high-order prefix estimates

Section 4.4. The ordered mass tail retains the multiplicity of the single time letter on the
coefficient. Weighted Cauchy–Schwarz converts a resolved cap bulk into the scalar damped energy
estimate. The spacetime version uses the induction in spatial degree.
-/

public section

namespace NLW

open Function MeasureTheory Set
open scoped BigOperators

local notation "X" => OuterTorus × UnitSphere
local notation "μ" => outerTransverseMeasure
local notation "Letter" => ShiftedAcousticTangentialLetter
local notation "Mixed" => AcousticMixedLetter
local notation "WordL2" => L2Array (Fin 6) outerTransverseMeasure

private theorem outgoingHighPrefix_sum_empty_split (v : List Mixed) (f : List Mixed → ℝ) :
    ((graphWordSplits v).map
      (fun p => if p.1 = [] then f p.2 else 0)).sum = f v := by
  induction v generalizing f with
  | nil => simp [graphWordSplits]
  | cons i v ih =>
    simp [graphWordSplits, List.map_map, Function.comp_def]
    exact ih (fun p => f (i :: p))

private theorem outgoingHighPrefix_sum_time_split_spatial (v : List Letter)
    (f : List Mixed → ℝ) :
    ((graphWordCoefficientSplits (v.map some)).map
      (fun p => if p.1 = [none] then f p.2 else 0)).sum = 0 := by
  induction v generalizing f with
  | nil => rfl
  | cons i v ih =>
    simp [graphWordCoefficientSplits, List.map_map, Function.comp_def]
    exact ih (fun p => f (some i :: p))

private theorem outgoingHighPrefix_sum_time_split_cons (v : List Mixed)
    (f : List Mixed → ℝ) :
    ((graphWordCoefficientSplits (none :: v)).map
      (fun p => if p.1 = [none] then f p.2 else 0)).sum =
      f v + ((graphWordCoefficientSplits v).map
        (fun p => if p.1 = [none] then f (none :: p.2) else 0)).sum := by
  simpa [graphWordCoefficientSplits, List.map_map, Function.comp_def] using
    congrArg (fun y : ℝ => y + ((graphWordCoefficientSplits v).map
      (fun p => if p.1 = [none] then f (none :: p.2) else 0)).sum)
      (outgoingHighPrefix_sum_empty_split v f)

/-- Section 4.4, (4.29). Each choice of a single time letter on the coefficient leaves the same
ordered field word. -/
theorem outgoing_mixed_single_time_split_sum (n : ℕ) (v : List Letter)
    (f : List Mixed → ℝ) :
    ((graphWordCoefficientSplits (List.replicate (n + 1) none ++ v.map some)).map
      (fun p => if p.1 = [none] then f p.2 else 0)).sum =
      ((n : ℝ) + 1) * f (List.replicate n none ++ v.map some) := by
  induction n generalizing f with
  | zero =>
    rw [List.replicate_succ, List.cons_append, outgoingHighPrefix_sum_time_split_cons]
    simp only [List.replicate_zero, List.nil_append, Nat.cast_zero, zero_add, one_mul,
      outgoingHighPrefix_sum_time_split_spatial v (fun p => f (none :: p)), add_zero]
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, outgoingHighPrefix_sum_time_split_cons,
      ih (fun p => f (none :: p))]
    have he : none :: (List.replicate n none ++ v.map some) =
        List.replicate (n + 1) none ++ v.map some := by
      rw [List.replicate_succ, List.cons_append]
    simp only [he, Nat.cast_succ]
    ring

/-- Section 4.4, (4.29). Split a scalar entry of the ordered mass tail into the single-time
coefficient contribution and the remaining terms. -/
theorem outgoing_mixed_mass_tail_eq (n : ℕ) (v : List Letter)
    (g : List Mixed → List Mixed → ℝ) :
    let q := graphWordCoefficientSplits (List.replicate (n + 1) none ++ v.map some)
    (q.map (fun p => g p.1 p.2)).sum =
      ((n : ℝ) + 1) * g [none] (List.replicate n none ++ v.map some) +
        (q.map (fun p => if p.1 = [none] then 0 else g p.1 p.2)).sum := by
  intro q
  calc
    _ = (q.map (fun p =>
        (if p.1 = [none] then g [none] p.2 else 0) +
          (if p.1 = [none] then 0 else g p.1 p.2))).sum := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro p _
      by_cases hp : p.1 = [none] <;> simp [hp]
    _ = _ := by
      rw [List.sum_map_add]
      dsimp only [q]
      rw [outgoing_mixed_single_time_split_sum]

/-- Section 4.4, (4.30). Combine the corrected model transport and reaction bound with the finite
coefficient defect and the time derivative of the kinetic correction. -/
theorem outgoing_high_velocity_coefficient_le
    {ε t A qt L V q defect C₀ C₁ C₂ : ℝ}
    (hA₀ : 0 ≤ A) (hA : A ≤ 2 * t) (hC₁ : 0 ≤ C₁) (hqt : |qt| ≤ C₁)
    (hmodel : |L + q * V| ≤ ε * C₀) (hdefect : |defect| ≤ ε * C₂) :
    A * qt + (L + q * V) + defect ≤ 2 * C₁ * t + (C₀ + C₂) * ε := by
  have htime : A * qt ≤ 2 * t * C₁ :=
    (mul_le_mul_of_nonneg_left ((le_abs_self qt).trans hqt) hA₀).trans
      (mul_le_mul_of_nonneg_right hA hC₁)
  have hL := (le_abs_self (L + q * V)).trans hmodel
  have hd := (le_abs_self defect).trans hdefect
  calc
    _ ≤ 2 * t * C₁ + ε * C₀ + ε * C₂ := add_le_add (add_le_add htime hL) hd
    _ = _ := by ring

private theorem outgoingHighPrefix_integrable {f : X → ℝ} (hf : Continuous f) :
    Integrable f μ := by
  have : CompactSpace UnitSphere :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)
  exact hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem outgoingHighPrefix_integral_sqrt_mul_le {u v : X → ℝ}
    (hu : Continuous u) (hv : Continuous v)
    (hu₀ : ∀ x, 0 ≤ u x) (hv₀ : ∀ x, 0 ≤ v x) :
    (∫ x, √(u x) * √(v x) ∂μ) ≤ (√(∫ x, u x ∂μ)) * (√(∫ x, v x ∂μ)) := by
  have hu₂ (x : X) : (√(u x)) ^ 2 = u x := Real.sq_sqrt (hu₀ x)
  have hv₂ (x : X) : (√(v x)) ^ 2 = v x := Real.sq_sqrt (hv₀ x)
  have hU : MemLp (fun x => √(u x)) 2 μ :=
    (memLp_two_iff_integrable_sq (outgoingHighPrefix_integrable hu.sqrt).aestronglyMeasurable).2
      ((funext hu₂).symm ▸ outgoingHighPrefix_integrable hu)
  have hV : MemLp (fun x => √(v x)) 2 μ :=
    (memLp_two_iff_integrable_sq (outgoingHighPrefix_integrable hv.sqrt).aestronglyMeasurable).2
      ((funext hv₂).symm ▸ outgoingHighPrefix_integrable hv)
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (f := fun x => √(u x)) (g := fun x => √(v x))
    (ae_of_all outerTransverseMeasure fun _ => Real.sqrt_nonneg _)
    (ae_of_all outerTransverseMeasure fun _ => Real.sqrt_nonneg _)
    (by simpa only [ENNReal.ofReal_ofNat] using hU)
    (by simpa only [ENNReal.ofReal_ofNat] using hV)
  have htwo (z : ℝ) : z ^ (2 : ℝ) = z ^ (2 : ℕ) := Real.rpow_natCast z 2
  simpa only [← Real.sqrt_eq_rpow, htwo, hu₂, hv₂] using h

/-- Section 4.4, (4.30). Integrate the resolved bulk on a cap. The factors in every work term
include the same cap weight. -/
theorem outgoing_high_bulk_integral_le
    {n : ℕ} {t ε C : ℝ} (hC : 0 ≤ C)
    {W P F H D R qW qP qWP : X → ℝ}
    (hW : Continuous W) (hP : Continuous P) (hF : Continuous F) (hH : Continuous H)
    (hD : Continuous D) (hR : Continuous R)
    (hW₀ : ∀ x, 0 ≤ W x) (hP₀ : ∀ x, 0 ≤ P x)
    (hF₀ : ∀ x, 0 ≤ F x) (hH₀ : ∀ x, 0 ≤ H x)
    (hqW : ∀ x, qW x ≤ C * (t + ε))
    (hqP : ∀ x, qP x ≤ C) (hqWP : ∀ x, qWP x ≤ C)
    (hbulk : ∀ x, R x ≤ (1 - 2 * (n : ℝ)) * D x + qW x * W x + qP x * P x +
      qWP x * (√(W x) * √(P x)) + C * (√(W x) * √(F x) + √(P x) * √(H x))) :
    let w := √(∫ x, W x ∂μ)
    let p := √(∫ x, P x ∂μ)
    let f := √(∫ x, F x ∂μ)
    let h := √(∫ x, H x ∂μ)
    (∫ x, R x ∂μ) ≤ (1 - 2 * (n : ℝ)) * (∫ x, D x ∂μ) +
      C * (t * w ^ 2 + p ^ 2 + w * p + ε * w ^ 2 + w * f + p * h) := by
  intro w p f h
  let l (x : X) := t * W x + P x + √(W x) * √(P x) + ε * W x +
    √(W x) * √(F x) + √(P x) * √(H x)
  let k : ℝ := 1 - 2 * (n : ℝ)
  have hiW := outgoingHighPrefix_integrable hW
  have hiP := outgoingHighPrefix_integrable hP
  have hiD := outgoingHighPrefix_integrable hD
  have hiWP : Integrable (fun x => √(W x) * √(P x)) μ :=
    outgoingHighPrefix_integrable (hW.sqrt.mul hP.sqrt)
  have hiWF : Integrable (fun x => √(W x) * √(F x)) μ :=
    outgoingHighPrefix_integrable (hW.sqrt.mul hF.sqrt)
  have hiPH : Integrable (fun x => √(P x) * √(H x)) μ :=
    outgoingHighPrefix_integrable (hP.sqrt.mul hH.sqrt)
  have hi₁ : Integrable (fun x => t * W x + P x) μ := (hiW.const_mul t).add hiP
  have hi₂ : Integrable (fun x => t * W x + P x + √(W x) * √(P x)) μ := hi₁.add hiWP
  have hi₃ : Integrable (fun x => t * W x + P x + √(W x) * √(P x) + ε * W x) μ :=
    hi₂.add (hiW.const_mul ε)
  have hi₄ : Integrable
      (fun x => t * W x + P x + √(W x) * √(P x) + ε * W x + √(W x) * √(F x)) μ :=
    hi₃.add hiWF
  have hil : Integrable l μ := hi₄.add hiPH
  have hpt (x : X) : R x ≤ k * D x + C * l x := by
    calc
      _ ≤ k * D x + qW x * W x + qP x * P x + qWP x * (√(W x) * √(P x)) +
          C * (√(W x) * √(F x) + √(P x) * √(H x)) := hbulk x
      _ ≤ k * D x + (C * (t + ε)) * W x + C * P x + C * (√(W x) * √(P x)) +
          C * (√(W x) * √(F x) + √(P x) * √(H x)) :=
        add_le_add (add_le_add (add_le_add
          (add_le_add le_rfl (mul_le_mul_of_nonneg_right (hqW x) (hW₀ x)))
          (mul_le_mul_of_nonneg_right (hqP x) (hP₀ x)))
          (mul_le_mul_of_nonneg_right (hqWP x)
            (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))) le_rfl
      _ = _ := by dsimp only [l]; ring
  have hmono : (∫ x, R x ∂μ) ≤ ∫ x, k * D x + C * l x ∂μ :=
    integral_mono (outgoingHighPrefix_integrable hR) ((hiD.const_mul k).add (hil.const_mul C)) hpt
  rw [integral_add (hiD.const_mul k) (hil.const_mul C),
    integral_const_mul k D, integral_const_mul C l] at hmono
  refine hmono.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hC))
  dsimp only [l, w, p]
  rw [integral_add hi₄ hiPH, integral_add hi₃ hiWF, integral_add hi₂ (hiW.const_mul ε),
    integral_add hi₁ hiWP, integral_add (hiW.const_mul t) hiP, integral_const_mul t W,
    integral_const_mul ε W, Real.sq_sqrt (integral_nonneg hW₀), Real.sq_sqrt (integral_nonneg hP₀)]
  exact add_le_add (add_le_add (add_le_add
    (add_le_add le_rfl (outgoingHighPrefix_integral_sqrt_mul_le hW hP hW₀ hP₀)) le_rfl)
    (outgoingHighPrefix_integral_sqrt_mul_le hW hF hW₀ hF₀))
    (outgoingHighPrefix_integral_sqrt_mul_le hP hH hP₀ hH₀)

/-- Section 4.4 ((4.31)). A resolved bulk and uniformly scaled sources control the cap energy and
integrated velocity on a prefix. -/
theorem outgoing_high_cap_prefix_of_resolved_bulk
    {n : ℕ} (hn : 1 ≤ n) {C U : ℝ} (hC : 0 ≤ C) (hU : 0 ≤ U)
    {ε a b : ℝ} (hε : 0 < ε) (hεs : ε < 1 / (16 * (C + 1)))
    (ha : 0 ≤ a) (hab : a ≤ b)
    {E : ℝ → ℝ} {W P F H D R qW qP qWP : ℝ → X → ℝ}
    (hE : ContinuousOn E (Icc a b))
    (hWi : IntervalIntegrable (fun t => ∫ x, W t x ∂μ) volume a b)
    (hcont : ∀ t ∈ Ioo a b, Continuous (W t) ∧ Continuous (P t) ∧
      Continuous (F t) ∧ Continuous (H t) ∧ Continuous (D t) ∧ Continuous (R t))
    (hnonneg : ∀ t x, 0 ≤ W t x ∧ 0 ≤ P t x ∧ 0 ≤ F t x ∧ 0 ≤ H t x)
    (hd : ∀ t ∈ Ioo a b, HasDerivAt E (deriv E t) t ∧ deriv E t ≤ ∫ x, R t x ∂μ)
    (hD : ∀ t ∈ Ioo a b, (∫ x, W t x ∂μ) / 4 ≤ ∫ x, D t x ∂μ)
    (hlo : ∀ t ∈ Ioo a b, (t * (∫ x, W t x ∂μ) + ∫ x, P t x ∂μ) / 4 ≤ E t)
    (hF : ∀ t ∈ Ioo a b,
      (∫ x, F t x ∂μ) ≤ (U * ε ^ 3) ^ 2 ∧ (∫ x, H t x ∂μ) ≤ (U * ε ^ 3) ^ 2)
    (hq : ∀ t ∈ Ioo a b, ∀ x, qW t x ≤ C * (t + ε) ∧ qP t x ≤ C ∧ qWP t x ≤ C)
    (hbulk : ∀ t ∈ Ioo a b, ∀ x,
      R t x ≤ (1 - 2 * (n : ℝ)) * D t x + qW t x * W t x + qP t x * P t x +
        qWP t x * (√(W t x) * √(P t x)) +
        C * (√(W t x) * √(F t x) + √(P t x) * √(H t x))) :
    E b + (∫ t in a..b, (∫ x, W t x ∂μ)) / 16 ≤
      Real.exp ((6 * C + 16 * C ^ 2) * (b - a)) *
        (E a + (4 * C ^ 2 + C / 2) * (2 * U ^ 2 * ε ^ 6) * (b - a)) := by
  let w (t : ℝ) := √(∫ x, W t x ∂μ)
  let p (t : ℝ) := √(∫ x, P t x ∂μ)
  let f (t : ℝ) := √(∫ x, F t x ∂μ)
  let h (t : ℝ) := √(∫ x, H t x ∂μ)
  have hwSq (t : ℝ) : w t ^ 2 = ∫ x, W t x ∂μ :=
    Real.sq_sqrt (integral_nonneg fun x => (hnonneg t x).1)
  have hpSq (t : ℝ) : p t ^ 2 = ∫ x, P t x ∂μ :=
    Real.sq_sqrt (integral_nonneg fun x => (hnonneg t x).2.1)
  have hsmall : C * ε ≤ 1 / 16 := by
    have hden : 0 < 16 * (C + 1) := by positivity
    have he := (lt_div_iff₀ hden).mp hεs
    nlinarith only [he, hε]
  have hresult := outgoing_high_energy_le_of_scaled_source
    (w := w) (p := p) (f := f) (h := h) (B := fun t => ∫ x, D t x ∂μ)
    hn hab ha hC hsmall hE (by simpa only [hwSq] using hWi)
    (fun t ht => (hd t ht).1)
    (fun t ht => by rw [hwSq]; exact hD t ht)
    (fun t ht => by rw [hwSq, hpSq]; exact hlo t ht)
    (fun t ht => by
      have hUε := mul_nonneg hU (pow_nonneg hε.le 3)
      exact ⟨by
        rw [abs_of_nonneg (Real.sqrt_nonneg _)]
        exact Real.sqrt_le_iff.mpr ⟨hUε, (hF t ht).1⟩,
        by
          rw [abs_of_nonneg (Real.sqrt_nonneg _)]
          exact Real.sqrt_le_iff.mpr ⟨hUε, (hF t ht).2⟩⟩)
    (fun t ht => by
      obtain ⟨hwc, hpc, hfc, hhc, hdc, hrc⟩ := hcont t ht
      exact (hd t ht).2.trans (outgoing_high_bulk_integral_le hC hwc hpc hfc hhc hdc hrc
        (fun x => (hnonneg t x).1) (fun x => (hnonneg t x).2.1)
        (fun x => (hnonneg t x).2.2.1) (fun x => (hnonneg t x).2.2.2)
        (fun x => (hq t ht x).1) (fun x => (hq t ht x).2.1)
        (fun x => (hq t ht x).2.2) (hbulk t ht)))
  simpa only [hwSq] using hresult

/-- Section 4.4, (4.31) and Step 5 of the proof of Proposition 4.6. A cap bulk resolved pointwise
and a spacetime source budget ordered by spatial degree give the high prefix improvement. The index
may carry both the cap and the mixed word. -/
theorem outgoing_high_prefix_inequality_of_cap_bulk
    {ι : Type*} (j : ℕ) (rank order : ι → ℕ)
    (hrank : ∀ i, rank i ≤ j) (horder : ∀ i, 1 ≤ order i)
    {C U : ℝ} (hC : 0 ≤ C) (hU : 0 ≤ U) :
    ∃ C' ≥ (0 : ℝ), ∃ εmax > (0 : ℝ),
      ∀ {ε R₀ b : ℝ}, 0 < ε → ε < εmax → 1 ≤ R₀ →
      let a := ε ^ 2 * R₀
      a ≤ b → b ≤ 3 / 2 →
      ∀ (E : ι → ℝ → ℝ) (W P F H D R qW qP qWP : ι → ℝ → X → ℝ),
      let w (i : ι) (t : ℝ) := √(∫ x, W i t x ∂μ)
      let v (i : ι) (t : ℝ) := √(∫ x, P i t x ∂μ)
      let f (i : ι) (t : ℝ) := √(∫ x, F i t x ∂μ)
      let h (i : ι) (t : ℝ) := √(∫ x, H i t x ∂μ)
      let L := outgoingBootstrapLog ε R₀ b
      let A := (1 + Real.log R₀) * L ^ (j + 1)
      let Y (i : ι) := (ε ^ 3)⁻¹ *
        ((⨆ t : Icc a b, √(t.val * w i t ^ 2 + v i t ^ 2)) +
          √(∫ t in a..b, w i t ^ 2))
      (∀ i, ContinuousOn (E i) (Icc a b)) →
      (∀ i, IntervalIntegrable (fun t => ∫ x, W i t x ∂μ) volume a b) →
      (∀ i, IntervalIntegrable (fun t => (∫ x, F i t x ∂μ) + ∫ x, H i t x ∂μ) volume a b) →
      (∀ i t, t ∈ Ioo a b → Continuous (W i t) ∧ Continuous (P i t) ∧
        Continuous (F i t) ∧ Continuous (H i t) ∧ Continuous (D i t) ∧ Continuous (R i t)) →
      (∀ i t x, 0 ≤ W i t x ∧ 0 ≤ P i t x ∧ 0 ≤ F i t x ∧ 0 ≤ H i t x) →
      (∀ i t, t ∈ Ioo a b →
        HasDerivAt (E i) (deriv (E i) t) t ∧ deriv (E i) t ≤ ∫ x, R i t x ∂μ) →
      (∀ i t, t ∈ Ioo a b → w i t ^ 2 / 4 ≤ ∫ x, D i t x ∂μ) →
      (∀ i t, t ∈ Icc a b → (t * w i t ^ 2 + v i t ^ 2) / 4 ≤ E i t) →
      (∀ i, E i a ≤ 4 * (a * w i a ^ 2 + v i a ^ 2)) →
      (∀ i t, t ∈ Ioo a b → ∀ x,
        qW i t x ≤ C * (t + ε) ∧ qP i t x ≤ C ∧ qWP i t x ≤ C) →
      (∀ i t, t ∈ Ioo a b → ∀ x,
        R i t x ≤ (1 - 2 * (order i : ℝ)) * D i t x + qW i t x * W i t x +
          qP i t x * P i t x + qWP i t x * (√(W i t x) * √(P i t x)) +
          C * (√(W i t x) * √(F i t x) + √(P i t x) * √(H i t x))) →
      (∀ i, (ε ^ 3)⁻¹ * √(a * w i a ^ 2 + v i a ^ 2) ≤ U * (1 + Real.log R₀)) →
      (∀ i M, 0 ≤ M → (∀ k, rank k < rank i → Y k ≤ M) →
        (ε ^ 3)⁻¹ * √(∫ t in a..b, f i t ^ 2 + h i t ^ 2) ≤ U * A * (1 + M)) →
      ∀ i, Y i ≤ C' * (1 + Real.log R₀) ^ (j + 2) * L ^ ((j + 1) ^ 2) +
        outgoingBootstrapRemainder j C' ε R₀ b := by
  obtain ⟨C', hC', εmax, hεmax, hprefix⟩ :=
    outgoing_high_prefix_inequality_of_spacetime_source j rank order hrank horder hC hU
  refine ⟨C', hC', εmax, hεmax, ?_⟩
  intro ε R₀ b hε hεs hR a hab hb E W P F H D R qW qP qWP w v f h L A Y
    hE hWi hFi hcont hnonneg hd hD hlo hhi hq hbulk hinit hsource
  have hwSq (i : ι) (t : ℝ) : w i t ^ 2 = ∫ x, W i t x ∂μ :=
    Real.sq_sqrt (integral_nonneg fun x => (hnonneg i t x).1)
  have hfSq (i : ι) (t : ℝ) : f i t ^ 2 = ∫ x, F i t x ∂μ :=
    Real.sq_sqrt (integral_nonneg fun x => (hnonneg i t x).2.2.1)
  have hhSq (i : ι) (t : ℝ) : h i t ^ 2 = ∫ x, H i t x ∂μ :=
    Real.sq_sqrt (integral_nonneg fun x => (hnonneg i t x).2.2.2)
  refine hprefix (ε := ε) (R₀ := R₀) (b := b) hε hεs hR hab hb E
    (fun i t => deriv (E i) t) (fun i t => ∫ x, D i t x ∂μ) w v f h hE
    (fun i => by simpa only [hwSq] using hWi i)
    (fun i => by simpa only [hfSq, hhSq] using hFi i)
    (fun i t ht => (hd i t ht).1) hD hlo hhi ?_ hinit hsource
  intro i t ht
  obtain ⟨hwc, hvc, hfc, hhc, hdc, hrc⟩ := hcont i t ht
  exact (hd i t ht).2.trans (outgoing_high_bulk_integral_le hC hwc hvc hfc hhc hdc hrc
    (fun x => (hnonneg i t x).1) (fun x => (hnonneg i t x).2.1)
    (fun x => (hnonneg i t x).2.2.1) (fun x => (hnonneg i t x).2.2.2)
    (fun x => (hq i t ht x).1) (fun x => (hq i t ht x).2.1)
    (fun x => (hq i t ht x).2.2) (hbulk i t ht))

/-- Section 4.4 (continuation of the outgoing solution). Sum the cap observables over a cover to
obtain the global word comparison. -/
theorem outgoing_twoLevel_sqrt_word_prefix_from_cap_cover
    {ι : Type*} [Fintype ι] {m : ℕ} {c scale : ℝ}
    (hc : 0 < c) {w : ι → X → ℝ}
    (hw : ∀ i, Continuous (w i)) (hw₀ : ∀ i x, 0 ≤ w i x)
    (hw₁ : ∀ i x, w i x ≤ 1) (hcov : ∀ x, c ≤ ∑ i, w i x)
    (d : List Letter → WordL2) (e : List Letter → X → ℝ)
    (he : ∀ v ∈ graphWordsThrough Letter (m - 1), Continuous (e v))
    (he₀ : ∀ v ∈ graphWordsThrough Letter (m - 1), ∀ x, 0 ≤ e v x)
    (hnorm : ∀ v ∈ graphWordsThrough Letter (m - 1), ‖d v‖ ^ 2 = ∫ x, e v x ∂μ)
    (Xobs Yobs : ι → ℝ)
    (hcap : ∀ i, √(∑ v ∈ graphWordsThrough Letter (m - 1), ∫ x, w i x * e v x ∂μ) ≤
      scale * (Xobs i + Yobs i)) :
    √(∑ v ∈ graphWordsThrough Letter (m - 1), ‖d v‖ ^ 2) ≤
      (√(c⁻¹) * scale) * ((∑ i, Xobs i) + ∑ i, Yobs i) := by
  have hglob := (global_word_sum_sq_compare_localized hc hw hw₀ hw₁ hcov d e he he₀ hnorm).2.2
  refine hglob.trans ?_
  calc
    _ ≤ √(c⁻¹) * (∑ i, scale * (Xobs i + Yobs i)) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hcap i) (Real.sqrt_nonneg _)
    _ = _ := by rw [← Finset.mul_sum, Finset.sum_add_distrib, mul_assoc]

end NLW
