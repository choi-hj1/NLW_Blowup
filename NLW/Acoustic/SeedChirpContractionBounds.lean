module

public import NLW.Acoustic.SeedChirpEstimate
public import NLW.Acoustic.AcousticOverlapConjugation
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Localized bounds for the chirped acoustic seed

The cutoff residual and added operator use the same base jet and trial segment.
The source is differentiated before insertion in the weighted norms. In the
low estimate the difference of coefficients acts on the output jet pointwise.
-/

public section

open MeasureTheory Set
open scoped ContDiff ENNReal

namespace NLW

private theorem seedChirpCoefficient_eval {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] (F : P → ℝ) (c δ χ : ℝ) (p v q : P) :
    seedChirpCoefficient F c δ χ p v q = δ * (χ * seedChirpAverage F c (p, v) q) :=
  rfl

/-- The two cutoff terms in the ball, with the inverse correction scale in
the source and the operator cutoff outside the segment average. -/
theorem interior_seed_chirp_cutoff_terms {n : ℕ}
    {α δ c B w₀ W₀ χs χo : ℝ} {p v : SeedFirstJet n} (H K : SeedHessianJet n)
    (hc : c ≠ 0) (hw₀ : w₀ ≤ seedSlope p) (hW₀ : W₀ ≤ seedSpacelike p)
    (hwpos : 0 < w₀) (hWpos : 0 < W₀) (hB : 0 ≤ B)
    (htime : |v.1| ≤ B) (hspace : ∑ i, v.2 i ^ 2 ≤ B ^ 2)
    (hwBudget : |c| * B ≤ w₀ / 2)
    (hWBudget : 2 * (|c| * B) + (|c| * B) ^ 2 ≤ W₀ / 2) :
    χs * (-acousticInteriorResidual α δ p H / c) =
        χs * (-seedResidual α p H / c) +
          seedChirpSource (interiorSeedChirp α) δ (χs / c) p ∧
    χo * ((acousticInteriorResidual α δ (seedJetSegment p v c 1) (H + c • K) -
        acousticInteriorResidual α δ p H) / c) =
      χo * seedTrialOperator α c p v v H K +
        seedChirpCoefficient (interiorSeedChirp α) c δ χo p v v := by
  refine ⟨interior_seed_chirp_source_eq α δ c χs p H, ?_⟩
  rw [acousticInterior_seed_chirp_normalized_difference H K hc hw₀ hW₀ hwpos hWpos
    hB htime hspace hwBudget hWBudget]
  simp only [seedChirpCoefficient_eval, one_mul]
  ring

/-- The two cutoff terms in the scaled chart. The source cutoff carries
the scaled residual multiplier and the operator cutoff carries that
multiplier times the correction scale. -/
theorem outer_seed_chirp_cutoff_terms
    {α L κ δ c μ χs χo : ℝ} {p v : AcousticOuterFirstJet} (H K : AcousticOuterSecondJet)
    (hc : c ≠ 0)
    (hz : ((κ, p), (0, v)) ∈ seedChirpSegmentDomain (outerSeedChirpDomain α L) c) :
    χs * (-μ * acousticOuterResidual α L κ δ p H) =
      χs * (-μ * acousticOuterResidual α L κ 0 p H) +
        seedChirpSource (outerSeedChirp α L) δ (χs * μ) (κ, p) ∧
    χo * (μ * (acousticOuterResidual α L κ δ (p + c • v) (H + c • K) -
        acousticOuterResidual α L κ δ p H)) =
      (χo * (μ * c)) * outerSeedTrialOperator α L κ c p v v H K +
        seedChirpCoefficient (outerSeedChirp α L) c δ (χo * (μ * c)) (κ, p) (0, v) (0, v) := by
  refine ⟨outer_seed_chirp_source_eq α L κ δ μ χs p H, ?_⟩
  rw [acousticOuter_seed_chirp_normalized_difference H K hc hz]
  simp only [seedChirpCoefficient_eval, one_mul]
  ring

/-- The two normalized source formulas coincide on the physical overlap
for a common cutoff and a common graph jet. -/
theorem acoustic_overlap_seed_chirp_source {α L κ σ δ ε d χ : ℝ}
    (j : ScaledAcousticJet) (hα : α ≠ 0) (hε : ε ≠ 0) (hκ : κ ≠ 0)
    (hσ : σ ^ 2 = κ * ScaledAcousticJet.angularCoeff α L κ) :
    seedChirpSource (outerSeedChirp α L) δ (χ * (d * ε)) (κ, acousticOuterFirst j) =
      (d * ε ^ 2 / (4 * κ)) *
        seedChirpSource (interiorSeedChirp α) δ (χ / (α * ε / 2))
          (acousticOverlapBallFirst α κ σ j) := by
  have hN : acousticOuterNumerator α L κ (acousticOuterFirst j) = j.numerator α L κ := by
    simp only [acousticOuterNumerator, acousticOuterJet, acousticOuterFirst,
      ScaledAcousticJet.numerator, ScaledAcousticJet.gradSq]
  have hw : acousticOuterSlope α (acousticOuterFirst j) =
      seedSlope (acousticOverlapBallFirst α κ σ j) := rfl
  simp only [seedChirpSource, smul_eq_mul, outerSeedChirp, interiorSeedChirp, hN, hw,
    acoustic_overlap_ball_spacelike j hσ]
  field_simp [hα, hε, hκ]
  ring

section Source

private theorem lpNorm_le_const_of_ae_bound {X Y : Type*} [MeasurableSpace X]
    [NormedAddCommGroup Y] {μ : Measure X} [IsFiniteMeasure μ] {f : X → Y} {b : ℝ}
    (hb : 0 ≤ b) (hf : AEStronglyMeasurable f μ)
    (h : ∀ᵐ x ∂μ, ‖f x‖ ≤ b) :
    MemLp f 2 μ ∧ lpNorm f 2 μ ≤ (μ univ ^ (1 / 2 : ℝ)).toReal * b := by
  have hmajor : MemLp (fun _ : X => b) 2 μ := memLp_const b
  have hle : ∀ᵐ x ∂μ, ‖f x‖ ≤ ‖(fun _ : X => b) x‖ := by
    simpa only [Real.norm_of_nonneg hb] using h
  refine ⟨hmajor.mono hf hle, ?_⟩
  calc
    lpNorm f 2 μ ≤ lpNorm (fun _ : X => b) 2 μ := by
      rw [← toReal_eLpNorm, ← toReal_eLpNorm]
      exact ENNReal.toReal_mono hmajor.eLpNorm_ne_top (eLpNorm_mono_ae hf hle)
    _ = _ := by
      rw [lpNorm_const' (by norm_num) (by simp), Real.norm_of_nonneg hb]
      simp only [Measure.real, ENNReal.toReal_rpow, ENNReal.toReal_ofNat, one_div]
      exact mul_comm _ _

variable {E P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- The derivatives of the normalized, cut source have the same damping
bound in every weighted measure with bounded square root of its mass.
The jet input includes the differentiated cutoff and normalization in the
chart where the derivatives are taken. -/
theorem exists_seed_chirp_source_weighted_bound (m : ℕ) {U : Set P} (hU : IsOpen U)
    {F : P → ℝ} (hF : ContDiffOn ℝ ∞ F U) {K : Set (P × ℝ)}
    (hK : IsCompact K) (hKU : K ⊆ U ×ˢ univ) (B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {u : E → P × ℝ} {μ : Measure E} [IsFiniteMeasure μ] (δ : ℝ) {j : ℕ},
        j ≤ m →
        AEStronglyMeasurable
          (iteratedFDeriv ℝ j (fun x => seedChirpSource F δ (u x).2 (u x).1)) μ →
        (∀ᵐ x ∂μ, ContDiffAt ℝ (m : ℕ) u x ∧ u x ∈ K ∧
          ∀ i ≤ m, ‖iteratedFDeriv ℝ i u x‖ ≤ B) →
        let s := iteratedFDeriv ℝ j (fun x => seedChirpSource F δ (u x).2 (u x).1)
        MemLp s 2 μ ∧ lpNorm s 2 μ ≤ (μ univ ^ (1 / 2 : ℝ)).toReal * (C * |δ|) := by
  obtain ⟨C, hC, h⟩ := exists_seed_chirp_source_jet_bound (E := E) m hU hF hK hKU B
  refine ⟨C, hC, ?_⟩
  intro u μ _ δ j hj hm hu
  exact lpNorm_le_const_of_ae_bound (mul_nonneg hC (abs_nonneg δ)) hm
    (hu.mono fun _ ⟨hs, hx, hb⟩ => h δ hs hx hb j hj)

/-- The native outer source estimate includes both the source cutoff and the
scaled-equation multiplier, with all their chart derivatives. -/
theorem exists_outer_seed_chirp_source_weighted_bound (m : ℕ) (α L B : ℝ)
    {K : Set ((ℝ × AcousticOuterFirstJet) × ℝ)} (hK : IsCompact K)
    (hKU : K ⊆ outerSeedChirpDomain α L ×ˢ univ)
    (κ χ μ₀ : E → ℝ) (p : E → AcousticOuterFirstJet) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {μ : Measure E} [IsFiniteMeasure μ] (δ : ℝ) {j : ℕ},
      j ≤ m →
      (∀ᵐ x ∂μ, ContDiffAt ℝ (m : ℕ) (fun y => ((κ y, p y), χ y * μ₀ y)) x ∧
        ((κ x, p x), χ x * μ₀ x) ∈ K ∧
        ∀ i ≤ m, ‖iteratedFDeriv ℝ i (fun y => ((κ y, p y), χ y * μ₀ y)) x‖ ≤ B) →
      let s := iteratedFDeriv ℝ j
        (fun x => seedChirpSource (outerSeedChirp α L) δ (χ x * μ₀ x) (κ x, p x))
      AEStronglyMeasurable s μ →
      MemLp s 2 μ ∧ lpNorm s 2 μ ≤ (μ univ ^ (1 / 2 : ℝ)).toReal * (C * |δ|) := by
  obtain ⟨C, hC, h⟩ := exists_seed_chirp_source_weighted_bound (E := E) m
    (isOpen_outerSeedChirpDomain α L) (contDiffOn_outerSeedChirp α L) hK hKU B
  refine ⟨C, hC, ?_⟩
  intro μ _ δ j hj hu s hm
  exact h (u := fun x => ((κ x, p x), χ x * μ₀ x)) δ hj hm hu

end Source

section Overlap

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [MeasurableSpace A]

local notation "Chart" => (ℝ × ℝ) × ℝ × A

/-- The cut physical source has a uniform bound on all derivatives through
order `m` in the ball lift and after inverse time translation, radial
pullback and source renormalization to the outer lift. The same constant
works for every finite weighted measure on these chart regions. -/
theorem exists_acoustic_seed_chirp_source_overlap_bound {n : ℕ} (m : ℕ)
    (α c B : ℝ) (Ω : ℝ × ℝ) (ε : ℝ) {ξ H d κ : ℝ → ℝ}
    (hξ : ContDiff ℝ ∞ ξ) (hH : ContDiff ℝ ∞ H) (hd : ContDiff ℝ ∞ d)
    (hκ : ContDiff ℝ ∞ κ)
    {U V S : Set Chart} (hU : IsOpen U) (hV : IsOpen V)
    (hS : IsCompact S) (hSU : S ⊆ U)
    (hκ₀ : ∀ z ∈ U, κ z.2.1 ≠ 0)
    (hTV : MapsTo (acousticOuterToBallChart Ω ε ξ H) U V)
    {K : Set (SeedFirstJet n × ℝ)} (hK : IsCompact K)
    (hKU : K ⊆ {p | seedSlope p ≠ 0} ×ˢ univ)
    (p : Chart → SeedFirstJet n) (χ : Chart → ℝ)
    (hu : ContDiffOn ℝ (m : ℕ) (fun x => (p x, χ x / c)) V)
    (hjet : ∀ x ∈ V, (p x, χ x / c) ∈ K ∧
      ∀ j ≤ m, ‖iteratedFDeriv ℝ j (fun y => (p y, χ y / c)) x‖ ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (δ : ℝ) {j : ℕ}, j ≤ m →
      let f := fun x => seedChirpSource (interiorSeedChirp α) δ (χ x / c) (p x)
      let g := acousticBallToOuterSource Ω ε ξ H d κ f
      (∀ x ∈ V, ‖iteratedFDeriv ℝ j f x‖ ≤ C * |δ|) ∧
      (∀ x ∈ S, ‖iteratedFDeriv ℝ j g x‖ ≤ C * |δ|) ∧
      ∀ {μ ν : Measure Chart} [IsFiniteMeasure μ] [IsFiniteMeasure ν],
        (∀ᵐ x ∂μ, x ∈ V) → (∀ᵐ x ∂ν, x ∈ S) →
        AEStronglyMeasurable (iteratedFDeriv ℝ j f) μ →
        AEStronglyMeasurable (iteratedFDeriv ℝ j g) ν →
        MemLp (iteratedFDeriv ℝ j f) 2 μ ∧ MemLp (iteratedFDeriv ℝ j g) 2 ν ∧
        lpNorm (iteratedFDeriv ℝ j f) 2 μ + lpNorm (iteratedFDeriv ℝ j g) 2 ν ≤
          ((μ univ ^ (1 / 2 : ℝ)).toReal + (ν univ ^ (1 / 2 : ℝ)).toReal) * (C * |δ|) := by
  obtain ⟨C, hC, hb⟩ := exists_seed_chirp_source_jet_bound (E := Chart) m
    isOpen_interiorSeedChirpDomain (contDiffOn_interiorSeedChirp α) hK hKU B
  obtain ⟨T, hT, ht⟩ := exists_acoustic_ball_to_outer_source_bound m Ω ε hξ hH hd hκ
    hU hV hS hSU hκ₀ hTV
  refine ⟨max C (T * C), hC.trans (le_max_left _ _), ?_⟩
  intro δ j hj f g
  have hBall (x : Chart) (hx : x ∈ V) (i : ℕ) (hi : i ≤ m) :
      ‖iteratedFDeriv ℝ i f x‖ ≤ C * |δ| :=
    hb δ (hu.contDiffAt (hV.mem_nhds hx)) (hjet x hx).1 (hjet x hx).2 i hi
  have hp : ContDiffOn ℝ (m : ℕ) p V := hu.fst
  have hχ : ContDiffOn ℝ (m : ℕ) (fun x => χ x / c) V := hu.snd
  have hf : ContDiffOn ℝ (m : ℕ) f V := by
    have hF := ((contDiffOn_interiorSeedChirp α).of_le (by simp : (m : ℕ∞ω) ≤ (∞ : ℕ∞ω))).comp hp
      (fun x hx => (hKU (hjet x hx).1).1)
    exact contDiffOn_const.mul (hχ.neg.mul hF)
  have hbf (x : Chart) (hx : x ∈ V) : ‖iteratedFDeriv ℝ j f x‖ ≤ max C (T * C) * |δ| :=
    (hBall x hx j hj).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg δ))
  have hog (x : Chart) (hx : x ∈ S) : ‖iteratedFDeriv ℝ j g x‖ ≤ max C (T * C) * |δ| := by
    calc
      _ ≤ T * (C * |δ|) := ht hf (mul_nonneg hC (abs_nonneg δ)) x hx
        (hBall _ (hTV (hSU hx))) j hj
      _ = (T * C) * |δ| := (mul_assoc _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg δ)
  refine ⟨hbf, hog, ?_⟩
  intro μ ν _ _ hμ hν hmf hmg
  have hbound : 0 ≤ max C (T * C) * |δ| :=
    mul_nonneg (hC.trans (le_max_left _ _)) (abs_nonneg δ)
  obtain ⟨hmf', hbf'⟩ := lpNorm_le_const_of_ae_bound hbound hmf (hμ.mono hbf)
  obtain ⟨hmg', hog'⟩ := lpNorm_le_const_of_ae_bound hbound hmg (hν.mono hog)
  exact ⟨hmf', hmg', (add_le_add hbf' hog').trans_eq (add_mul _ _ _).symm⟩

end Overlap

private theorem sqrt_sum_sq_le_card_mul {ι : Type*} {s : Finset ι} {a : ι → ℝ} {D : ℝ}
    (hn : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, a i ≤ D) :
    Real.sqrt (∑ i ∈ s, a i ^ 2) ≤ s.card * D := by
  have hs : 0 ≤ ∑ i ∈ s, a i := Finset.sum_nonneg hn
  calc
    _ ≤ ∑ i ∈ s, a i :=
      Real.sqrt_le_iff.mpr ⟨hs, Finset.sum_sq_le_sq_sum_of_nonneg hn⟩
    _ ≤ ∑ _ ∈ s, D := Finset.sum_le_sum hb
    _ = _ := by simp

/-- Combine the derivative bounds into the sum of the two weighted Sobolev
norms at one center. The derivative slots can be coordinate derivatives
or frame derivatives after the fixed chart comparisons. -/
theorem seed_chirp_weighted_sobolev_le {ι : Type*} (s : Finset ι)
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {f : ι → X → ℝ} {g : ι → Y → ℝ}
    {B O C δ : ℝ}
    (hb : ∀ i ∈ s, lpNorm (f i) 2 μ ≤ B * (C * |δ|))
    (ho : ∀ i ∈ s, lpNorm (g i) 2 ν ≤ O * (C * |δ|)) :
    Real.sqrt (∑ i ∈ s, lpNorm (f i) 2 μ ^ 2) +
      Real.sqrt (∑ i ∈ s, lpNorm (g i) 2 ν ^ 2) ≤
        (s.card * (B + O) * C) * |δ| := by
  calc
    _ ≤ s.card * (B * (C * |δ|)) + s.card * (O * (C * |δ|)) :=
      add_le_add (sqrt_sum_sq_le_card_mul (fun _ _ => lpNorm_nonneg) hb)
        (sqrt_sum_sq_le_card_mul (fun _ _ => lpNorm_nonneg) ho)
    _ = _ := by ring

section Product

variable {X P : Type*} [MeasurableSpace X] [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- A difference of chirp coefficients acts on the first-jet component of the
output's bounded jet of order two. The local multiplication is performed
before taking the weighted norm of the trial difference. -/
theorem seed_chirp_product_weighted_bound {μ : Measure X}
    {A B : X → P →L[ℝ] ℝ} {q v w : X → P} {C M δ : ℝ}
    (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hcoef : ∀ᵐ x ∂μ, ‖A x - B x‖ ≤ C * |δ| * ‖v x - w x‖)
    (hout : ∀ᵐ x ∂μ, ‖q x‖ ≤ M)
    (hm : AEStronglyMeasurable (fun x => (A x - B x) (q x)) μ)
    (hv : MemLp (fun x => v x - w x) 2 μ) :
    MemLp (fun x => (A x - B x) (q x)) 2 μ ∧
    lpNorm (fun x => (A x - B x) (q x)) 2 μ ≤
      (C * M * |δ|) * lpNorm (fun x => v x - w x) 2 μ := by
  let a := C * M * |δ|
  have ha : 0 ≤ a := by positivity
  have hg : MemLp (a • (fun x => v x - w x)) 2 μ := hv.const_smul a
  have h : ∀ᵐ x ∂μ, ‖(A x - B x) (q x)‖ ≤ ‖(a • (fun x => v x - w x)) x‖ := by
    filter_upwards [hcoef, hout] with x hx hq
    calc
      _ ≤ ‖A x - B x‖ * ‖q x‖ := (A x - B x).le_opNorm (q x)
      _ ≤ (C * |δ| * ‖v x - w x‖) * M := mul_le_mul hx hq (norm_nonneg _) (by positivity)
      _ = _ := by rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg ha]; dsimp [a]; ring
  refine ⟨hg.mono hm h, ?_⟩
  calc
    _ ≤ lpNorm (a • (fun x => v x - w x)) 2 μ := by
      rw [← toReal_eLpNorm, ← toReal_eLpNorm]
      exact ENNReal.toReal_mono hg.eLpNorm_ne_top (eLpNorm_mono_ae hm h)
    _ = _ := by
      rw [lpNorm_const_smul]
      change ‖a‖ * _ = _
      rw [Real.norm_of_nonneg ha]

/-- Compact admissible segments give the pointwise coefficient bound and hence
the weighted product bound with a single constant for all localization centers. -/
theorem exists_seed_chirp_product_weighted_bound {P : Type}
    [NormedAddCommGroup P] [NormedSpace ℝ P] (c : ℝ) {U : Set P} (hU : IsOpen U)
    {F : P → ℝ} (hF : ContDiffOn ℝ ∞ F U)
    {K : Set ((P × P) × ℝ)} (hK : IsCompact K)
    (hKU : K ⊆ seedChirpSegmentDomain U c ×ˢ univ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {μ : Measure X} {p v w q : X → P} {χ : X → ℝ} (δ : ℝ) {M : ℝ},
      0 ≤ M →
      (∀ᵐ x ∂μ, ((p x, v x), χ x) ∈ K ∧ ((p x, w x), χ x) ∈ K ∧ ‖q x‖ ≤ M) →
      let A := fun z => seedChirpCoefficient F c δ (χ z) (p z) (v z)
      let B := fun z => seedChirpCoefficient F c δ (χ z) (p z) (w z)
      AEStronglyMeasurable (fun x => (A x - B x) (q x)) μ →
      MemLp (fun x => v x - w x) 2 μ →
      (∀ᵐ x ∂μ, ‖A x - B x‖ ≤ C * |δ| * ‖v x - w x‖) ∧
      MemLp (fun x => (A x - B x) (q x)) 2 μ ∧
      lpNorm (fun x => (A x - B x) (q x)) 2 μ ≤
        (C * M * |δ|) * lpNorm (fun x => v x - w x) 2 μ := by
  obtain ⟨C, hC, h⟩ := exists_seed_chirp_coefficient_lipschitz c hU hF hK hKU
  refine ⟨C, hC, ?_⟩
  intro μ p v w q χ δ M hM hj A B hm hv
  have hc : ∀ᵐ x ∂μ, ‖A x - B x‖ ≤ C * |δ| * ‖v x - w x‖ :=
    hj.mono (fun _ hx => h δ hx.1 hx.2.1)
  exact ⟨hc, seed_chirp_product_weighted_bound hC hM hc (hj.mono fun _ hx => hx.2.2) hm hv⟩

end Product

/-- A uniform coefficient constant for both chart prescriptions. The ball
operator multiplier is its cutoff. The outer operator multiplier includes
the cutoff, the source normalization and the outer correction scale. -/
theorem exists_acoustic_seed_chirp_coefficient_difference_bound {n : ℕ}
    (α L cb co : ℝ)
    {Kb : Set ((SeedFirstJet n × SeedFirstJet n) × ℝ)}
    {Ko : Set (((ℝ × AcousticOuterFirstJet) × (ℝ × AcousticOuterFirstJet)) × ℝ)}
    (hKb : IsCompact Kb) (hKo : IsCompact Ko)
    (hb : Kb ⊆ seedChirpSegmentDomain {p | seedSlope p ≠ 0} cb ×ˢ univ)
    (ho : Ko ⊆ seedChirpSegmentDomain (outerSeedChirpDomain α L) co ×ˢ univ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ δ : ℝ,
      (∀ {p v w : SeedFirstJet n} {χ : ℝ}, ((p, v), χ) ∈ Kb → ((p, w), χ) ∈ Kb →
        ‖seedChirpCoefficient (interiorSeedChirp α) cb δ χ p v -
            seedChirpCoefficient (interiorSeedChirp α) cb δ χ p w‖ ≤ C * |δ| * ‖v - w‖) ∧
      (∀ {κ χ μ : ℝ} {p v w : AcousticOuterFirstJet},
        (((κ, p), (0, v)), χ * (μ * co)) ∈ Ko →
        (((κ, p), (0, w)), χ * (μ * co)) ∈ Ko →
        ‖seedChirpCoefficient (outerSeedChirp α L) co δ (χ * (μ * co)) (κ, p) (0, v) -
            seedChirpCoefficient (outerSeedChirp α L) co δ (χ * (μ * co)) (κ, p) (0, w)‖ ≤
          C * |δ| * ‖v - w‖) := by
  obtain ⟨B, hB, hb'⟩ := exists_seed_chirp_coefficient_lipschitz cb
    isOpen_interiorSeedChirpDomain (contDiffOn_interiorSeedChirp α) hKb hb
  obtain ⟨O, _, ho'⟩ := exists_seed_chirp_coefficient_lipschitz co
    (isOpen_outerSeedChirpDomain α L) (contDiffOn_outerSeedChirp α L) hKo ho
  refine ⟨max B O, hB.trans (le_max_left _ _), fun δ => ⟨?_, ?_⟩⟩
  · intro p v w χ hv hw
    exact (hb' δ hv hw).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg δ)) (norm_nonneg _))
  · intro κ χ μ p v w hv hw
    have hnorm : ‖((0 : ℝ), v) - (0, w)‖ = ‖v - w‖ := by
      rw [Prod.mk_sub_mk, sub_self, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
    exact ((ho' δ hv hw).trans_eq (by rw [hnorm])).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg δ)) (norm_nonneg _))

section Localized

variable {X Y I : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- The order-zero source norm takes the sum of the chart norms at a common
localization center and then the supremum over centers. The measures include
the chart volume densities and the localization weights. -/
@[expose] noncomputable def seedLocalizedSourceNorm
    (μ : I → Measure X) (ν : I → Measure Y) (f : X → ℝ) (g : Y → ℝ) : ℝ :=
  ⨆ i, lpNorm f 2 (μ i) + lpNorm g 2 (ν i)

/-- The uniform two-chart weighted bound gives a bound on the localized norm. -/
theorem seedLocalizedSourceNorm_le [Nonempty I] {μ : I → Measure X} {ν : I → Measure Y}
    {f : X → ℝ} {g : Y → ℝ} {D : ℝ}
    (h : ∀ i, lpNorm f 2 (μ i) + lpNorm g 2 (ν i) ≤ D) :
    seedLocalizedSourceNorm μ ν f g ≤ D :=
  ciSup_le h

omit [MeasurableSpace X] in
/-- Subtract the two equations with the same source. The difference of
coefficients acts on the second output. A trial-independent part cancels
through the difference of the undamped operators. -/
theorem seed_chirp_subtract_output_equations
    {P V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [AddCommGroup V] [Module ℝ V]
    (D E : V →ₗ[ℝ] X → ℝ) (J : V →ₗ[ℝ] X → P)
    (A B : X → P →L[ℝ] ℝ) (u v : V) (s : X → ℝ)
    (hu : ∀ x, D u x + A x (J u x) = s x)
    (hv : ∀ x, E v x + B x (J v x) = s x) :
    (fun x => D (u - v) x + A x (J (u - v) x)) =
      fun x => (E - D) v x + (B x - A x) (J v x) := by
  funext x
  simp only [map_sub, Pi.sub_apply]
  change D u x - D v x + (A x (J u x) - A x (J v x)) =
    E v x - D v x + (B x (J v x) - A x (J v x))
  linarith only [hu x, hv x]

/-- The quarter contraction margin absorbs the added chirp. The two
first-jet comparisons are measured in the same local weights as the two
residuals. The low inverse is applied to the source obtained by subtracting
the output equations. -/
theorem seed_chirp_low_contraction_slack [Nonempty I]
    {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {Hb Ho : Type*} [NormedAddCommGroup Hb] [NormedAddCommGroup Ho]
    {μ : I → Measure X} {ν : I → Measure Y}
    {Ab Bb : X → P →L[ℝ] ℝ} {Ao Bo : Y → Q →L[ℝ] ℝ}
    {q : X → P × Hb} {r : Y → Q × Ho} {v w : X → P} {V W : Y → Q}
    {gb : X → ℝ} {go : Y → ℝ}
    {C M gain L b d N δ : ℝ}
    (hC : 0 ≤ C) (hM : 0 ≤ M) (hL : 0 ≤ L) (hd : 0 ≤ d)
    (hbase : L * b ≤ 1 / 4) (hchirp : L * (C * M * gain) * |δ| ≤ 1 / 4)
    (hb : ∀ i, MemLp gb 2 (μ i) ∧ MemLp go 2 (ν i) ∧
      lpNorm gb 2 (μ i) + lpNorm go 2 (ν i) ≤ b * d)
    (hvb : ∀ i, MemLp (fun x => v x - w x) 2 (μ i))
    (hvo : ∀ i, MemLp (fun x => V x - W x) 2 (ν i))
    (hjet : ∀ i, lpNorm (fun x => v x - w x) 2 (μ i) +
      lpNorm (fun x => V x - W x) 2 (ν i) ≤ gain * d)
    (hAb : ∀ x, ‖Ab x - Bb x‖ ≤ C * |δ| * ‖v x - w x‖)
    (hAo : ∀ x, ‖Ao x - Bo x‖ ≤ C * |δ| * ‖V x - W x‖)
    (hqb : ∀ x, ‖q x‖ ≤ M) (hqo : ∀ x, ‖r x‖ ≤ M)
    (hmb : ∀ i, AEStronglyMeasurable (fun x => (Ab x - Bb x) (q x).1) (μ i))
    (hmo : ∀ i, AEStronglyMeasurable (fun x => (Ao x - Bo x) (r x).1) (ν i))
    (hInv : N ≤ L * seedLocalizedSourceNorm μ ν
      (gb + fun x => (Ab x - Bb x) (q x).1) (go + fun x => (Ao x - Bo x) (r x).1)) :
    N ≤ (1 / 2) * d := by
  have hs : seedLocalizedSourceNorm μ ν
      (gb + fun x => (Ab x - Bb x) (q x).1) (go + fun x => (Ao x - Bo x) (r x).1) ≤
      (b + (C * M * gain) * |δ|) * d := by
    apply seedLocalizedSourceNorm_le
    intro i
    obtain ⟨_, hpb⟩ := seed_chirp_product_weighted_bound hC hM
      (.of_forall hAb) (.of_forall fun x => (norm_fst_le (q x)).trans (hqb x)) (hmb i) (hvb i)
    obtain ⟨_, hpo⟩ := seed_chirp_product_weighted_bound hC hM
      (.of_forall hAo) (.of_forall fun x => (norm_fst_le (r x)).trans (hqo x)) (hmo i) (hvo i)
    have ht := add_le_add
      (lpNorm_add_le (g := fun x => (Ab x - Bb x) (q x).1) (hb i).1
        (by norm_num : (1 : ℝ≥0∞) ≤ 2))
      (lpNorm_add_le (g := fun x => (Ao x - Bo x) (r x).1) (hb i).2.1
        (by norm_num : (1 : ℝ≥0∞) ≤ 2))
    refine ht.trans ?_
    calc
      _ ≤ b * d + (C * M * |δ|) * (gain * d) := by
        have h := mul_le_mul_of_nonneg_left (hjet i) (show 0 ≤ C * M * |δ| by positivity)
        rw [mul_add] at h
        linarith only [(hb i).2.2, hpb, hpo, h]
      _ = _ := by ring
  refine hInv.trans ((mul_le_mul_of_nonneg_left hs hL).trans ?_)
  have h : L * (b + (C * M * gain) * |δ|) ≤ 1 / 2 := by
    rw [mul_add, ← mul_assoc L]
    linarith only [hbase, hchirp]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right h hd

end Localized

/-- An interior trace satisfying the fixed-point equation in an uncut chart
has zero physical residual at that same trace. -/
theorem acousticInterior_seed_chirp_fixedPoint_residual_zero {n : ℕ}
    {α δ c B w₀ W₀ : ℝ} {p v : SeedFirstJet n} (H K : SeedHessianJet n)
    (hc : c ≠ 0) (hw₀ : w₀ ≤ seedSlope p) (hW₀ : W₀ ≤ seedSpacelike p)
    (hwpos : 0 < w₀) (hWpos : 0 < W₀) (hB : 0 ≤ B)
    (htime : |v.1| ≤ B) (hspace : ∑ i, v.2 i ^ 2 ≤ B ^ 2)
    (hwBudget : |c| * B ≤ w₀ / 2)
    (hWBudget : 2 * (|c| * B) + (|c| * B) ^ 2 ≤ W₀ / 2)
    (hfix : seedTrialOperator α c p v v H K +
      seedChirpCoefficient (interiorSeedChirp α) c δ 1 p v v =
        -acousticInteriorResidual α δ p H / c) :
    acousticInteriorResidual α δ (seedJetSegment p v c 1) (H + c • K) = 0 :=
  (seed_chirp_fixedPoint_residual_zero_iff hc
    (acousticInterior_seed_chirp_normalized_difference H K hc hw₀ hW₀ hwpos hWpos
      hB htime hspace hwBudget hWBudget)).mp hfix

/-- The fixed-point equation in the outer portion of the interior solve
gives the uncut scaled equation wherever both cutoffs are one. -/
theorem acousticOuter_seed_chirp_fixedPoint_residual_zero
    {α L κ δ c μ : ℝ} {p v : AcousticOuterFirstJet} (H K : AcousticOuterSecondJet)
    (hc : c ≠ 0) (hμ : μ ≠ 0)
    (hz : ((κ, p), (0, v)) ∈ seedChirpSegmentDomain (outerSeedChirpDomain α L) c)
    (hfix : (μ * c) * (outerSeedTrialOperator α L κ c p v v H K +
      seedChirpCoefficient (outerSeedChirp α L) c δ 1 (κ, p) (0, v) (0, v)) =
        -μ * acousticOuterResidual α L κ δ p H) :
    acousticOuterResidual α L κ δ (p + c • v) (H + c • K) = 0 := by
  let A := outerSeedTrialOperator α L κ c p v v H K +
    seedChirpCoefficient (outerSeedChirp α L) c δ 1 (κ, p) (0, v) (0, v)
  have hdiff := acousticOuter_seed_chirp_normalized_difference (μ := μ) (δ := δ) H K hc hz
  change μ * (_ - _) = (μ * c) * A at hdiff
  have hdiff' : (acousticOuterResidual α L κ δ (p + c • v) (H + c • K) -
      acousticOuterResidual α L κ δ p H) / c = A := by
    apply (div_eq_iff hc).mpr
    exact mul_left_cancel₀ hμ (by simpa only [mul_assoc, mul_comm c A] using hdiff)
  apply (seed_chirp_fixedPoint_residual_zero_iff hc hdiff').mp
  apply (eq_div_iff hc).mpr
  apply mul_left_cancel₀ hμ
  change (μ * c) * A = -μ * acousticOuterResidual α L κ δ p H at hfix
  simpa only [mul_assoc, mul_comm c A, neg_mul, mul_neg] using hfix

end NLW
