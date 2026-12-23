module

public import NLW.Acoustic.OuterExactInitial
public import NLW.Acoustic.OuterExactEmbedding
import all NLW.Acoustic.OuterExactInitial
import all NLW.Acoustic.OuterExactGrowth
import all NLW.Acoustic.BaseFamilyOuterPrefixInitial
import all NLW.Acoustic.BaseFamilyOuterPrefixEmbedding
import all NLW.Acoustic.BaseFamilyOuterPrefixEnergy
import all NLW.Acoustic.BaseFamilyOuterPrefixSource
import all NLW.Acoustic.FinitePhysicalMixedTame

/-! # Short words from the localized energies

Section 6.2: local embedding controls the short mixed words at a point by the localized square
integral centered at this point. The only losses are the inverse of the smallest word weight and a
numerical constant.
-/

public section

namespace NLW

open Filter Function MeasureTheory Set
open scoped ContDiff Matrix Topology

local notation "X" => OuterTorus × UnitSphere
local notation "μ" => outerTransverseMeasure
local notation "L" => ShiftedAcousticTangentialLetter
local notation "Vec" => Fin 6 → ℝ
local notation "Mat" => Fin 6 → Fin 6 → ℝ
local notation "MixedLetter" => AcousticMixedLetter
local notation "Jet" => AcousticJet
local notation "mixedJet" => finiteAcousticMixedJet
local notation "ω" => mixedWordWeight
local notation "𝒲" => graphWordsThrough MixedLetter

local instance instCompactSpaceUnitSphereOuterExactShort : CompactSpace UnitSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)

/-- Section 6.2, local embedding for the differences: a mixed word with four spare orders at the
point `x` is bounded by the localized square integral centered at `x.2`. The numerical constant `K`
depends on nothing, in particular not on the radius `J`. -/
theorem exists_norm_mixedJet_sq_le_outerExactSquare :
    ∃ K > (0 : ℝ), ∀ {mode : FiniteGraphNormalization} {ε : ℝ} {hε : ε ≠ 0} {α ℓ δ γ J : ℝ}
      {Ω : ℝ × ℝ} {B : ℝ → C(X, FiniteAcousticBackground)} {a b c : ℝ} {k : ℕ} {g : C(X, Vec)}
      {G : List L → ℝ → C(X, Vec)} {V : ℝ → C(X, Vec)},
      FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B a b c k g G V → 0 < c →
      ∀ (F : ℝ × ((ℝ × ℝ) × Space) → FiniteAcousticBackground), ContDiff ℝ ∞ F →
      (∀ (t : ℝ) (θ : ℝ × ℝ) (x : UnitSphere),
        B t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), x) = F (t, (θ, x))) →
      |ε| ≤ 1 → 4 ≤ J → ∀ {θ lam tau w₀ : ℝ} {l : ℕ}, 0 < θ → θ ≤ 1 → 0 < w₀ →
      (∀ p : List MixedLetter, p.length ≤ l → w₀ ≤ θ * ω lam tau p) →
      ∀ v : List MixedLetter, v.length + 4 ≤ l → v.length + 4 ≤ k →
      ∀ {t : ℝ}, t ∈ Ioo a b → ∀ x : X,
      w₀ ^ 2 * ‖mixedJet 1 G v t x‖ ^ 2 ≤ K * outerExactSquare ε J θ lam tau a b l G x.2 t := by
  obtain ⟨K, hK₀, hK⟩ := exists_norm_sq_le_outerExactWeight
  refine ⟨K * ((𝒲 4).card : ℝ) + 1, by positivity, ?_⟩
  intro mode ε hε α ℓ δ γ J Ω B a b c k g G V hL hc F hF hB hε₁ hJ θ lam tau w₀ l hθ hθ₁ hw₀ hω v
    hvl hvk t ht x
  have hu := hL.hasMixedJets_words hc F hF hB
  let u : Jet Vec := fun w ↦ mixedJet 1 G (w ++ v)
  have hu' : HasMixedJets 1 J a b 4 u := fun w hw j s hs y ↦
    hu (w ++ v) (by rw [List.length_append]; omega) j s hs y
  have hcont (w : List MixedLetter) (_ : w.length ≤ 4) : Continuous (u w t) := by
    change Continuous fun y ↦ (1 : ℝ) ^ mixedTime (w ++ v) •
      iteratedDeriv (mixedTime (w ++ v)) (G (mixedSpace (w ++ v))) t y
    exact (iteratedDeriv (mixedTime (w ++ v)) (G (mixedSpace (w ++ v))) t).continuous.const_smul
      ((1 : ℝ) ^ mixedTime (w ++ v))
  have h := hK hε₁ hJ hu' ht hcont x
  let E := outerExactSquare ε J θ lam tau a b l G x.2 t
  have hE₀ : 0 ≤ E := outerExactSquare_nonneg ..
  have hterm (w : List MixedLetter) (hw : w ∈ 𝒲 4) :
      w₀ ^ 2 * (∫ y, outerExactWeight ε J x.2 y * ∑ i, u w t y i ^ 2 ∂μ) ≤ E := by
    have hw' := mem_graphWordsThrough.mp hw
    have hlen : (w ++ v).length ≤ l := by rw [List.length_append]; omega
    have hωp := hω _ hlen
    refine le_trans ?_ (Finset.single_le_sum (f := fun q ↦ ∫ y, outerExactWeight ε J x.2 y *
      ∑ i, weightedMixedWord θ lam tau a b G q t y i ^ 2 ∂μ) (fun _ _ ↦ integral_nonneg fun y ↦
        mul_nonneg (outerExactWeight_nonneg ε J x.2 y) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      (mem_graphWordsThrough.mpr hlen))
    rw [← integral_const_mul]
    have := hcont w hw'
    refine integral_mono (integrable_of_continuous_outerTransverse (by fun_prop))
      (integrable_of_continuous_outerTransverse (by fun_prop)) fun y ↦ ?_
    dsimp only
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (outerExactWeight_nonneg ε J x.2 y)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [weightedMixedWord_apply θ lam tau G _ ht y, Pi.smul_apply, outgoingScaleVec_apply,
      smul_eq_mul, ← mul_pow, ← mul_assoc, mul_pow, mul_pow]
    refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hw₀.le (hωp.trans ?_) 2) (sq_nonneg _)
    rw [mul_comm]
    have hωq : 0 ≤ ω lam tau (w ++ v) := (pos_of_mul_pos_right (hw₀.trans_le hωp) hθ.le).le
    exact mul_le_mul_of_nonneg_left (le_outgoingPotentialWeight hθ₁ i) hωq
  have hsum := Finset.sum_le_sum hterm
  rw [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hsum
  change ‖mixedJet 1 G v t x‖ ^ 2 ≤ _ at h
  calc
    _ ≤ w₀ ^ 2 * (K * ∑ w ∈ 𝒲 4, ∫ y, outerExactWeight ε J x.2 y * ∑ i, u w t y i ^ 2 ∂μ) :=
      mul_le_mul_of_nonneg_left h (sq_nonneg _)
    _ = K * (w₀ ^ 2 * ∑ w ∈ 𝒲 4, ∫ y, outerExactWeight ε J x.2 y * ∑ i, u w t y i ^ 2 ∂μ) := by
      ring
    _ ≤ K * (((𝒲 4).card : ℝ) * E) := mul_le_mul_of_nonneg_left hsum hK₀
    _ ≤ (K * ((𝒲 4).card : ℝ) + 1) * E := by linarith only [hE₀]

section Evolution

variable {mode : FiniteGraphNormalization} {ε : ℝ} {hε : ε ≠ 0} {α ℓ δ γ J : ℝ} {Ω : ℝ × ℝ}
  {B : ℝ → C(X, FiniteAcousticBackground)} {a b c D : ℝ} {k M : ℕ} {g : C(X, Vec)}
  {G : List L → ℝ → C(X, Vec)} {V : ℝ → C(X, Vec)}
  {C Λ lam tau θ r ρ w₀ : ℝ} {m₀ : ℝ → ℝ} {bg : Jet FiniteAcousticBackground} {A₀ R₀ : Jet Mat}
  {S₀ : L → Jet Mat} {f₀ : Jet Vec}

/-- Section 6.2: at the initial time every weighted mixed word is small in the supremum norm, when
the spatial words of the data are small. -/
theorem OuterExactReference.initial_word_norm_le
    (hE : OuterExactReference mode M C m₀ Λ lam tau θ r ρ ε α ℓ δ γ J Ω B a D
      bg A₀ R₀ S₀ f₀)
    (hL : FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B a b c k g G V)
    (hc : 0 < c) (F : ℝ × ((ℝ × ℝ) × Space) → FiniteAcousticBackground) (hF : ContDiff ℝ ∞ F)
    (hB : ∀ (t : ℝ) (θ : ℝ × ℝ) (x : UnitSphere),
      B t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), x) = F (t, (θ, x)))
    (hab : a < b)
    (hl₁ : lam ≤ 1) (hτ₁ : tau ≤ 1) (hC : 0 ≤ C) (hΛ : 1 ≤ Λ) (hr : 0 ≤ r) (hw₀ : 0 < w₀)
    (hθ : 0 < θ) (hθ₁ : θ ≤ 1) (hl : 0 < lam) (hτ : 0 < tau)
    (hω : ∀ p : List MixedLetter, p.length ≤ M → w₀ ≤ θ * ω lam tau p)
    (hbD : b ≤ D) (hMk : M ≤ k) {σ : ℝ} (hσ : 0 < σ)
    (hdata : ∀ q : List L, q.length ≤ M → ‖G q a‖ ≤ σ) (hρ : 0 ≤ ρ)
    (h₁ : outgoingInitialFactor Λ C w₀ c M ^ M * (2 * σ + ρ) ≤ 1)
    (h₂ : outgoingInitialFactor Λ C w₀ c M ^ M * (2 * σ + ρ) ≤ r)
    (v : List MixedLetter) (hvM : 2 * v.length ≤ M)
    (hUc : ContinuousOn (weightedMixedWord θ lam tau a b G v) (Icc a b)) :
    ‖weightedMixedWord θ lam tau a b G v a‖ ≤
      outgoingInitialFactor Λ C w₀ c M ^ M * (2 * σ + ρ) := by
  classical
  have hΛ₀ : 0 ≤ Λ := zero_le_one.trans hΛ
  have hΓ₁ := one_le_outgoingInitialFactor hΛ₀ hC hw₀ hc M
  have hh₀ : 0 ≤ 2 * σ + ρ := by positivity
  have hH₀ : 0 ≤ outgoingInitialFactor Λ C w₀ c M ^ M * (2 * σ + ρ) :=
    mul_nonneg (pow_nonneg (zero_le_one.trans hΓ₁) _) hh₀
  have haI : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hnear : ∀ᶠ t in 𝓝[>] a, t ∈ Ioo a b ∧ ∀ q ∈ graphWordsThrough L M, ‖G q t‖ ≤ 2 * σ := by
    have hI : ∀ᶠ t in 𝓝[>] a, t ∈ Ioo a b := Ioo_mem_nhdsGT hab
    refine hI.and ?_
    rw [Filter.eventually_all_finset]
    intro q hq
    have hq' := mem_graphWordsThrough.mp hq
    have hcq := ((hL.2.2.1 q (hq'.trans hMk)).norm a haI).mono_left
      (nhdsWithin_le_of_mem (Icc_mem_nhdsGT hab))
    exact (hcq.eventually (gt_mem_nhds ((hdata q hq').trans_lt (by linarith only [hσ])))).mono
      fun _ h ↦ h.le
  have hlim : Tendsto (fun t ↦ ‖weightedMixedWord θ lam tau a b G v t‖) (𝓝[>] a)
      (𝓝 ‖weightedMixedWord θ lam tau a b G v a‖) :=
    (hUc a haI).norm.mono_left (nhdsWithin_le_of_mem (Icc_mem_nhdsGT hab))
  refine le_of_tendsto hlim ?_
  filter_upwards [hnear] with t ⟨ht, hq⟩
  refine (ContinuousMap.norm_le _ hH₀).mpr fun x ↦ ?_
  have hmix := hE.mixedJet_le_of_spatial hL hc F hF hB hl₁ hτ₁ hC hΛ hr hw₀ hθ hθ₁ hl hτ hω hbD
    hMk ht x hh₀ (by linarith only [hσ]) (fun q hq' ↦ (((G q t).norm_coe_le_norm x).trans
      (hq q (mem_graphWordsThrough.mpr hq'))).trans (le_add_of_nonneg_right hρ))
    h₁ h₂ M le_rfl v ((mixedParabolicOrder_le v).trans hvM)
  rw [weightedMixedWord_apply θ lam tau G v ht x, norm_smul, Real.norm_eq_abs,
    abs_of_pos (mixedWordWeight_pos hl hτ v)]
  exact (mul_le_of_le_one_left (norm_nonneg _)
    (mixedWordWeight_le_one hl hτ hl₁ hτ₁ v)).trans
      ((norm_outgoingScaleVec_le hθ hθ₁ _).trans hmix)

end Evolution

end NLW
