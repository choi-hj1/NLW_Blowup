module

public import NLW.Acoustic.OuterExactApriori
public import NLW.Acoustic.FiniteNonlinearTopOrder
import NLW.Acoustic.BaseFamilyOuterPrefixRegularity
import NLW.Acoustic.FinitePhysicalEnergyGronwall
import NLW.Acoustic.BaseFamilyOuterPrefixSmall
import all NLW.Acoustic.OuterExactApriori
import all NLW.Acoustic.OuterExactGrowth
import all NLW.Acoustic.BaseFamilyOuterPrefixInitial
import all NLW.Acoustic.BaseFamilyOuterPrefixEmbedding
import all NLW.Acoustic.BaseFamilyOuterPrefixEnergy
import all NLW.Acoustic.FinitePhysicalMixedTame
import all NLW.Acoustic.FiniteNonlinearLocalSolution
import all NLW.Acoustic.FiniteNonlinearUniqueness

/-! # Existence of the exact solution on the whole interval of the comparison

Section 6.3, existence on the entire interval, for which Lemma B.4(ii) applies since at fixed `ε`
the sphere is compact. The local estimates at all centers bound the solution in the tube of the
comparison. At a fixed radius `J` they also bound all word norms, which is the continuation
criterion. The dependence of this last bound on `J` is irrelevant: it does not enter the hypotheses.
The initial data have finite regularity only.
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
local notation "toL2" => shiftedAcousticArrayToL2
local notation "𝒲" => graphWordsThrough MixedLetter

local instance instCompactSpaceUnitSphereOuterExactExistence : CompactSpace UnitSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)

private theorem wordBound_lower {J : ℝ} {n m : ℕ} (h : n ≤ m)
    {x : L2Array (Fin 6) outerTransverseMeasure} {Q : ℝ} (hx : FiniteAcousticWordBound J m x Q) :
    FiniteAcousticWordBound J n x Q := by
  obtain ⟨d, hd, hQ⟩ := hx
  refine ⟨d, fun w hw ↦ hd w (hw.trans h), le_trans (Real.sqrt_le_sqrt ?_) hQ⟩
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun w hw ↦ ?_) fun _ _ _ ↦ sq_nonneg _
  exact mem_graphWordsThrough.mpr ((mem_graphWordsThrough.mp hw).trans h)

/-- An evolution with a bounded top word norm keeps finitely many additional
word orders of its initial data. Only these orders of the data are used. -/
theorem FiniteAcousticLocalEvolution.outerExact_exists_finite_orders
    {mode : FiniteGraphNormalization} {ε : ℝ} {hε : ε ≠ 0} {α ℓ δ γ J : ℝ} {Ω : ℝ × ℝ}
    {B : ℝ → C(X, FiniteAcousticBackground)} {a b c S Q : ℝ} {m : ℕ}
    {g : C(X, Vec)} {G : List L → ℝ → C(X, Vec)} {V : ℝ → C(X, Vec)}
    (h : FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B a b c (m - 5) g G V)
    (hm : 12 ≤ m) (hJ : 4 ≤ J) (hab : a < b) (hc : 0 < c)
    (F : ℝ × ((ℝ × ℝ) × Space) → FiniteAcousticBackground) (hF : ContDiff ℝ ∞ F)
    (hB : ∀ (t : ℝ) (θ : ℝ × ℝ) (y : UnitSphere),
      B t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) = F (t, (θ, y)))
    (hS : ∀ t ∈ Icc a b, FiniteAcousticWordBound J m (toL2 (G [] t)) S)
    (n : ℕ) (hg : FiniteAcousticWordBound J (m + n) (toL2 g) Q) :
    ∃ (S' : ℝ) (G' : List L → ℝ → C(X, Vec)) (V' : ℝ → C(X, Vec)),
      FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B a b c (m + n - 5) g G' V' ∧
      (∀ t ∈ Icc a b, FiniteAcousticWordBound J (m + n) (toL2 (G' [] t)) S') ∧
      EqOn (G' []) (G []) (Icc a b) := by
  induction n with
  | zero => exact ⟨S, G, V, h, hS, fun _ _ ↦ rfl⟩
  | succ n ih =>
    obtain ⟨S₁, G₁, V₁, h₁, hS₁, he₁⟩ := ih (wordBound_lower (by omega) hg)
    obtain ⟨S₂, G₂, V₂, h₂, hS₂, he₂⟩ :=
      h₁.exists_raise_order (by omega) hJ hab hc F hF hB hS₁ hg
    exact ⟨S₂, G₂, V₂, h₂, hS₂, he₂.trans he₁⟩

/-- At a fixed radius the localizing weight is bounded below on the whole
sphere. This is used only for the qualitative continuation criterion. -/
private theorem outerExactWeight_lower (ε J : ℝ) (p : UnitSphere) (x : X) :
    J ^ 2 / (1 + ε ^ 2 * (2 * J ^ 2)) ^ 2 ≤ outerExactWeight ε J p x := by
  have h₀ := outerExactHeight_nonneg J p x
  have h₁ : outerExactHeight J p x ≤ 2 * J ^ 2 := by
    have h := abs_real_inner_le_norm (x.2 : Space) (p : Space)
    rw [mem_sphere_zero_iff_norm.mp x.2.property, mem_sphere_zero_iff_norm.mp p.property,
      mul_one] at h
    have h' := mul_le_mul_of_nonneg_left (neg_le_of_abs_le h) (sq_nonneg J)
    unfold outerExactHeight
    linarith only [h']
  have h₂ := mul_nonneg (sq_nonneg ε) h₀
  have h₃ := mul_le_mul_of_nonneg_left h₁ (sq_nonneg ε)
  rw [outerExactWeight_apply]
  refine div_le_div_of_nonneg_left (sq_nonneg J) (by positivity) ?_
  exact pow_le_pow_left₀ (by positivity) (by linarith only [h₃]) 2

/-- At a fixed radius the localized square integral at one center bounds the
square integrals of all spatial words. -/
private theorem norm_toL2_word_sq_le {ε J θ lam tau a b w₀ : ℝ} {l : ℕ}
    (hθ₁ : θ ≤ 1) (hl : 0 < lam) (hτ : 0 < tau) (hw₀ : 0 < w₀)
    (hω : ∀ p : List MixedLetter, p.length ≤ l → w₀ ≤ θ * ω lam tau p)
    (G : List L → ℝ → C(X, Vec)) (p : UnitSphere) (t : ℝ) (w : List L) (hw : w.length ≤ l) :
    J ^ 2 / (1 + ε ^ 2 * (2 * J ^ 2)) ^ 2 * (w₀ ^ 2 * ‖toL2 (G w t)‖ ^ 2) ≤
      outerExactSquare ε J θ lam tau a b l G p t := by
  let q : List MixedLetter := w.map some
  have hq : mixedTime q = 0 ∧ mixedSpace q = w := by
    simpa only [List.replicate_zero, List.nil_append] using mixed_normal_form 0 w
  have hql : q.length ≤ l := by simpa only [q, List.length_map] using hw
  have hωq := hω q hql
  have hωp := mixedWordWeight_pos hl hτ q
  have hx (x : X) : weightedMixedWord θ lam tau a b G q t x =
      ω lam tau q • outgoingScaleVec θ (G w t x) := by
    simp only [weightedMixedWord, hq.1, hq.2, iteratedDerivWithin_zero]
    rfl
  refine le_trans ?_ (Finset.single_le_sum (f := fun q ↦ ∫ x, outerExactWeight ε J p x *
    ∑ i, weightedMixedWord θ lam tau a b G q t x i ^ 2 ∂μ) (fun _ _ ↦ integral_nonneg fun x ↦
      mul_nonneg (outerExactWeight_nonneg ε J p x) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    (mem_graphWordsThrough.mpr hql))
  rw [norm_sq_shiftedAcousticArrayToL2, ← integral_const_mul, ← integral_const_mul]
  refine integral_mono (integrable_of_continuous_outerTransverse (by fun_prop))
    (integrable_of_continuous_outerTransverse (by fun_prop)) fun x ↦ ?_
  refine mul_le_mul (outerExactWeight_lower ε J p x) ?_
    (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    (outerExactWeight_nonneg ε J p x)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [hx, Pi.smul_apply, outgoingScaleVec_apply, smul_eq_mul, ← mul_pow, ← mul_assoc, mul_pow,
    mul_pow]
  refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hw₀.le (hωq.trans ?_) 2) (sq_nonneg _)
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (le_outgoingPotentialWeight hθ₁ i) hωp.le

/-- Section 6.3, the exact solution on the whole interval `[a, D]` of the comparison, on the whole
torus times the sphere, in either normalization. The tube condition asks that the actual equation be
nondegenerate with margin `c` for all states of size at most `r` about the comparison. The data have
the finite regularity `2 m + 3`. The smallness conditions are those of `exists_outerExact_apriori`
with `l = m - 1`, `low = m - 5`; the radius `J` does not enter them. The solution stays `κ`-close to
the comparison in the mixed words through order `m - 5`. -/
theorem exists_outerExact_evolution :
    ∃ K > (0 : ℝ), ∀ {mode : FiniteGraphNormalization} {ε : ℝ} (hε : ε ≠ 0) {α ℓ δ γ J : ℝ}
      {Ω : ℝ × ℝ} {B : ℝ → C(X, FiniteAcousticBackground)} {a c D : ℝ} {m : ℕ} {g : C(X, Vec)}
      {C Λ lam tau θ r ρ w₀ : ℝ} {m₀ Ψ : ℝ → ℝ} {bg : Jet FiniteAcousticBackground}
      {A₀ R₀ : Jet Mat} {S₀ : L → Jet Mat} {f₀ : Jet Vec}, 12 ≤ m →
    OuterExactReference mode (2 * (m - 1)) C m₀ Λ lam tau θ r ρ ε α ℓ δ γ J Ω B a D
      bg A₀ R₀ S₀ f₀ → 0 < c →
    ∀ (F : ℝ × ((ℝ × ℝ) × Space) → FiniteAcousticBackground), ContDiff ℝ ∞ F →
    (∀ (t : ℝ) (θ : ℝ × ℝ) (x : UnitSphere),
      B t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), x) = F (t, (θ, x))) →
    (∀ t ∈ Icc a D, ∀ x (u : Vec), ‖u‖ ≤ r → (B t x, u) ∈ finiteAcousticPointDomain mode ε α ℓ γ ∧
      ∀ z : Vec, c * (∑ i, z i ^ 2) ≤ z ⬝ᵥ
        (Matrix.of (finiteAcousticPointCoefficients mode ε α ℓ δ γ (B t x, u)).1 *ᵥ z)) →
    0 < ε → ε ≤ 1 → a < D → 4 ≤ J → 0 ≤ C → 1 ≤ Λ → 0 ≤ r → 0 ≤ ρ →
    0 < θ → θ ≤ 1 → 0 < lam → lam ≤ 1 → 0 < tau → tau ≤ 1 → 0 < w₀ → w₀ ≤ 1 →
    (∀ p : List MixedLetter, p.length ≤ 2 * (m - 1) → w₀ ≤ θ * ω lam tau p) →
    (∀ t ∈ Ioo a D, 0 < m₀ t) → ContinuousOn Ψ (Icc a D) →
    (∀ t ∈ Ioo a D, HasDerivAt Ψ (m₀ t)⁻¹ t) →
    ∀ {Gr : ℝ}, (∀ t ∈ Icc a D, Real.exp (outerExactRate (m - 1) C * (Ψ t - Ψ a)) ≤ Gr) →
    ∀ {σ : ℝ}, 0 < σ → ∀ {g₀ : List L → C(X, Vec)}, g₀ [] = g →
    (∀ q : List L, q.length < 2 * m + 3 → ∀ (j : L) (s : ℝ),
      HasDerivAt (fun r ↦ (g₀ q).comp (finiteAcousticTangentialFlow J j r))
        ((g₀ (j :: q)).comp (finiteAcousticTangentialFlow J j s)) s) →
    (∀ q : List L, q.length ≤ 2 * m + 3 → ‖g₀ q‖ ≤ σ) →
    ∀ {κ : ℝ}, 0 < κ → κ ≤ 1 → κ ≤ r →
    θ⁻¹ ^ 2 * (outgoingDifferenceConstant Λ (m - 1) + outgoingDifferenceConstant Λ (m - 5)) * κ ≤
      C * w₀ →
    outerExactInitialSize Λ C w₀ (c / 4) σ ρ (2 * (m - 1)) ≤ 1 →
    outerExactInitialSize Λ C w₀ (c / 4) σ ρ (2 * (m - 1)) ≤ r →
    ((𝒲 (m - 5)).card : ℝ) * outerExactInitialSize Λ C w₀ (c / 4) σ ρ (2 * (m - 1)) < κ * w₀ →
    K * outerExactFinalEnergy ε Λ C w₀ (c / 4) σ ρ Gr (D - a) (2 * (m - 1)) (m - 1) <
      c / 4 * (w₀ * (κ * w₀ / ((𝒲 (m - 5)).card : ℝ))) ^ 2 →
    ∃ (G : List L → ℝ → C(X, Vec)) (V : ℝ → C(X, Vec)),
      FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B a D c (2 * (m - 1)) g G V ∧
      (∀ t ∈ Icc a D, ∀ w : List L, w.length ≤ m - 5 → ‖G w t‖ ≤ κ) ∧
      ∀ t ∈ Ioo a D, ∀ v : List MixedLetter, v.length ≤ m - 5 → ∀ x, ‖mixedJet 1 G v t x‖ ≤ κ := by
  classical
  obtain ⟨K, hK, hap⟩ := exists_outerExact_apriori
  refine ⟨K, hK, ?_⟩
  intro mode ε hε α ℓ δ γ J Ω B a c D m g C Λ lam tau θ r ρ w₀ m₀ Ψ bg A₀ R₀ S₀ f₀ hm hE hc F hF hB
    hTube hε₀ hε₁ haD hJ hC hΛ hr hρ hθ hθ₁ hl hl₁ hτ hτ₁ hw₀ hw₁ hω hm₀ hΨ hΨd Gr hGr σ hσ g₀ hg₀
    hgd hgσ κ hκ hκ₁ hκr hsmall h₁ h₂ h₃ hfin
  have hc₄ : 0 < c / 4 := by positivity
  have hword := finiteAcousticWordBound_of_small_words (l := 2 * m + 3) hgd hgσ
  rw [hg₀] at hword
  have hbound {b : ℝ} (hab : a < b) (hbD : b ≤ D)
      {G : List L → ℝ → C(X, Vec)} {V : ℝ → C(X, Vec)}
      (h : FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B a b (c / 4) (2 * (m - 1)) g G V) :=
    hap hE h hc₄ F hF hB hε₀ hε₁ hab hbD hJ hC hΛ hr hρ hθ hθ₁ hl hl₁ hτ hτ₁ hw₀ hw₁ hω hm₀ hΨ
      hΨd (l := m - 1) (low := m - 5) (by omega) (by omega) (by omega) le_rfl le_rfl (by omega) hGr
      hσ (fun q hq ↦ by
        have hi : G q a = g₀ q := by
          induction q with
          | nil => rw [h.1, hg₀]
          | cons j q ih =>
            have hq' : q.length < 2 * (m - 1) := hq
            have e₁ := h.2.2.2.1 a ⟨le_rfl, hab.le⟩ q hq' j 0
            rw [ih hq'.le] at e₁
            have e₂ := e₁.unique (hgd q (by omega) j 0)
            simpa only [finiteAcousticTangentialFlow_zero, ContinuousMap.comp_id] using e₂
        rw [hi]
        exact hgσ q (by omega)) hκ hκ₁ hκr hsmall h₁ h₂ h₃ hfin
  let N : ℝ := J ^ 2 / (1 + ε ^ 2 * (2 * J ^ 2)) ^ 2 * w₀ ^ 2 * (c / 4)
  have hJ₀ : 0 < J := by linarith only [hJ]
  have hN : 0 < N := by positivity
  let P := outerExactFinalEnergy ε Λ C w₀ (c / 4) σ ρ Gr (D - a) (2 * (m - 1)) (m - 1) / N
  have hBc : Continuous B := (finiteAcousticBackground_regular_of_ambient J B F hF hB).1.continuous
  let f : ℝ × X × Vec → FiniteAcousticPoint := fun q ↦ (B q.1 q.2.1, q.2.2)
  have hf : Continuous f :=
    ((hBc.comp continuous_fst).eval (continuous_fst.comp continuous_snd)).prodMk
      (continuous_snd.comp continuous_snd)
  let Kc : Set FiniteAcousticPoint := f '' (Icc a D ×ˢ (univ ×ˢ Metric.closedBall 0 r))
  have hKc : IsCompact Kc :=
    (isCompact_Icc.prod (isCompact_univ.prod (isCompact_closedBall 0 r))).image hf
  have hmem {t : ℝ} (ht : t ∈ Icc a D) (x : X) {u : Vec} (hu : ‖u‖ ≤ r) : (B t x, u) ∈ Kc :=
    ⟨(t, x, u), ⟨ht, mem_univ _, by simpa using hu⟩, rfl⟩
  have hKT (q : FiniteAcousticPoint) (hq : q ∈ Kc) :
      ∃ t ∈ Icc a D, ∃ x, ∃ u : Vec, ‖u‖ ≤ r ∧ q = (B t x, u) := by
    obtain ⟨⟨t, x, u⟩, ⟨ht, -, hu⟩, rfl⟩ := hq
    exact ⟨t, ht, x, u, by simpa using hu, rfl⟩
  have hraise {b c' : ℝ} (hc' : 0 < c') (hab : a < b) {G : List L → ℝ → C(X, Vec)}
      {V : ℝ → C(X, Vec)} {S : ℝ}
      (h : FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B a b c' (m - 5) g G V)
      (hS : ∀ t ∈ Icc a b, FiniteAcousticWordBound J m (toL2 (G [] t)) S) :
      ∃ (G' : List L → ℝ → C(X, Vec)) (V' : ℝ → C(X, Vec)),
        FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B a b c' (2 * (m - 1)) g G' V' ∧
        EqOn (G' []) (G []) (Icc a b) := by
    obtain ⟨_, G', V', h', -, he⟩ := h.outerExact_exists_finite_orders hm hJ hab hc' F hF hB hS (m + 3)
      (wordBound_lower (by omega) hword)
    rw [show m + (m + 3) - 5 = 2 * (m - 1) by omega] at h'
    exact ⟨G', V', h', he⟩
  have hga : ‖g‖ ≤ r := by
    have h := hgσ [] (Nat.zero_le _)
    rw [hg₀] at h
    refine h.trans (le_trans ?_ h₂)
    have hf := one_le_pow₀ (n := 2 * (m - 1))
      (one_le_outgoingInitialFactor (zero_le_one.trans hΛ) hC hw₀ hc₄ (2 * (m - 1)))
    have hσρ : 0 ≤ 2 * σ + ρ := by positivity
    exact (by linarith only [hσ, hρ] : σ ≤ 2 * σ + ρ).trans (le_mul_of_one_le_left hσρ hf)
  let p₀ : UnitSphere := ⟨EuclideanSpace.single 0 1, mem_sphere_zero_iff_norm.mpr (by simp)⟩
  obtain ⟨R, G, V, hG, hGR⟩ := exists_finiteAcousticNonlinearEvolution_of_lowerWordBound m hm mode hε
    α ℓ δ γ Ω hJ B F hF hB haD g (wordBound_lower (by omega) hword) hc
    (Real.sqrt_nonneg (((graphWordsThrough L (m - 1)).card : ℝ) * P))
    hKc (fun q hq ↦ by
      obtain ⟨t, ht, x, u, hu, rfl⟩ := hKT q hq
      exact (hTube t ht x u hu).1)
    (fun x ↦ hmem ⟨le_rfl, haD.le⟩ x ((g.norm_coe_le_norm x).trans hga))
    (fun q hq ↦ by
      obtain ⟨t, ht, x, u, hu, rfl⟩ := hKT q hq
      exact (hTube t ht x u hu).2)
    (by
      intro b hab hbD G V h ⟨S, hS⟩ t ht
      obtain ⟨G', V', h', he⟩ := hraise hc₄ hab h hS
      obtain ⟨hs, -, hsq⟩ := hbound hab hbD h'
      refine ⟨fun x ↦ hmem ⟨ht.1, ht.2.trans hbD⟩ x ?_, fun w ↦ toL2 (G' w t), fun w hw ↦ ?_, ?_⟩
      · rw [← he ht]
        exact (((G' [] t).norm_coe_le_norm x).trans (hs t ht [] (Nat.zero_le _))).trans hκr
      · rw [← he ht]
        exact h'.hasShiftedAcousticTangentialWord ht w (by omega)
      · refine Real.sqrt_le_sqrt ?_
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_le_sum fun w hw ↦ ?_
        have h₅ := norm_toL2_word_sq_le (ε := ε) (J := J) (a := a) (b := b) hθ₁ hl hτ hw₀
          (fun p hp ↦ hω p (by omega)) G' p₀ t w (mem_graphWordsThrough.mp hw)
        have h₆ := (mul_le_mul_of_nonneg_left h₅ hc₄.le).trans (hsq t ht _)
        rw [le_div_iff₀ hN]
        exact (by dsimp only [N]; ring : _ = _).trans_le h₆)
  obtain ⟨G', V', hG', -⟩ := hraise hc haD hG fun t ht ↦ (hGR t ht).1
  have hG₄ : FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B a D (c / 4) (2 * (m - 1)) g G' V' := by
    refine ⟨hG'.1, hG'.2.1, hG'.2.2.1, hG'.2.2.2.1, fun t ht ↦ ⟨(hG'.2.2.2.2 t ht).1, fun x ↦ ?_⟩⟩
    obtain ⟨hd, hM, heq⟩ := (hG'.2.2.2.2 t ht).2 x
    refine ⟨hd, fun z ↦ le_trans ?_ (hM z), heq⟩
    exact mul_le_mul_of_nonneg_right (by linarith only [hc])
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  obtain ⟨hs, hmix, -⟩ := hbound haD le_rfl hG₄
  exact ⟨G', V', hG', hs, hmix⟩

end NLW
