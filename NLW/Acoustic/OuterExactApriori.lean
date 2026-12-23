module

public import NLW.Acoustic.OuterExactShort
import NLW.Acoustic.OuterExactBootstrap
import all NLW.Acoustic.OuterExactGrowth
import all NLW.Acoustic.OuterExactInitial
import all NLW.Acoustic.OuterExactShort
import all NLW.Acoustic.BaseFamilyOuterPrefixInitial
import all NLW.Acoustic.BaseFamilyOuterPrefixEnergy
import all NLW.Acoustic.BaseFamilyOuterPrefixSource
import all NLW.Acoustic.BaseFamilyOuterPrefixEmbedding
import all NLW.Acoustic.FinitePhysicalMixedTame

/-! # The comparison estimate on an interval of existence

Section 6.2, Proposition 6.3 with the bootstrap that closes them. For a solution on `[a, b]` whose
initial spatial words and whose comparison residual are small, the short spatial words of the
difference stay small on `[a, b]` and the short mixed words on `(a, b)`. The energies at all centers
are used together. All constants are explicit in the coefficient bounds, the word weights and the
growth factor. The radius `J` of the sphere does not enter.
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

local instance instCompactSpaceUnitSphereOuterExactApriori : CompactSpace UnitSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)

/-- The supremum size of the initial mixed words. -/
noncomputable def outerExactInitialSize (Λ C w₀ c σ ρ : ℝ) (M : ℕ) : ℝ :=
  outgoingInitialFactor Λ C w₀ c M ^ M * (2 * σ + ρ)

/-- The bound for the localized energies on the whole interval, with growth
factor `Gr` and length `T`. -/
noncomputable def outerExactFinalEnergy (ε Λ C w₀ c σ ρ Gr T : ℝ) (M l : ℕ) : ℝ :=
  Gr * (outerExactInitialEnergy ε Λ C w₀ M l (outerExactInitialSize Λ C w₀ c σ ρ M) +
    outerExactRate l C * ρ ^ 2 * ((ε ^ 2)⁻¹ / 2) * T)

section Words

variable {a b θ lam tau w₀ : ℝ} {G : List L → ℝ → C(X, Vec)}

private theorem mul_norm_mixedJet_le (hθ : 0 < θ) (hθ₁ : θ ≤ 1) (hl : 0 < lam) (hτ : 0 < tau)
    (v : List MixedLetter) (hω : w₀ ≤ θ * ω lam tau v) {t : ℝ} (ht : t ∈ Ioo a b) (x : X) :
    w₀ * ‖mixedJet 1 G v t x‖ ≤ ‖weightedMixedWord θ lam tau a b G v t‖ := by
  refine le_trans ?_ ((weightedMixedWord θ lam tau a b G v t).norm_coe_le_norm x)
  rw [weightedMixedWord_apply θ lam tau G v ht x, norm_smul, Real.norm_eq_abs,
    abs_of_pos (mixedWordWeight_pos hl hτ v)]
  calc
    _ ≤ θ * ω lam tau v * ‖mixedJet 1 G v t x‖ := mul_le_mul_of_nonneg_right hω (norm_nonneg _)
    _ = ω lam tau v * (θ * ‖mixedJet 1 G v t x‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_norm_le_norm_outgoingScaleVec hθ hθ₁ _)
      (mixedWordWeight_pos hl hτ v).le

private theorem mul_norm_word_le (hθ : 0 < θ) (hθ₁ : θ ≤ 1) (hl : 0 < lam) (hτ : 0 < tau)
    (w : List L) (hω : w₀ ≤ θ * ω lam tau (w.map some)) (hw₀ : 0 < w₀) (t : ℝ) :
    w₀ * ‖G w t‖ ≤ ‖weightedMixedWord θ lam tau a b G (w.map some) t‖ := by
  have hq : mixedTime (w.map some) = 0 ∧ mixedSpace (w.map some) = w := by
    simpa only [List.replicate_zero, List.nil_append] using mixed_normal_form 0 w
  rw [mul_comm, ← le_div_iff₀ hw₀]
  refine (ContinuousMap.norm_le _ (div_nonneg (norm_nonneg _) hw₀.le)).mpr fun x ↦ ?_
  rw [le_div_iff₀ hw₀, mul_comm]
  refine le_trans ?_ ((weightedMixedWord θ lam tau a b G (w.map some) t).norm_coe_le_norm x)
  have he : weightedMixedWord θ lam tau a b G (w.map some) t x =
      ω lam tau (w.map some) • outgoingScaleVec θ (G w t x) := by
    simp only [weightedMixedWord, hq.1, hq.2, iteratedDerivWithin_zero]
    rfl
  rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos (mixedWordWeight_pos hl hτ _)]
  calc
    _ ≤ θ * ω lam tau (w.map some) * ‖G w t x‖ := mul_le_mul_of_nonneg_right hω (norm_nonneg _)
    _ = ω lam tau (w.map some) * (θ * ‖G w t x‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_norm_le_norm_outgoingScaleVec hθ hθ₁ _)
      (mixedWordWeight_pos hl hτ _).le

private theorem norm_weightedMixedWord_le (hθ : 0 < θ) (hθ₁ : θ ≤ 1) (hl : 0 < lam)
    (hτ : 0 < tau) (hl₁ : lam ≤ 1) (hτ₁ : tau ≤ 1) (v : List MixedLetter) {t q : ℝ}
    (ht : t ∈ Ioo a b) (hq : 0 ≤ q) (h : ∀ x, ‖mixedJet 1 G v t x‖ ≤ q) :
    ‖weightedMixedWord θ lam tau a b G v t‖ ≤ q := by
  refine (ContinuousMap.norm_le _ hq).mpr fun x ↦ ?_
  rw [weightedMixedWord_apply θ lam tau G v ht x, norm_smul, Real.norm_eq_abs,
    abs_of_pos (mixedWordWeight_pos hl hτ v)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (mixedWordWeight_le_one hl hτ hl₁ hτ₁ v)).trans
    ((norm_outgoingScaleVec_le hθ hθ₁ _).trans (h x))

end Words

/-- Section 6.2, Proposition 6.3 closed on an interval of existence `[a, b]` of the solution. The
comparison is given on `(a, D)`, `b ≤ D`, through order `M`. The function `Ψ` is a primitive of `1 /
m₀`, where `m₀ > 0` is the lower bound of the time matrix, and `Gr` bounds the exponential of the
rate times `Ψ`. Assume `1 ≤ low`, `low + 4 ≤ l`, `l + 1 < 2 (low + 1)`, `2 l ≤ M ≤ k` and `l + 1 ≤
k`, that the initial spatial words through order `M` are at most `σ`, the residual is at most `ρ`,
and the stated smallness inequalities for `κ`, the initial size and the final energy. Then the
spatial words of length at most `low` are at most `κ` for `t ∈ [a, b]`, the mixed words of length at
most `low` are at most `κ` for `t ∈ (a, b)`, and at every center the margin `c` times the localized
square integral through order `l` is at most the final energy for `t ∈ [a, b]`. The numerical
constant `K` is the one of the local embedding. -/
theorem exists_outerExact_apriori :
    ∃ K > (0 : ℝ), ∀ {mode : FiniteGraphNormalization} {ε : ℝ} {hε : ε ≠ 0} {α ℓ δ γ J : ℝ}
      {Ω : ℝ × ℝ} {B : ℝ → C(X, FiniteAcousticBackground)} {a b c D : ℝ} {k M : ℕ} {g : C(X, Vec)}
      {G : List L → ℝ → C(X, Vec)} {V : ℝ → C(X, Vec)}
      {C Λ lam tau θ r ρ w₀ : ℝ} {m₀ Ψ : ℝ → ℝ} {bg : Jet FiniteAcousticBackground}
      {A₀ R₀ : Jet Mat} {S₀ : L → Jet Mat} {f₀ : Jet Vec},
    OuterExactReference mode M C m₀ Λ lam tau θ r ρ ε α ℓ δ γ J Ω B a D bg A₀ R₀ S₀ f₀ →
    FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B a b c k g G V → 0 < c →
    ∀ (F : ℝ × ((ℝ × ℝ) × Space) → FiniteAcousticBackground), ContDiff ℝ ∞ F →
    (∀ (t : ℝ) (θ : ℝ × ℝ) (x : UnitSphere),
      B t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), x) = F (t, (θ, x))) →
    0 < ε → ε ≤ 1 → a < b → b ≤ D → 4 ≤ J → 0 ≤ C → 1 ≤ Λ → 0 ≤ r → 0 ≤ ρ →
    0 < θ → θ ≤ 1 → 0 < lam → lam ≤ 1 → 0 < tau → tau ≤ 1 → 0 < w₀ → w₀ ≤ 1 →
    (∀ p : List MixedLetter, p.length ≤ M → w₀ ≤ θ * ω lam tau p) →
    (∀ t ∈ Ioo a D, 0 < m₀ t) → ContinuousOn Ψ (Icc a D) →
    (∀ t ∈ Ioo a D, HasDerivAt Ψ (m₀ t)⁻¹ t) →
    ∀ {l low : ℕ}, 1 ≤ low → low + 4 ≤ l → l + 1 < 2 * (low + 1) → 2 * l ≤ M → M ≤ k → l + 1 ≤ k →
    ∀ {Gr : ℝ}, (∀ t ∈ Icc a D, Real.exp (outerExactRate l C * (Ψ t - Ψ a)) ≤ Gr) →
    ∀ {σ : ℝ}, 0 < σ → (∀ q : List L, q.length ≤ M → ‖G q a‖ ≤ σ) →
    ∀ {κ : ℝ}, 0 < κ → κ ≤ 1 → κ ≤ r →
    θ⁻¹ ^ 2 * (outgoingDifferenceConstant Λ l + outgoingDifferenceConstant Λ low) * κ ≤ C * w₀ →
    outerExactInitialSize Λ C w₀ c σ ρ M ≤ 1 → outerExactInitialSize Λ C w₀ c σ ρ M ≤ r →
    ((𝒲 low).card : ℝ) * outerExactInitialSize Λ C w₀ c σ ρ M < κ * w₀ →
    K * outerExactFinalEnergy ε Λ C w₀ c σ ρ Gr (D - a) M l <
      c * (w₀ * (κ * w₀ / ((𝒲 low).card : ℝ))) ^ 2 →
    (∀ t ∈ Icc a b, ∀ w : List L, w.length ≤ low → ‖G w t‖ ≤ κ) ∧
      (∀ t ∈ Ioo a b, ∀ v : List MixedLetter, v.length ≤ low → ∀ x, ‖mixedJet 1 G v t x‖ ≤ κ) ∧
      ∀ t ∈ Icc a b, ∀ p, c * outerExactSquare ε J θ lam tau a b l G p t ≤
        outerExactFinalEnergy ε Λ C w₀ c σ ρ Gr (D - a) M l := by
  obtain ⟨K, hK, hemb⟩ := exists_norm_mixedJet_sq_le_outerExactSquare
  refine ⟨K, hK, ?_⟩
  intro mode ε hε α ℓ δ γ J Ω B a b c D k M g G V C Λ lam tau θ r ρ w₀ m₀ Ψ bg A₀ R₀ S₀ f₀ hE hL hc
    F hF hB hε₀ hε₁ hab hbD hJ hC hΛ hr hρ hθ hθ₁ hl hl₁ hτ hτ₁ hw₀ hw₁ hω hm₀ hΨ hΨd l low hlow
    hlowl hcount hlM hMk hlk Gr hGr σ hσ hdata κ hκ hκ₁ hκr hsmall h₁ h₂ h₃ hfin
  have haI : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hω' (p : List MixedLetter) (hp : p.length ≤ l) : w₀ ≤ θ * ω lam tau p := hω p (by omega)
  have hω'' (p : List MixedLetter) (hp : p.length ≤ l) : w₀ ≤ ω lam tau p :=
    (hω' p hp).trans (mul_le_of_le_one_left (mixedWordWeight_pos hl hτ p).le hθ₁)
  let E (p : UnitSphere) := outerExactEnergy mode hε α ℓ δ γ J θ lam tau a b l B G p
  let S (t : ℝ) : ℝ := ∑ v ∈ 𝒲 low, ‖weightedMixedWord θ lam tau a b G v t‖
  set Q := outerExactFinalEnergy ε Λ C w₀ c σ ρ Gr (D - a) M l with hQ
  set H := outerExactInitialSize Λ C w₀ c σ ρ M with hH
  set N : ℝ := ((𝒲 low).card : ℝ) with hN
  have hN₀ : 0 < N := by
    have h : [] ∈ 𝒲 low := mem_graphWordsThrough.mpr (Nat.zero_le _)
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨[], h⟩)
  have hder := fun p ↦ hE.energy_deriv_le hL hc F hF hB hε₀ hε₁ hab hbD hθ hθ₁ hl hτ hl₁ hτ₁
    (by linarith only [hJ]) hC hΛ hr hw₀ hw₁ hω'' (by omega) hlow (by omega) hcount (by omega)
    hlk p
  choose hEc E' hE' using hder
  have hUc (v : List MixedLetter) (hv : v ∈ 𝒲 low) :
      ContinuousOn (weightedMixedWord θ lam tau a b G v) (Icc a b) := by
    obtain ⟨A, R, T, f, hjets⟩ := hL.exists_coefficientJets hc F hF hB
    exact (hL.weighted_word_energy hc F hF hB hab hjets hθ lam tau v
      (by have := mem_graphWordsThrough.mp hv; omega)).1
  have hSc : ContinuousOn S (Icc a b) := continuousOn_finsetSum _ fun v hv ↦ (hUc v hv).norm
  have hSw {t : ℝ} (v : List MixedLetter) (hv : v.length ≤ low) :
      ‖weightedMixedWord θ lam tau a b G v t‖ ≤ S t :=
    Finset.single_le_sum (f := fun v ↦ ‖weightedMixedWord θ lam tau a b G v t‖)
      (fun _ _ ↦ norm_nonneg _) (mem_graphWordsThrough.mpr hv)
  have hrate := outerExactRate_nonneg l hC
  have hshort {t : ℝ} (ht : t ∈ Ioo a b) (hS : S t ≤ κ * w₀) (v : List MixedLetter)
      (hv : v.length ≤ low) (x : X) : ‖mixedJet 1 G v t x‖ ≤ κ := by
    have h := (mul_norm_mixedJet_le hθ hθ₁ hl hτ v (hω' v (by omega)) ht x).trans
      ((hSw v hv).trans hS)
    exact le_of_mul_le_mul_left (h.trans_eq (mul_comm _ _)) hw₀
  have hSqE {t : ℝ} (ht : t ∈ Icc a b) (p : UnitSphere) :
      c * outerExactSquare ε J θ lam tau a b l G p t ≤ E p t :=
    hL.margin_mul_outerExactSquare_le ht p
  have hP : 0 ≤ outerExactRate l C * ρ ^ 2 * ((ε ^ 2)⁻¹ / 2) := by positivity
  have hEa (p : UnitSphere) : 0 ≤ E p a ∧ E p a ≤ outerExactInitialEnergy ε Λ C w₀ M l H :=
    ⟨(mul_nonneg hc.le (outerExactSquare_nonneg ..)).trans (hSqE haI p),
      hE.energy_initial_le hL hc F hF hB hε₀ hab hl₁ hτ₁ hC hΛ hr hw₀ hθ hθ₁ hl hτ hω hbD hMk hlM
        hσ hdata hρ p h₁ h₂ (hEc p)⟩
  have hSa : S a < κ * w₀ := by
    refine lt_of_le_of_lt ?_ h₃
    calc
      _ ≤ ∑ _v ∈ 𝒲 low, H := Finset.sum_le_sum fun v hv ↦
        hE.initial_word_norm_le hL hc F hF hB hab hl₁ hτ₁ hC hΛ hr hw₀ hθ hθ₁ hl hτ hω hbD hMk hσ
          hdata hρ h₁ h₂ v (by have := mem_graphWordsThrough.mp hv; omega) (hUc v hv)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  let q := √(K * Q / c) / w₀
  have hq : 0 ≤ q := div_nonneg (Real.sqrt_nonneg _) hw₀.le
  have hqκ : N * q < κ * w₀ := by
    have h : √(K * Q / c) < w₀ * (κ * w₀ / N) := by
      refine (Real.sqrt_lt' (by positivity)).mpr ?_
      rw [div_lt_iff₀ hc, mul_comm _ c]
      exact hfin
    have h' : q < κ * w₀ / N := (div_lt_iff₀' hw₀).mpr h
    rwa [lt_div_iff₀ hN₀, mul_comm] at h'
  have hES (s : ℝ) (hs : s ∈ Ioo a b) (h : ∀ p, E p s ≤ Q) : S s ≤ N * q := by
    calc
      _ ≤ ∑ _v ∈ 𝒲 low, q := Finset.sum_le_sum fun v hv ↦ by
        have hv' := mem_graphWordsThrough.mp hv
        refine norm_weightedMixedWord_le hθ hθ₁ hl hτ hl₁ hτ₁ v hs hq fun x ↦ ?_
        have he := hemb hL hc F hF hB (by rwa [abs_of_pos hε₀]) hJ hθ hθ₁ hw₀ hω' v (by omega)
          (by omega) hs x
        have hsq : outerExactSquare ε J θ lam tau a b l G x.2 s ≤ Q / c := by
          rw [le_div_iff₀' hc]
          exact (hSqE (Ioo_subset_Icc_self hs) x.2).trans (h x.2)
        rw [le_div_iff₀' hw₀]
        refine Real.le_sqrt_of_sq_le ?_
        rw [mul_pow, mul_div_assoc]
        exact he.trans (mul_le_mul_of_nonneg_left hsq hK.le)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hsub (s : ℝ) (hs : s ∈ Ioo a b) : s ∈ Ioo a D := ⟨hs.1, hs.2.trans_le hbD⟩
  have hboot := outerExact_bootstrap (ι := UnitSphere) (E := E) (E' := E') (S := S)
    (Φ := fun s ↦ outerExactRate l C * Ψ s) (φ := fun s ↦ outerExactRate l C * (m₀ s)⁻¹)
    (Q := Q) (Gr := Gr) (R := outerExactInitialEnergy ε Λ C w₀ M l H) (κ := κ * w₀)
    hP hEc (fun p s hs ↦ (hE' p s hs).1)
    (continuousOn_const.mul (hΨ.mono (Icc_subset_Icc_right hbD)))
    (fun s hs ↦ (hΨd s (hsub s hs)).const_mul _)
    (fun s hs ↦ mul_nonneg hrate (inv_nonneg.mpr (hm₀ s (hsub s hs)).le))
    (fun s hs hS p ↦ by
      have h := (hE' p s hs).2 κ hκ.le hκ₁ hκr hsmall fun v hv x ↦ hshort hs hS v hv x
      refine h.trans (add_le_add ?_ le_rfl)
      have hm := hE.mul_square_le hL (l := l) (Ioo_subset_Icc_self hs) (hsub s hs) (fun x ↦ by
        have h := hshort hs hS [] (Nat.zero_le _) x
        rw [mixedJet_nil] at h
        exact h.trans hκr) p
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hrate
      rw [inv_mul_eq_div, le_div_iff₀' (hm₀ s (hsub s hs))]
      exact hm)
    hEa (fun s hs ↦ by
      have h := hGr s ⟨hs.1, hs.2.trans hbD⟩
      rwa [mul_sub] at h)
    (by
      have hGr₀ : 0 ≤ Gr := (Real.exp_pos _).le.trans (hGr a ⟨le_rfl, hab.le.trans hbD⟩)
      rw [hQ, outerExactFinalEnergy]
      refine mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (sub_le_sub_right hbD a) hP)) hGr₀)
    hSc hSa hqκ hES
  refine ⟨fun t ht w hw ↦ ?_, fun t ht v hv x ↦ ?_, fun t ht p ↦ ?_⟩
  · have hlen : (w.map some).length ≤ low := by simpa only [List.length_map] using hw
    have h := (mul_norm_word_le (a := a) (b := b) hθ hθ₁ hl hτ w (hω' _ (by omega)) hw₀ t).trans
      ((hSw _ hlen).trans (hboot t ht).1.le)
    exact le_of_mul_le_mul_left (h.trans_eq (mul_comm _ _)) hw₀
  · exact hshort ht (hboot t (Ioo_subset_Icc_self ht)).1.le v hv x
  · exact (hSqE ht p).trans ((hboot t ht).2 p)

end NLW
