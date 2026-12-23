module

public import NLW.Acoustic.OuterDampingPrefix
import NLW.Acoustic.BaseFamilyOuterPrefixEstimate
import NLW.Acoustic.BaseFamilyOuterPrefixRegularity
import NLW.Acoustic.FinitePhysicalEnergyGronwall
import NLW.Acoustic.FinitePhysicalWordEmbedding
import all NLW.Acoustic.BaseFamilyOuterPrefixInitial
import all NLW.Acoustic.FiniteNonlinearLocalSolution

/-! # Outer evolutions from small data of finite order

The limit `δ → 0` in Corollary 6.4, and Section 6.3, continuation of the outer solution at fixed
parameters. The data have finitely many square integrable words. If the words through a low order
are small, and the comparison field has a small residual, the nonlinear system has a solution on the
whole slab, the low words stay small, and all words of the data persist. It is assumed that the
coefficients are defined and the time matrix is bounded below on the values of size at most `r`. The
smallness depends on the order, `J`, the interval, the constants of these bounds and of the
comparison coefficients, `r` and the target size `η`.
-/

public section

namespace NLW

open Filter MeasureTheory Set
open scoped ContDiff Matrix Topology

local notation "X" => OuterTorus × UnitSphere
local notation "L" => ShiftedAcousticTangentialLetter
local notation "Vec" => Fin 6 → ℝ
local notation "Mat" => Fin 6 → Fin 6 → ℝ
local notation "MixedLetter" => AcousticMixedLetter
local notation "Jet" => AcousticJet
local notation "mixedJet" => finiteAcousticMixedJet
local notation "toL2" => shiftedAcousticArrayToL2

local instance instCompactSpaceUnitSphereOuterDampingEvolution : CompactSpace UnitSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)

/-- A word bound through order `m` contains the word bounds of lower order. -/
theorem FiniteAcousticWordBound.mono_order {J R : ℝ} {m n : ℕ}
    {x : L2Array (Fin 6) outerTransverseMeasure} (h : FiniteAcousticWordBound J m x R)
    (hn : n ≤ m) : FiniteAcousticWordBound J n x R := by
  obtain ⟨d, hd, hs⟩ := h
  refine ⟨d, fun w hw ↦ hd w (hw.trans hn), (Real.sqrt_le_sqrt ?_).trans hs⟩
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun w hw ↦ mem_graphWordsThrough.mpr ((mem_graphWordsThrough.mp hw).trans hn))
    (fun _ _ _ ↦ sq_nonneg _)

/-- A word bound can be increased. -/
theorem FiniteAcousticWordBound.mono_bound {J R R' : ℝ} {m : ℕ}
    {x : L2Array (Fin 6) outerTransverseMeasure} (h : FiniteAcousticWordBound J m x R)
    (hR : R ≤ R') : FiniteAcousticWordBound J m x R' := by
  obtain ⟨d, hd, hs⟩ := h
  exact ⟨d, hd, hs.trans hR⟩

/-- Lemma B.4(ii), continuation of the solution: finitely many additional word orders of the initial
data persist along an evolution with a bounded top word norm. -/
theorem FiniteAcousticLocalEvolution.exists_raise_orders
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
    obtain ⟨S₁, G₁, V₁, h₁, hS₁, he₁⟩ := ih (hg.mono_order (by omega))
    obtain ⟨S₂, G₂, V₂, h₂, hS₂, he₂⟩ :=
      h₁.exists_raise_order (by omega) hJ hab hc F hF hB hS₁ hg
    exact ⟨S₂, G₂, V₂, h₂, hS₂, he₂.trans he₁⟩

/-- The comparison estimates with a larger bound of the residual. -/
theorem BaseFamilyOuterReferenceEstimates.mono_residual {M : ℕ}
    {C m₀ Λ lam tau θ r ρ ρ' ε α ℓ δ γ J a D : ℝ} {Ω : ℝ × ℝ}
    {B : ℝ → C(X, FiniteAcousticBackground)} {bg : Jet FiniteAcousticBackground} {A₀ Rr : Jet Mat}
    {S₀ : L → Jet Mat} {f₀ : Jet Vec}
    (h : BaseFamilyOuterReferenceEstimates M C m₀ Λ lam tau θ r ρ ε α ℓ δ γ J Ω B a D bg A₀ Rr
      S₀ f₀) (hρ : ρ ≤ ρ') :
    BaseFamilyOuterReferenceEstimates M C m₀ Λ lam tau θ r ρ' ε α ℓ δ γ J Ω B a D bg A₀ Rr
      S₀ f₀ :=
  { h with residual := fun t ht x p hp ↦ (h.residual t ht x p hp).trans hρ }

/-- Section 6.3, continuation on the whole slab, and the limit `δ → 0` in Corollary 6.4, at fixed
parameters. There is one size `s`, depending only on `m`, `J`, `a`, `D`, `c`, `C₀`, `m₀`, `Λ`, `r`
and `η`, with the following property. If the comparison field has residual at most `s`, the
coefficients are defined with time matrix at least `c` on the values of size at most `r`, and the
tangential words of the data through order `2 (m - 1)` are at most `s`, the nonlinear system has a
solution on `[a, D]`. Its square integrable words through order `m - 1` and its mixed words through
order `m - 5` are at most `η`, its values are at most `r`, and it has all the words of the data,
through any finite order `n ≥ 2 m + 5`. -/
theorem exists_outerDamping_evolution {m : ℕ} (hm : 12 ≤ m)
    {J a D c C₀ m₀ Λ r η : ℝ} (hJ : 4 ≤ J) (ha : 0 < a) (haD : a < D) (hc : 0 < c)
    (hC₀ : 0 < C₀) (hm₀ : 0 < m₀) (hΛ : 1 ≤ Λ) (hr : 0 < r) (hη : 0 < η) :
    ∃ s > (0 : ℝ), s ≤ 1 ∧ ∀ {ε : ℝ} (hε : ε ≠ 0) {α ℓ δ γ : ℝ} {Ω : ℝ × ℝ}
      {B : ℝ → C(X, FiniteAcousticBackground)}
      (F : ℝ × ((ℝ × ℝ) × Space) → FiniteAcousticBackground), ContDiff ℝ ∞ F →
      (∀ (t : ℝ) (θ : ℝ × ℝ) (x : UnitSphere),
        B t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), x) = F (t, (θ, x))) →
      ∀ {bg : Jet FiniteAcousticBackground} {A₀ Rr : Jet Mat} {S₀ : L → Jet Mat} {f₀ : Jet Vec},
      BaseFamilyOuterReferenceEstimates (2 * (m - 1)) C₀ m₀ Λ 1 1 1 r s ε α ℓ δ γ J Ω B
        a D bg A₀ Rr S₀ f₀ →
      (∀ t ∈ Icc a D, ∀ (x : X) (u : Vec), ‖u‖ ≤ r →
        (B t x, u) ∈ finiteAcousticPointDomain .outgoing ε α ℓ γ ∧
        ∀ z : Vec, c * (∑ i, z i ^ 2) ≤ z ⬝ᵥ
          (Matrix.of (finiteAcousticPointCoefficients .outgoing ε α ℓ δ γ (B t x, u)).1 *ᵥ z)) →
      ∀ {g : C(X, Vec)} {n : ℕ} {Q : ℝ}, 2 * m + 5 ≤ n → FiniteAcousticWordBound J n (toL2 g) Q →
      ∀ {g₀ : List L → C(X, Vec)}, g₀ [] = g →
      (∀ q : List L, q.length < 2 * (m - 1) → ∀ (j : L) (u : ℝ),
        HasDerivAt (fun v ↦ (g₀ q).comp (finiteAcousticTangentialFlow J j v))
          ((g₀ (j :: q)).comp (finiteAcousticTangentialFlow J j u)) u) →
      (∀ q : List L, q.length ≤ 2 * (m - 1) → ‖g₀ q‖ ≤ s) →
      ∃ (G : List L → ℝ → C(X, Vec)) (V : ℝ → C(X, Vec)),
        FiniteAcousticLocalEvolution .outgoing hε α ℓ δ γ J Ω B a D c (n - 5) g G V ∧
        (∃ S : ℝ, ∀ t ∈ Icc a D, FiniteAcousticWordBound J n (toL2 (G [] t)) S) ∧
        (∀ t ∈ Icc a D, FiniteAcousticWordBound J (m - 1) (toL2 (G [] t)) η) ∧
        (∀ t ∈ Icc a D, ∀ x, ‖G [] t x‖ ≤ r) ∧
        ∀ t ∈ Ioo a D, ∀ p : List MixedLetter, p.length ≤ m - 5 → ∀ x,
          ‖mixedJet 1 G p t x‖ ≤ η := by
  set e := 536 * √(4 * Real.pi * J ^ 2) with he
  have he₀ : 0 ≤ e := by positivity
  set η₁ := min η (r / (e + 1)) with hη₁def
  have hη₁ : 0 < η₁ := lt_min hη (by positivity)
  have heη : e * η₁ ≤ r := by
    have h : η₁ ≤ r / (e + 1) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h
    nlinarith only [h, hη₁]
  obtain ⟨s, hs, hs₁, hsmall⟩ := exists_outerDamping_smallness hm hJ ha haD
    (div_pos hc four_pos) hC₀ hm₀ hΛ hr hη₁
  refine ⟨min s r, lt_min hs hr, (min_le_left _ _).trans hs₁, ?_⟩
  intro ε hε α ℓ δ γ Ω B F hF hB bg A₀ Rr S₀ f₀ hE' htube g n Q hn hg g₀ hg₀ hgd hgs'
  have hE := hE'.mono_residual (min_le_left s r)
  have hgs (q : List L) (hq : q.length ≤ 2 * (m - 1)) : ‖g₀ q‖ ≤ s :=
    (hgs' q hq).trans (min_le_left _ _)
  have hsr : ‖g₀ []‖ ≤ r := (hgs' [] (Nat.zero_le _)).trans (min_le_right _ _)
  have hc₄ : 0 < c / 4 := div_pos hc four_pos
  -- Bounds for every competing evolution, at a sufficiently high order.
  have hraise {b : ℝ} (hab : a < b) (hbD : b ≤ D) {G : List L → ℝ → C(X, Vec)}
      {V : ℝ → C(X, Vec)}
      (h : FiniteAcousticLocalEvolution .outgoing hε α ℓ δ γ J Ω B a b (c / 4) (m - 5) g G V)
      (hS : ∃ S : ℝ, ∀ t ∈ Icc a b, FiniteAcousticWordBound J m (toL2 (G [] t)) S) :
      ∃ (S' : ℝ) (G' : List L → ℝ → C(X, Vec)) (V' : ℝ → C(X, Vec)),
        FiniteAcousticLocalEvolution .outgoing hε α ℓ δ γ J Ω B a b (c / 4) (n - 5) g G' V' ∧
        (∀ t ∈ Icc a b, FiniteAcousticWordBound J n (toL2 (G' [] t)) S') ∧
        EqOn (G' []) (G []) (Icc a b) ∧
        (∀ t ∈ Icc a b, FiniteAcousticWordBound J (m - 1) (toL2 (G' [] t)) η₁) ∧
        ∀ t ∈ Ioo a b, ∀ p : List MixedLetter, p.length ≤ m - 5 → ∀ x,
          ‖mixedJet 1 G' p t x‖ ≤ η₁ := by
    obtain ⟨S, hS⟩ := hS
    have hmn : m + (n - m) = n := by omega
    obtain ⟨S', G', V', h', hS', heq⟩ := h.exists_raise_orders hm hJ hab hc₄ F hF hB hS (n - m)
      (Q := Q) (by rwa [hmn])
    rw [hmn] at h' hS'
    obtain ⟨hw, hj⟩ := hsmall hε F hF hB hE hab hbD (by omega) h' (fun q hq ↦ by
      rw [h'.initial_word_eq hab.le (by omega) hg₀ hgd q hq]
      exact hgs q hq)
    exact ⟨S', G', V', h', hS', heq, hw, hj⟩
  have hBc : Continuous B := (finiteAcousticBackground_regular_of_ambient J B F hF hB).1.continuous
  have hBj : Continuous (fun q : ℝ × X ↦ B q.1 q.2) :=
    ContinuousEval.continuous_eval.comp (hBc.prodMap continuous_id)
  let K : Set FiniteAcousticPoint :=
    (fun q : ℝ × X × Vec ↦ (B q.1 q.2.1, q.2.2)) ''
      (Icc a D ×ˢ (univ : Set X) ×ˢ Metric.closedBall (0 : Vec) r)
  have hK : IsCompact K := by
    refine (isCompact_Icc.prod (isCompact_univ.prod (isCompact_closedBall _ _))).image ?_
    exact (hBj.comp (continuous_fst.prodMk continuous_snd.fst)).prodMk continuous_snd.snd
  have hmem {t : ℝ} (ht : t ∈ Icc a D) (x : X) {u : Vec} (hu : ‖u‖ ≤ r) : (B t x, u) ∈ K :=
    ⟨(t, x, u), ⟨ht, mem_univ _, mem_closedBall_zero_iff.mpr hu⟩, rfl⟩
  have hKU : K ⊆ finiteAcousticPointDomain .outgoing ε α ℓ γ := by
    rintro _ ⟨⟨t, x, u⟩, ⟨ht, -, hu⟩, rfl⟩
    exact (htube t ht x u (mem_closedBall_zero_iff.mp hu)).1
  have hMass : ∀ p ∈ K, ∀ z : Vec, c * (∑ i, z i ^ 2) ≤ z ⬝ᵥ
      (Matrix.of (finiteAcousticPointCoefficients .outgoing ε α ℓ δ γ p).1 *ᵥ z) := by
    rintro _ ⟨⟨t, x, u⟩, ⟨ht, -, hu⟩, rfl⟩
    exact (htube t ht x u (mem_closedBall_zero_iff.mp hu)).2
  have hsup {b : ℝ} {k : ℕ} {G' : List L → ℝ → C(X, Vec)} {V' : ℝ → C(X, Vec)} {c' : ℝ}
      (h' : FiniteAcousticLocalEvolution .outgoing hε α ℓ δ γ J Ω B a b c' k g G' V')
      (hk : 4 ≤ k) {t : ℝ} (ht : t ∈ Icc a b)
      (hw : FiniteAcousticWordBound J (m - 1) (toL2 (G' [] t)) η₁) (x : X) :
      ‖G' [] t x‖ ≤ r :=
    ((G' [] t).norm_coe_le_norm x).trans ((h'.norm_word_le_of_finiteAcousticWordBound ht []
      (by simpa using hk) (by simp only [List.length_nil]; omega) hw hJ).trans heη)
  obtain ⟨S, G, V, hL, hS⟩ := exists_finiteAcousticNonlinearEvolution_of_lowerWordBound m hm
    .outgoing hε α ℓ δ γ Ω hJ B F hF hB haD g (hg.mono_order (by omega)) hc hη₁.le hK hKU
    (fun x ↦ hmem ⟨le_rfl, haD.le⟩ x (by
      rw [← hg₀]
      exact ((g₀ []).norm_coe_le_norm x).trans hsr)) hMass
    (fun b hab hbD G V h hS t ht ↦ by
      obtain ⟨S', G', V', h', -, heq, hw, -⟩ := hraise hab hbD h hS
      have hw' := hw t ht
      have hx := hsup h' (by omega) ht hw'
      rw [heq ht] at hw' hx
      exact ⟨fun x ↦ hmem ⟨ht.1, ht.2.trans hbD⟩ x (hx x), hw'⟩)
  -- The words of the data persist on the whole slab.
  have hmn : m + (n - m) = n := by omega
  obtain ⟨S', G', V', h', hS', heq⟩ := hL.exists_raise_orders hm hJ haD hc F hF hB
    (fun t ht ↦ (hS t ht).1) (n - m) (Q := Q) (by rwa [hmn])
  rw [hmn] at h' hS'
  have h₄ : FiniteAcousticLocalEvolution .outgoing hε α ℓ δ γ J Ω B a D (c / 4) (n - 5) g G' V' :=
    ⟨h'.1, h'.2.1, h'.2.2.1, h'.2.2.2.1, fun t ht ↦ ⟨(h'.2.2.2.2 t ht).1, fun x ↦
      ⟨((h'.2.2.2.2 t ht).2 x).1, fun z ↦ (mul_le_mul_of_nonneg_right (by linarith only [hc])
        (Finset.sum_nonneg fun i _ ↦ sq_nonneg (z i))).trans (((h'.2.2.2.2 t ht).2 x).2.1 z),
        ((h'.2.2.2.2 t ht).2 x).2.2⟩⟩⟩
  obtain ⟨hw, hj⟩ := hsmall hε F hF hB hE haD le_rfl (by omega) h₄ (fun q hq ↦ by
    rw [h₄.initial_word_eq haD.le (by omega) hg₀ hgd q hq]
    exact hgs q hq)
  exact ⟨G', V', h', ⟨S', hS'⟩, fun t ht ↦ (hw t ht).mono_bound (min_le_left _ _),
    fun t ht x ↦ hsup h₄ (by omega) ht (hw t ht) x,
    fun t ht p hp x ↦ (hj t ht p hp x).trans (min_le_left _ _)⟩

end NLW
