module

public import NLW.Acoustic.ShiftedAxisElliptic

import all NLW.Acoustic.ShiftedAxisElliptic
import all NLW.Acoustic.ShiftedNormalRegularity

/-! # Nested cutoff regularity at the shifted axis

A scalar source costs one fewer spatial derivative than a flux source.
On nested cutoffs this lets the mixed angular-spatial terms use the
preceding spatial level. The angular commutators of the spatial principal
coefficient use the current level at strictly shorter angular words.
-/

public section

open Filter Set MeasureTheory TemperedDistribution FourierTransform LineDeriv
open scoped ENNReal InnerProductSpace Topology SchwartzMap ContDiff LineDeriv

namespace NLW

section OrbitCalculus

variable {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Iterated strong orbit derivatives for a family of translation flows. -/
abbrev ShiftedAxisOrbitRegular (X : ι → AcousticTranslationFlow E) : ℕ → E → Prop :=
  AxisOrbitRegular (fun i t a ↦ (X i).act t a)

private theorem shiftedAxis_regular_pred (S : ι → ℝ → E → E)
    {n : ℕ} {a : E} (h : AxisOrbitRegular S (n + 1) a) :
    AxisOrbitRegular S n a := by
  induction n generalizing a with
  | zero => exact True.intro
  | succ n ih =>
    intro i
    obtain ⟨b, hd, hr⟩ := h i
    exact ⟨b, hd, ih hr⟩

private theorem shiftedAxis_orbit_pred (X : ι → AcousticTranslationFlow E)
    {n : ℕ} {a : E} (h : ShiftedAxisOrbitRegular X (n + 1) a) :
    ShiftedAxisOrbitRegular X n a :=
  shiftedAxis_regular_pred (fun i t a ↦ (X i).act t a) h

private theorem shiftedAxis_orbit_zero (X : ι → AcousticTranslationFlow E) (n : ℕ) :
    ShiftedAxisOrbitRegular X n (0 : E) := by
  induction n with
  | zero => exact True.intro
  | succ n ih =>
    intro i
    exact ⟨0, by simpa only [map_zero] using hasDerivAt_const (0 : ℝ) (0 : E), ih⟩

private theorem shiftedAxis_orbit_add (X : ι → AcousticTranslationFlow E)
    {n : ℕ} {a b : E} (ha : ShiftedAxisOrbitRegular X n a)
    (hb : ShiftedAxisOrbitRegular X n b) : ShiftedAxisOrbitRegular X n (a + b) := by
  induction n generalizing a b with
  | zero => exact True.intro
  | succ n ih =>
    intro i
    obtain ⟨a', ha', har⟩ := ha i
    obtain ⟨b', hb', hbr⟩ := hb i
    exact ⟨a' + b', by simpa only [map_add, Pi.add_def] using ha'.add hb', ih har hbr⟩

private theorem shiftedAxis_orbit_sub (X : ι → AcousticTranslationFlow E)
    {n : ℕ} {a b : E} (ha : ShiftedAxisOrbitRegular X n a)
    (hb : ShiftedAxisOrbitRegular X n b) : ShiftedAxisOrbitRegular X n (a - b) := by
  induction n generalizing a b with
  | zero => exact True.intro
  | succ n ih =>
    intro i
    obtain ⟨a', ha', har⟩ := ha i
    obtain ⟨b', hb', hbr⟩ := hb i
    exact ⟨a' - b', by simpa only [map_sub, Pi.sub_def] using ha'.sub hb', ih har hbr⟩

private theorem shiftedAxis_orbit_sum {κ : Type*} (X : ι → AcousticTranslationFlow E)
    {n : ℕ} (s : Finset κ) (a : κ → E)
    (h : ∀ j ∈ s, ShiftedAxisOrbitRegular X n (a j)) :
    ShiftedAxisOrbitRegular X n (∑ j ∈ s, a j) := by
  classical
  apply Finset.sum_induction _ (fun z ↦ ShiftedAxisOrbitRegular X n z)
  · exact fun _ _ ↦ shiftedAxis_orbit_add X
  · exact shiftedAxis_orbit_zero X n
  · exact h

/-- Translate the output and translate back the input of a coefficient map.
The two flows can act on different spaces, as for a scalar-to-flux multiplier. -/
noncomputable def shiftedAxisConjugate
    (X : ι → AcousticTranslationFlow E) (Y : ι → AcousticTranslationFlow F)
    (i : ι) (t : ℝ) (A : E →L[ℝ] F) : E →L[ℝ] F :=
  ((Y i).act t).toContinuousLinearMap.comp (A.comp ((X i).act (-t)).toContinuousLinearMap)

private theorem shiftedAxisConjugate_zero
    (X : ι → AcousticTranslationFlow E) (Y : ι → AcousticTranslationFlow F)
    (i : ι) (A : E →L[ℝ] F) : shiftedAxisConjugate X Y i 0 A = A := by
  ext x
  simp only [shiftedAxisConjugate, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, neg_zero, (X i).act_zero, (Y i).act_zero]

private theorem shiftedAxisConjugate_apply_act
    (X : ι → AcousticTranslationFlow E) (Y : ι → AcousticTranslationFlow F)
    (i : ι) (t : ℝ) (A : E →L[ℝ] F) (a : E) :
    shiftedAxisConjugate X Y i t A ((X i).act t a) = (Y i).act t (A a) := by
  simp only [shiftedAxisConjugate, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, ← (X i).act_add, neg_add_cancel, (X i).act_zero]

private theorem shiftedAxis_orbit_apply
    (X : ι → AcousticTranslationFlow E) (Y : ι → AcousticTranslationFlow F)
    {n : ℕ} {A : E →L[ℝ] F} {a : E}
    (hA : AxisOrbitRegular (shiftedAxisConjugate X Y) n A)
    (ha : ShiftedAxisOrbitRegular X n a) : ShiftedAxisOrbitRegular Y n (A a) := by
  induction n generalizing A a with
  | zero => exact True.intro
  | succ n ih =>
    have hA₀ := shiftedAxis_regular_pred (shiftedAxisConjugate X Y) hA
    intro i
    obtain ⟨A', hAd, hAr⟩ := hA i
    obtain ⟨a', had, har⟩ := ha i
    refine ⟨A' a + A a', ?_,
      shiftedAxis_orbit_add Y (ih hAr (shiftedAxis_orbit_pred X ha)) (ih hA₀ har)⟩
    simpa only [shiftedAxisConjugate_apply_act, shiftedAxisConjugate_zero, (X i).act_zero]
      using hAd.clm_apply had

private theorem shiftedAxis_orbit_map
    (X : ι → AcousticTranslationFlow E) (Y : ι → AcousticTranslationFlow F)
    (P : E →L[ℝ] F) (hP : ∀ i t a, P ((X i).act t a) = (Y i).act t (P a))
    {n : ℕ} {a : E} (ha : ShiftedAxisOrbitRegular X n a) :
    ShiftedAxisOrbitRegular Y n (P a) := by
  induction n generalizing a with
  | zero => exact True.intro
  | succ n ih =>
    intro i
    obtain ⟨b, hd, hr⟩ := ha i
    exact ⟨P b, by simpa only [Function.comp_def, hP] using
      P.hasFDerivAt.comp_hasDerivAt 0 hd, ih hr⟩

end OrbitCalculus

section SpatialGain

variable {ι H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]

/-- On the weak gradient graph, `n` spatial orders of the gradient give
`n + 1` spatial orders of the scalar field. -/
theorem axisOrbitRegular_scalar_succ_of_weakGradientGraph [CompleteSpace H]
    (X : ι → AcousticTranslationFlow H) (T : ι → AcousticTranslationFlow G)
    (P : ι → G →L[ℝ] H)
    (hP : ∀ i j t a, P i ((T j).act t a) = (X j).act t (P i a))
    (u : axisWeakGradientGraph X P) {n : ℕ} (hu : ShiftedAxisOrbitRegular T n u.val.2) :
    ShiftedAxisOrbitRegular X (n + 1) u.val.1 := by
  intro i
  refine ⟨P i u.val.2, ?_, shiftedAxis_orbit_map T X (P i) (hP i) hu⟩
  simpa only [(X i).act_zero] using hasDerivAt_axisWeakGradientGraph X P u i 0

private theorem shiftedAxis_eventually_coefficient_le
    (T : ι → AcousticTranslationFlow G) (i : ι) (A A' : G →L[ℝ] G) (a : G)
    (hA : HasDerivAt (fun t : ℝ ↦ axisConjugate T i t A) A' 0) :
    ∃ B : ℝ, ∀ᶠ t in 𝓝[≠] (0 : ℝ),
      ‖(T i).act t (A ((T i).act (-t) a)) - A a‖ ≤ ‖t‖ * B := by
  have h := (hA.clm_apply (hasDerivAt_const (0 : ℝ) a)).isBigO_sub
  obtain ⟨B, _, hB⟩ := h.exists_pos
  refine ⟨B, ?_⟩
  filter_upwards [nhdsWithin_le_nhds hB.bound] with t ht
  simpa only [axisConjugate, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, neg_zero, (T i).act_zero, sub_zero, mul_comm B]
    using ht

private theorem shiftedAxis_eventually_flux_le (T : AcousticTranslationFlow G) {q q' : G}
    (h : HasDerivAt (fun t : ℝ ↦ T.act t q) q' 0) :
    ∃ Q : ℝ, ∀ᶠ t in 𝓝[≠] (0 : ℝ), ‖axisDifferenceQuotient t (T.act t).toLinearMap q‖ ≤ Q := by
  refine ⟨‖q'‖ + 1, ?_⟩
  have he := h.tendsto_slope_zero.norm.eventually_lt_const (u := ‖q'‖ + 1) (lt_add_one _)
  simpa only [zero_add, T.act_zero, axisDifferenceQuotient, LinearMap.smul_apply,
    LinearMap.sub_apply, LinearMap.id_apply, LinearIsometry.coe_toLinearMap]
    using he.mono fun _ ht ↦ ht.le

/-- Spatial elliptic gain with a scalar source of order `n.pred` and a flux source of order `n`
(Section 5.5). The last difference quotient falls on the test for the scalar source. -/
theorem axisOrbitRegular_of_weakGradientGraph_pred [CompleteSpace H] [CompleteSpace G]
    (X : ι → AcousticTranslationFlow H) (T : ι → AcousticTranslationFlow G)
    (P : ι → G →L[ℝ] H)
    (hX : ∀ i j s t a, (X i).act s ((X j).act t a) = (X j).act t ((X i).act s a))
    (hP : ∀ i j t a, P i ((T j).act t a) = (X j).act t (P i a))
    {lam C : ℝ} (hlam : 0 < lam) (hC : 0 ≤ C) (hPC : ∀ i, ‖P i‖ ≤ C)
    (A : G →L[ℝ] G) (hell : ∀ a, lam * ‖a‖ ^ 2 ≤ ⟪A a, a⟫_ℝ)
    (n : ℕ) (hA : AxisOrbitRegular (axisConjugate T) n A)
    (u : axisWeakGradientGraph X P) (f : H) (q : G)
    (hf : ShiftedAxisOrbitRegular X n.pred f) (hq : ShiftedAxisOrbitRegular T n q)
    (heq : ∀ v : axisWeakGradientGraph X P,
      ⟪A u.val.2, v.val.2⟫_ℝ = ⟪f, v.val.1⟫_ℝ + ⟪q, v.val.2⟫_ℝ) :
    ShiftedAxisOrbitRegular T n u.val.2 := by
  let W := axisWeakGradientGraph X P
  let J := (LinearMap.fst ℝ H G).comp W.subtype
  let D := (LinearMap.snd ℝ H G).comp W.subtype
  let R := axisWeakGradientTranslate X T P hX hP
  have hclosed : IsClosed (Set.range fun v : W ↦ (J v, D v)) := by
    change IsClosed (Set.range (Subtype.val : W → H × G))
    rw [Subtype.range_coe]
    exact isClosed_axisWeakGradientGraph X P
  have hJ : ∀ i t (v : W), J (R i t v) = (X i).act t (J v) := fun _ _ _ ↦ rfl
  have hD : ∀ i t (v : W), D (R i t v) = (T i).act t (D v) := fun _ _ _ ↦ rfl
  have htest (i : ι) (v : W) :
      ∃ jv : H, ‖jv‖ ≤ C * ‖D v‖ ∧
        ∀ s, HasDerivAt (fun t : ℝ ↦ (X i).act t (J v)) ((X i).act s jv) s := by
    refine ⟨P i v.val.2, ?_, hasDerivAt_axisWeakGradientGraph X P v i⟩
    change ‖P i v.val.2‖ ≤ C * ‖v.val.2‖
    exact ((P i).le_opNorm v.val.2).trans
      (mul_le_mul_of_nonneg_right (hPC i) (norm_nonneg v.val.2))
  induction n generalizing u f q with
  | zero => exact True.intro
  | succ n ih =>
    change ShiftedAxisOrbitRegular X n f at hf
    have hA₀ := shiftedAxis_regular_pred (axisConjugate T) hA
    have hf₀ : ShiftedAxisOrbitRegular X n.pred f := by
      cases n with
      | zero => exact True.intro
      | succ k => exact shiftedAxis_orbit_pred X hf
    have hu₀ := ih hA₀ u f q hf₀ (shiftedAxis_orbit_pred T hq) heq
    intro i
    obtain ⟨A', hAd, hAr⟩ := hA i
    obtain ⟨q', hqd, hqr⟩ := hq i
    obtain ⟨B, hB⟩ := shiftedAxis_eventually_coefficient_le T i A A' (D u) hAd
    obtain ⟨Q, hQ⟩ := shiftedAxis_eventually_flux_le (T i) hqd
    obtain ⟨u', _, _, hu'⟩ := exists_axisEnergy_deriv_of_weakEquation J D u hclosed
      (R i) (X i) (T i) (hJ i) (hD i) A.toLinearMap f q hlam hC hell (htest i)
      hB hQ heq (dense_axisOrbit_differentiable (T i)) (fun _ h ↦ h)
    refine ⟨D u', hu', ?_⟩
    cases n with
    | zero => exact True.intro
    | succ k =>
      obtain ⟨f', hfd, hfr⟩ := hf i
      refine ih hA₀ u' f' (q' - A' (D u)) hfr ?_ ?_
      · exact shiftedAxis_orbit_sub T hqr (shiftedAxis_orbit_apply T T hAr hu₀)
      · exact axis_weakEquation_deriv J D u u' (R i) (X i) (T i) (hJ i) (hD i)
          A A' f f' q q' hAd hu' hfd hqd heq

end SpatialGain

section NestedCutoffs

variable {α ι V H G ρ : Type*} [AddCommGroup V] [Module ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]

/-- The nested cutoff induction of Section 5.5, in the weak-gradient graph representation. At cutoff
level `k` the scalar field has `k + 1` spatial derivatives and the gradient has `k`, for angular
words with `β.length + 2 * k ≤ B`.

The scalar source can use two extra angular derivatives of the field and
one extra angular derivative of the gradient from the preceding cutoff.
The flux can use one extra angular derivative of the field from that
cutoff and gradients at the current cutoff with strictly shorter angular
words. The latter terms account for angular commutators of the principal
spatial coefficient. The source identities specify the coefficient maps
after multiplication by the cutoff and its gradient. -/
theorem axisOrbitRegular_of_nestedCutoffs
    (X : ι → AcousticTranslationFlow H) (T : ι → AcousticTranslationFlow G)
    (P : ι → G →L[ℝ] H)
    (hX : ∀ i j s t a, (X i).act s ((X j).act t a) = (X j).act t ((X i).act s a))
    (hP : ∀ i j t a, P i ((T j).act t a) = (X j).act t (P i a))
    {lam C : ℝ} (hlam : 0 < lam) (hC : 0 ≤ C) (hPC : ∀ i, ‖P i‖ ≤ C)
    (J : V →ₗ[ℝ] H) (D : V →ₗ[ℝ] G)
    (c : ℕ → V →ₗ[ℝ] axisWeakGradientGraph X P)
    (c' : ℕ → axisWeakGradientGraph X P →ₗ[ℝ] V)
    (m : ℕ → H →ₗ[ℝ] H) (n : ℕ → G →ₗ[ℝ] G)
    (b : ℕ → H →ₗ[ℝ] G) (b' : ℕ → G →ₗ[ℝ] H)
    (A₀ : G →L[ℝ] G) (A : ℕ → G →L[ℝ] G)
    (hm : ∀ k x y, ⟪x, m k y⟫_ℝ = ⟪m k x, y⟫_ℝ)
    (hn : ∀ k x y, ⟪x, n k y⟫_ℝ = ⟪n k x, y⟫_ℝ)
    (hb : ∀ k x y, ⟪x, b k y⟫_ℝ = ⟪b' k x, y⟫_ℝ)
    (hj : ∀ k v, J (c' k v) = m k v.val.1)
    (hd : ∀ k v, D (c' k v) = n k v.val.2 + b k v.val.1)
    (hc : ∀ k v, (c k v).val.2 = n k (D v) + b k (J v))
    (hmatch : ∀ k x, A k (n k x) = n k (A₀ x))
    (N B : ℕ)
    (hell : ∀ k < N, ∀ a, lam * ‖a‖ ^ 2 ≤ ⟪A (k + 1) a, a⟫_ℝ)
    (hA : ∀ k < N, AxisOrbitRegular (axisConjugate T) (k + 1) (A (k + 1)))
    (u : List α → V) (f : List α → H) (q : List α → G)
    (heq : ∀ β, β.length ≤ B → ∀ v,
      ⟪A₀ (D (u β)), D v⟫_ℝ = ⟪f β, J v⟫_ℝ + ⟪q β, D v⟫_ℝ)
    (F : ℕ → List α → H) (Q : ℕ → List α → G)
    (s₀ s₁ s₂ : Finset (List α)) (s₃ : List α → Finset ρ)
    (prefix₃ : List α → ρ → List α)
    (hs₀ : ∀ p ∈ s₀, p.length ≤ 2) (hs₁ : ∀ p ∈ s₁, p.length ≤ 1)
    (hs₂ : ∀ p ∈ s₂, p.length ≤ 1)
    (hs₃ : ∀ β j, j ∈ s₃ β → (prefix₃ β j).length < β.length)
    (L₀ : ℕ → List α → List α → H →L[ℝ] H)
    (L₁ : ℕ → List α → List α → G →L[ℝ] H)
    (L₂ : ℕ → List α → List α → H →L[ℝ] G)
    (L₃ : ℕ → List α → ρ → G →L[ℝ] G)
    (hF : ∀ k < N, ∀ β : List α, β.length + 2 * (k + 1) ≤ B →
      ShiftedAxisOrbitRegular X k (F k β))
    (hQ : ∀ k < N, ∀ β : List α, β.length + 2 * (k + 1) ≤ B →
      ShiftedAxisOrbitRegular T (k + 1) (Q k β))
    (hL₀ : ∀ k < N, ∀ β p, p ∈ s₀ →
      AxisOrbitRegular (shiftedAxisConjugate X X) k (L₀ k β p))
    (hL₁ : ∀ k < N, ∀ β p, p ∈ s₁ →
      AxisOrbitRegular (shiftedAxisConjugate T X) k (L₁ k β p))
    (hL₂ : ∀ k < N, ∀ β p, p ∈ s₂ →
      AxisOrbitRegular (shiftedAxisConjugate X T) (k + 1) (L₂ k β p))
    (hL₃ : ∀ k < N, ∀ β j, j ∈ s₃ β →
      AxisOrbitRegular (shiftedAxisConjugate T T) (k + 1) (L₃ k β j))
    (hfcut : ∀ k < N, ∀ β : List α, β.length + 2 * (k + 1) ≤ B →
      m (k + 1) (f β) + b' (k + 1) (q β - A₀ (D (u β))) =
        (F k β + ∑ p ∈ s₀, L₀ k β p (c k (u (p ++ β))).val.1) +
          ∑ p ∈ s₁, L₁ k β p (c k (u (p ++ β))).val.2)
    (hqcut : ∀ k < N, ∀ β : List α, β.length + 2 * (k + 1) ≤ B →
      n (k + 1) (q β) + A (k + 1) (b (k + 1) (J (u β))) =
        (Q k β + ∑ p ∈ s₂, L₂ k β p (c k (u (p ++ β))).val.1) +
          ∑ j ∈ s₃ β, L₃ k β j (c (k + 1) (u (prefix₃ β j))).val.2) :
    ∀ k ≤ N, ∀ β : List α, β.length + 2 * k ≤ B →
      ShiftedAxisOrbitRegular T k (c k (u β)).val.2 ∧
        ShiftedAxisOrbitRegular X (k + 1) (c k (u β)).val.1 := by
  have hg : ∀ k ≤ N, ∀ β : List α, β.length + 2 * k ≤ B →
      ShiftedAxisOrbitRegular T k (c k (u β)).val.2 := by
    intro k
    induction k with
    | zero =>
      intro _ _ _
      exact True.intro
    | succ k ih =>
      intro hk
      have hkN : k < N := by omega
      have step : ∀ l (β : List α), β.length = l → β.length + 2 * (k + 1) ≤ B →
          ShiftedAxisOrbitRegular T (k + 1) (c (k + 1) (u β)).val.2 := by
        intro l
        induction l using Nat.strong_induction_on with
        | ind l ihβ =>
          intro β hlen hβ
          have hprev (p : List α) (hp : p.length ≤ 2) :
              ShiftedAxisOrbitRegular T k (c k (u (p ++ β))).val.2 :=
            ih (by omega) (p ++ β) (by rw [List.length_append]; omega)
          have hscalar (p : List α) (hp : p.length ≤ 2) :
              ShiftedAxisOrbitRegular X (k + 1) (c k (u (p ++ β))).val.1 :=
            axisOrbitRegular_scalar_succ_of_weakGradientGraph X T P hP _ (hprev p hp)
          let fc := m (k + 1) (f β) + b' (k + 1) (q β - A₀ (D (u β)))
          let qc := n (k + 1) (q β) + A (k + 1) (b (k + 1) (J (u β)))
          have hfc : ShiftedAxisOrbitRegular X k fc := by
            dsimp only [fc]
            rw [hfcut k hkN β hβ]
            apply shiftedAxis_orbit_add X
            · apply shiftedAxis_orbit_add X (hF k hkN β hβ)
              apply shiftedAxis_orbit_sum X s₀
              intro p hp
              exact shiftedAxis_orbit_apply X X (hL₀ k hkN β p hp)
                (shiftedAxis_orbit_pred X (hscalar p (hs₀ p hp)))
            · apply shiftedAxis_orbit_sum X s₁
              intro p hp
              have hp' := hs₁ p hp
              exact shiftedAxis_orbit_apply T X (hL₁ k hkN β p hp)
                (hprev p (by omega))
          have hqc : ShiftedAxisOrbitRegular T (k + 1) qc := by
            dsimp only [qc]
            rw [hqcut k hkN β hβ]
            apply shiftedAxis_orbit_add T
            · apply shiftedAxis_orbit_add T (hQ k hkN β hβ)
              apply shiftedAxis_orbit_sum T s₂
              intro p hp
              have hp' := hs₂ p hp
              exact shiftedAxis_orbit_apply X T (hL₂ k hkN β p hp)
                (hscalar p (by omega))
            · apply shiftedAxis_orbit_sum T (s₃ β)
              intro j hj'
              have hshort := hs₃ β j hj'
              exact shiftedAxis_orbit_apply T T (hL₃ k hkN β j hj')
                (ihβ (prefix₃ β j).length (by omega) (prefix₃ β j) rfl (by omega))
          let W := axisWeakGradientGraph X P
          let j := (LinearMap.fst ℝ H G).comp W.subtype
          let d := (LinearMap.snd ℝ H G).comp W.subtype
          have he : ∀ v : W,
              ⟪A (k + 1) (c (k + 1) (u β)).val.2, v.val.2⟫_ℝ =
                ⟪fc, v.val.1⟫_ℝ + ⟪qc, v.val.2⟫_ℝ :=
            axis_cutoff_weakEquation J D j d (c (k + 1)) (c' (k + 1))
              (m (k + 1)) (n (k + 1)) (b (k + 1)) (b' (k + 1)) A₀.toLinearMap
              (A (k + 1)).toLinearMap (hm _) (hn _) (hb _) (hj _) (hd _) (hc _)
              (hmatch _) (u β) (f β) (q β) (heq β (by omega))
          exact axisOrbitRegular_of_weakGradientGraph_pred X T P hX hP hlam hC hPC
            (A (k + 1)) (hell k hkN) (k + 1) (hA k hkN)
            (c (k + 1) (u β)) fc qc hfc hqc he
      exact fun β hβ ↦ step β.length β rfl hβ
  intro k hk β hβ
  exact ⟨hg k hk β hβ, axisOrbitRegular_scalar_succ_of_weakGradientGraph
    X T P hP _ (hg k hk β hβ)⟩

end NestedCutoffs

section ChartEmbedding

variable {α ι σ H E : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem shiftedAxis_lineDeriv_comm (v t : E) (U : 𝓢'(E, ℂ)) :
    ∂_{v} (∂_{t} U) = ∂_{t} (∂_{v} U) := by
  have h : 𝓕 (∂_{v} (∂_{t} U)) = 𝓕 (∂_{t} (∂_{v} U)) := by
    have hv : (fun x : E ↦ (inner ℝ x v : ℂ)).HasTemperateGrowth := by fun_prop
    have ht : (fun x : E ↦ (inner ℝ x t : ℂ)).HasTemperateGrowth := by fun_prop
    simp only [fourier_lineDerivOp_eq, map_smul, smul_smul,
      smulLeftCLM_smulLeftCLM_apply hv ht, smulLeftCLM_smulLeftCLM_apply ht hv]
    rw [mul_comm (fun x ↦ (inner ℝ x t : ℂ))]
  simpa only [fourierInv_fourier_eq] using congrArg (fun W : 𝓢'(E, ℂ) ↦ 𝓕⁻ W) h

/-- Read the separated angular and spatial derivative counts as total
weak derivative orders on a Euclidean chart. -/
theorem shiftedWeakWord_memL2_of_axisOrbitRegular
    (X : σ → AcousticTranslationFlow H) (R : H → Lp ℂ 2 (volume : Measure E))
    (da : α → E) (ds : σ → E) (d : Option ι → E) (tag : Option ι → α ⊕ σ)
    (htag : ∀ i, d i = (tag i).elim da ds)
    (hread : ∀ i (a b : H), HasDerivAt (fun t : ℝ ↦ (X i).act t a) b 0 →
      ∂_{ds i} (R a : 𝓢'(E, ℂ)) = (R b : 𝓢'(E, ℂ)))
    (M : ℕ) (v : List α → H)
    (ha : ∀ i β, ∂_{da i} (R (v β) : 𝓢'(E, ℂ)) = (R (v (i :: β)) : 𝓢'(E, ℂ)))
    (hs : ∀ β : List α, β.length ≤ M → ShiftedAxisOrbitRegular X (M - β.length) (v β)) :
    ∀ w : List (Option ι), w.length ≤ M →
      MemSobolev 0 2 (shiftedWeakWord d w (R (v []) : 𝓢'(E, ℂ))) := by
  let dist (a : H) : 𝓢'(E, ℂ) := R a
  let SW (s : List σ) (U : 𝓢'(E, ℂ)) :=
    shiftedWeakWord (fun i : Option σ ↦ i.elim 0 ds) (s.map some) U
  have hcomm (a : E) (s : List σ) (U : 𝓢'(E, ℂ)) :
      SW s (∂_{a} U) = ∂_{a} (SW s U) := by
    induction s with
    | nil => rfl
    | cons i s ih =>
      change ∂_{ds i} (SW s (∂_{a} U)) = ∂_{a} (∂_{ds i} (SW s U))
      rw [ih, shiftedAxis_lineDeriv_comm (ds i) a]
  have hsp : ∀ (s : List σ) (n : ℕ) (a : H), s.length ≤ n →
      ShiftedAxisOrbitRegular X n a → MemSobolev 0 2 (SW s (dist a)) := by
    intro s
    induction s with
    | nil =>
      intro n a _ _
      exact memSobolev_zero_iff.mpr ⟨R a, rfl⟩
    | cons i s ih =>
      intro n a hlen hr
      simp only [List.length_cons] at hlen
      cases n with
      | zero => omega
      | succ n =>
        obtain ⟨b, hb, hbr⟩ := hr i
        have hrb : ∂_{ds i} (dist a) = dist b := hread i a b hb
        change MemSobolev 0 2 (∂_{ds i} (SW s (dist a)))
        rw [← hcomm (ds i) s (dist a), hrb]
        exact ih n b (by omega) hbr
  have hsplit (w : List (Option ι)) :
      ∃ (s : List σ) (β : List α), s.length + β.length = w.length ∧
        shiftedWeakWord d w (dist (v [])) = SW s (dist (v β)) := by
    induction w with
    | nil => exact ⟨[], [], rfl, rfl⟩
    | cons i w ih =>
      obtain ⟨s, β, hlen, he⟩ := ih
      cases ht : tag i with
      | inl j =>
        refine ⟨s, j :: β, by simp only [List.length_cons]; omega, ?_⟩
        change ∂_{d i} (shiftedWeakWord d w (dist (v []))) = SW s (dist (v (j :: β)))
        have hi : d i = da j := by rw [htag i, ht] <;> rfl
        have hj : ∂_{da j} (dist (v β)) = dist (v (j :: β)) := ha j β
        rw [hi, he, ← hcomm (da j) s (dist (v β)), hj]
      | inr j =>
        refine ⟨j :: s, β, by simp only [List.length_cons]; omega, ?_⟩
        change ∂_{d i} (shiftedWeakWord d w (dist (v []))) = ∂_{ds j} (SW s (dist (v β)))
        have hi : d i = ds j := by rw [htag i, ht] <;> rfl
        rw [hi, he]
  intro w hw
  obtain ⟨s, β, hlen, he⟩ := hsplit w
  change MemSobolev 0 2 (shiftedWeakWord d w (dist (v [])))
  rw [he]
  exact hsp s (M - β.length) (v β) (by omega) (hs β (by omega))

/-- Axis regularity on an open chart (Section 6.5, Theorem 3(i)). The total weak derivative budget
`m + 4` from the localized fields supplies the `m + 3` Bessel order required by the local embedding.
-/
theorem exists_contDiffOn_ae_eq_of_shiftedAxis_orbits
    {κ : Type*} [Fintype κ] (e : OrthonormalBasis κ ℝ E)
    (X : σ → AcousticTranslationFlow H) (R : H → Lp ℂ 2 (volume : Measure E))
    (da : α → E) (ds : σ → E) (d : Option ι → E) (tag : Option ι → α ⊕ σ)
    (htag : ∀ i, d i = (tag i).elim da ds)
    (idx : κ → Option ι) (he : ∀ j, e j = d (idx j))
    (hread : ∀ i (a b : H), HasDerivAt (fun t : ℝ ↦ (X i).act t a) b 0 →
      ∂_{ds i} (R a : 𝓢'(E, ℂ)) = (R b : 𝓢'(E, ℂ)))
    {m : ℕ} (hd : Module.finrank ℝ E ≤ 5) {U : Set E} (u : E → ℝ)
    (h : ∀ x ∈ U, ∃ (V : Set E) (v : List α → H),
      IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ R (v []) =ᵐ[volume.restrict V] (fun y ↦ (u y : ℂ)) ∧
        (∀ i β, ∂_{da i} (R (v β) : 𝓢'(E, ℂ)) = (R (v (i :: β)) : 𝓢'(E, ℂ))) ∧
        (∀ β : List α, β.length ≤ m + 4 →
          ShiftedAxisOrbitRegular X (m + 4 - β.length) (v β))) :
    ∃ f : E → ℝ, ContDiffOn ℝ m f U ∧ f =ᵐ[volume.restrict U] u := by
  apply exists_contDiffOn_ae_eq_of_shiftedInterior_localSobolev hd u
  intro x hx
  obtain ⟨V, v, hV, hxV, hVU, huv, ha, hs⟩ := h x hx
  exact ⟨V, R (v []), hV, hxV, hVU, huv, memSobolev_of_shiftedWeakWords e d idx he
    (shiftedWeakWord_memL2_of_axisOrbitRegular X R da ds d tag htag hread (m + 4) v ha hs)⟩

end ChartEmbedding

end NLW
