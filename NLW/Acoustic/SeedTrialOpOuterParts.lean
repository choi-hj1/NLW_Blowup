module

public import NLW.Acoustic.SeedTrialOpOuterGeometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The numerators of the scaled equation in fixed derivatives

Proof of Lemma 6.2 on the outer interval. The derivatives of the numerator `ℋ` along the radial and
the time variables, its angular contraction with the gradient of `G`, and the variations of these
expressions in the first jet are polynomials in the two jets. Their fixed derivatives, and the
change between two systems, are bounded by powers of the polynomial size `Λ`.
-/

public section

set_option linter.concreteInstances false

open Filter
open scoped Topology

namespace NLW

open ScaledAcousticJet

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]

/-- Two scaled systems at a point: the numerical conditions, the bounds of the
radial variable, of the first jets `X, X'` and of the second jets `H, H'` with
their differences, and the lower bounds of the denominators. -/
structure SeedTrialOpOuterData [SeedTrialOpWeight] (m j k : ℕ) (Λ η α α' L : ℝ) (κ : D → ℝ)
    (X X' : D → AcousticOuterFirstJet) (H H' : D → AcousticOuterSecondJet) (x : D) : Prop where
  scale : SeedTrialOpOuterScale m Λ η α α' L
  height : SeedTrialOpJet m κ x (Λ ^ k)
  first : SeedTrialOpOuterFirst m Λ η k X X' x
  second : ∀ i, SeedTrialOpPair m Λ η k (fun y => H y i) (fun y => H' y i) x
  gap : SeedTrialOpOuterGap j Λ α L (κ x) (X x)
  gap' : SeedTrialOpOuterGap j Λ α' L (κ x) (X' x)

/-- The first and the second jet of the argument of the operator, with derivatives
through order `m` at most `Λ ^ k`. Constant test jets give the coefficients. -/
structure SeedTrialOpOuterTest [SeedTrialOpWeight] (m k : ℕ) (Λ : ℝ) (q : D → AcousticOuterFirstJet)
    (K : D → AcousticOuterSecondJet) (x : D) : Prop where
  radial : SeedTrialOpJet m (fun y => (q y).1) x (Λ ^ k)
  time : SeedTrialOpJet m (fun y => (q y).2.1) x (Λ ^ k)
  angular₁ : SeedTrialOpJet m (fun y => (q y).2.2.1) x (Λ ^ k)
  angular₂ : SeedTrialOpJet m (fun y => (q y).2.2.2) x (Λ ^ k)
  second : ∀ i, SeedTrialOpJet m (fun y => K y i) x (Λ ^ k)

namespace SeedTrialOpOuterScale

variable {m k l : ℕ} {Λ η α α' L : ℝ} {f g f₂ g₂ : D → ℝ} {x : D}

theorem mul [SeedTrialOpWeight] (hs : SeedTrialOpOuterScale m Λ η α α' L) (hf : SeedTrialOpPair m Λ η k f g x)
    (hg : SeedTrialOpPair m Λ η l f₂ g₂ x) :
    SeedTrialOpPair m Λ η (k + l + 1) (fun y => f y * f₂ y) (fun y => g y * g₂ y) x :=
  hf.mul hg hs.threshold hs.eta

theorem add [SeedTrialOpWeight] (hs : SeedTrialOpOuterScale m Λ η α α' L) (hf : SeedTrialOpPair m Λ η k f g x)
    (hg : SeedTrialOpPair m Λ η l f₂ g₂ x) :
    SeedTrialOpPair m Λ η (k + l + 1) (fun y => f y + f₂ y) (fun y => g y + g₂ y) x :=
  hf.add hg hs.two_le hs.eta

theorem sub [SeedTrialOpWeight] (hs : SeedTrialOpOuterScale m Λ η α α' L) (hf : SeedTrialOpPair m Λ η k f g x)
    (hg : SeedTrialOpPair m Λ η l f₂ g₂ x) :
    SeedTrialOpPair m Λ η (k + l + 1) (fun y => f y - f₂ y) (fun y => g y - g₂ y) x :=
  hf.sub hg hs.two_le hs.eta

theorem test_pair [SeedTrialOpWeight] (hs : SeedTrialOpOuterScale m Λ η α α' L) {c : ℝ} (hc : |c| ≤ 1) (x : D) :
    SeedTrialOpPair m Λ η 0 (fun _ : D => c) (fun _ => c) x :=
  SeedTrialOpPair.const (hs.abs_le_one hc) hs.nonneg hs.eta

end SeedTrialOpOuterScale

namespace SeedTrialOpOuterData

variable {m j k : ℕ} {Λ η α α' L : ℝ} {κ : D → ℝ} {X X' : D → AcousticOuterFirstJet}
  {H H' : D → AcousticOuterSecondJet} {x : D}

theorem height_pair [SeedTrialOpWeight] (h : SeedTrialOpOuterData m j k Λ η α α' L κ X X' H H' x) :
    SeedTrialOpPair m Λ η k κ κ x :=
  SeedTrialOpPair.same h.height h.scale.nonneg h.scale.eta

/-- The same first jets with the second jet of the argument. -/
theorem withTest [SeedTrialOpWeight] (h : SeedTrialOpOuterData m j k Λ η α α' L κ X X' H H' x)
    {q : D → AcousticOuterFirstJet} {K : D → AcousticOuterSecondJet}
    (hK : SeedTrialOpOuterTest m k Λ q K x) :
    SeedTrialOpOuterData m j k Λ η α α' L κ X X' K K x where
  scale := h.scale
  height := h.height
  first := h.first
  second i := SeedTrialOpPair.same (hK.second i) h.scale.nonneg h.scale.eta
  gap := h.gap
  gap' := h.gap'

end SeedTrialOpOuterData

/-- The radial derivative of the numerator is a polynomial in the jets. -/
theorem numeratorκ_acousticOuterJet (α L κ : ℝ) (X : AcousticOuterFirstJet)
    (H : AcousticOuterSecondJet) :
    (acousticOuterJet X H).numeratorκ α L κ =
      2 * H 0 - α * (((X.1 * X.1 + 2 * (κ * (X.1 * H 0))) +
        angularCoeffκ α L κ * (X.2.2.1 * X.2.2.1 + X.2.2.2 * X.2.2.2)) +
        2 * (angularCoeff α L κ * (X.2.2.1 * H 3 + X.2.2.2 * H 4))) := by
  simp only [numeratorκ, gradSq, gradGκ, acousticOuterJet]
  ring

/-- The time derivative of the numerator is a polynomial in the jets. -/
theorem numeratorA_acousticOuterJet (α L κ : ℝ) (X : AcousticOuterFirstJet)
    (H : AcousticOuterSecondJet) :
    (acousticOuterJet X H).numeratorA α L κ =
      2 * H 1 - α * (2 * (κ * (X.1 * H 1)) +
        2 * (angularCoeff α L κ * (X.2.2.1 * H 5 + X.2.2.2 * H 6))) := by
  simp only [numeratorA, gradGa, acousticOuterJet]
  ring

/-- The angular contraction of the numerator is a polynomial in the jets. -/
theorem gradGNumerator_acousticOuterJet (α L κ : ℝ) (X : AcousticOuterFirstJet)
    (H : AcousticOuterSecondJet) :
    (acousticOuterJet X H).gradGNumerator α L κ =
      4 * (X.2.2.1 * H 3 + X.2.2.2 * H 4) -
        α * (4 * (κ * (X.1 * (X.2.2.1 * H 3 + X.2.2.2 * H 4))) +
          2 * (angularCoeff α L κ * (X.2.2.1 * (H 7 * X.2.2.1 + H 8 * X.2.2.2) +
            X.2.2.2 * (H 8 * X.2.2.1 + H 9 * X.2.2.2)))) := by
  simp only [gradGNumerator, gradGκ, hessGG, acousticOuterJet]
  ring

/-- The radial derivative of the numerator. -/
theorem exists_seedTrialOp_numeratorRadial_pair (m j k : ℕ) : ∃ N : ℕ,
    ∀ [SeedTrialOpWeight] {Λ η α α' L : ℝ} {κ : D → ℝ} {X X' : D → AcousticOuterFirstJet}
      {H H' : D → AcousticOuterSecondJet} {x : D},
    SeedTrialOpOuterData m j k Λ η α α' L κ X X' H H' x →
    SeedTrialOpPair m Λ η N (fun y => (acousticOuterJet (X y) (H y)).numeratorκ α L (κ y))
      (fun y => (acousticOuterJet (X' y) (H' y)).numeratorκ α' L (κ y)) x := by
  obtain ⟨N, hN⟩ := exists_seedTrialOp_angular_pair (D := D) m k
  obtain ⟨M, hM⟩ := exists_seedTrialOp_angularRadial_pair (D := D) m k
  apply Exists.intro
  intro _ Λ η α α' L κ X X' H H' x h
  have s := h.scale
  have two := s.const_pair (c := 2) (by norm_num [abs_of_pos]) x
  have hb := hN s h.height h.gap.chart h.gap'.chart
  have hb' := hM s h.height h.gap.chart h.gap'.chart
  have X₁ := h.first.angular₁
  have X₂ := h.first.angular₂
  simp only [numeratorκ_acousticOuterJet]
  exact s.sub (s.mul two (h.second 0)) (s.mul (s.alpha_pair x)
    (s.add (s.add (s.add (s.mul h.first.radial h.first.radial)
        (s.mul two (s.mul h.height_pair (s.mul h.first.radial (h.second 0)))))
      (s.mul hb' (s.add (s.mul X₁ X₁) (s.mul X₂ X₂))))
      (s.mul two (s.mul hb (s.add (s.mul X₁ (h.second 3)) (s.mul X₂ (h.second 4)))))))

/-- The time derivative of the numerator. -/
theorem exists_seedTrialOp_numeratorTime_pair (m j k : ℕ) : ∃ N : ℕ,
    ∀ [SeedTrialOpWeight] {Λ η α α' L : ℝ} {κ : D → ℝ} {X X' : D → AcousticOuterFirstJet}
      {H H' : D → AcousticOuterSecondJet} {x : D},
    SeedTrialOpOuterData m j k Λ η α α' L κ X X' H H' x →
    SeedTrialOpPair m Λ η N (fun y => (acousticOuterJet (X y) (H y)).numeratorA α L (κ y))
      (fun y => (acousticOuterJet (X' y) (H' y)).numeratorA α' L (κ y)) x := by
  obtain ⟨N, hN⟩ := exists_seedTrialOp_angular_pair (D := D) m k
  apply Exists.intro
  intro _ Λ η α α' L κ X X' H H' x h
  have s := h.scale
  have two := s.const_pair (c := 2) (by norm_num [abs_of_pos]) x
  have hb := hN s h.height h.gap.chart h.gap'.chart
  simp only [numeratorA_acousticOuterJet]
  exact s.sub (s.mul two (h.second 1)) (s.mul (s.alpha_pair x)
    (s.add (s.mul two (s.mul h.height_pair (s.mul h.first.radial (h.second 1))))
      (s.mul two (s.mul hb (s.add (s.mul h.first.angular₁ (h.second 5))
        (s.mul h.first.angular₂ (h.second 6)))))))

/-- The angular contraction of the gradient of `G` with that of the numerator. -/
theorem exists_seedTrialOp_gradNumerator_pair (m j k : ℕ) : ∃ N : ℕ,
    ∀ [SeedTrialOpWeight] {Λ η α α' L : ℝ} {κ : D → ℝ} {X X' : D → AcousticOuterFirstJet}
      {H H' : D → AcousticOuterSecondJet} {x : D},
    SeedTrialOpOuterData m j k Λ η α α' L κ X X' H H' x →
    SeedTrialOpPair m Λ η N (fun y => (acousticOuterJet (X y) (H y)).gradGNumerator α L (κ y))
      (fun y => (acousticOuterJet (X' y) (H' y)).gradGNumerator α' L (κ y)) x := by
  obtain ⟨N, hN⟩ := exists_seedTrialOp_angular_pair (D := D) m k
  apply Exists.intro
  intro _ Λ η α α' L κ X X' H H' x h
  have s := h.scale
  have two := s.const_pair (c := 2) (by norm_num [abs_of_pos]) x
  have four := s.const_pair (c := 4) (by norm_num [abs_of_pos]) x
  have hb := hN s h.height h.gap.chart h.gap'.chart
  have X₁ := h.first.angular₁
  have X₂ := h.first.angular₂
  have hg := s.add (s.mul X₁ (h.second 3)) (s.mul X₂ (h.second 4))
  simp only [gradGNumerator_acousticOuterJet]
  exact s.sub (s.mul four hg) (s.mul (s.alpha_pair x)
    (s.add (s.mul four (s.mul h.height_pair (s.mul h.first.radial hg)))
      (s.mul two (s.mul hb (s.add
        (s.mul X₁ (s.add (s.mul (h.second 7) X₁) (s.mul (h.second 8) X₂)))
        (s.mul X₂ (s.add (s.mul (h.second 8) X₁) (s.mul (h.second 9) X₂))))))))

section Variation

/-- The variation of the numerator. -/
theorem exists_seedTrialOp_numeratorVar_pair (m j k : ℕ) : ∃ N : ℕ,
    ∀ [SeedTrialOpWeight] {Λ η α α' L : ℝ} {κ : D → ℝ} {X X' : D → AcousticOuterFirstJet}
      {H H' : D → AcousticOuterSecondJet} {q : D → AcousticOuterFirstJet}
      {K : D → AcousticOuterSecondJet} {x : D},
    SeedTrialOpOuterData m j k Λ η α α' L κ X X' H H' x → SeedTrialOpOuterTest m k Λ q K x →
    SeedTrialOpPair m Λ η N (fun y => seedTrialOpNumeratorVar α L (κ y) (X y) (q y))
      (fun y => seedTrialOpNumeratorVar α' L (κ y) (X' y) (q y)) x := by
  obtain ⟨N, hN⟩ := exists_seedTrialOp_angular_pair (D := D) m k
  apply Exists.intro
  intro _ Λ η α α' L κ X X' H H' q K x h hq
  have s := h.scale
  have two := s.const_pair (c := 2) (by norm_num [abs_of_pos]) x
  have hb := hN s h.height h.gap.chart h.gap'.chart
  have q₀ := SeedTrialOpPair.same hq.radial s.nonneg s.eta
  have q₁ := SeedTrialOpPair.same hq.angular₁ s.nonneg s.eta
  have q₂ := SeedTrialOpPair.same hq.angular₂ s.nonneg s.eta
  exact s.sub (s.sub (s.mul two q₀) (s.mul (s.alpha_pair x)
      (s.mul (s.mul two h.height_pair) (s.mul h.first.radial q₀))))
    (s.mul (s.alpha_pair x) (s.mul hb (s.mul two
      (s.add (s.mul h.first.angular₁ q₁) (s.mul h.first.angular₂ q₂)))))

/-- The variation of the radial derivative of the numerator. -/
theorem exists_seedTrialOp_numeratorRadialVar_pair (m j k : ℕ) : ∃ N : ℕ,
    ∀ [SeedTrialOpWeight] {Λ η α α' L : ℝ} {κ : D → ℝ} {X X' : D → AcousticOuterFirstJet}
      {H H' : D → AcousticOuterSecondJet} {q : D → AcousticOuterFirstJet}
      {K : D → AcousticOuterSecondJet} {x : D},
    SeedTrialOpOuterData m j k Λ η α α' L κ X X' H H' x → SeedTrialOpOuterTest m k Λ q K x →
    SeedTrialOpPair m Λ η N (fun y => seedTrialOpNumeratorRadialVar α L (κ y) (X y) (q y) (H y))
      (fun y => seedTrialOpNumeratorRadialVar α' L (κ y) (X' y) (q y) (H' y)) x := by
  obtain ⟨N, hN⟩ := exists_seedTrialOp_angular_pair (D := D) m k
  obtain ⟨M, hM⟩ := exists_seedTrialOp_angularRadial_pair (D := D) m k
  apply Exists.intro
  intro _ Λ η α α' L κ X X' H H' q K x h hq
  have s := h.scale
  have two := s.const_pair (c := 2) (by norm_num [abs_of_pos]) x
  have hb := hN s h.height h.gap.chart h.gap'.chart
  have hb' := hM s h.height h.gap.chart h.gap'.chart
  have q₀ := SeedTrialOpPair.same hq.radial s.nonneg s.eta
  have q₁ := SeedTrialOpPair.same hq.angular₁ s.nonneg s.eta
  have q₂ := SeedTrialOpPair.same hq.angular₂ s.nonneg s.eta
  exact (s.mul (s.alpha_pair x) (s.add (s.add (s.add (s.mul two (s.mul h.first.radial q₀))
      (s.mul (s.mul two h.height_pair) (s.mul q₀ (h.second 0))))
      (s.mul hb' (s.mul two (s.add (s.mul h.first.angular₁ q₁) (s.mul h.first.angular₂ q₂)))))
    (s.mul (s.mul two hb) (s.add (s.mul q₁ (h.second 3)) (s.mul q₂ (h.second 4)))))).neg

/-- The variation of the time derivative of the numerator. -/
theorem exists_seedTrialOp_numeratorTimeVar_pair (m j k : ℕ) : ∃ N : ℕ,
    ∀ [SeedTrialOpWeight] {Λ η α α' L : ℝ} {κ : D → ℝ} {X X' : D → AcousticOuterFirstJet}
      {H H' : D → AcousticOuterSecondJet} {q : D → AcousticOuterFirstJet}
      {K : D → AcousticOuterSecondJet} {x : D},
    SeedTrialOpOuterData m j k Λ η α α' L κ X X' H H' x → SeedTrialOpOuterTest m k Λ q K x →
    SeedTrialOpPair m Λ η N (fun y => seedTrialOpNumeratorTimeVar α L (κ y) (q y) (H y))
      (fun y => seedTrialOpNumeratorTimeVar α' L (κ y) (q y) (H' y)) x := by
  obtain ⟨N, hN⟩ := exists_seedTrialOp_angular_pair (D := D) m k
  apply Exists.intro
  intro _ Λ η α α' L κ X X' H H' q K x h hq
  have s := h.scale
  have two := s.const_pair (c := 2) (by norm_num [abs_of_pos]) x
  have hb := hN s h.height h.gap.chart h.gap'.chart
  have q₀ := SeedTrialOpPair.same hq.radial s.nonneg s.eta
  have q₁ := SeedTrialOpPair.same hq.angular₁ s.nonneg s.eta
  have q₂ := SeedTrialOpPair.same hq.angular₂ s.nonneg s.eta
  exact (s.mul (s.alpha_pair x) (s.add
    (s.mul (s.mul two h.height_pair) (s.mul q₀ (h.second 1)))
    (s.mul (s.mul two hb) (s.add (s.mul q₁ (h.second 5)) (s.mul q₂ (h.second 6)))))).neg

/-- The variation of the angular contraction. -/
theorem exists_seedTrialOp_gradNumeratorVar_pair (m j k : ℕ) : ∃ N : ℕ,
    ∀ [SeedTrialOpWeight] {Λ η α α' L : ℝ} {κ : D → ℝ} {X X' : D → AcousticOuterFirstJet}
      {H H' : D → AcousticOuterSecondJet} {q : D → AcousticOuterFirstJet}
      {K : D → AcousticOuterSecondJet} {x : D},
    SeedTrialOpOuterData m j k Λ η α α' L κ X X' H H' x → SeedTrialOpOuterTest m k Λ q K x →
    SeedTrialOpPair m Λ η N (fun y => seedTrialOpGradNumeratorVar α L (κ y) (X y) (q y) (H y))
      (fun y => seedTrialOpGradNumeratorVar α' L (κ y) (X' y) (q y) (H' y)) x := by
  obtain ⟨N, hN⟩ := exists_seedTrialOp_angular_pair (D := D) m k
  apply Exists.intro
  intro _ Λ η α α' L κ X X' H H' q K x h hq
  have s := h.scale
  have two := s.const_pair (c := 2) (by norm_num [abs_of_pos]) x
  have four := s.const_pair (c := 4) (by norm_num [abs_of_pos]) x
  have hb := hN s h.height h.gap.chart h.gap'.chart
  have q₀ := SeedTrialOpPair.same hq.radial s.nonneg s.eta
  have q₁ := SeedTrialOpPair.same hq.angular₁ s.nonneg s.eta
  have q₂ := SeedTrialOpPair.same hq.angular₂ s.nonneg s.eta
  have X₁ := h.first.angular₁
  have X₂ := h.first.angular₂
  have hq34 := s.add (s.mul q₁ (h.second 3)) (s.mul q₂ (h.second 4))
  exact s.sub (s.mul four hq34) (s.mul (s.alpha_pair x) (s.add
    (s.mul (s.mul four h.height_pair) (s.add
      (s.mul q₀ (s.add (s.mul X₁ (h.second 3)) (s.mul X₂ (h.second 4))))
      (s.mul h.first.radial hq34)))
    (s.mul (s.mul two hb) (s.add (s.add (s.add
      (s.mul q₁ (s.add (s.mul (h.second 7) X₁) (s.mul (h.second 8) X₂)))
      (s.mul X₁ (s.add (s.mul (h.second 7) q₁) (s.mul (h.second 8) q₂))))
      (s.mul q₂ (s.add (s.mul (h.second 8) X₁) (s.mul (h.second 9) X₂))))
      (s.mul X₂ (s.add (s.mul (h.second 8) q₁) (s.mul (h.second 9) q₂)))))))

end Variation

end NLW
