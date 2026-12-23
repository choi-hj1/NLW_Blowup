module

public import NLW.Acoustic.SeedTrialOpOuterParts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The coefficients of the outer operator through angular invariants

Proof of Lemma 6.2 on the outer interval. This module writes the principal part of the scaled
equation and its first variation as functions of the contractions of gradients and Hessians on the
sphere, and proves their polynomial bounds and the Lipschitz bounds for two systems.
`seedTrialOpInvOf` (`SeedTrialOpLetter`) computes the contractions with the three rotations of the
sphere.
-/

public section

set_option linter.concreteInstances false

open Filter
open scoped Topology

namespace NLW

open ScaledAcousticJet

/-- The contractions of the base jet: `R = 2 G_κ`, `G_a`, `|∇G|²`, the second derivatives `R_κ`,
`R_a`, `G_aa`, and the contractions of `∇G` with `∇G_κ`, `∇G_a` and twice with the Hessian. -/
structure SeedTrialOpInv where
  R : ℝ
  a : ℝ
  s : ℝ
  H₀ : ℝ
  H₁ : ℝ
  H₂ : ℝ
  gκ : ℝ
  ga : ℝ
  gg : ℝ

/-- The contractions of the jet of the argument `h`, partly with the gradient of the base: `2 h_κ`,
`h_a`, `∇G·∇h`, `∇h·∇G_κ`, `∇h·∇G_a`, twice the Hessian of `G` on `∇G, ∇h`, then `2 h_κκ`, `2 h_aκ`,
`h_aa`, `Δh`, `∇G·∇h_κ`, `∇G·∇h_a` and the Hessian of `h` on `∇G`. -/
structure SeedTrialOpInvArg where
  q₀ : ℝ
  q₁ : ℝ
  gq : ℝ
  qκ : ℝ
  qa : ℝ
  gh : ℝ
  K₀ : ℝ
  K₁ : ℝ
  K₂ : ℝ
  lap : ℝ
  gκ : ℝ
  ga : ℝ
  gg : ℝ

namespace SeedTrialOpInv

/-- The numerator `ℋ`. -/
@[expose] noncomputable def numerator (α L κ : ℝ) (b : SeedTrialOpInv) : ℝ :=
  2 * b.R - α * (κ * (b.R * b.R)) - α * (angularCoeff α L κ * b.s)

/-- The slope `w`. -/
@[expose] noncomputable def slope (α : ℝ) (b : SeedTrialOpInv) : ℝ := 1 + α * b.a

/-- The radial derivative of the numerator. -/
@[expose] noncomputable def radial (α L κ : ℝ) (b : SeedTrialOpInv) : ℝ :=
  2 * b.H₀ - α * (((b.R * b.R + 2 * (κ * (b.R * b.H₀))) + angularCoeffκ α L κ * b.s) +
    2 * (angularCoeff α L κ * b.gκ))

/-- The time derivative of the numerator. -/
@[expose] noncomputable def time (α L κ : ℝ) (b : SeedTrialOpInv) : ℝ :=
  2 * b.H₁ - α * (2 * (κ * (b.R * b.H₁)) + 2 * (angularCoeff α L κ * b.ga))

/-- The angular contraction of the gradients of `G` and of the numerator. -/
@[expose] noncomputable def grad (α L κ : ℝ) (b : SeedTrialOpInv) : ℝ :=
  4 * b.gκ - α * (4 * (κ * (b.R * b.gκ)) + 2 * (angularCoeff α L κ * b.gg))

end SeedTrialOpInv

/-- The principal part at the base `b` applied to the argument `t`. -/
@[expose] noncomputable def seedTrialOpPrincipal (α L κ : ℝ) (b : SeedTrialOpInv)
    (t : SeedTrialOpInvArg) : ℝ :=
  κ * t.K₀ + 1 / 2 * (angularCoeff α L κ * t.lap) -
    (1 - α * (κ * b.R)) * ((2 * t.K₀ - α * (2 * (κ * (b.R * t.K₀)) +
      2 * (angularCoeff α L κ * t.gκ))) * (b.numerator α L κ)⁻¹) +
    α * (1 / 2 * (angularCoeff α L κ * ((4 * t.gκ - α * (4 * (κ * (b.R * t.gκ)) +
      2 * (angularCoeff α L κ * t.gg))) * (b.numerator α L κ)⁻¹))) +
    1 / 2 * ((1 + 2 * α) * ((2 * t.K₁ - α * (2 * (κ * (b.R * t.K₁)) +
        2 * (angularCoeff α L κ * t.ga))) * (b.slope α)⁻¹ -
      α * (t.K₂ * (b.numerator α L κ * ((b.slope α)⁻¹ * (b.slope α)⁻¹)))))

/-- The variation of the numerator. -/
@[expose] noncomputable def seedTrialOpVarN (α L κ : ℝ) (b : SeedTrialOpInv)
    (t : SeedTrialOpInvArg) : ℝ :=
  2 * t.q₀ - α * (2 * (κ * (b.R * t.q₀))) - α * (angularCoeff α L κ * (2 * t.gq))

/-- The variation of the radial derivative of the numerator. -/
@[expose] noncomputable def seedTrialOpVarK (α L κ : ℝ) (b : SeedTrialOpInv)
    (t : SeedTrialOpInvArg) : ℝ :=
  -(α * (((2 * (b.R * t.q₀) + 2 * (κ * (t.q₀ * b.H₀))) + angularCoeffκ α L κ * (2 * t.gq)) +
    2 * (angularCoeff α L κ * t.qκ)))

/-- The variation of the time derivative of the numerator. -/
@[expose] noncomputable def seedTrialOpVarA (α L κ : ℝ) (b : SeedTrialOpInv)
    (t : SeedTrialOpInvArg) : ℝ :=
  -(α * (2 * (κ * (t.q₀ * b.H₁)) + 2 * (angularCoeff α L κ * t.qa)))

/-- The variation of the angular contraction. -/
@[expose] noncomputable def seedTrialOpVarG (α L κ : ℝ) (b : SeedTrialOpInv)
    (t : SeedTrialOpInvArg) : ℝ :=
  4 * t.qκ - α * (4 * (κ * (t.q₀ * b.gκ + b.R * t.qκ)) + 2 * (angularCoeff α L κ * t.gh))

/-- The first variation of the scaled residual in the first jet at the base `b`. -/
@[expose] noncomputable def seedTrialOpVariation (α L κ : ℝ) (b : SeedTrialOpInv)
    (t : SeedTrialOpInvArg) : ℝ :=
  (α - 2 * (α * (L * (κ * (chartDenom α L κ)⁻¹)))) * t.q₀ +
    α * (κ * (t.q₀ * (b.radial α L κ * (b.numerator α L κ)⁻¹))) -
    (1 - α * (κ * b.R)) * ((seedTrialOpVarK α L κ b t * b.numerator α L κ -
      b.radial α L κ * seedTrialOpVarN α L κ b t) *
        ((b.numerator α L κ)⁻¹ * (b.numerator α L κ)⁻¹)) +
    α * (1 / 2 * (angularCoeff α L κ * ((seedTrialOpVarG α L κ b t * b.numerator α L κ -
      b.grad α L κ * seedTrialOpVarN α L κ b t) *
        ((b.numerator α L κ)⁻¹ * (b.numerator α L κ)⁻¹)))) +
    1 / 2 * ((1 + 2 * α) * ((seedTrialOpVarA α L κ b t * b.slope α -
        b.time α L κ * (α * t.q₁)) * ((b.slope α)⁻¹ * (b.slope α)⁻¹) -
      α * (b.H₂ * ((seedTrialOpVarN α L κ b t * (b.slope α * b.slope α) -
        b.numerator α L κ * (2 * (b.slope α * (α * t.q₁)))) *
          (((b.slope α)⁻¹ * (b.slope α)⁻¹) * ((b.slope α)⁻¹ * (b.slope α)⁻¹))))))

/-- The lower bounds of the three denominators at one point. -/
structure SeedTrialOpInvGap (j : ℕ) (Λ α L κ : ℝ) (b : SeedTrialOpInv) : Prop where
  chart : 1 / 2 ≤ |chartDenom α L κ|
  numerator : 1 / 2 ≤ Λ ^ j * |b.numerator α L κ|
  slope : 1 / 2 ≤ |b.slope α|

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]

/-- Two systems at a point: the numerical conditions, the bounds of the contractions of the
two bases with their differences, and the lower bounds of the denominators. -/
structure SeedTrialOpInvData [SeedTrialOpWeight] (m j k : ℕ) (Λ η α α' L : ℝ) (κ : D → ℝ)
    (b b' : D → SeedTrialOpInv) (x : D) : Prop where
  scale : SeedTrialOpOuterScale m Λ η α α' L
  height : SeedTrialOpJet m κ x (Λ ^ k)
  R : SeedTrialOpPair m Λ η k (fun y => (b y).R) (fun y => (b' y).R) x
  a : SeedTrialOpPair m Λ η k (fun y => (b y).a) (fun y => (b' y).a) x
  s : SeedTrialOpPair m Λ η k (fun y => (b y).s) (fun y => (b' y).s) x
  H₀ : SeedTrialOpPair m Λ η k (fun y => (b y).H₀) (fun y => (b' y).H₀) x
  H₁ : SeedTrialOpPair m Λ η k (fun y => (b y).H₁) (fun y => (b' y).H₁) x
  H₂ : SeedTrialOpPair m Λ η k (fun y => (b y).H₂) (fun y => (b' y).H₂) x
  gκ : SeedTrialOpPair m Λ η k (fun y => (b y).gκ) (fun y => (b' y).gκ) x
  ga : SeedTrialOpPair m Λ η k (fun y => (b y).ga) (fun y => (b' y).ga) x
  gg : SeedTrialOpPair m Λ η k (fun y => (b y).gg) (fun y => (b' y).gg) x
  gap : SeedTrialOpInvGap j Λ α L (κ x) (b x)
  gap' : SeedTrialOpInvGap j Λ α' L (κ x) (b' x)

/-- The bounds of the contractions of the argument with the two bases. -/
structure SeedTrialOpInvArgData [SeedTrialOpWeight] (m k : ℕ) (Λ η : ℝ) (t t' : D → SeedTrialOpInvArg) (x : D) : Prop where
  q₀ : SeedTrialOpPair m Λ η k (fun y => (t y).q₀) (fun y => (t' y).q₀) x
  q₁ : SeedTrialOpPair m Λ η k (fun y => (t y).q₁) (fun y => (t' y).q₁) x
  gq : SeedTrialOpPair m Λ η k (fun y => (t y).gq) (fun y => (t' y).gq) x
  qκ : SeedTrialOpPair m Λ η k (fun y => (t y).qκ) (fun y => (t' y).qκ) x
  qa : SeedTrialOpPair m Λ η k (fun y => (t y).qa) (fun y => (t' y).qa) x
  gh : SeedTrialOpPair m Λ η k (fun y => (t y).gh) (fun y => (t' y).gh) x
  K₀ : SeedTrialOpPair m Λ η k (fun y => (t y).K₀) (fun y => (t' y).K₀) x
  K₁ : SeedTrialOpPair m Λ η k (fun y => (t y).K₁) (fun y => (t' y).K₁) x
  K₂ : SeedTrialOpPair m Λ η k (fun y => (t y).K₂) (fun y => (t' y).K₂) x
  lap : SeedTrialOpPair m Λ η k (fun y => (t y).lap) (fun y => (t' y).lap) x
  gκ : SeedTrialOpPair m Λ η k (fun y => (t y).gκ) (fun y => (t' y).gκ) x
  ga : SeedTrialOpPair m Λ η k (fun y => (t y).ga) (fun y => (t' y).ga) x
  gg : SeedTrialOpPair m Λ η k (fun y => (t y).gg) (fun y => (t' y).gg) x

private theorem half_pair [SeedTrialOpWeight] {m : ℕ} {Λ η α α' L : ℝ} (s : SeedTrialOpOuterScale m Λ η α α' L)
    (x : D) : SeedTrialOpPair m Λ η 0 (fun _ : D => (1 / 2 : ℝ)) (fun _ => 1 / 2) x :=
  s.test_pair (by norm_num [abs_of_pos]) x

private theorem lapse_pair [SeedTrialOpWeight] {m : ℕ} {Λ η α α' L : ℝ} (s : SeedTrialOpOuterScale m Λ η α α' L)
    (x : D) : SeedTrialOpPair m Λ η 4 (fun _ : D => 1 + 2 * α) (fun _ => 1 + 2 * α') x :=
  (s.add (s.test_pair (c := 1) (by norm_num) x)
    (s.mul (s.const_pair (c := 2) (by norm_num [abs_of_pos]) x) (s.alpha_pair x))).mono
      (one_le_two.trans s.two_le) s.eta (by omega)

variable {m j k : ℕ} {Λ η α α' L : ℝ} {κ : D → ℝ} {b b' : D → SeedTrialOpInv} {x : D}

namespace SeedTrialOpInvData

theorem height_pair [SeedTrialOpWeight] (h : SeedTrialOpInvData m j k Λ η α α' L κ b b' x) :
    SeedTrialOpPair m Λ η k κ κ x :=
  SeedTrialOpPair.same h.height h.scale.nonneg h.scale.eta

theorem symm [SeedTrialOpWeight] (h : SeedTrialOpInvData m j k Λ η α α' L κ b b' x) :
    SeedTrialOpInvData m j k Λ η α' α L κ b' b x :=
  ⟨⟨h.scale.threshold, h.scale.eta, h.scale.alpha', h.scale.alpha,
    (abs_sub_comm _ _).trans_le h.scale.alpha_sub, h.scale.scale⟩, h.height, h.R.symm, h.a.symm,
    h.s.symm, h.H₀.symm, h.H₁.symm, h.H₂.symm, h.gκ.symm, h.ga.symm, h.gg.symm, h.gap', h.gap⟩

end SeedTrialOpInvData

/-- The numerator and its reciprocal, the reciprocal of the slope and the three derivatives of the
numerator. -/
theorem exists_seedTrialOpInv_parts_pair (m j k : ℕ) : ∃ N : ℕ,
    ∀ [SeedTrialOpWeight] {Λ η α α' L : ℝ} {κ : D → ℝ} {b b' : D → SeedTrialOpInv} {x : D},
    SeedTrialOpInvData m j k Λ η α α' L κ b b' x →
    SeedTrialOpPair m Λ η N (fun y => (b y).numerator α L (κ y))
        (fun y => (b' y).numerator α' L (κ y)) x ∧
      SeedTrialOpPair m Λ η N (fun y => ((b y).numerator α L (κ y))⁻¹)
        (fun y => ((b' y).numerator α' L (κ y))⁻¹) x ∧
      SeedTrialOpPair m Λ η N (fun y => (b y).slope α) (fun y => (b' y).slope α') x ∧
      SeedTrialOpPair m Λ η N (fun y => ((b y).slope α)⁻¹) (fun y => ((b' y).slope α')⁻¹) x ∧
      SeedTrialOpPair m Λ η N (fun y => (b y).radial α L (κ y))
        (fun y => (b' y).radial α' L (κ y)) x ∧
      SeedTrialOpPair m Λ η N (fun y => (b y).time α L (κ y))
        (fun y => (b' y).time α' L (κ y)) x ∧
      SeedTrialOpPair m Λ η N (fun y => (b y).grad α L (κ y))
        (fun y => (b' y).grad α' L (κ y)) x := by
  obtain ⟨B, hB⟩ := exists_seedTrialOp_angular_pair (D := D) m k
  obtain ⟨M, hM⟩ := exists_seedTrialOp_angularRadial_pair (D := D) m k
  have key : ∃ n₀ n₁ n₂ n₃ n₄ n₅ n₆ : ℕ, ∀ [SeedTrialOpWeight] {Λ η α α' L : ℝ} {κ : D → ℝ}
      {b b' : D → SeedTrialOpInv} {x : D}, SeedTrialOpInvData m j k Λ η α α' L κ b b' x →
      SeedTrialOpPair m Λ η n₀ (fun y => (b y).numerator α L (κ y))
          (fun y => (b' y).numerator α' L (κ y)) x ∧
        SeedTrialOpPair m Λ η n₁ (fun y => ((b y).numerator α L (κ y))⁻¹)
          (fun y => ((b' y).numerator α' L (κ y))⁻¹) x ∧
        SeedTrialOpPair m Λ η n₂ (fun y => (b y).slope α) (fun y => (b' y).slope α') x ∧
        SeedTrialOpPair m Λ η n₃ (fun y => ((b y).slope α)⁻¹) (fun y => ((b' y).slope α')⁻¹) x ∧
        SeedTrialOpPair m Λ η n₄ (fun y => (b y).radial α L (κ y))
          (fun y => (b' y).radial α' L (κ y)) x ∧
        SeedTrialOpPair m Λ η n₅ (fun y => (b y).time α L (κ y))
          (fun y => (b' y).time α' L (κ y)) x ∧
        SeedTrialOpPair m Λ η n₆ (fun y => (b y).grad α L (κ y))
          (fun y => (b' y).grad α' L (κ y)) x := by
    iterate 7 apply Exists.intro
    intro _ Λ η α α' L κ b b' x h
    have s := h.scale
    have a := s.alpha_pair x
    have one := s.test_pair (c := 1) (by norm_num) x
    have two := s.const_pair (c := 2) (by norm_num [abs_of_pos]) x
    have four := s.const_pair (c := 4) (by norm_num [abs_of_pos]) x
    have hb := hB s h.height h.gap.chart h.gap'.chart
    have hb' := hM s h.height h.gap.chart h.gap'.chart
    have hn := s.sub (s.sub (s.mul two h.R) (s.mul a (s.mul h.height_pair (s.mul h.R h.R))))
      (s.mul a (s.mul hb h.s))
    have hw := s.add one (s.mul a h.a)
    exact ⟨hn, hn.inv_of_le s.threshold s.eta h.gap.numerator h.gap'.numerator, hw,
      hw.inv s.threshold s.eta h.gap.slope h.gap'.slope,
      s.sub (s.mul two h.H₀) (s.mul a (s.add (s.add (s.add (s.mul h.R h.R)
        (s.mul two (s.mul h.height_pair (s.mul h.R h.H₀)))) (s.mul hb' h.s))
          (s.mul two (s.mul hb h.gκ)))),
      s.sub (s.mul two h.H₁) (s.mul a (s.add (s.mul two (s.mul h.height_pair (s.mul h.R h.H₁)))
        (s.mul two (s.mul hb h.ga)))),
      s.sub (s.mul four h.gκ) (s.mul a (s.add (s.mul four (s.mul h.height_pair (s.mul h.R h.gκ)))
        (s.mul two (s.mul hb h.gg))))⟩
  obtain ⟨n₀, n₁, n₂, n₃, n₄, n₅, n₆, hn⟩ := key
  refine ⟨n₀ + n₁ + n₂ + n₃ + n₄ + n₅ + n₆, fun [SeedTrialOpWeight] {Λ η α α' L κ b b' x} h => ?_⟩
  have h1 : (1 : ℝ) ≤ Λ := one_le_two.trans h.scale.two_le
  obtain ⟨p0, p1, p2, p3, p4, p5, p6⟩ := hn h
  exact ⟨p0.mono h1 h.scale.eta (by omega), p1.mono h1 h.scale.eta (by omega),
    p2.mono h1 h.scale.eta (by omega), p3.mono h1 h.scale.eta (by omega),
    p4.mono h1 h.scale.eta (by omega), p5.mono h1 h.scale.eta (by omega),
    p6.mono h1 h.scale.eta (by omega)⟩

/-- The principal part of the scaled equation at the trial endpoint: polynomial bounds, and the
Lipschitz bound for two systems. -/
theorem exists_seedTrialOpPrincipal_pair (m j k : ℕ) : ∃ N : ℕ,
    ∀ [SeedTrialOpWeight] {Λ η α α' L : ℝ} {κ : D → ℝ} {b b' : D → SeedTrialOpInv} {t t' : D → SeedTrialOpInvArg} {x : D},
    SeedTrialOpInvData m j k Λ η α α' L κ b b' x → SeedTrialOpInvArgData m k Λ η t t' x →
    SeedTrialOpPair m Λ η N (fun y => seedTrialOpPrincipal α L (κ y) (b y) (t y))
      (fun y => seedTrialOpPrincipal α' L (κ y) (b' y) (t' y)) x := by
  obtain ⟨B, hB⟩ := exists_seedTrialOp_angular_pair (D := D) m k
  obtain ⟨M, hM⟩ := exists_seedTrialOpInv_parts_pair (D := D) m j k
  apply Exists.intro
  intro _ Λ η α α' L κ b b' t t' x h u
  have s := h.scale
  have a := s.alpha_pair x
  have one := s.test_pair (c := 1) (by norm_num) x
  have two := s.const_pair (c := 2) (by norm_num [abs_of_pos]) x
  have four := s.const_pair (c := 4) (by norm_num [abs_of_pos]) x
  have hb := hB s h.height h.gap.chart h.gap'.chart
  obtain ⟨hn, hi, -, hw, -, -, -⟩ := hM h
  exact s.add (s.add (s.sub (s.add (s.mul h.height_pair u.K₀)
      (s.mul (half_pair s x) (s.mul hb u.lap)))
    (s.mul (s.sub one (s.mul a (s.mul h.height_pair h.R)))
      (s.mul (s.sub (s.mul two u.K₀) (s.mul a (s.add
        (s.mul two (s.mul h.height_pair (s.mul h.R u.K₀))) (s.mul two (s.mul hb u.gκ))))) hi)))
    (s.mul a (s.mul (half_pair s x) (s.mul hb (s.mul (s.sub (s.mul four u.gκ) (s.mul a (s.add
      (s.mul four (s.mul h.height_pair (s.mul h.R u.gκ))) (s.mul two (s.mul hb u.gg))))) hi)))))
    (s.mul (half_pair s x) (s.mul (lapse_pair s x) (s.sub
      (s.mul (s.sub (s.mul two u.K₁) (s.mul a (s.add
        (s.mul two (s.mul h.height_pair (s.mul h.R u.K₁))) (s.mul two (s.mul hb u.ga))))) hw)
      (s.mul a (s.mul u.K₂ (s.mul hn (s.mul hw hw)))))))

/-- The first variation of the scaled equation with the second jet of the base fixed: polynomial
bounds, and the Lipschitz bound for two systems. -/
theorem exists_seedTrialOpVariation_pair (m j k : ℕ) : ∃ N : ℕ,
    ∀ [SeedTrialOpWeight] {Λ η α α' L : ℝ} {κ : D → ℝ} {b b' : D → SeedTrialOpInv} {t t' : D → SeedTrialOpInvArg} {x : D},
    SeedTrialOpInvData m j k Λ η α α' L κ b b' x → SeedTrialOpInvArgData m k Λ η t t' x →
    SeedTrialOpPair m Λ η N (fun y => seedTrialOpVariation α L (κ y) (b y) (t y))
      (fun y => seedTrialOpVariation α' L (κ y) (b' y) (t' y)) x := by
  obtain ⟨C, hC⟩ := exists_seedTrialOp_chart_pair (D := D) m k
  obtain ⟨B, hB⟩ := exists_seedTrialOp_angular_pair (D := D) m k
  obtain ⟨B', hB'⟩ := exists_seedTrialOp_angularRadial_pair (D := D) m k
  obtain ⟨M, hM⟩ := exists_seedTrialOpInv_parts_pair (D := D) m j k
  apply Exists.intro
  intro _ Λ η α α' L κ b b' t t' x h u
  have s := h.scale
  have a := s.alpha_pair x
  have one := s.test_pair (c := 1) (by norm_num) x
  have two := s.const_pair (c := 2) (by norm_num [abs_of_pos]) x
  have four := s.const_pair (c := 4) (by norm_num [abs_of_pos]) x
  have hd := hC s h.height h.gap.chart h.gap'.chart
  have hb := hB s h.height h.gap.chart h.gap'.chart
  have hb' := hB' s h.height h.gap.chart h.gap'.chart
  obtain ⟨hn, hi, hs, hw, hr, ht, hg⟩ := hM h
  have hw2 := s.mul hw hw
  have vN := s.sub (s.sub (s.mul two u.q₀) (s.mul a (s.mul two (s.mul h.height_pair
    (s.mul h.R u.q₀))))) (s.mul a (s.mul hb (s.mul two u.gq)))
  have vK := (s.mul a (s.add (s.add (s.add (s.mul two (s.mul h.R u.q₀))
    (s.mul two (s.mul h.height_pair (s.mul u.q₀ h.H₀)))) (s.mul hb' (s.mul two u.gq)))
      (s.mul two (s.mul hb u.qκ)))).neg
  have vA := (s.mul a (s.add (s.mul two (s.mul h.height_pair (s.mul u.q₀ h.H₁)))
    (s.mul two (s.mul hb u.qa)))).neg
  have vG := s.sub (s.mul four u.qκ) (s.mul a (s.add (s.mul four (s.mul h.height_pair
    (s.add (s.mul u.q₀ h.gκ) (s.mul h.R u.qκ)))) (s.mul two (s.mul hb u.gh))))
  exact s.add (s.add (s.sub (s.add
      (s.mul (s.sub a (s.mul two (s.mul a (s.mul (s.scale_pair x) (s.mul h.height_pair hd))))) u.q₀)
      (s.mul a (s.mul h.height_pair (s.mul u.q₀ (s.mul hr hi)))))
    (s.mul (s.sub one (s.mul a (s.mul h.height_pair h.R)))
      (s.mul (s.sub (s.mul vK hn) (s.mul hr vN)) (s.mul hi hi))))
    (s.mul a (s.mul (half_pair s x) (s.mul hb
      (s.mul (s.sub (s.mul vG hn) (s.mul hg vN)) (s.mul hi hi))))))
    (s.mul (half_pair s x) (s.mul (lapse_pair s x) (s.sub
      (s.mul (s.sub (s.mul vA hs) (s.mul ht (s.mul a u.q₁))) hw2)
      (s.mul a (s.mul h.H₂ (s.mul (s.sub (s.mul vN (s.mul hs hs))
        (s.mul hn (s.mul two (s.mul hs (s.mul a u.q₁))))) (s.mul hw2 hw2)))))))

/-- At `α = 0` the principal part is that of the leading equation. -/
theorem seedTrialOpPrincipal_zero (L κ : ℝ) (b : SeedTrialOpInv) (t : SeedTrialOpInvArg) :
    seedTrialOpPrincipal 0 L κ b t = (κ - b.R⁻¹) * t.K₀ + t.K₁ + t.lap / 2 := by
  have hb : angularCoeff 0 L κ = 1 := by simp [angularCoeff, chartDenom]
  simp only [seedTrialOpPrincipal, SeedTrialOpInv.numerator, SeedTrialOpInv.slope, hb, zero_mul,
    mul_zero, sub_zero, add_zero, inv_one, mul_one, one_mul, mul_inv]
  ring

/-- At `α = 0` the first variation is that of the leading equation. -/
theorem seedTrialOpVariation_zero (L κ : ℝ) (b : SeedTrialOpInv) (t : SeedTrialOpInvArg) :
    seedTrialOpVariation 0 L κ b t = b.H₀ * (b.R⁻¹ * b.R⁻¹) * t.q₀ := by
  simp only [seedTrialOpVariation, seedTrialOpVarN, seedTrialOpVarK, seedTrialOpVarA,
    SeedTrialOpInv.numerator, SeedTrialOpInv.slope, SeedTrialOpInv.radial, SeedTrialOpInv.time,
    zero_mul, mul_zero, sub_zero, add_zero, neg_zero, inv_one, mul_one, one_mul, mul_inv]
  ring

end NLW
