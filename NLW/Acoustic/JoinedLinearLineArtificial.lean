module

public import NLW.Acoustic.JoinedLinearLineEstimate
public import NLW.Acoustic.TimeLineOutwardExtOperator
import NLW.Acoustic.TimeLineOutwardExtOrbit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The artificial extension of the linearization at the seed

Section 6.5, Theorem 3(ii): the linearization in the interior is extended to an operator on a
compact ball with the cutoff of Lemma 5.1, and this operator is written in one physical
representation. If the coefficients `A`, continuous on the torus times space, are the true
linearization at the reference graph along the orbit of the time and for `|y| < r`, `r > S`, and if
they are represented by the joined problem and the joined problem has directional solution operators
(with the further hypotheses of the theorems below), then the extension with the coefficients `A`
satisfies the statement `TimeLineOutwardExtArtificialEstimate` with the radius `S`.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "Q" => TubeJetIndex (Fin 4)
local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Circle₂" => AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)

/-- A family of coefficients with the second order part symmetrized. The operator depends only on
the symmetrized coefficients. -/
@[expose] noncomputable def lineSymm {Z : Type*} (A : Q → Z → ℝ) : Q → Z → ℝ
  | none => A none
  | some (.inl i) => A (some (.inl i))
  | some (.inr (i, j)) => fun p => (A (some (.inr (i, j))) p + A (some (.inr (j, i))) p) / 2

/-- The symmetrized coefficients `A` on the torus times space agree along the orbit of the direction
`v` with those of the linearization at the graph `φ` for `|y| < r`. -/
@[expose] def LineTrue (v e : ℝ × ℝ) (α r : ℝ) (φ : ST → ℝ) (A : Q → Circle₂ × Space → ℝ) : Prop :=
  ∀ (a : Q) (t : ℝ) (y : Space), ‖y‖ < r → lineSymm A a (torusTube v e (t, 0), y) =
    lineSymm (graphTrialTimeLineCoefficient α 0 0 φ) a (t, y)

private theorem continuous_lineSymm {A : Q → Circle₂ × Space → ℝ} (hA : ∀ a, Continuous (A a))
    (a : Q) : Continuous (lineSymm A a) := by
  rcases a with _ | i | ⟨i, j⟩
  · exact hA _
  · exact hA _
  · exact ((hA (some (.inr (i, j)))).add (hA (some (.inr (j, i))))).div_const 2

/-- The solve on the torus depends only on the symmetrized coefficients. -/
theorem TimeLineOutwardExtTorusSolve.congr_symm {v : ℝ × ℝ} {b C : ℝ}
    {A A' : Q → Circle₂ × Space → ℝ} (h : TimeLineOutwardExtTorusSolve v b A C)
    (hA : ∀ a p, lineSymm A a p = lineSymm A' a p) : TimeLineOutwardExtTorusSolve v b A' C := by
  intro S hS
  obtain ⟨W, hW, hWe, hWn⟩ := h S hS
  refine ⟨W, hW, hWe.mono fun p hp => ?_, hWn⟩
  have key (A : Q → Circle₂ × Space → ℝ) (X : Q → ℝ)
      (hX : ∀ i j, X (some (.inr (i, j))) = X (some (.inr (j, i)))) :
      ∑ a, A a p * X a = ∑ a, lineSymm A a p * X a := by
    rw [Fintype.sum_option, Fintype.sum_option, Fintype.sum_sum_type, Fintype.sum_sum_type,
      Fintype.sum_prod_type, Fintype.sum_prod_type]
    have h₁ : ∑ i, ∑ j, A (some (.inr (i, j))) p * X (some (.inr (i, j))) =
        ∑ i, ∑ j, A (some (.inr (j, i))) p * X (some (.inr (i, j))) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hX j i]
    have h₂ : ∑ i, ∑ j, lineSymm A (some (.inr (i, j))) p * X (some (.inr (i, j))) =
        (∑ i, ∑ j, A (some (.inr (i, j))) p * X (some (.inr (i, j))) +
          ∑ i, ∑ j, A (some (.inr (j, i))) p * X (some (.inr (i, j)))) / 2 := by
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      change (A (some (.inr (i, j))) p + A (some (.inr (j, i))) p) / 2 * _ = _
      ring
    rw [h₂, ← h₁, add_self_div_two]
    rfl
  have hX (i j : Fin 4) :
      W (acousticTubeJetMultiIndex (by decide : 2 ≤ 41) (some (.inr (i, j)))) p =
        W (acousticTubeJetMultiIndex (by decide : 2 ≤ 41) (some (.inr (j, i)))) p := by
    have h₁ : acousticTubeJetMultiIndex (by decide : 2 ≤ 41) (some (.inr (i, j))) =
        acousticTubeJetMultiIndex (by decide : 2 ≤ 41) (some (.inr (j, i))) :=
      Subtype.ext (funext fun l => Fin.ext ((List.Perm.swap j i []).count_eq l))
    rw [h₁]
  rw [← hp, key A' _ hX, key A _ hX]
  exact Finset.sum_congr rfl fun a _ => by rw [hA a p]

/-- Section 6.5, Theorem 3(ii): the directional estimate for continuous coefficients which are the
true linearization for `|y| < r`, `r > S`, gives the statement on the artificial extension with the
radius `S`. The cutoff changes only between `S` and `r`. -/
theorem timeLineOutwardExtArtificialEstimate_of_directional {v e : ℝ × ℝ} (hv : v.1 ≠ 0)
    (hirr : Irrational (v.2 / v.1)) {α S r r₂ b R : ℝ} {φ : ST → ℝ} (hS : 0 < S) (hSr : S < r)
    (hrR : r ≤ R) (hS₂ : S < r₂) (hrb : r₂ < b) (hbR : b ≤ R) {A : Q → Circle₂ × Space → ℝ}
    (hA : ∀ a, Continuous (A a)) (htrue : LineTrue v e α r φ A)
    (hdir : TimeLineOutwardExtDirectionalEstimate v e b r₂ A) :
    TimeLineOutwardExtArtificialEstimate v e α S R φ := by
  obtain ⟨ρ, hρ₁, hρ₂⟩ := exists_between hSr
  have hsq : S ^ 2 < ρ ^ 2 := pow_lt_pow_left₀ hρ₁ hS.le two_ne_zero
  have hρ₀ : 0 < ρ := hS.trans hρ₁
  let χ : Space → ℝ := lineRadialCut (S ^ 2) (ρ ^ 2)
  have hχc : Continuous χ := contDiff_lineRadialCut.continuous
  have hχ0 (y : Space) (hy : ρ ≤ ‖y‖) : χ y = 0 :=
    lineRadialCut_eq_zero hsq (pow_le_pow_left₀ hρ₀.le hy 2)
  refine ⟨r₂, b, ρ, hS₂, hrb, hbR, hρ₂.trans_le hrR, χ, hχc, fun y => ?_, fun y hy => ?_, hχ0, A, hA,
    fun B hB hBo => ?_⟩
  · change |Real.smoothTransition _| ≤ 1
    rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  · exact lineRadialCut_eq_one hsq (pow_le_pow_left₀ (norm_nonneg _) hy.le 2)
  · have h (a : Q) : lineSymm B a = fun p => χ p.2 * lineSymm A a p := by
      have hd := denseRange_torusTube_timeLine hv hirr e
      have hd' : DenseRange (Prod.map (fun t : ℝ => torusTube v e (t, 0)) (id : Space → Space)) :=
        hd.prodMap denseRange_id
      refine hd'.equalizer (continuous_lineSymm hB a)
        ((hχc.comp continuous_snd).mul (continuous_lineSymm hA a)) (funext fun z => ?_)
      change lineSymm B a (torusTube v e (z.1, 0), z.2) =
        χ z.2 * lineSymm A a (torusTube v e (z.1, 0), z.2)
      have h₁ : lineSymm B a (torusTube v e (z.1, 0), z.2) =
          χ z.2 * lineSymm (graphTrialTimeLineCoefficient α 0 0 φ) a z := by
        rcases a with _ | i | ⟨i, j⟩
        · exact hBo _ z.1 z.2
        · exact hBo _ z.1 z.2
        · change (B _ _ + B _ _) / 2 = _ * ((_ + _) / 2)
          rw [hBo, hBo]
          ring
      rw [h₁]
      rcases lt_or_ge ‖z.2‖ r with hz | hz
      · rw [htrue a z.1 z.2 hz]
      · rw [hχ0 z.2 (hρ₂.le.trans hz), zero_mul, zero_mul]
    have he (D : Q → Circle₂ × Space → ℝ) (a : Q) (p : Circle₂ × Space) :
        lineSymm (fun a p => A a p + D a p) a p =
          lineSymm (fun a p => (B a p + (1 - χ p.2) * A a p) + D a p) a p := by
      have h₁ := congrFun (h a) p
      rcases a with _ | i | ⟨i, j⟩
      · change B none p = χ p.2 * A none p at h₁
        change A none p + D none p = B none p + (1 - χ p.2) * A none p + D none p
        rw [h₁]
        ring
      · change B (some (.inl i)) p = χ p.2 * A (some (.inl i)) p at h₁
        change A (some (.inl i)) p + D (some (.inl i)) p =
          B (some (.inl i)) p + (1 - χ p.2) * A (some (.inl i)) p + D (some (.inl i)) p
        rw [h₁]
        ring
      · change (B (some (.inr (i, j))) p + B (some (.inr (j, i))) p) / 2 =
          χ p.2 * ((A (some (.inr (i, j))) p + A (some (.inr (j, i))) p) / 2) at h₁
        change (A (some (.inr (i, j))) p + D (some (.inr (i, j))) p +
            (A (some (.inr (j, i))) p + D (some (.inr (j, i))) p)) / 2 =
          (B (some (.inr (i, j))) p + (1 - χ p.2) * A (some (.inr (i, j))) p + D (some (.inr (i, j))) p +
            (B (some (.inr (j, i))) p + (1 - χ p.2) * A (some (.inr (j, i))) p +
              D (some (.inr (j, i))) p)) / 2
        linarith
    obtain ⟨η, hη, C, hC, hest⟩ := hdir
    exact ⟨η, hη, C, hC, fun D h₁ h₂ h₃ h₄ h₅ => (hest D h₁ h₂ h₃ h₄ h₅).congr_symm (he D)⟩

variable {q : JoinedParams}

/-- The orbit direction on the torus for the slow rate `ε⁻¹ Ω` and the periods one. -/
theorem lineDirection_eq : q.lineDirection = timeLineOutwardExtDirection (q.ε⁻¹ • q.Ω) 1 1 := by
  refine Prod.ext ?_ ?_
  · change 2 * Real.pi * (q.ε⁻¹ * q.Ω.1) = q.ε⁻¹ * q.Ω.1 * (2 * Real.pi / 1)
    rw [div_one, mul_comm]
  · change 2 * Real.pi * (q.ε⁻¹ * q.Ω.2) = q.ε⁻¹ * q.Ω.2 * (2 * Real.pi / 1)
    rw [div_one, mul_comm]

theorem lineDirection_fst_ne_zero (h : q.Ω.1 ≠ 0) : q.lineDirection.1 ≠ 0 :=
  mul_ne_zero (by positivity) (mul_ne_zero (inv_ne_zero q.eps_pos.ne') h)

theorem irrational_lineDirection (h : Irrational (q.Ω.2 / q.Ω.1)) :
    Irrational (q.lineDirection.2 / q.lineDirection.1) := by
  have h₁ : q.lineDirection.2 / q.lineDirection.1 = q.Ω.2 / q.Ω.1 := by
    change 2 * Real.pi * (q.ε⁻¹ * q.Ω.2) / (2 * Real.pi * (q.ε⁻¹ * q.Ω.1)) = _
    rw [mul_div_mul_left _ _ (by positivity), mul_div_mul_left _ _ (inv_ne_zero q.eps_pos.ne')]
  rwa [h₁]

/-- Section 6.5, Theorem 3(ii): the statement on the artificial extension of the linearization at
the reference graph `φ`, with the radius `S` of the tilted crossing, on the unit ball. The
hypotheses are: the irrational time direction; the wave `P₁` periodic and vanishing for `κ > K / 2`;
`0 < S < r ≤ R`, `1 ≤ R`, and `S` less than the radius of `κ = 1/2` in the chart; the continuous
coefficients `A` which are the true linearization along the orbit for `|y| < r` (`LineTrue`) and
which are represented by the joined problem (`LineSeed`); and the directional solution operators of
order `40` for all smooth operators of size `2 η` through order `44`. The last three are not proved
here. -/
theorem timeLineOutwardExtArtificialEstimate_of_lineSeed {c : LineChart q} {P₁ : Smooth}
    (hΩ : q.Ω.1 ≠ 0) (hirr : Irrational (q.Ω.2 / q.Ω.1)) (hP : P₁ ∈ smallPeriodic)
    (hP' : ∀ w : Outer, 1 / 2 * q.K < 1 + q.ε * w.1 → (P₁ : Outer → ℝ) w = 0)
    {A : Q → Circle₂ × Space → ℝ} (hA : ∀ a, Continuous (A a)) {η Λ m₀ C : ℝ} (hη : 0 < η)
    (hm₀ : 0 < m₀) (hC : 0 ≤ C) (hseed : LineSeed c P₁ A η Λ m₀)
    (hsolve : ∀ E : JoinedSmallOperator, E.LineSmall q 44 (2 * η) →
      Nonempty (DirectionalJoinedLinear q P₁ E 40 C)) {e : ℝ × ℝ} {α S r R : ℝ} {φ : ST → ℝ}
    (hS : 0 < S) (hSr : S < r) (hrR : r ≤ R) (hR : 1 ≤ R) (hSc : S < c.rad (-(1 / 2) / q.ε))
    (htrue : LineTrue q.lineDirection e α r φ A) :
    TimeLineOutwardExtArtificialEstimate q.lineDirection e α S R φ := by
  obtain ⟨r₂, h₁, h₂⟩ := exists_between hSc
  have hrad : c.rad (-(1 / 2) / q.ε) < 1 := by
    have h := c.strictAnti_rad (show q.left < -(1 / 2) / q.ε from
      div_lt_div_of_pos_right (by linarith [q.one_le_K]) q.eps_pos)
    rwa [c.rad_left] at h
  exact timeLineOutwardExtArtificialEstimate_of_directional (lineDirection_fst_ne_zero hΩ)
    (irrational_lineDirection hirr) hS hSr hrR h₁ (h₂.trans hrad) hR hA htrue
    (hseed.directionalEstimate hP hP' hA hη hm₀ hC hsolve h₂ e)

end NLW
