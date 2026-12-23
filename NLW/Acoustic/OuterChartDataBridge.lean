module

public import NLW.Acoustic.OuterChartDataSplit
public import NLW.Acoustic.OuterChartBootSystem

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The outgoing background as a system of jets

Section 4.4, (4.19) and (4.20): outgoing profiles with bounded scaled derivatives and slowly varying
torus mean of the height, together with a smooth periodic solution of the difference system, give a
`ChartSystem.IsSystem`, the form in which the bootstrap uses the equations. The time frequencies are
`1 / J` and `√2 / J`. The torus primitives and the scaled means of `c₁⁰` and `T₁` are constructed
here.
-/

public section

namespace NLW

open Set
open scoped BigOperators Topology ContDiff

/-- The scaled derivatives of a periodic function on the chart. -/
@[expose] noncomputable def outerChartJet (ε : ℝ) (f : OuterChartPoint → ℝ) : ChartJet :=
  fun s ↦ outerChartField (outerChartWord (outerChartLetter ε) s.toList f)

theorem isChartJet_outerChartJet {ε : ℝ} (hε : ε ≠ 0) {f : OuterChartPoint → ℝ}
    (hf : ContDiff ℝ ∞ f) (hp : OuterChartPeriodic f) (a b : ℝ) (K : ℕ) :
    IsChartJet ε a b K (outerChartJet ε f) :=
  ⟨fun s _ ↦ (outerChart_multiset_jet hε hf hp s).1.continuousOn,
    fun s _ t _ x ↦ (outerChart_multiset_jet hε hf hp s).2.1 t x,
    fun s _ t _ j r x ↦ (outerChart_multiset_jet hε hf hp s).2.2 t j r x⟩

theorem outerChartJet_nil (ε : ℝ) (f : OuterChartPoint → ℝ) (t : ℝ) (x : BootPlane) :
    outerChartJet ε f 0 t x = f (t, outerChartSection x) := by
  simp only [outerChartJet, Multiset.toList_zero, outerChartWord_nil, outerChartField]

theorem outerChartJet_none (ε : ℝ) (f : OuterChartPoint → ℝ) (t : ℝ) (x : BootPlane) :
    outerChartJet ε f {none} t x = ε ^ 2 * outerChartTime f (t, outerChartSection x) := by
  simp only [outerChartJet, Multiset.toList_singleton, outerChartField]
  have h : outerChartLetter ε none = ε ^ 2 • ((1 : ℝ), (0 : InwardTraceParameters)) := by
    simp [outerChartLetter]
  change inwardTraceDirectional (outerChartLetter ε none) f _ = _
  rw [h]
  exact (fderiv ℝ f _).map_smul _ _

theorem outerChartJet_some (ε : ℝ) (f : OuterChartPoint → ℝ) (j : BootLetter) (t : ℝ)
    (x : BootPlane) :
    outerChartJet ε f {some j} t x = outerChartSpace j f (t, outerChartSection x) := by
  simp only [outerChartJet, Multiset.toList_singleton]
  rfl

/-- A word in `ε² ∂ₛ` and `∂` has a factor `ε` for each `ε² ∂ₛ`, compared with the word in `ε ∂_s`
and `∂`. -/
theorem outerChartWord_letter_eq (ε : ℝ) {f : OuterChartPoint → ℝ} (hf : ContDiff ℝ ∞ f)
    (w : List (Option BootLetter)) (z : OuterChartPoint) :
    outerChartWord (outerChartLetter ε) w f z =
      ε ^ chartRadial (w : Multiset ChartMixed) *
        outerChartWord (outerScaledLetter ε) w f z := by
  induction w generalizing z with
  | nil => simp [chartRadial]
  | cons c w ih =>
    have hs := contDiff_outerChartWord (δ := outerScaledLetter ε) hf w
    set k := chartRadial (w : Multiset ChartMixed)
    have hc : outerChartLetter ε c = (if c = none then ε else 1) • outerScaledLetter ε c := by
      rcases c with - | j <;> simp [outerChartLetter, outerScaledLetter, pow_two]
    have hd : inwardTraceDirectional (outerChartLetter ε c)
        (fun z ↦ ε ^ k * outerChartWord (outerScaledLetter ε) w f z) z =
        ε ^ k * ((if c = none then ε else 1) * inwardTraceDirectional (outerScaledLetter ε c)
          (outerChartWord (outerScaledLetter ε) w f) z) := by
      rw [outerChartDirectional_mul' contDiff_const hs, outerChartDirectional_const', hc]
      change 0 * _ + ε ^ k * (fderiv ℝ (outerChartWord (outerScaledLetter ε) w f) z) (_ • _) = _
      rw [map_smul, smul_eq_mul, zero_mul, zero_add]
      rfl
    have hr : chartRadial ((c :: w : List (Option BootLetter)) : Multiset ChartMixed) =
        k + if c = none then 1 else 0 := by
      rw [← Multiset.cons_coe]
      unfold chartRadial
      rw [Multiset.count_cons]
      simp only [eq_comm]
      rfl
    rw [outerChartWord_cons, outerChartWord_cons, funext fun z ↦ ih z, hd, hr]
    split_ifs
    · rw [pow_succ]
      ring
    · rw [add_zero, one_mul]

/-- A family with bounded scaled derivatives gives known coefficients on all
chart sets over the regions, with one constant. -/
theorem OuterBounded.isChartCoefficient {P : Type*} {K : ℕ} {ε : P → ℝ}
    {Ω : P → Set OuterChartPoint} {f : P → OuterChartPoint → ℝ} (hf : OuterBounded K ε Ω f)
    (hp : ∀ i, OuterChartPeriodic (f i)) (hε : ∀ i, 0 < ε i) :
    ∃ c, 0 ≤ c ∧ ∀ i {a b : ℝ} {V : ℝ → Set BootPlane},
      (∀ t ∈ Icc a b, ∀ x ∈ V t, (t, outerChartSection x) ∈ Ω i) → ∀ {c' : ℝ}, c ≤ c' →
      IsChartCoefficient c' (ε i) a b K V (outerChartJet (ε i) (f i)) := by
  obtain ⟨c, hc₀, hc⟩ := hf.nonneg_bound
  refine ⟨c, hc₀, fun i a b V hV c' hc' ↦
    ⟨isChartJet_outerChartJet (hε i).ne' (hf.1 i) (hp i) a b K, fun s hs t ht x hx ↦ ?_⟩⟩
  have hl : s.toList.length ≤ K := by rwa [Multiset.length_toList]
  change |outerChartWord (outerChartLetter (ε i)) s.toList (f i) (t, outerChartSection x)| ≤ _
  rw [outerChartWord_letter_eq _ (hf.1 i), Multiset.coe_toList, abs_mul, abs_of_pos (pow_pos (hε i) _), mul_comm]
  exact mul_le_mul_of_nonneg_right ((hc _ hl i _ (hV t ht x hx)).trans hc')
    (pow_pos (hε i) _).le

namespace OuterProfile

/-- The functions of (4.19) and (4.20) for the profiles `O` and the unknowns `w`, `p`, with their
scaled derivatives. The natural number `J` is the denominator of the time frequencies. -/
@[expose] noncomputable def jetSystem (O : OuterProfile) (F : OuterFrame) (ε : ℝ) (J : ℕ)
    (w : OuterChartPoint → ℝ) (p : Fin 2 → OuterChartPoint → ℝ) : ChartSystem where
  w := outerChartJet ε w
  q := outerChartJet ε fun z ↦ w z * ((O.speed F ε z)⁻¹ * (O.speed F ε z + w z)⁻¹)
  p := fun v ↦ outerChartJet ε (p v)
  a := outerChartJet ε (O.a₁ F ε)
  u := outerChartJet ε fun z ↦ outerDir F.D O.Q z + ε * O.r z
  d := outerChartJet ε (O.d₁ ε)
  c := outerChartJet ε (O.reaction F ε)
  g := outerChartJet ε fun z ↦ outerChartTime (O.speed F ε) z * (O.speed F ε z)⁻¹
  f := outerChartJet ε fun z ↦ -(O.d ε z * O.e z)
  T₀ := outerCoeff F.D
  T₁ := fun j ↦ outerChartJet ε (O.T₁ F ε j)
  kc := outerChartJet ε (outerPrimitive J ε (O.reaction F ε))
  mc := outerChartJet ε fun z ↦ ε⁻¹ * outerMean (O.reaction F ε) z
  kT := fun j ↦ outerChartJet ε (outerPrimitive J ε (O.T₁ F ε j))
  mT := fun j ↦ outerChartJet ε fun z ↦ ε⁻¹ * outerMean (O.T₁ F ε j) z

end OuterProfile

namespace OuterProfileBounds

variable {P : Type*} {ε : P → ℝ} {Ω : P → Set OuterChartPoint} {O : P → OuterProfile}
  {F : P → OuterFrame}

private theorem primitive_identity {J : ℕ} (hJ : 0 < J) {ε : ℝ} (hε : ε ≠ 0) {F : OuterFrame}
    (hF : F.time = (1 / (J : ℝ), √2 / (J : ℝ))) {f : OuterChartPoint → ℝ}
    (hf : ContDiff ℝ ∞ f) (hp : OuterChartPeriodic f) (t : ℝ) (x : BootPlane) :
    ∑ j, outerCoeff F.D j * outerChartJet ε (outerPrimitive J ε f) {some j} t x =
      outerChartJet ε f 0 t x -
        ε * outerChartJet ε (fun z ↦ ε⁻¹ * outerMean f z) 0 t x := by
  simp only [outerChartJet_some, outerChartJet_nil]
  rw [← outerDir_eq_sum, OuterFrame.D, hF, outerDir_outerPrimitive hJ hε hf hp,
    mul_inv_cancel_left₀ hε]

/-- Section 4.4, (4.19) with (4.20). For outgoing profiles with bounded scaled derivatives and
slowly varying torus mean of the height, every smooth periodic solution of the difference system
gives a system of jets with one constant `c` for the whole family. The function `w` is assumed only
to keep `R^out + w` away from zero; no size of `w` or `p` is assumed.
-/
theorem exists_isSystem {J : ℕ} (hJ : 0 < J) (K : ℕ)
    (h : OuterProfileBounds (K + 1 + 2 * (K + 1 + 9)) ε Ω O F)
    (hm : OuterProfileSlow (K + 1 + 2 * (K + 1 + 9)) ε Ω O)
    (hF : ∀ i, (F i).time = (1 / (J : ℝ), √2 / (J : ℝ))) :
    ∃ c, 0 ≤ c ∧ ∀ i {w : OuterChartPoint → ℝ} {p : Fin 2 → OuterChartPoint → ℝ},
      ContDiff ℝ ∞ w → OuterChartPeriodic w → (∀ v, ContDiff ℝ ∞ (p v)) →
      (∀ v, OuterChartPeriodic (p v)) → (∀ z, (O i).speed (F i) (ε i) z + w z ≠ 0) →
      ∀ {Ω' : Set OuterChartPoint} {a b : ℝ} {V : ℝ → Set BootPlane},
      ((O i).system (F i) (ε i) w p).Solves (ε i) (fun j v ↦ outerCoeff ((F i).Y (ε i) v) j) Ω' →
      (∀ t ∈ Icc a b, ∀ x ∈ V t, (t, outerChartSection x) ∈ Ω i) →
      (∀ t ∈ Ioo a b, ∀ x ∈ V t, (t, outerChartSection x) ∈ Ω') →
      ((O i).jetSystem (F i) (ε i) J w p).IsSystem (ε i) c a b K
        (fun j v ↦ outerCoeff ((F i).Y (ε i) v) j) V := by
  have hpos (i) := (h.small i).1
  have hm' : ∀ i, OuterChartPeriodic ((O i).speed (F i) (ε i)) := fun i ↦
    ((hm.Q i).directional (0, (F i).D)).map₂ (hm.r i) fun a b ↦ 1 + ε i * a + ε i ^ 2 * b
  have hd₁ (i) : OuterChartPeriodic ((O i).d₁ (ε i)) :=
    ((hm.Q i).directional (1, 0)).map₂ (outerChartPeriodic_const (0 : ℝ)) fun a _ ↦ -(ε i * a)
  have hYQ (i) (v) : OuterChartPeriodic (outerDir ((F i).Y (ε i) v) (O i).Q) :=
    (hm.Q i).directional _
  have hpT (i) (j) : OuterChartPeriodic ((O i).T₁ (F i) (ε i) j) := by
    have hs : OuterChartPeriodic fun z ↦ ∑ v, outerCoeff ((F i).Y (ε i) v) j *
        outerDir ((F i).Y (ε i) v) (O i).Q z := OuterChartPeriodic.sum _ fun v ↦
      (hYQ i v).map₂ (outerChartPeriodic_const (0 : ℝ))
        fun b _ ↦ outerCoeff ((F i).Y (ε i) v) j * b
    exact (hd₁ i).map₂ hs fun x y ↦ outerCoeff (F i).D j * x - 1 / 2 * ((1 + ε i * x) * y)
  have hpc (i) : OuterChartPeriodic ((O i).reaction (F i) (ε i)) := by
    have hsum : OuterChartPeriodic fun z ↦ ∑ v, outerDir ((F i).Y (ε i) v)
        (outerDir ((F i).Y (ε i) v) (O i).Q) z := OuterChartPeriodic.sum _ fun v ↦
      (hYQ i v).directional (0, (F i).Y (ε i) v)
    have h₁ := ((hm.Q i).directional (1, 0)).map₂ hsum
      fun a b ↦ 1 / 4 * ((1 + ε i * -(ε i * a)) * b)
    have h₂ := ((hm' i).directional (1, 0)).map₂ (hm' i) fun a b ↦ a * (b⁻¹ * b⁻¹)
    exact h₁.map₂ h₂ fun a b ↦ -a - b
  have hmean {f : P → OuterChartPoint → ℝ} (i) :
      OuterChartPeriodic fun z ↦ (ε i)⁻¹ * outerMean (f i) z :=
    ⟨fun _ _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩
  have hDQ (i) : OuterChartPeriodic (outerDir (F i).D (O i).Q) := (hm.Q i).directional _
  have hpa (i) : OuterChartPeriodic ((O i).a₁ (F i) (ε i)) := by
    have hsum : OuterChartPeriodic fun z ↦ ∑ v, outerDir ((F i).Y (ε i) v) (O i).Q z *
        outerDir ((F i).Y (ε i) v) (O i).Q z :=
      OuterChartPeriodic.sum _ fun v ↦ (hYQ i v).map₂ (hYQ i v) (· * ·)
    have h₁ := (hDQ i).map₂ ((hm.r i).map₂ (hm' i) fun a b ↦ (a, b)) fun a b ↦
      (a * a + ε i * a * b.1 - b.1) * b.2⁻¹
    exact (h₁.map₂ (hm.Q i) (· - ·)).map₂ hsum fun a b ↦ a - 1 / 4 * b
  obtain ⟨c₁, h₁, b₁⟩ := (h.bounded_a₁.mono (show K ≤ _ by omega)).isChartCoefficient hpa hpos
  obtain ⟨c₂, h₂, b₂⟩ := ((h.slope_time.mono (show K ≤ _ by omega)).add
    ((h.r.mono (show K ≤ _ by omega)).const_mul h.abs_small)).isChartCoefficient
      (fun i ↦ (hDQ i).map₂ (hm.r i) fun a b ↦ a + ε i * b) hpos
  obtain ⟨c₃, h₃, b₃⟩ := (h.bounded_d₁.mono (show K ≤ _ by omega)).isChartCoefficient hd₁ hpos
  obtain ⟨c₄, h₄, b₄⟩ := (h.bounded_reaction.mono (show K ≤ _ by omega)).isChartCoefficient
    hpc hpos
  obtain ⟨c₅, h₅, b₅⟩ := ((h.bounded_speed_time.mono (show K ≤ _ by omega)).mul
    (h.bounded_speed_inv.mono (show K ≤ _ by omega))).isChartCoefficient
      (fun i ↦ ((hm' i).directional (1, 0)).map₂ (hm' i) fun a b ↦ a * b⁻¹) hpos
  obtain ⟨c₆, h₆, b₆⟩ := (((h.bounded_d.mono (show K ≤ _ by omega)).mul
    (h.e.mono (show K ≤ _ by omega))).neg).isChartCoefficient
      (fun i ↦ (hd₁ i).map₂ (hm.e i) fun a b ↦ -((1 + ε i * a) * b)) hpos
  choose c₇ h₇ b₇ using fun j ↦
    ((h.bounded_T₁ j).mono (show K ≤ _ by omega)).isChartCoefficient (fun i ↦ hpT i j) hpos
  obtain ⟨c₈, h₈, b₈⟩ := ((h.bounded_reaction.mono
    (show K + 2 * (K + 9) ≤ _ by omega)).primitive hpc (fun i ↦ (hpos i).ne') hm.tube J
      ).isChartCoefficient (fun i ↦ outerPrimitive_periodic) hpos
  obtain ⟨c₉, h₉, b₉⟩ := (h.bounded_mean_reaction hm.Q hm.r hm.tube).isChartCoefficient
    hmean hpos
  choose c₁₀ h₁₀ b₁₀ using fun j ↦ (((h.bounded_T₁ j).mono
    (show K + 2 * (K + 9) ≤ _ by omega)).primitive (fun i ↦ hpT i j) (fun i ↦ (hpos i).ne')
      hm.tube J).isChartCoefficient (fun i ↦ outerPrimitive_periodic) hpos
  choose c₁₁ h₁₁ b₁₁ using fun j ↦ (h.bounded_mean_T₁ hm j).isChartCoefficient hmean hpos
  have s₇ : 0 ≤ ∑ j, c₇ j := Finset.sum_nonneg fun j _ ↦ h₇ j
  have s₁₀ : 0 ≤ ∑ j, c₁₀ j := Finset.sum_nonneg fun j _ ↦ h₁₀ j
  have s₁₁ : 0 ≤ ∑ j, c₁₁ j := Finset.sum_nonneg fun j _ ↦ h₁₁ j
  have l₇ (j) := Finset.single_le_sum (fun j _ ↦ h₇ j) (Finset.mem_univ j)
  have l₁₀ (j) := Finset.single_le_sum (fun j _ ↦ h₁₀ j) (Finset.mem_univ j)
  have l₁₁ (j) := Finset.single_le_sum (fun j _ ↦ h₁₁ j) (Finset.mem_univ j)
  refine ⟨c₁ + c₂ + c₃ + c₄ + c₅ + c₆ + (∑ j, c₇ j) + c₈ + c₉ + (∑ j, c₁₀ j) + ∑ j, c₁₁ j,
    by positivity, fun i w p hw hpw hp hpp hne Ω' a b V hsol hV hV' ↦ ?_⟩
  have hε := hpos i
  have hO := h.smooth i
  have hU := hO.speed (F := F i) (ε := ε i)
  have hU₀ := h.ne_zero i
  have hd := hO.d₁ (ε := ε i)
  have hd' : ContDiff ℝ ∞ ((O i).d (ε i)) := contDiff_const.add (contDiff_const.mul hd)
  constructor
  · exact isChartJet_outerChartJet hε.ne' hw hpw a b K
  · exact isChartJet_outerChartJet hε.ne'
      (hw.mul ((hU.inv hU₀).mul ((hU.add hw).inv hne)))
      (hpw.map₂ (hm' i) fun a b ↦ a * (b⁻¹ * (b + a)⁻¹)) a b K
  · exact fun v ↦ isChartJet_outerChartJet hε.ne' (hp v) (hpp v) a b K
  · exact b₁ i hV (by linarith only [h₂, h₃, h₄, h₅, h₆, s₇, h₈, h₉, s₁₀, s₁₁])
  · exact b₂ i hV (by linarith only [h₁, h₃, h₄, h₅, h₆, s₇, h₈, h₉, s₁₀, s₁₁])
  · exact b₃ i hV (by linarith only [h₁, h₂, h₄, h₅, h₆, s₇, h₈, h₉, s₁₀, s₁₁])
  · exact b₄ i hV (by linarith only [h₁, h₂, h₃, h₅, h₆, s₇, h₈, h₉, s₁₀, s₁₁])
  · exact b₅ i hV (by linarith only [h₁, h₂, h₃, h₄, h₆, s₇, h₈, h₉, s₁₀, s₁₁])
  · exact b₆ i hV (by linarith only [h₁, h₂, h₃, h₄, h₅, s₇, h₈, h₉, s₁₀, s₁₁])
  · exact fun j ↦ b₇ j i hV
      (by linarith only [h₁, h₂, h₃, h₄, h₅, h₆, l₇ j, h₈, h₉, s₁₀, s₁₁])
  · exact b₈ i hV (by linarith only [h₁, h₂, h₃, h₄, h₅, h₆, s₇, h₉, s₁₀, s₁₁])
  · exact b₉ i hV (by linarith only [h₁, h₂, h₃, h₄, h₅, h₆, s₇, h₈, s₁₀, s₁₁])
  · exact fun j ↦ b₁₀ j i hV
      (by linarith only [h₁, h₂, h₃, h₄, h₅, h₆, s₇, h₈, h₉, l₁₀ j, s₁₁])
  · exact fun j ↦ b₁₁ j i hV
      (by linarith only [h₁, h₂, h₃, h₄, h₅, h₆, s₇, h₈, h₉, s₁₀, l₁₁ j])
  · intro t ht x hx
    have hv := hsol.velocity _ (hV' t ht x hx)
    simp only [OuterProfile.jetSystem, outerChartJet_nil, outerChartJet_none, outerChartJet_some,
      OuterProfile.d]
    rw [inv_mul_cancel_left₀ (pow_ne_zero 2 hε.ne')]
    simp only [OuterProfile.system, OuterProfile.d] at hv
    linear_combination hv
  · intro t ht x hx v
    have hv := hsol.gradient _ (hV' t ht x hx) v
    simp only [OuterProfile.jetSystem, outerChartJet_nil, outerChartJet_none, outerChartJet_some]
    rw [inv_mul_cancel_left₀ (pow_ne_zero 2 hε.ne')]
    have hs (j : BootLetter) (z : OuterChartPoint) :
        outerChartSpace j (fun q ↦ (O i).d (ε i) q * w q) z =
          (1 + ε i * (O i).d₁ (ε i) z) * outerChartSpace j w z +
            ε i * outerChartSpace j ((O i).d₁ (ε i)) z * w z := by
      have e₁ : (O i).d (ε i) = fun z ↦ 1 + ε i * (O i).d₁ (ε i) z := rfl
      unfold outerChartSpace
      rw [outerChartDirectional_mul' hd' hw, e₁,
        outerChartDirectional_add' contDiff_const (contDiff_const.mul hd),
        outerChartDirectional_const', outerChartDirectional_mul' contDiff_const hd,
        outerChartDirectional_const']
      ring
    simp only [OuterProfile.system, hs] at hv
    exact hv
  · intro t ht x hx
    simp only [OuterProfile.jetSystem, outerChartJet_nil]
    set z := (t, outerChartSection x)
    have e : 1 + ε i * (outerDir (F i).D (O i).Q z + ε i * (O i).r z) =
        (O i).speed (F i) (ε i) z := by
      unfold OuterProfile.speed
      ring
    rw [e, mul_assoc, ← mul_inv, inv_mul_cancel₀ (mul_ne_zero (hU₀ z) (hne z)), mul_one]
  · exact fun t _ x _ ↦ primitive_identity hJ hε.ne' (hF i) (h.bounded_reaction.1 i) (hpc i) t x
  · exact fun t _ x _ j ↦
      primitive_identity hJ hε.ne' (hF i) ((h.bounded_T₁ j).1 i) (hpT i j) t x

end OuterProfileBounds

end NLW
