module

public import NLW.Acoustic.OuterChartDataSymbol
public import NLW.Acoustic.OuterChartDataChart

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The coefficients of the outgoing chart system

Section 4.4, (4.20): the coefficients of the difference system of outgoing profiles with bounded
data and slowly varying torus mean of the height have, for small `ε`, the decomposition
`BootCoefficient.Represents` used by the energy estimates of (4.31). The bootstrap bounds on `w₁`
remain a hypothesis.
-/

public section

namespace NLW

open Set
open scoped BigOperators Topology ContDiff

namespace OuterProfile

/-- The coefficient functions of (4.20) for the profiles `O` and the velocity difference `w`, on the
real chart. -/
@[expose] noncomputable def coefficient (O : OuterProfile) (F : OuterFrame) (ε : ℝ) (J : ℕ)
    (w : OuterChartPoint → ℝ) (l : ℕ) :
    BootCoefficient BootPlane BootLetter (Fin l → BootLetter) where
  a₁ := outerChartField (O.a₁ F ε)
  a₁s := outerChartField (outerChartTime (O.a₁ F ε))
  U := outerChartField (O.speed F ε)
  Us := outerChartField (outerChartTime (O.speed F ε))
  w := outerChartField w
  ws := outerChartField (outerChartTime w)
  K := outerChartField fun z I K ↦ O.correction F ε J I K z
  DK := outerChartField fun z j I K ↦ outerChartSpace j (O.correction F ε J I K) z
  T₀ := outerCoeff F.D
  T₁ := outerChartField fun z j ↦ O.T₁ F ε j z
  mean := outerChartField fun z I K ↦ outerMean (O.symbol F ε I K) z

end OuterProfile

namespace OuterProfileBounds

variable {P : Type*} {n l J : ℕ} {ε : P → ℝ} {Ω : P → Set OuterChartPoint} {O : P → OuterProfile}
  {F : P → OuterFrame}

/-- One constant bounds a finite collection of bounded families. -/
private theorem common_bound {κ : Type*} [Finite κ] {f : κ → P → OuterChartPoint → ℝ}
    (hf : ∀ k, ∃ C, ∀ i, ∀ z ∈ Ω i, |f k i z| ≤ C) :
    ∃ C, 0 ≤ C ∧ ∀ k i, ∀ z ∈ Ω i, |f k i z| ≤ C := by
  have := Fintype.ofFinite κ
  choose C hC using hf
  refine ⟨∑ k, |C k|, Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, fun k i z hz ↦ ?_⟩
  exact ((hC k i z hz).trans (le_abs_self _)).trans
    (Finset.single_le_sum (f := fun k ↦ |C k|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ k))

theorem periodic_T₁ (hm : OuterProfileMeans Ω O) (i : P) (j : BootLetter) :
    OuterChartPeriodic ((O i).T₁ (F i) (ε i) j) := by
  have hd : OuterChartPeriodic ((O i).d₁ (ε i)) :=
    ((hm.Q i).directional (1, 0)).map₂ (outerChartPeriodic_const (0 : ℝ))
      fun a _ ↦ -(ε i * a)
  have hs : OuterChartPeriodic fun z ↦ ∑ v, outerCoeff ((F i).Y (ε i) v) j *
      outerDir ((F i).Y (ε i) v) (O i).Q z := OuterChartPeriodic.sum _ fun v ↦
    ((hm.Q i).directional (0, (F i).Y (ε i) v)).map₂ (outerChartPeriodic_const (0 : ℝ))
      fun b _ ↦ outerCoeff ((F i).Y (ε i) v) j * b
  exact hd.map₂ hs fun x y ↦ outerCoeff (F i).D j * x - 1 / 2 * ((1 + ε i * x) * y)

theorem periodic_speed (hm : OuterProfileMeans Ω O) (i : P) :
    OuterChartPeriodic ((O i).speed (F i) (ε i)) :=
  ((hm.Q i).directional (0, (F i).D)).map₂ (hm.r i) fun a b ↦ 1 + ε i * a + ε i ^ 2 * b

theorem periodic_reaction (hm : OuterProfileMeans Ω O) (i : P) :
    OuterChartPeriodic ((O i).reaction (F i) (ε i)) := by
  have hsum : OuterChartPeriodic fun z ↦ ∑ v, outerDir ((F i).Y (ε i) v)
      (outerDir ((F i).Y (ε i) v) (O i).Q) z := OuterChartPeriodic.sum _ fun v ↦
    ((hm.Q i).directional (0, (F i).Y (ε i) v)).directional (0, (F i).Y (ε i) v)
  have hU := periodic_speed (F := F) (ε := ε) hm i
  have h₁ := ((hm.Q i).directional (1, 0)).map₂ hsum
    fun a b ↦ 1 / 4 * ((1 + ε i * -(ε i * a)) * b)
  have h₂ := (hU.directional (1, 0)).map₂ hU fun a b ↦ a * (b⁻¹ * b⁻¹)
  exact h₁.map₂ h₂ fun a b ↦ -a - b

theorem periodic_symbol (hm : OuterProfileMeans Ω O) (i : P)
    (I K : Fin l → BootLetter) : OuterChartPeriodic ((O i).symbol (F i) (ε i) I K) := by
  have hite (p : Prop) [Decidable p] {f : OuterChartPoint → ℝ} (hf : OuterChartPeriodic f) :
      OuterChartPeriodic fun z ↦ if p then f z else 0 := by
    by_cases hp : p
    · simpa only [hp, ite_true] using hf
    · simp only [hp, ite_false]
      exact outerChartPeriodic_const 0
  have hR (I K : Fin l → BootLetter) :
      OuterChartPeriodic ((O i).reactionMatrix (F i) (ε i) I K) := by
    have hs : OuterChartPeriodic fun z ↦ ∑ k, ∑ j, if K = Function.update I k j then
        outerChartSpace (I k) ((O i).T₁ (F i) (ε i) j) z else 0 :=
      OuterChartPeriodic.sum _ fun k ↦ OuterChartPeriodic.sum _ fun j ↦
        hite _ ((periodic_T₁ hm i j).directional (0, outerChartDirection (I k)))
    exact (periodic_reaction hm i).map₂ hs fun a b ↦ a * bootUnit I K + b
  have hd : OuterChartPeriodic ((O i).divergence (F i) (ε i)) :=
    OuterChartPeriodic.sum _ fun j ↦
      (periodic_T₁ hm i j).directional (0, outerChartDirection j)
  exact ((hR I K).map₂ (hR K I) (· + ·)).map₂ hd fun a b ↦ a - b * bootUnit I K

/-- The correction `K_l` is smooth with bounded derivatives in `∂`, `ε ∂_s`; `n + 2(n+9)` orders of
the profiles are used. Its symmetry and periodicity come from `symbol_symm` and
`outerPrimitive_periodic`. -/
theorem bounded_correction (h : OuterProfileBounds (n + 2 * (n + 9)) ε Ω O F)
    (hm : OuterProfileMeans Ω O) (I K : Fin l → BootLetter) :
    OuterBounded n ε Ω fun i ↦ (O i).correction (F i) (ε i) J I K :=
  (h.bounded_symbol I K).primitive (fun i ↦ periodic_symbol hm i I K)
    (fun i ↦ (h.small i).1.ne') hm.tube J

/-- `∂_Ω K_l = M_l - ⟨M_l⟩`. -/
theorem dir_correction (h : OuterProfileBounds n ε Ω O F) (hm : OuterProfileMeans Ω O)
    (hJ : 0 < J) (i : P) (hF : (F i).time = (1 / (J : ℝ), √2 / (J : ℝ)))
    (I K : Fin l → BootLetter) (z : OuterChartPoint) :
    ∑ j, outerCoeff (F i).D j * outerChartSpace j ((O i).correction (F i) (ε i) J I K) z =
      (O i).symbol (F i) (ε i) I K z - outerMean ((O i).symbol (F i) (ε i) I K) z := by
  rw [← outerDir_eq_sum, OuterFrame.D, hF]
  exact outerDir_outerPrimitive hJ (h.small i).1.ne' ((h.bounded_symbol I K).1 i)
    (periodic_symbol hm i I K) z

/-- Section 4.4, (4.20) and the coefficient bounds before (4.31). For outgoing profiles with bounded
data and slowly varying torus mean of the height, the coefficients of the difference system have the
decomposition and the bounds required by the energy estimates, with one constant `c` for all members
of the family with `ε` small. The velocity difference `w` is arbitrary; its bootstrap bounds are a
hypothesis. The slow transport is bounded by the slope of the height. -/
theorem exists_represents (h : OuterProfileBounds 21 ε Ω O F) (hm : OuterProfileMeans Ω O)
    (hJ : 0 < J) (hF : ∀ i, (F i).time = (1 / (J : ℝ), √2 / (J : ℝ))) (l : ℕ) :
    ∃ c, 0 ≤ c ∧ ∃ ε₁ > 0, ∀ i, ε i ≤ ε₁ →
      ∀ {w : OuterChartPoint → ℝ} {p : Fin 2 → OuterChartPoint → ℝ}, ContDiff ℝ ∞ w →
      ∀ {N m : ℕ} {B R₀ s : ℝ} {η : BootLetter → Fin 2 → ℝ} {V : ℝ → Set BootPlane},
      (∀ t ∈ Icc (ε i ^ 2 * R₀) s, ∀ x ∈ V t, (t, outerChartSection x) ∈ Ω i) →
      (∀ t ∈ Ioo (ε i ^ 2 * R₀) s, ∀ x ∈ V t,
        |outerChartField w t x| ≤
          B * (R₀ ^ (1 / 8 : ℝ) * ε i ^ 2 * (1 + Real.log (t / (ε i ^ 2 * R₀))) ^ N) ∧
        |outerChartField (outerChartTime w) t x| ≤
          B * (R₀ ^ (1 / 8 : ℝ) * ε i * (1 + Real.log (t / (ε i ^ 2 * R₀))) ^ N / √t)) →
      ((O i).coefficient (F i) (ε i) J w l).Represents
          (((O i).system (F i) (ε i) w p).chart (ε i) η ((O i).correction (F i) (ε i) J) m)
          N B c (ε i) R₀ s V ∧
        ∀ {κ : ℝ}, (∀ v, ∀ z ∈ Ω i, |outerDir ((F i).Y (ε i) v) (O i).Q z| ≤ κ / 2) →
          ∀ t ∈ Ioo (ε i ^ 2 * R₀) s, ∀ x ∈ V t, ∀ a,
            |(((O i).system (F i) (ε i) w p).chart (l := l) (ε i) η
              ((O i).correction (F i) (ε i) J) m).T t x (Sum.inr a)| ≤ κ / 2 * ε i := by
  have bd {n : ℕ} {f : P → OuterChartPoint → ℝ} (hf : OuterBounded n ε Ω f) :
      ∃ C, 0 ≤ C ∧ ∀ i, ∀ z ∈ Ω i, |f i z| ≤ C := hf.bound
  have fam {n : ℕ} {f : P → OuterChartPoint → ℝ} (hf : OuterBounded n ε Ω f) :
      ∃ C, ∀ i, ∀ z ∈ Ω i, |f i z| ≤ C := (hf.bound).imp fun _ h ↦ h.2
  have hK (I K : Fin l → BootLetter) := h.bounded_correction (n := 1) (J := J) hm I K
  obtain ⟨c₁, hc₁, b₁⟩ := bd h.bounded_a₁
  obtain ⟨c₂, hc₂, b₂⟩ := bd h.bounded_a₁.time
  obtain ⟨c₃, hc₃, b₃⟩ := bd h.bounded_speed_time
  obtain ⟨c₄, hc₄, b₄⟩ := common_bound (Ω := Ω)
    (f := fun (q : (Fin l → BootLetter) × (Fin l → BootLetter)) i ↦
      (O i).correction (F i) (ε i) J q.1 q.2) fun q ↦ fam (hK q.1 q.2)
  obtain ⟨c₅, hc₅, b₅⟩ := common_bound (Ω := Ω)
    (f := fun (q : BootLetter × (Fin l → BootLetter) × (Fin l → BootLetter)) i ↦
      outerChartSpace q.1 ((O i).correction (F i) (ε i) J q.2.1 q.2.2))
    fun q ↦ fam ((hK q.2.1 q.2.2).space q.1)
  obtain ⟨c₆, hc₆, b₆⟩ := common_bound (Ω := Ω)
    (f := fun (q : (Fin l → BootLetter) × (Fin l → BootLetter)) i z ↦
      ε i * outerChartTime ((O i).correction (F i) (ε i) J q.1 q.2) z)
    fun q ↦ fam (hK q.1 q.2).time
  obtain ⟨c₇, hc₇, b₇⟩ := common_bound (Ω := Ω)
    (f := fun (j : BootLetter) i ↦ (O i).T₁ (F i) (ε i) j) fun j ↦ fam (h.bounded_T₁ j)
  obtain ⟨c₈, hc₈, b₈⟩ := common_bound (Ω := Ω)
    (f := fun (j : BootLetter) i ↦ outerChartSpace j ((O i).T₁ (F i) (ε i) j))
    fun j ↦ fam ((h.bounded_T₁ j).space j)
  obtain ⟨c₉, hc₉, b₉⟩ := bd h.bounded_d₁
  obtain ⟨c₁₀, hc₁₀, b₁₀⟩ := common_bound (Ω := Ω)
    (f := fun (j : BootLetter) i ↦ outerChartSpace j ((O i).d₁ (ε i)))
    fun j ↦ fam (h.bounded_d₁.space j)
  obtain ⟨c₁₁, hc₁₁, b₁₁⟩ := common_bound (Ω := Ω)
    (f := fun (q : (Fin l → BootLetter) × (Fin l → BootLetter)) i ↦
      (O i).reactionMatrix (F i) (ε i) q.1 q.2) fun q ↦ fam (h.bounded_reactionMatrix q.1 q.2)
  have hmean (q : (Fin l → BootLetter) × (Fin l → BootLetter)) :
      ∃ C, ∀ i, ∀ z ∈ Ω i, |(ε i)⁻¹ * outerMean ((O i).symbol (F i) (ε i) q.1 q.2) z| ≤ C := by
    obtain ⟨-, C, -, hC⟩ := h.mean_symbol hm q.1 q.2
    refine ⟨C, fun i z hz ↦ ?_⟩
    have hε := (h.small i).1
    rw [abs_mul, abs_of_pos (inv_pos.mpr hε), inv_mul_le_iff₀ hε, mul_comm]
    exact hC i z hz
  obtain ⟨c₁₂, hc₁₂, b₁₂⟩ := common_bound (Ω := Ω)
    (f := fun (q : (Fin l → BootLetter) × (Fin l → BootLetter)) i z ↦
      (ε i)⁻¹ * outerMean ((O i).symbol (F i) (ε i) q.1 q.2) z) hmean
  have hinj : 0 ≤ c₁ + c₂ + c₃ + c₄ + c₅ + c₆ + c₇ + c₈ + c₉ + c₁₀ + c₁₁ + c₁₂ := by positivity
  refine ⟨_, hinj, 1 / (c₉ + 1), by positivity, ?_⟩
  set c := c₁ + c₂ + c₃ + c₄ + c₅ + c₆ + c₇ + c₈ + c₉ + c₁₀ + c₁₁ + c₁₂ with hc
  obtain ⟨le₁, le₂, le₃, le₄, le₅, le₆, le₇, le₈, le₁₀, le₁₁, le₁₂⟩ : c₁ ≤ c ∧ c₂ ≤ c ∧ c₃ ≤ c ∧
      c₄ ≤ c ∧ c₅ ≤ c ∧ c₆ ≤ c ∧ c₇ ≤ c ∧ c₈ ≤ c ∧ c₁₀ ≤ c ∧ c₁₁ ≤ c ∧ c₁₂ ≤ c := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      linarith only [hc, hc₁, hc₂, hc₃, hc₄, hc₅, hc₆, hc₇, hc₈, hc₉, hc₁₀, hc₁₁, hc₁₂]
  intro i hi w p hw N m B R₀ s η V hV hboot
  have hε := (h.small i).1
  have hO := h.smooth i
  have mem {t : ℝ} (ht : t ∈ Ioo (ε i ^ 2 * R₀) s) {x : BootPlane} (hx : x ∈ V t) :=
    hV t (Ioo_subset_Icc_self ht) x hx
  have hd (z : OuterChartPoint) (hz : z ∈ Ω i) : |(O i).d (ε i) z| ≤ 2 := by
    have h₁ : ε i * c₉ ≤ 1 := by
      have := (le_div_iff₀ (by positivity : 0 < c₉ + 1)).mp hi
      linarith only [this, hε]
    have h₂ : |ε i * (O i).d₁ (ε i) z| ≤ 1 := by
      rw [abs_mul, abs_of_pos hε]
      exact (mul_le_mul_of_nonneg_left (b₉ i z hz) hε.le).trans h₁
    exact (abs_add_le _ _).trans (by rw [abs_one]; linarith only [h₂])
  have hdd (j : BootLetter) (z : OuterChartPoint) :
      outerChartSpace j ((O i).d (ε i)) z / ε i = outerChartSpace j ((O i).d₁ (ε i)) z := by
    have e : outerChartSpace j ((O i).d (ε i)) z =
        ε i * outerChartSpace j ((O i).d₁ (ε i)) z := by
      have e₁ : (O i).d (ε i) = fun z ↦ 1 + ε i * (O i).d₁ (ε i) z := rfl
      unfold outerChartSpace
      rw [e₁, outerChartDirectional_add' contDiff_const (contDiff_const.mul hO.d₁),
        outerChartDirectional_const', outerChartDirectional_mul' contDiff_const hO.d₁,
        outerChartDirectional_const']
      simp only [zero_mul, zero_add]
    rw [e, mul_div_cancel_left₀ _ hε.ne']
  refine ⟨?_, ?_⟩
  · constructor
    · intro t _ x _
      change t + ε i ^ 2 * _ - _ * (_⁻¹ * _⁻¹) = t + ε i ^ 2 * _ - _ / (_ * _)
      rw [div_eq_mul_inv, mul_inv]
      rfl
    · exact fun t _ x _ ↦ hasDerivAt_outerChartField_time (h.bounded_a₁.1 i) t x
    · exact fun t _ x _ ↦ hasDerivAt_outerChartField_time hO.speed t x
    · exact fun t _ x _ ↦ hasDerivAt_outerChartField_time hw t x
    · exact fun t ht x hx ↦ ⟨(b₁ i _ (mem ht hx)).trans le₁,
        (b₂ i _ (mem ht hx)).trans le₂⟩
    · exact fun t ht x hx ↦ ⟨(h.speed i _ (mem ht hx)).1, (h.speed i _ (mem ht hx)).2,
        (b₃ i _ (mem ht hx)).trans le₃⟩
    · exact hboot
    · exact fun _ _ _ _ ↦ rfl
    · exact fun _ _ _ _ ↦ rfl
    · exact fun t ht x hx I K ↦ (b₄ (I, K) i _ (hV t ht x hx)).trans le₄
    · exact fun t ht x hx j I K ↦ (b₅ (j, I, K) i _ (mem ht hx)).trans le₅
    · exact fun t ht x hx I K ↦ (b₆ (I, K) i _ (mem ht hx)).trans le₆
    · exact fun _ _ _ _ ↦ rfl
    · exact fun t ht x hx j ↦ ⟨(b₇ j i _ (mem ht hx)).trans le₇,
        (b₈ j i _ (mem ht hx)).trans le₈⟩
    · refine fun t ht x hx ↦ ⟨hd _ (mem ht hx), fun j ↦ ?_⟩
      change |outerChartSpace j ((O i).d (ε i)) (t, outerChartSection x) / ε i| ≤ c
      rw [hdd]
      exact (b₁₀ j i _ (mem ht hx)).trans le₁₀
    · exact fun t ht x hx I K ↦ (b₁₁ (I, K) i _ (mem ht hx)).trans le₁₁
    · exact fun t _ x _ I K ↦ h.dir_correction hm hJ i (hF i) I K (t, outerChartSection x)
    · intro t ht x hx I K
      have hb := b₁₂ (I, K) i _ (mem ht hx)
      rw [abs_mul, abs_of_pos (inv_pos.mpr hε), inv_mul_le_iff₀ hε, mul_comm] at hb
      exact hb.trans (mul_le_mul_of_nonneg_right le₁₂ hε.le)
  · intro κ hκ t ht x hx a
    have hz := mem ht hx
    change |outerCoeff (F i).D (Sum.inr a) / ε i + (O i).T₁ (F i) (ε i) (Sum.inr a)
      (t, outerChartSection x)| ≤ _
    rw [outerCoeff_D_slow, zero_div, zero_add, OuterProfile.T₁_slow, abs_neg, abs_mul,
      abs_of_pos (half_pos hε), abs_mul]
    have hp := mul_le_mul (hd _ hz) (hκ a _ hz) (abs_nonneg _) zero_le_two
    have := mul_le_mul_of_nonneg_left hp (half_pos hε).le
    linarith only [this]

end OuterProfileBounds

end NLW
