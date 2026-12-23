module

public import NLW.Angular.RoundSlowMixedRegularity
public import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Weighted mixed quotient induction

Time and rotation derivatives enter the same ordered product rule. We attach a
power of the time scale to each letter and keep those powers outside the
derivations. This gives the normalized mass quotient estimate at every finite
order without estimates for any of the quotient's higher derivatives.
-/

public section

namespace NLW

section OrderedDerivations

variable {ι A : Type*} [CommRing A] [Algebra ℝ A]

/-- Composition of an ordered word of derivations, with the head acting last. -/
@[expose] def slowDerivationWord (D : ι → Derivation ℝ A A) : List ι → A → A
  | [], f => f
  | i :: w, f => D i (slowDerivationWord D w f)

/-- Ordered splits assigning at least one letter to the first factor. The
list retains repeated splits when the derivation letters coincide. -/
@[expose] def slowWordProductRemainder : List ι → List (List ι × List ι)
  | [] => []
  | i :: w =>
    (slowWordProductRemainder w).map (fun (u, v) => (u, i :: v)) ++
    (([], w) :: slowWordProductRemainder w).map (fun (u, v) => (i :: u, v))

private theorem slowWordProductRemainder_length (w : List ι) :
    (slowWordProductRemainder w).length + 1 = 2 ^ w.length := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    simp only [slowWordProductRemainder, List.length_append, List.length_map,
      List.length_cons, pow_succ, ← ih]
    omega

private theorem slowWordProductRemainder_length_eq {w u v : List ι}
    (h : (u, v) ∈ slowWordProductRemainder w) :
    0 < u.length ∧ u.length + v.length = w.length := by
  induction w generalizing u v with
  | nil => simp [slowWordProductRemainder] at h
  | cons i w ih =>
    simp only [slowWordProductRemainder, List.mem_append, List.mem_map, List.mem_cons] at h
    rcases h with ⟨⟨a, b⟩, hm, he⟩ | ⟨⟨a, b⟩, hm, he⟩
    · cases he
      obtain ⟨ha, hs⟩ := ih hm
      exact ⟨ha, by simp only [List.length_cons]; omega⟩
    · cases he
      rcases hm with he | hm
      · cases he
        simp [Nat.add_comm]
      · obtain ⟨_, hs⟩ := ih hm
        simp only [List.length_cons]
        omega

/-- The weight counts the total time-scaling power of the letters in the word. -/
@[expose] def slowDerivationWeight (weight : ι → ℕ) (w : List ι) : ℕ :=
  (w.map weight).sum

private theorem slowWordProductRemainder_weight (weight : ι → ℕ)
    {w u v : List ι} (h : (u, v) ∈ slowWordProductRemainder w) :
    slowDerivationWeight weight u + slowDerivationWeight weight v =
      slowDerivationWeight weight w := by
  induction w generalizing u v with
  | nil => simp [slowWordProductRemainder] at h
  | cons i w ih =>
    simp only [slowWordProductRemainder, List.mem_append, List.mem_map, List.mem_cons] at h
    rcases h with ⟨⟨a, b⟩, hm, he⟩ | ⟨⟨a, b⟩, hm, he⟩
    · cases he
      have hs := ih hm
      simp only [slowDerivationWeight, List.map_cons, List.sum_cons] at hs ⊢
      omega
    · cases he
      rcases hm with he | hm
      · cases he
        simp [slowDerivationWeight]
      · have hs := ih hm
        simp only [slowDerivationWeight, List.map_cons, List.sum_cons] at hs ⊢
        omega

private theorem slowDerivationWord_mul (D : ι → Derivation ℝ A A)
    (w : List ι) (f g : A) :
    slowDerivationWord D w (f * g) = f * slowDerivationWord D w g +
      ((slowWordProductRemainder w).map
        (fun (u, v) => slowDerivationWord D u f * slowDerivationWord D v g)).sum := by
  induction w with
  | nil => simp [slowDerivationWord, slowWordProductRemainder]
  | cons i w ih =>
    simp only [slowDerivationWord, ih, map_add, slowWordProductRemainder, List.map_append,
      List.map_map, List.sum_append, List.map_cons, List.sum_cons,
      Derivation.leibniz, smul_eq_mul]
    have hs (L : List (List ι × List ι)) :
        D i (L.map (fun (u, v) => slowDerivationWord D u f * slowDerivationWord D v g)).sum =
        (L.map (fun (u, v) => slowDerivationWord D u f * D i (slowDerivationWord D v g))).sum +
        (L.map (fun (u, v) => D i (slowDerivationWord D u f) * slowDerivationWord D v g)).sum := by
      induction L with
      | nil => simp
      | cons uv L ih =>
        obtain ⟨u, v⟩ := uv
        simp only [List.map_cons, List.sum_cons, map_add, ih, Derivation.leibniz, smul_eq_mul]
        ring
    rw [hs]
    simp only [Function.comp_def, slowDerivationWord]
    ring

private theorem slowWordRemainder_bound (weight : ι → ℕ) (w : List ι)
    {f q : List ι → ℝ} {t M : ℝ} (ht : 0 ≤ t)
    (hb : ∀ u v, (u, v) ∈ slowWordProductRemainder w →
      (|f u| * t ^ slowDerivationWeight weight u) *
        (|q v| * t ^ slowDerivationWeight weight v) ≤ M) :
    |((slowWordProductRemainder w).map (fun (u, v) => f u * q v)).sum| *
      t ^ slowDerivationWeight weight w ≤ (slowWordProductRemainder w).length * M := by
  let L := slowWordProductRemainder w
  have hsum (l : List (List ι × List ι)) (hl : ∀ a ∈ l, a ∈ L) :
      |(l.map (fun (u, v) => f u * q v)).sum| *
        t ^ slowDerivationWeight weight w ≤ l.length * M := by
    induction l with
    | nil => simp
    | cons uv ls ih =>
      obtain ⟨u, v⟩ := uv
      have huv := hl (u, v) (List.mem_cons_self)
      have htail := ih (fun a ha => hl a (List.mem_cons_of_mem _ ha))
      have hhead : |(f u * q v)| *
          t ^ slowDerivationWeight weight w ≤ M := by
        rw [abs_mul, ← slowWordProductRemainder_weight weight huv, pow_add]
        calc
          _ = (|f u| * t ^ slowDerivationWeight weight u) *
              (|q v| * t ^ slowDerivationWeight weight v) := by ring
          _ ≤ _ := hb u v huv
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add,
        Nat.cast_one]
      calc
        _ ≤ (|(f u * q v)| +
            |(ls.map (fun (u, v) => f u * q v)).sum|) *
            t ^ slowDerivationWeight weight w := by
              apply mul_le_mul_of_nonneg_right (abs_add_le _ _)
              exact pow_nonneg ht _
        _ ≤ _ := by rw [add_mul, add_mul, one_mul]; exact add_le_add hhead htail |>.trans_eq (add_comm _ _)
  exact hsum L (fun _ h => h)

/-- A positive coefficient of size at least `κ * t` costs one inverse power
of time under division, uniformly for every mixed word of length at most
`n`. The denominator needs only its nonempty words, and the quotient's
derivatives require no input estimates. The word weight may count any
chosen subset of the derivations, in particular only the time letters. -/
theorem exists_slowWord_quotient_bound (n : ℕ)
    {κ B F : ℝ} (hκ : 0 < κ) (hB : 0 ≤ B) (hF : 0 ≤ F) :
    ∃ C ≥ (0 : ℝ), ∀ {ι : Type*} (weight : ι → ℕ) {f g q : List ι → ℝ}
      (_heq : ∀ w : List ι, w.length ≤ n →
        g w = f [] * q w + ((slowWordProductRemainder w).map (fun (u, v) => f u * q v)).sum)
      {t δ : ℝ} (_ht : 0 < t) (_hδ : 0 ≤ δ) (_hpos : κ * t ≤ f [])
      (_hf : ∀ w : List ι, 0 < w.length → w.length ≤ n →
        |f w| * t ^ slowDerivationWeight weight w ≤ B * t)
      (_hg : ∀ w : List ι, w.length ≤ n →
        |g w| * t ^ slowDerivationWeight weight w ≤ F * δ),
      ∀ w : List ι, w.length ≤ n →
        |q w| * t ^ slowDerivationWeight weight w ≤ C * δ / t := by
  have hsolve {t δ K x : ℝ} (ht : 0 < t)
      (hx : (κ * t) * x ≤ K * δ) : x ≤ (K / κ) * δ / t := by
    apply (le_div_iff₀ ht).2
    calc
      x * t = ((κ * t) * x) / κ := by field_simp [hκ.ne']
      _ ≤ (K * δ) / κ := div_le_div_of_nonneg_right hx hκ.le
      _ = K / κ * δ := by ring
  induction n with
  | zero =>
    refine ⟨F / κ, div_nonneg hF hκ.le, ?_⟩
    intro ι weight f g q heq t δ ht _ hpos _ hg w hw
    have hw' : w = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hw)
    subst w
    have hft : 0 < f [] := (mul_pos hκ ht).trans_le hpos
    have h := hg [] (by simp)
    simp only [slowDerivationWeight, List.map_nil, List.sum_nil, pow_zero, mul_one] at h ⊢
    apply hsolve ht
    calc
      _ ≤ f [] * |q []| := mul_le_mul_of_nonneg_right hpos (abs_nonneg _)
      _ = |g []| := by
        have he := heq [] (by simp)
        simp only [slowWordProductRemainder, List.map_nil, List.sum_nil, add_zero] at he
        rw [he, abs_mul, abs_of_pos hft]
      _ ≤ _ := h
  | succ n ih =>
    obtain ⟨Cn, hCn, hprev⟩ := ih
    let C' := (F + (2 : ℝ) ^ (n + 1) * B * Cn) / κ
    refine ⟨max Cn C', hCn.trans (le_max_left _ _), ?_⟩
    intro ι weight f g q heq t δ ht hδ hpos hf hg w hw
    have hlow := hprev weight (fun v hv => heq v (by omega)) ht hδ hpos
      (fun v hv hlen => hf v hv (by omega)) (fun v hlen => hg v (by omega))
    by_cases hle : w.length ≤ n
    · exact (hlow w hle).trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hδ) ht.le)
    have hft : 0 < f [] := (mul_pos hκ ht).trans_le hpos
    let L := slowWordProductRemainder w
    let E := (L.map (fun (u, v) => f u * q v)).sum
    have hbound : |E| * t ^ slowDerivationWeight weight w ≤ (2 : ℝ) ^ (n + 1) * B * Cn * δ := by
      have h := slowWordRemainder_bound weight w ht.le
        (t := t) (f := f) (q := q) (M := B * Cn * δ) (by
          intro u v huv
          obtain ⟨hu, huvlen⟩ := slowWordProductRemainder_length_eq huv
          calc
            _ ≤ (B * t) * (Cn * δ / t) := mul_le_mul
              (hf u hu (by omega)) (hlow v (by omega))
              (mul_nonneg (abs_nonneg _) (pow_nonneg ht.le _)) (mul_nonneg hB ht.le)
            _ = _ := by field_simp [ht.ne'])
      have hlen : (L.length : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by
        have hh := slowWordProductRemainder_length w
        have hw' : w.length = n + 1 := by omega
        rw [hw'] at hh
        exact_mod_cast (show L.length ≤ 2 ^ (n + 1) by dsimp only [L]; omega)
      exact h.trans ((mul_le_mul_of_nonneg_right hlen (by positivity)).trans_eq (by ring))
    have hrel : f [] * q w =
        g w - E := by
      rw [heq w hw]
      change _ = _ + E - E
      ring
    have hgoal : |q w| * t ^ slowDerivationWeight weight w ≤
        C' * δ / t := by
      apply hsolve ht
      calc
        _ ≤ f [] * (|q w| * t ^ slowDerivationWeight weight w) :=
          mul_le_mul_of_nonneg_right hpos (mul_nonneg (abs_nonneg _) (pow_nonneg ht.le _))
        _ = |f [] * q w| * t ^ slowDerivationWeight weight w := by
          rw [abs_mul, abs_of_pos hft, mul_assoc]
        _ ≤ (|g w| + |E|) * t ^ slowDerivationWeight weight w := by
          rw [hrel]
          exact mul_le_mul_of_nonneg_right (abs_sub _ _) (pow_nonneg ht.le _)
        _ ≤ _ := by
          rw [add_mul, add_mul]
          exact add_le_add (hg w hw) hbound
    exact hgoal.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hδ) ht.le)


/-- The normalized quotient bound applies directly to evaluated derivations
on a commutative algebra. -/
theorem exists_slowDerivationWord_quotient_bound (n : ℕ)
    {κ B F : ℝ} (hκ : 0 < κ) (hB : 0 ≤ B) (hF : 0 ≤ F) :
    ∃ C ≥ (0 : ℝ), ∀ {ι A : Type*} [CommRing A] [Algebra ℝ A]
      (D : ι → Derivation ℝ A A) (e : A →+* ℝ) (weight : ι → ℕ)
      {f g q : A} (_heq : f * q = g) {t δ : ℝ} (_ht : 0 < t) (_hδ : 0 ≤ δ)
      (_hpos : κ * t ≤ e f)
      (_hf : ∀ w : List ι, 0 < w.length → w.length ≤ n →
        |e (slowDerivationWord D w f)| * t ^ slowDerivationWeight weight w ≤ B * t)
      (_hg : ∀ w : List ι, w.length ≤ n →
        |e (slowDerivationWord D w g)| * t ^ slowDerivationWeight weight w ≤ F * δ),
      ∀ w : List ι, w.length ≤ n →
        |e (slowDerivationWord D w q)| * t ^ slowDerivationWeight weight w ≤ C * δ / t := by
  obtain ⟨C, hC, h⟩ := exists_slowWord_quotient_bound n hκ hB hF
  refine ⟨C, hC, ?_⟩
  intro ι A _ _ D e weight f g q heq t δ ht hδ hpos hf hg w hw
  apply h weight _ ht hδ hpos hf hg w hw
  intro v _
  rw [← heq, slowDerivationWord_mul, map_add, map_mul, map_list_sum, List.map_map]
  congr 2
  apply List.map_congr_left
  intro uv _
  obtain ⟨u, v⟩ := uv
  exact map_mul e _ _


end OrderedDerivations

open Set
open scoped ContDiff

private theorem contDiffOn_slowWord_list_sum {ι : Type*} {n : ℕ}
    {I : Set ℝ} (L : List ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ L, ContDiffOn ℝ n (f i) I) :
    ContDiffOn ℝ n (fun t => (L.map (fun i => f i t)).sum) I := by
  induction L with
  | nil => simpa only [List.map_nil, List.sum_nil] using
      (contDiffOn_const : ContDiffOn ℝ n (fun _ : ℝ => (0 : ℝ)) I)
  | cons i L ih =>
    simpa only [List.map_cons, List.sum_cons] using
      (hf i List.mem_cons_self).add (ih (fun j hj => hf j (List.mem_cons_of_mem _ hj)))

/-- A finite word quotient inherits time regularity from the numerator and
denominator words in the same budget. The proof solves each word by shorter
quotient words and only uses the undifferentiated denominator as a divisor. -/
theorem contDiffOn_slowWord_quotient {ι : Type*} {I : Set ℝ} {n N : ℕ}
    {f g q : List ι → ℝ → ℝ}
    (hpos : ∀ t ∈ I, f [] t ≠ 0)
    (hf : ∀ w : List ι, w.length ≤ N → ContDiffOn ℝ n (f w) I)
    (hg : ∀ w : List ι, w.length ≤ N → ContDiffOn ℝ n (g w) I)
    (heq : ∀ w : List ι, w.length ≤ N → ∀ t ∈ I,
      g w t = f [] t * q w t +
        ((slowWordProductRemainder w).map (fun (u, v) => f u t * q v t)).sum) :
    ∀ w : List ι, w.length ≤ N → ContDiffOn ℝ n (q w) I := by
  intro w
  induction w using WellFounded.induction (measure List.length).wf with
  | h w ih =>
    intro hw
    let L := slowWordProductRemainder w
    have hsum : ContDiffOn ℝ n (fun t => (L.map (fun (u, v) => f u t * q v t)).sum) I := by
      apply contDiffOn_slowWord_list_sum
      rintro ⟨u, v⟩ huv
      obtain ⟨hu, hlen⟩ := slowWordProductRemainder_length_eq huv
      exact (hf u (by omega)).mul (ih v (show v.length < w.length by omega) (by omega))
    refine (((hg w hw).sub hsum).div (hf [] (Nat.zero_le _)) hpos).congr ?_
    intro t ht
    change q w t = (g w t - (L.map (fun (u, v) => f u t * q v t)).sum) / f [] t
    apply (eq_div_iff (hpos t ht)).2
    rw [heq w hw t ht]
    rw [add_sub_cancel_right, mul_comm]

private theorem contDiffOn_succ_of_slowWord_rate {I : Set ℝ} (hI : UniqueDiffOn ℝ I)
    {n : ℕ} {v q : ℝ → ℝ} (hq : ContDiffOn ℝ n q I)
    (hder : ∀ t ∈ I, HasDerivWithinAt v (q t) I t) :
    ContDiffOn ℝ (n + 1 : ℕ) v I := by
  rw [Nat.cast_succ, contDiffOn_succ_iff_derivWithin hI]
  refine ⟨fun t ht => (hder t ht).differentiableWithinAt, by simp, hq.congr ?_⟩
  intro t ht
  exact (hder t ht).derivWithin (hI t ht)

/-- The time regularity induction for the slow word equations. The full
velocity rate is the mass quotient. The forcing rate uses only velocity,
with a spatial cost of two letters. Since this forcing rate loses one
time derivative before it is used, each new velocity time order spends
one unit of total budget. Only first-order evolution equations occur
among the inputs. -/
theorem contDiffOn_roundSlow_word_velocity_of_first_order
    {ι : Type*} {I : Set ℝ} (hI : UniqueDiffOn ℝ I) (N : ℕ)
    {V U F Q : List ι → ℝ → ℝ} (c : ℝ)
    (hV : ∀ w : List ι, w.length ≤ N → ContinuousOn (V w) I)
    (hF : ∀ w : List ι, w.length ≤ N → ContinuousOn (F w) I)
    (hV₀ : ∀ t ∈ I, V [] t ≠ 0)
    (hA₀ : ∀ t ∈ I, U [] t - 1 + t - c ≠ 0)
    (hInv : ∀ w : List ι, w.length ≤ N → ∀ t ∈ I,
      (if w.isEmpty then 1 else 0 : ℝ) = V [] t * U w t +
        ((slowWordProductRemainder w).map (fun (u, v) => V u t * U v t)).sum)
    (hQuot : ∀ w : List ι, w.length ≤ N → ∀ t ∈ I,
      let A (v : List ι) := U v t + if v.isEmpty then t - 1 - c else 0
      F w t = A [] * Q w t +
        ((slowWordProductRemainder w).map (fun (u, v) => A u * Q v t)).sum)
    (hRate : ∀ w : List ι, w.length ≤ N → ∀ t ∈ I, HasDerivWithinAt (V w) (Q w t) I t)
    (L : List (ι × ι)) (l : ι × ι → ℝ)
    (hForce : ∀ w : List ι, w.length + 2 ≤ N → ∀ t ∈ I,
      HasDerivWithinAt (F w)
        ((L.map (fun ij => l ij * V (w ++ [ij.1, ij.2]) t)).sum) I t) :
    ∀ j (w : List ι), w.length + j ≤ N → ContDiffOn ℝ j (V w) I := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    cases j with
    | zero =>
      intro w hw
      exact contDiffOn_zero.mpr (hV w (by omega))
    | succ j =>
      intro w hw
      let K := N - (j + 1)
      have hwK : w.length ≤ K := by dsimp only [K]; omega
      have hVR (v : List ι) (hv : v.length ≤ K) : ContDiffOn ℝ j (V v) I :=
        ih j (Nat.lt_succ_self _) v (by dsimp only [K] at hv; omega)
      have hFR (v : List ι) (hv : v.length ≤ K) : ContDiffOn ℝ j (F v) I := by
        cases j with
        | zero => exact contDiffOn_zero.mpr (hF v (by dsimp [K] at hv; omega))
        | succ k =>
          have hsum := contDiffOn_slowWord_list_sum (n := k) (I := I) L
            (f := fun ij t => l ij * V (v ++ [ij.1, ij.2]) t)
          refine contDiffOn_succ_of_slowWord_rate hI (hsum ?_) ?_
          · intro ij _
            apply contDiffOn_const.mul
            exact ih k (by omega) (v ++ [ij.1, ij.2]) (by
              simp only [List.length_append, List.length_cons, List.length_nil]
              dsimp [K] at hv
              omega)
          · exact hForce v (by dsimp [K] at hv; omega)
      have hUR : ∀ v : List ι, v.length ≤ K → ContDiffOn ℝ j (U v) I :=
        contDiffOn_slowWord_quotient hV₀ hVR (fun _ _ => contDiffOn_const)
          (fun v hv t ht => hInv v (by dsimp only [K] at hv; omega) t ht)
      let A (v : List ι) (t : ℝ) := U v t + if v.isEmpty then t - 1 - c else 0
      have hAR (v : List ι) (hv : v.length ≤ K) : ContDiffOn ℝ j (A v) I := by
        apply (hUR v hv).add
        change ContDiffOn ℝ j (fun t : ℝ => if v.isEmpty then t - 1 - c else 0) I
        by_cases h : v.isEmpty = true
        · simpa [h] using
            ((contDiffOn_id.sub contDiffOn_const).sub contDiffOn_const :
              ContDiffOn ℝ j (fun t : ℝ => t - 1 - c) I)
        · simpa [h] using
            (contDiffOn_const : ContDiffOn ℝ j (fun _ : ℝ => (0 : ℝ)) I)
      have hAR₀ (t : ℝ) (ht : t ∈ I) : A [] t ≠ 0 := by
        change U [] t + (t - 1 - c) ≠ 0
        convert hA₀ t ht using 1
        ring
      have hQR := contDiffOn_slowWord_quotient hAR₀ hAR hFR
        (fun v hv t ht => hQuot v (by dsimp only [K] at hv; omega) t ht)
      exact contDiffOn_succ_of_slowWord_rate hI (hQR w hwK)
        (hRate w (by omega))

/-- Time Leibniz coefficients for two ordered rotation subwords. -/
@[expose] noncomputable def slowWordTimeProduct {ι : Type*}
    (j : ℕ) (f q : ℕ → List ι → ℝ) (u v : List ι) : ℝ :=
  ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * f i u * q (j - i) v

/-- The full mixed Leibniz product of two time and rotation word tables. -/
@[expose] noncomputable def slowMixedWordProduct {ι : Type*}
    (j : ℕ) (w : List ι) (f q : ℕ → List ι → ℝ) : ℝ :=
  slowWordTimeProduct j f q [] w +
    ((slowWordProductRemainder w).map (fun (u, v) => slowWordTimeProduct j f q u v)).sum

private theorem abs_weighted_timeProduct_le {ι : Type*}
    {j : ℕ} {f q : ℕ → List ι → ℝ} (u v : List ι) {t P : ℝ} (ht : 0 ≤ t)
    (h : ∀ i ≤ j, (|f i u| * t ^ i) * (|q (j - i) v| * t ^ (j - i)) ≤ P) :
    |slowWordTimeProduct j f q u v| * t ^ j ≤ (2 : ℝ) ^ j * P := by
  have hchoose : (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) = (2 : ℝ) ^ j := by
    exact_mod_cast Nat.sum_range_choose j
  unfold slowWordTimeProduct
  rw [← hchoose, Finset.sum_mul]
  calc
    _ ≤ (∑ i ∈ Finset.range (j + 1), |(j.choose i : ℝ) * f i u * q (j - i) v|) * t ^ j :=
      mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (pow_nonneg ht _)
    _ ≤ _ := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i hi => ?_
      have hi' : i ≤ j := by have := Finset.mem_range.mp hi; omega
      have he : t ^ j = t ^ i * t ^ (j - i) := by
        rw [← pow_add, Nat.add_sub_of_le hi']
      rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), he]
      calc
        _ = (j.choose i : ℝ) * ((|f i u| * t ^ i) * (|q (j - i) v| * t ^ (j - i))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (h i hi') (Nat.cast_nonneg _)

private theorem abs_weighted_timeRemainder_le {ι : Type*}
    {j : ℕ} {f q : ℕ → List ι → ℝ} (w : List ι) {t P : ℝ} (ht : 0 ≤ t) (hP : 0 ≤ P)
    (h : ∀ i, 0 < i → i ≤ j → (|f i []| * t ^ i) * (|q (j - i) w| * t ^ (j - i)) ≤ P) :
    |∑ i ∈ Finset.range j, (j.choose (i + 1) : ℝ) * f (i + 1) [] * q (j - (i + 1)) w| *
      t ^ j ≤ (2 : ℝ) ^ j * P := by
  have hchoose : (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) = (2 : ℝ) ^ j := by
    exact_mod_cast Nat.sum_range_choose j
  have hsum : (∑ i ∈ Finset.range j, (j.choose (i + 1) : ℝ)) ≤ (2 : ℝ) ^ j := by
    rw [← hchoose, Finset.sum_range_succ']
    exact le_add_of_nonneg_right (Nat.cast_nonneg _)
  calc
    _ ≤ (∑ i ∈ Finset.range j, |(j.choose (i + 1) : ℝ) * f (i + 1) [] *
        q (j - (i + 1)) w|) * t ^ j :=
      mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (pow_nonneg ht _)
    _ ≤ (∑ i ∈ Finset.range j, (j.choose (i + 1) : ℝ)) * P := by
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_le_sum fun i hi => ?_
      have hi' : i + 1 ≤ j := Finset.mem_range.mp hi
      have he : t ^ j = t ^ (i + 1) * t ^ (j - (i + 1)) := by
        rw [← pow_add, Nat.add_sub_of_le hi']
      rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), he]
      calc
        _ = (j.choose (i + 1) : ℝ) *
            ((|f (i + 1) []| * t ^ (i + 1)) * (|q (j - (i + 1)) w| * t ^ (j - (i + 1)))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (h _ (by omega) hi') (Nat.cast_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_right hsum hP

private theorem abs_weighted_list_sum_le {ι : Type*} (L : List ι) (f : ι → ℝ)
    {T B : ℝ} (hT : 0 ≤ T) (h : ∀ i ∈ L, |f i| * T ≤ B) :
    |(L.map f).sum| * T ≤ L.length * B := by
  induction L with
  | nil => simp
  | cons i L ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    calc
      _ ≤ (|f i| + |(L.map f).sum|) * T :=
        mul_le_mul_of_nonneg_right (abs_add_le _ _) hT
      _ ≤ |f i| * T + L.length * B := by
        rw [add_mul]
        exact add_le_add le_rfl (ih (fun v hv => h v (List.mem_cons_of_mem _ hv)))
      _ ≤ B + L.length * B := add_le_add (h i List.mem_cons_self) le_rfl
      _ = _ := by ring

/-- Mixed coefficient tables with separate time and rotation indices have the
same quotient bound. The induction is on the combined budget `j + |w|`.
Only the undifferentiated denominator is inverted. -/
theorem exists_slowMixedWord_quotient_bound (N K : ℕ)
    {κ B F : ℝ} (hκ : 0 < κ) (hB : 0 ≤ B) (hF : 0 ≤ F) :
    ∃ C ≥ (0 : ℝ), ∀ {ι : Type*} {f g q : ℕ → List ι → ℝ}
      (_heq : ∀ j (w : List ι), j ≤ K → j + w.length ≤ N → g j w = slowMixedWordProduct j w f q)
      {t σ δ : ℝ} (_ht : 0 < t) (_hσ : 0 < σ) (_hδ : 0 ≤ δ) (_hpos : κ * σ ≤ f 0 [])
      (_hf : ∀ j (w : List ι), j ≤ K → 0 < j + w.length → j + w.length ≤ N →
        |f j w| * t ^ j ≤ B * σ)
      (_hg : ∀ j (w : List ι), j ≤ K → j + w.length ≤ N → |g j w| * t ^ j ≤ F * δ),
      ∀ j (w : List ι), j ≤ K → j + w.length ≤ N → |q j w| * t ^ j ≤ C * δ / σ := by
  have hsolve {t δ K x : ℝ} (ht : 0 < t)
      (hx : (κ * t) * x ≤ K * δ) : x ≤ (K / κ) * δ / t := by
    apply (le_div_iff₀ ht).2
    calc
      x * t = ((κ * t) * x) / κ := by field_simp [hκ.ne']
      _ ≤ (K * δ) / κ := div_le_div_of_nonneg_right hx hκ.le
      _ = K / κ * δ := by ring
  induction N with
  | zero =>
    refine ⟨F / κ, div_nonneg hF hκ.le, ?_⟩
    intro ι f g q heq t σ δ ht hσ _ hpos _ hg j w hjK hw
    have hj : j = 0 := by omega
    have hw' : w = [] := List.length_eq_zero_iff.mp (by omega)
    subst j w
    have hft := (mul_pos hκ hσ).trans_le hpos
    have hrel : g 0 [] = f 0 [] * q 0 [] := by
      simpa [slowMixedWordProduct, slowWordTimeProduct, slowWordProductRemainder] using
        heq 0 [] (Nat.zero_le _) (by simp)
    apply hsolve hσ
    rw [pow_zero, mul_one]
    calc
      _ ≤ f 0 [] * |q 0 []| := mul_le_mul_of_nonneg_right hpos (abs_nonneg _)
      _ = |g 0 []| := by rw [hrel, abs_mul, abs_of_pos hft]
      _ ≤ _ := by simpa only [pow_zero, mul_one] using hg 0 [] (Nat.zero_le _) (by simp)
  | succ N ih =>
    obtain ⟨C, hC, hprev⟩ := ih
    let S : ℝ := (2 : ℝ) ^ (N + 1)
    let C' := (F + (S + S * S) * B * C) / κ
    refine ⟨max C C', hC.trans (le_max_left _ _), ?_⟩
    intro ι f g q heq t σ δ ht hσ hδ hpos hf hg j w hjK hw
    have hlow := hprev (fun i v hi hv => heq i v hi (by omega)) ht hσ hδ hpos
      (fun i v hi hp hv => hf i v hi hp (by omega)) (fun i v hi hv => hg i v hi (by omega))
    by_cases hold : j + w.length ≤ N
    · exact (hlow j w hjK hold).trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hδ) hσ.le)
    have hft := (mul_pos hκ hσ).trans_le hpos
    let L := slowWordProductRemainder w
    let E := (L.map (fun (u, v) => slowWordTimeProduct j f q u v)).sum
    let T := ∑ i ∈ Finset.range j, (j.choose (i + 1) : ℝ) * f (i + 1) [] * q (j - (i + 1)) w
    have hsJ : (2 : ℝ) ^ j ≤ S := pow_le_pow_right₀ (by norm_num) (by omega)
    have hsW : (L.length : ℝ) ≤ S := by
      have hlen : (L.length : ℝ) ≤ (2 : ℝ) ^ w.length := by
        have hh := slowWordProductRemainder_length w
        exact_mod_cast (show L.length ≤ 2 ^ w.length by dsimp only [L]; omega)
      exact hlen.trans (pow_le_pow_right₀ (by norm_num) (by omega))
    have hprod (i : ℕ) (hi : i ≤ j) (u v : List ι)
        (hu : 0 < i + u.length) (hs : u.length + v.length = w.length) :
        (|f i u| * t ^ i) * (|q (j - i) v| * t ^ (j - i)) ≤ B * C * δ := by
      calc
        _ ≤ (B * σ) * (C * δ / σ) :=
          mul_le_mul (hf i u (hi.trans hjK) hu (by omega)) (hlow (j - i) v (by omega) (by omega))
            (mul_nonneg (abs_nonneg _) (pow_nonneg ht.le _)) (mul_nonneg hB hσ.le)
        _ = _ := by field_simp [hσ.ne']
    have hT : |T| * t ^ j ≤ S * (B * C * δ) := by
      exact (abs_weighted_timeRemainder_le w ht.le (by positivity)
        (fun i hi hij => hprod i hij [] w (by simpa using hi) (by simp))).trans
        (mul_le_mul_of_nonneg_right hsJ (by positivity))
    have hE : |E| * t ^ j ≤ (S * S) * (B * C * δ) := by
      have h := abs_weighted_list_sum_le L
        (fun (u, v) => slowWordTimeProduct j f q u v) (pow_nonneg ht.le j)
        (B := S * (B * C * δ)) (by
          rintro ⟨u, v⟩ huv
          obtain ⟨hu, hs⟩ := slowWordProductRemainder_length_eq huv
          exact (abs_weighted_timeProduct_le u v ht.le
            (fun i hi => hprod i hi u v (by omega) hs)).trans
            (mul_le_mul_of_nonneg_right hsJ (by positivity)))
      exact h.trans ((mul_le_mul_of_nonneg_right hsW (by positivity)).trans_eq (by ring))
    have hrel : f 0 [] * q j w = g j w - T - E := by
      rw [heq j w hjK hw, slowMixedWordProduct, slowWordTimeProduct, Finset.sum_range_succ']
      simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
      change _ = (T + _ + E) - T - E
      ring
    have hgoal : |q j w| * t ^ j ≤ C' * δ / σ := by
      apply hsolve hσ
      calc
        _ ≤ f 0 [] * (|q j w| * t ^ j) :=
          mul_le_mul_of_nonneg_right hpos (mul_nonneg (abs_nonneg _) (pow_nonneg ht.le _))
        _ = |f 0 [] * q j w| * t ^ j := by rw [abs_mul, abs_of_pos hft, mul_assoc]
        _ ≤ ((|g j w| + |T|) + |E|) * t ^ j := by
          rw [hrel]
          exact mul_le_mul_of_nonneg_right
            ((abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)) (pow_nonneg ht.le _)
        _ ≤ (F * δ + S * (B * C * δ)) + (S * S) * (B * C * δ) := by
          simp only [add_mul]
          exact add_le_add (add_le_add (hg j w hjK hw) hT) hE
        _ = _ := by ring
    exact hgoal.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hδ) hσ.le)


private theorem iteratedDerivWithin_slowWord_list_sum {ι : Type*} {I : Set ℝ}
    (hI : UniqueDiffOn ℝ I) {j : ℕ} {t : ℝ} (ht : t ∈ I) (L : List ι)
    {f : ι → ℝ → ℝ} (hf : ∀ i ∈ L, ContDiffOn ℝ j (f i) I) :
    iteratedDerivWithin j (fun s => (L.map (fun i => f i s)).sum) I t =
      (L.map (fun i => iteratedDerivWithin j (f i) I t)).sum := by
  induction L with
  | nil =>
    cases j with
    | zero => rfl
    | succ j => simp only [List.map_nil, List.sum_nil, iteratedDerivWithin_const,
        Nat.succ_ne_zero, ite_false]
  | cons i L ih =>
    have hl : ∀ k ∈ L, ContDiffOn ℝ j (f k) I :=
      fun k hk => hf k (List.mem_cons_of_mem _ hk)
    simp only [List.map_cons, List.sum_cons]
    rw [iteratedDerivWithin_fun_add ht hI (hf i List.mem_cons_self t ht)
      ((contDiffOn_slowWord_list_sum L hl) t ht), ih hl]

/-- Time differentiation of the ordered spatial product rule gives the
mixed coefficient product, on any interval with unique derivatives. -/
theorem iteratedDerivWithin_slowMixedWord_product {ι : Type*} {I : Set ℝ}
    (hI : UniqueDiffOn ℝ I) {t : ℝ} (ht : t ∈ I)
    (j : ℕ) (w : List ι) {f g q : List ι → ℝ → ℝ}
    (hf : ∀ v : List ι, v.length ≤ w.length → ContDiffOn ℝ j (f v) I)
    (hq : ∀ v : List ι, v.length ≤ w.length → ContDiffOn ℝ j (q v) I)
    (heq : ∀ s ∈ I, g w s = f [] s * q w s +
        ((slowWordProductRemainder w).map (fun (u, v) => f u s * q v s)).sum) :
    iteratedDerivWithin j (g w) I t = slowMixedWordProduct j w
      (fun i u => iteratedDerivWithin i (f u) I t) (fun i v => iteratedDerivWithin i (q v) I t) := by
  let L := slowWordProductRemainder w
  have hL (uv : List ι × List ι) (huv : uv ∈ L) :
      ContDiffOn ℝ j (fun s => f uv.1 s * q uv.2 s) I := by
    obtain ⟨u, v⟩ := uv
    obtain ⟨_, hlen⟩ := slowWordProductRemainder_length_eq huv
    exact (hf u (by omega)).mul (hq v (by omega))
  rw [iteratedDerivWithin_congr heq ht, iteratedDerivWithin_fun_add ht hI
    (((hf [] (Nat.zero_le _)).mul (hq w le_rfl)) t ht)
    ((contDiffOn_slowWord_list_sum L hL) t ht), slowMixedWordProduct]
  congr 1
  · have hprod := iteratedDerivWithin_mul ht hI (hf [] (Nat.zero_le _) t ht) (hq w le_rfl t ht)
    exact hprod
  · rw [iteratedDerivWithin_slowWord_list_sum hI ht L hL]
    congr 1
    apply List.map_congr_left
    intro uv huv
    obtain ⟨u, v⟩ := uv
    obtain ⟨_, hlen⟩ := slowWordProductRemainder_length_eq huv
    exact iteratedDerivWithin_mul ht hI (hf u (by omega) t ht) (hq v (by omega) t ht)


/-- The mixed derivative table of a constant. -/
@[expose] def slowConstantTable {ι : Type*} (z : ℝ) (j : ℕ) (w : List ι) : ℝ :=
  if j = 0 ∧ w = [] then z else 0

private theorem slowMixedWordProduct_sub {ι : Type*} (j : ℕ) (w : List ι)
    (f q r : ℕ → List ι → ℝ) :
    slowMixedWordProduct j w f (fun i v => q i v - r i v) =
      slowMixedWordProduct j w f q - slowMixedWordProduct j w f r := by
  have h (u v : List ι) :
      slowWordTimeProduct j f (fun i v => q i v - r i v) u v =
        slowWordTimeProduct j f q u v - slowWordTimeProduct j f r u v := by
    simp only [slowWordTimeProduct, mul_sub, Finset.sum_sub_distrib]
  have hl (L : List (List ι × List ι)) :
      (L.map (fun (u, v) => slowWordTimeProduct j f (fun i v => q i v - r i v) u v)).sum =
        (L.map (fun (u, v) => slowWordTimeProduct j f q u v)).sum -
        (L.map (fun (u, v) => slowWordTimeProduct j f r u v)).sum := by
    induction L with
    | nil => simp
    | cons xy L ih =>
      obtain ⟨u, v⟩ := xy
      simp only [List.map_cons, List.sum_cons]
      rw [h u v, ih]
      ring
  unfold slowMixedWordProduct
  rw [h [] w, hl]
  ring

private theorem slowMixedWordProduct_const_right {ι : Type*} (j : ℕ) (w : List ι)
    (f : ℕ → List ι → ℝ) (z : ℝ) :
    slowMixedWordProduct j w f (slowConstantTable z) = f j w * z := by
  have ht (u v : List ι) :
      slowWordTimeProduct j f (slowConstantTable z) u v =
        if v = [] then f j u * z else 0 := by
    by_cases hv : v = []
    · subst v
      rw [ite_eq_left rfl, slowWordTimeProduct, Finset.sum_eq_single j]
      · simp [slowConstantTable]
      · intro i hi hij
        have hh : j - i ≠ 0 := by
          have := Finset.mem_range.mp hi
          omega
        simp [slowConstantTable, hh]
      · intro hn
        exact (hn (Finset.mem_range.mpr (Nat.lt_succ_self _))).elim
    · simp [slowWordTimeProduct, slowConstantTable, hv]
  unfold slowMixedWordProduct
  simp only [ht]
  generalize f j = k
  induction w generalizing k with
  | nil => simp [slowWordProductRemainder]
  | cons i w ih =>
    simp only [slowWordProductRemainder, List.map_append, List.sum_append, List.map_map,
      List.map_cons, List.sum_cons, Function.comp_def, List.cons_ne_nil, ite_false]
    have hzero (L : List (List ι × List ι)) :
        (L.map (fun _ => (0 : ℝ))).sum = 0 := by induction L <;> simp_all
    rw [hzero, zero_add, zero_add]
    exact ih (fun v => k (i :: v))

/-- The reciprocal of the total velocity retains the small scale of every
nonconstant time or rotation derivative. This follows by solving for the
reciprocal after subtracting its value at the base point. -/
theorem exists_slowMixedWord_reciprocal_small (N K : ℕ) {B T : ℝ}
    (hB : 0 ≤ B) (hT : 0 ≤ T) :
    ∃ C ≥ (0 : ℝ), ∀ {ι : Type*} {V U : ℕ → List ι → ℝ} {t δ : ℝ}
      (_ht : 0 < t) (_hδ : 0 ≤ δ) (_hδT : δ ≤ T)
      (_hV₀ : 1 / 2 ≤ V 0 [])
      (_hInv : ∀ j (w : List ι), j ≤ K → j + w.length ≤ N →
        slowConstantTable 1 j w = slowMixedWordProduct j w V U)
      (_hV : ∀ j (w : List ι), j ≤ K → 0 < j + w.length → j + w.length ≤ N →
        |V j w| * t ^ j ≤ B * δ),
      ∀ j (w : List ι), j ≤ K → 0 < j + w.length → j + w.length ≤ N →
        |U j w| * t ^ j ≤ C * δ := by
  obtain ⟨C, hC, hQ⟩ := exists_slowMixedWord_quotient_bound N K
    (by norm_num : (0 : ℝ) < 1 / 2) (mul_nonneg hB hT) (by positivity : 0 ≤ 2 * B)
  refine ⟨C, hC, ?_⟩
  intro ι V U t δ ht hδ hδT hV₀ hInv hV
  have hVpos := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hV₀
  have hVU : V 0 [] * U 0 [] = 1 := by
    have h := hInv 0 [] (Nat.zero_le K) (by simp)
    simpa [slowConstantTable, slowMixedWordProduct, slowWordTimeProduct,
      slowWordProductRemainder, eq_comm] using h
  have hu0 : 0 ≤ U 0 [] := by
    by_contra! h
    have := mul_neg_of_pos_of_neg hVpos h
    linarith only [this, hVU]
  have hu2 : U 0 [] ≤ 2 := by
    have := mul_le_mul_of_nonneg_right hV₀ hu0
    linarith only [this, hVU]
  let u := U 0 []
  have hu0' : 0 ≤ u := hu0
  let g (j : ℕ) (w : List ι) := slowConstantTable 1 j w - V j w * u
  let q (j : ℕ) (w : List ι) := U j w - slowConstantTable u j w
  have heq (j : ℕ) (w : List ι) (hj : j ≤ K) (hw : j + w.length ≤ N) :
      g j w = slowMixedWordProduct j w V q := by
    simp only [q, g, slowMixedWordProduct_sub, slowMixedWordProduct_const_right, hInv j w hj hw]
  have hg (j : ℕ) (w : List ι) (hj : j ≤ K) (hw : j + w.length ≤ N) :
      |g j w| * t ^ j ≤ (2 * B) * δ := by
    by_cases ha : j = 0 ∧ w = []
    · obtain ⟨rfl, rfl⟩ := ha
      simp only [g, slowConstantTable, and_self, ite_true, u, hVU, sub_self, abs_zero, zero_mul]
      positivity
    · have hpos : 0 < j + w.length := by
        by_contra! hh
        exact ha ⟨by omega, List.length_eq_zero_iff.mp (by omega)⟩
      simp only [g, slowConstantTable, ite_eq_right ha, zero_sub, abs_neg, abs_mul,
        abs_of_nonneg hu0']
      calc
        _ = u * (|V j w| * t ^ j) := by ring
        _ ≤ 2 * (B * δ) := mul_le_mul hu2 (hV j w hj hpos hw)
          (mul_nonneg (abs_nonneg _) (pow_nonneg ht.le _)) (by norm_num)
        _ = _ := by ring
  have hh := hQ heq ht one_pos hδ (by simpa only [mul_one] using hV₀)
    (fun j w hj hp hw => by
      rw [mul_one]
      exact (hV j w hj hp hw).trans (mul_le_mul_of_nonneg_left hδT hB)) hg
  intro j w hj hp hw
  have ha : ¬ (j = 0 ∧ w = []) := by rintro ⟨rfl, rfl⟩; simp at hp
  simpa only [q, slowConstantTable, ite_eq_right ha, sub_zero, div_one] using hh j w hj hw


/-- The mixed derivative table of the affine time term in the slow mass. -/
@[expose] def slowAffineMassTable {ι : Type*} (t c : ℝ) (j : ℕ) (w : List ι) : ℝ :=
  if w = [] then (if j = 0 then t - 1 - c else if j = 1 then 1 else 0) else 0

/-- Quantitative induction for the finite slow word hierarchy. Positive time
orders and nonempty rotation words of the total velocity retain the small
amplitude `δ`. Each time derivative costs exactly one power of `t`, with
the same combined budget as the regularity induction. -/
theorem exists_slowMixedWord_velocity_bound (N K : ℕ) {B T L₀ : ℝ}
    (hB : 0 ≤ B) (hT : 0 ≤ T) (hL₀ : 0 ≤ L₀) :
    ∃ C ≥ (0 : ℝ), ∀ {ι : Type*} {V U A F Q : ℕ → List ι → ℝ} {t c δ : ℝ}
      (_ht : 0 < t) (_htT : t ≤ T) (_hδ : 0 ≤ δ) (_hδt : δ ≤ t)
      (_hV₀ : 1 / 2 ≤ V 0 []) (_hA₀ : t / 2 ≤ A 0 [])
      (_hA : ∀ j (w : List ι), j ≤ K → j + w.length ≤ N →
        A j w = U j w + slowAffineMassTable t c j w)
      (_hInv : ∀ j (w : List ι), j ≤ K → j + w.length ≤ N →
        slowConstantTable 1 j w = slowMixedWordProduct j w V U)
      (_hQuot : ∀ j (w : List ι), j ≤ K → j + w.length + 1 ≤ N →
        F j w = slowMixedWordProduct j w A Q)
      (_hV : ∀ w : List ι, 0 < w.length → w.length ≤ N → |V 0 w| ≤ B * δ)
      (_hF : ∀ w : List ι, w.length + 1 ≤ N → |F 0 w| ≤ B * δ)
      (_hRate : ∀ j (w : List ι), j < K → j + w.length + 1 ≤ N → V (j + 1) w = Q j w)
      (L : List (ι × ι)) (l : ι × ι → ℝ)
      (_hL : (L.map (fun ij => |l ij|)).sum ≤ L₀)
      (_hForce : ∀ j (w : List ι), j < K → j + w.length + 2 ≤ N →
        F (j + 1) w = (L.map (fun ij => l ij * V j (w ++ [ij.1, ij.2]))).sum),
      ∀ j (w : List ι), j ≤ K → 0 < j + w.length → j + w.length ≤ N →
        |V j w| * t ^ j ≤ C * δ := by
  induction K with
  | zero =>
    refine ⟨B, hB, ?_⟩
    intro ι V U A F Q t c δ ht htT hδ hδt hV₀ hA₀ hA hInv hQuot hV hF hRate L l hL hForce
      j w hj hp hw
    have hj' : j = 0 := by omega
    subst j
    simpa only [pow_zero, mul_one] using hV w (by omega) (by omega)
  | succ K ih =>
    obtain ⟨C, hC, hprev⟩ := ih
    obtain ⟨Cᵤ, hCᵤ, hRecip⟩ := exists_slowMixedWord_reciprocal_small N K hC hT
    let CF := B + T * L₀ * C
    have hCF : 0 ≤ CF := by dsimp only [CF]; positivity
    obtain ⟨Cq, hCq, hQ⟩ := exists_slowMixedWord_quotient_bound (N - 1) K
      (by norm_num : (0 : ℝ) < 1 / 2) (show 0 ≤ Cᵤ + 1 by positivity) hCF
    refine ⟨max C Cq, hC.trans (le_max_left _ _), ?_⟩
    intro ι V U A F Q t c δ ht htT hδ hδt hV₀ hA₀ hA hInv hQuot hV hF hRate L l hL hForce
      j w hj hp hw
    have hv := hprev ht htT hδ hδt hV₀ hA₀ (fun i u hi => hA i u (by omega))
      (fun i u hi => hInv i u (by omega)) (fun i u hi => hQuot i u (by omega))
      hV hF (fun i u hi => hRate i u (by omega)) L l hL (fun i u hi => hForce i u (by omega))
    by_cases hjold : j ≤ K
    · exact (hv j w hjold hp hw).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hδ)
    have hj' : j = K + 1 := by omega
    subst j
    have hN : 1 ≤ N := by omega
    have hu := hRecip ht hδ (hδt.trans htT) hV₀
      (fun i u hi => hInv i u (by omega)) hv
    have ham (i : ℕ) (u : List ι) (hi : i ≤ K) (hip : 0 < i + u.length)
        (hiN : i + u.length ≤ N - 1) :
        |A i u| * t ^ i ≤ (Cᵤ + 1) * t := by
      have hAff : |slowAffineMassTable t c i u| * t ^ i ≤ t := by
        by_cases h₀ : u = []
        · subst u
          have hi₀ : i ≠ 0 := by simpa only [List.length_nil, Nat.add_zero, Nat.pos_iff_ne_zero] using hip
          by_cases h₁ : i = 1
          · subst i
            simp [slowAffineMassTable]
          · simpa [slowAffineMassTable, hi₀, h₁] using ht.le
        · simpa [slowAffineMassTable, h₀] using ht.le
      rw [hA i u (by omega) (by omega)]
      calc
        _ ≤ (|U i u| + |slowAffineMassTable t c i u|) * t ^ i :=
          mul_le_mul_of_nonneg_right (abs_add_le _ _) (pow_nonneg ht.le _)
        _ ≤ Cᵤ * t + t := by
          rw [add_mul]
          exact add_le_add ((hu i u hi hip (by omega)).trans
            (mul_le_mul_of_nonneg_left hδt hCᵤ)) hAff
        _ = _ := by ring
    have hfm (i : ℕ) (u : List ι) (hi : i ≤ K) (hiN : i + u.length ≤ N - 1) :
        |F i u| * t ^ i ≤ CF * δ := by
      cases i with
      | zero =>
        simp only [pow_zero, mul_one]
        exact (hF u (by omega)).trans (mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_right (by positivity : 0 ≤ T * L₀ * C)) hδ)
      | succ i =>
        rw [hForce i u (by omega) (by omega), pow_succ, ← mul_assoc]
        have hs (P : List (ι × ι)) (hP : ∀ ij ∈ P, ij ∈ L) :
            |(P.map (fun ij => l ij * V i (u ++ [ij.1, ij.2]))).sum| * t ^ i ≤
              (P.map (fun ij => |l ij|)).sum * (C * δ) := by
          induction P with
          | nil => simp
          | cons ij P ih =>
            simp only [List.map_cons, List.sum_cons]
            have hword := hv i (u ++ [ij.1, ij.2]) (by omega)
              (by simp) (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
            calc
              _ ≤ |l ij * V i (u ++ [ij.1, ij.2])| * t ^ i +
                  |(P.map (fun ij => l ij * V i (u ++ [ij.1, ij.2]))).sum| * t ^ i := by
                    rw [← add_mul]
                    exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (pow_nonneg ht.le _)
              _ ≤ _ := by
                rw [abs_mul, mul_assoc, add_mul]
                exact add_le_add (mul_le_mul_of_nonneg_left hword (abs_nonneg _))
                  (ih (fun ij hij => hP ij (List.mem_cons_of_mem _ hij)))
        calc
          _ ≤ (L₀ * (C * δ)) * T := mul_le_mul
            ((hs L (fun _ h => h)).trans (mul_le_mul_of_nonneg_right hL (by positivity)))
            htT ht.le (by positivity)
          _ ≤ _ := by
            have h : 0 ≤ B * δ := mul_nonneg hB hδ
            dsimp only [CF]
            linarith only [h]
    have hq := hQ (fun i u hi hiN => hQuot i u (by omega) (by omega)) ht ht hδ
      (by simpa only [mul_comm (1 / 2 : ℝ) t, mul_one_div] using hA₀) ham hfm K w
      le_rfl (by omega)
    rw [hRate K w (by omega) (by omega), pow_succ, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hq ht.le).trans (by
      rw [div_mul_cancel₀ _ ht.ne']
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) hδ)


private theorem iteratedDerivWithin_slowAffineMassTable {ι : Type*} {I : Set ℝ}
    (hI : UniqueDiffOn ℝ I) {t : ℝ} (ht : t ∈ I) (c : ℝ) (j : ℕ) (w : List ι) :
    iteratedDerivWithin j (fun s => if w.isEmpty then s - 1 - c else 0) I t =
      slowAffineMassTable t c j w := by
  cases w with
  | nil =>
    cases j with
    | zero => simp [slowAffineMassTable]
    | succ j =>
      simp only [List.isEmpty_nil, ite_true, slowAffineMassTable, Nat.succ_ne_zero, ite_false]
      have hd : EqOn (derivWithin (fun s : ℝ => s - 1 - c) I) (fun _ => 1) I := by
        intro s hs
        exact (((hasDerivWithinAt_id s I).sub_const 1).sub_const c).derivWithin (hI s hs)
      rw [iteratedDerivWithin_succ', iteratedDerivWithin_congr hd ht, iteratedDerivWithin_const]
      cases j <;> simp
  | cons i w =>
    cases j <;> simp [slowAffineMassTable]

/-- Arbitrary mixed time and rotation bounds for the finite first-order
slow comparison word system on a time region with unique derivatives.
Only the initial spatial budgets and the first-order word equations are
used. The choice `δ = ε²` gives the slow-comparison time powers, with
no assumption on second or higher velocity derivatives. -/
theorem exists_bound_iteratedDerivWithin_roundSlow_word_velocity
    (N : ℕ) {B T L₀ : ℝ} (hB : 0 ≤ B) (hT : 0 ≤ T) (hL₀ : 0 ≤ L₀) :
    ∃ C ≥ (0 : ℝ), ∀ {ι : Type*} {I : Set ℝ} (_hI : UniqueDiffOn ℝ I)
      {V U F Q : List ι → ℝ → ℝ} {δ c : ℝ} (_hδ : 0 ≤ δ)
      (_ht : ∀ t ∈ I, 0 < t ∧ δ ≤ t ∧ t ≤ T)
      (_hV : ∀ w : List ι, w.length ≤ N → ContinuousOn (V w) I)
      (_hF : ∀ w : List ι, w.length ≤ N → ContinuousOn (F w) I)
      (_hV₀ : ∀ t ∈ I, 1 / 2 ≤ V [] t)
      (_hA₀ : ∀ t ∈ I, t / 2 ≤ U [] t + (t - 1 - c))
      (_hInv : ∀ w : List ι, w.length ≤ N → ∀ t ∈ I,
        (if w.isEmpty then 1 else 0 : ℝ) = V [] t * U w t +
          ((slowWordProductRemainder w).map (fun (u, v) => V u t * U v t)).sum)
      (_hQuot : ∀ w : List ι, w.length ≤ N → ∀ t ∈ I,
        let A (v : List ι) := U v t + if v.isEmpty then t - 1 - c else 0
        F w t = A [] * Q w t +
          ((slowWordProductRemainder w).map (fun (u, v) => A u * Q v t)).sum)
      (_hRate : ∀ w : List ι, w.length ≤ N → ∀ t ∈ I,
        HasDerivWithinAt (V w) (Q w t) I t)
      (L : List (ι × ι)) (l : ι × ι → ℝ)
      (_hL : (L.map (fun ij => |l ij|)).sum ≤ L₀)
      (_hForce : ∀ w : List ι, w.length + 2 ≤ N → ∀ t ∈ I,
        HasDerivWithinAt (F w) ((L.map (fun ij => l ij * V (w ++ [ij.1, ij.2]) t)).sum) I t)
      (_hVb : ∀ w : List ι, 0 < w.length → w.length ≤ N → ∀ t ∈ I, |V w t| ≤ B * δ)
      (_hFb : ∀ w : List ι, w.length + 1 ≤ N → ∀ t ∈ I, |F w t| ≤ B * δ),
      ∀ j (w : List ι), 0 < j + w.length → j + w.length ≤ N → ∀ t ∈ I,
        |iteratedDerivWithin j (V w) I t| ≤ C * δ / t ^ j := by
  obtain ⟨C, hC, hbound⟩ := exists_slowMixedWord_velocity_bound N N hB hT hL₀
  refine ⟨C, hC, ?_⟩
  intro ι I hI V U F Q δ c hδ ht hV hF hV₀ hA₀ hInv hQuot hRate L l hL hForce hVb hFb
  let A (v : List ι) (s : ℝ) := U v s + if v.isEmpty then s - 1 - c else 0
  have hvne (t : ℝ) (htI : t ∈ I) : V [] t ≠ 0 :=
    ne_of_gt ((by norm_num : (0 : ℝ) < 1 / 2).trans_le (hV₀ t htI))
  have hane (t : ℝ) (htI : t ∈ I) : A [] t ≠ 0 :=
    ne_of_gt ((half_pos (ht t htI).1).trans_le (hA₀ t htI))
  have hVreg := contDiffOn_roundSlow_word_velocity_of_first_order hI N c hV hF hvne
    (fun t htI => by
      have hh := hane t htI
      change U [] t + (t - 1 - c) ≠ 0 at hh
      convert hh using 1
      ring) hInv hQuot hRate L l hForce
  have hUreg (j : ℕ) (w : List ι) (hw : w.length + j ≤ N) : ContDiffOn ℝ j (U w) I :=
    contDiffOn_slowWord_quotient (N := N - j) hvne
      (fun v hv => hVreg j v (by omega))
      (fun _ _ => contDiffOn_const)
      (fun v hv s hs => hInv v (by omega) s hs) w (by omega)
  have hAreg (j : ℕ) (w : List ι) (hw : w.length + j ≤ N) : ContDiffOn ℝ j (A w) I := by
    apply (hUreg j w hw).add
    change ContDiffOn ℝ j (fun s : ℝ => if w.isEmpty then s - 1 - c else 0) I
    cases w
    · simpa using ((contDiffOn_id.sub contDiffOn_const).sub contDiffOn_const :
        ContDiffOn ℝ j (fun s : ℝ => s - 1 - c) I)
    · simpa using (contDiffOn_const : ContDiffOn ℝ j (fun _ : ℝ => (0 : ℝ)) I)
  have hFreg (j : ℕ) (w : List ι) (hw : w.length + j + 1 ≤ N) :
      ContDiffOn ℝ j (F w) I := by
    cases j with
    | zero => exact contDiffOn_zero.mpr (hF w (by omega))
    | succ j =>
      have hs := contDiffOn_slowWord_list_sum (n := j) (I := I) L
        (f := fun ij t => l ij * V (w ++ [ij.1, ij.2]) t)
      refine contDiffOn_succ_of_slowWord_rate hI (hs ?_) (hForce w (by omega))
      intro ij _
      exact contDiffOn_const.mul (hVreg j _ (by
        simp only [List.length_append, List.length_cons, List.length_nil]
        omega))
  have hQreg (j : ℕ) (w : List ι) (hw : w.length + j + 1 ≤ N) : ContDiffOn ℝ j (Q w) I :=
    contDiffOn_slowWord_quotient (N := N - (j + 1)) hane
      (fun v hv => hAreg j v (by omega))
      (fun v hv => hFreg j v (by omega))
      (fun v hv s hs => hQuot v (by omega) s hs) w (by omega)
  intro j w hjp hjW t htI
  obtain ⟨htpos, hδt, htT⟩ := ht t htI
  let jet (f : List ι → ℝ → ℝ) (i : ℕ) (v : List ι) := iteratedDerivWithin i (f v) I t
  apply (le_div_iff₀ (pow_pos htpos j)).2
  have h := hbound (V := jet V) (U := jet U) (A := jet A) (F := jet F) (Q := jet Q)
    (c := c) htpos htT hδ hδt (hV₀ t htI) (hA₀ t htI)
  refine h ?_ ?_ ?_ ?_ ?_ ?_ L l hL ?_ j w (by omega) hjp hjW
  · intro i v _ hi
    change iteratedDerivWithin i (fun s => U v s +
      if v.isEmpty then s - 1 - c else 0) I t = _
    have hcd : ContDiffOn ℝ i (fun s : ℝ => if v.isEmpty then s - 1 - c else 0) I := by
      cases v
      · simpa using ((contDiffOn_id.sub contDiffOn_const).sub contDiffOn_const :
          ContDiffOn ℝ i (fun s : ℝ => s - 1 - c) I)
      · simpa using (contDiffOn_const : ContDiffOn ℝ i (fun _ : ℝ => (0 : ℝ)) I)
    rw [iteratedDerivWithin_fun_add htI hI (hUreg i v (by omega) t htI) (hcd t htI),
      iteratedDerivWithin_slowAffineMassTable hI htI c]
  · intro i v _ hi
    have hh := iteratedDerivWithin_slowMixedWord_product hI htI i v
      (g := fun w _ => if w.isEmpty then 1 else 0)
      (fun u hu => hVreg i u (by omega)) (fun u hu => hUreg i u (by omega))
      (hInv v (by omega))
    convert hh using 1
    cases i <;> cases v <;> simp [slowConstantTable, iteratedDerivWithin_const]
  · intro i v _ hi
    exact iteratedDerivWithin_slowMixedWord_product hI htI i v
      (fun u hu => hAreg i u (by omega)) (fun u hu => hQreg i u (by omega))
      (hQuot v (by omega))
  · exact fun w hp hw => hVb w hp hw t htI
  · exact fun w hw => hFb w hw t htI
  · intro i v _ hi
    change iteratedDerivWithin (i + 1) (V v) I t = iteratedDerivWithin i (Q v) I t
    rw [iteratedDerivWithin_succ']
    exact iteratedDerivWithin_congr (fun s hs =>
      (hRate v (by omega) s hs).derivWithin (hI s hs)) htI
  · intro i v _ hi
    change iteratedDerivWithin (i + 1) (F v) I t =
      (L.map (fun ij => l ij * iteratedDerivWithin i (V (v ++ [ij.1, ij.2])) I t)).sum
    rw [iteratedDerivWithin_succ', iteratedDerivWithin_congr (s := I) (x := t)
      (fun s hs => (hForce v (by omega) s hs).derivWithin (hI s hs)) htI]
    rw [iteratedDerivWithin_slowWord_list_sum hI htI L (fun ij _ =>
      contDiffOn_const.mul (hVreg i _ (by
        simp only [List.length_append, List.length_cons, List.length_nil]; omega)))]
    congr 1
    apply List.map_congr_left
    intro ij _
    exact iteratedDerivWithin_const_mul_field (l ij) (V (v ++ [ij.1, ij.2]))


end NLW
