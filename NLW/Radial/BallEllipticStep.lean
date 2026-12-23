module

public import NLW.Radial.BallEllipticCutoff

import all NLW.Radial.PhysicalBallSobolevBootstrap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Leibniz and commutator estimates for differentiated equations

Section 5.5 (the elliptic part of (5.44)). On one compact set of a ball chart, with `L²` norms:
bounds for the frame derivatives of sums and of products with coefficients, a bound for the Leibniz
terms in which a derivative falls on the coefficient, and the bound of the principal part applied to
a word `w` of derivatives of `u` by the word applied to the principal part plus `#ι 2 ^ |w| Λ A`.
Here the coefficients have derivatives through order `|w|` at most `Λ` on the set and `u` has
derivatives through order `|w| + 1` at most `A` in `L²`. No ellipticity, no Hessian estimate and no
estimate on nested balls is proved here.
-/

public section

open MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace

namespace NLW

/-- The fixed orthonormal directions of a ball chart. -/
@[expose] noncomputable def ballFrame (i : Fin 3) : Space := EuclideanSpace.basisFun (Fin 3) ℝ i

theorem norm_ballFrame (i : Fin 3) : ‖ballFrame i‖ = 1 :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.1 i

/-- The derivatives of order at most `n` along the frame are bounded by `A` in
`L²` of a chart set. -/
@[expose] def BallJetLe (S : Set Space) (n : ℕ) (u : Space → ℂ) (A : ℝ) : Prop :=
  ∀ w : List (Fin 3), w.length ≤ n → ballChartL2Norm S (ballChartJet (w.map ballFrame) u) ≤ A

/-- The derivatives of order at most `n` of a coefficient along the frame are
bounded by `Λ` on a chart set. -/
@[expose] def BallCoeffLe (S : Set Space) (n : ℕ) (a : Space → ℝ) (Λ : ℝ) : Prop :=
  ∀ w : List (Fin 3), w.length ≤ n → ∀ x ∈ S,
    ‖ballChartJet (w.map ballFrame) (fun y => (a y : ℂ)) x‖ ≤ Λ

theorem BallJetLe.mono {S T : Set Space} (hT : IsCompact T) (hST : S ⊆ T) {n k : ℕ} (hk : k ≤ n)
    {u : Space → ℂ} (hu : ContDiff ℝ ∞ u) {A B : ℝ} (hAB : A ≤ B) (h : BallJetLe T n u A) :
    BallJetLe S k u B := fun w hw =>
  (ballChartL2Norm_mono hT hST Subset.rfl (contDiff_ballChartJet _ hu).continuous).trans
    ((h w (hw.trans hk)).trans hAB)

/-- The derivatives of a derivative along the frame. -/
theorem BallJetLe.derivative {S : Set Space} {n : ℕ} {u : Space → ℂ} (hu : ContDiff ℝ ∞ u) {A : ℝ}
    (h : BallJetLe S (n + 1) u A) (i : Fin 3) :
    BallJetLe S n (ballChartDerivative (ballFrame i) u) A := fun w hw => by
  rw [ballChartJet_derivative_comm _ _ hu]
  exact h (i :: w) (Nat.succ_le_succ hw)

section Norm

variable {S : Set Space} (hS : IsCompact S)
include hS

theorem ballChartL2Norm_add_le {u v : Space → ℂ} (hu : Continuous u) (hv : Continuous v) :
    ballChartL2Norm S (u + v) ≤ ballChartL2Norm S u + ballChartL2Norm S v :=
  toReal_eLpNorm_add_le (memLp_ballChart_of_isCompact hS hu) (memLp_ballChart_of_isCompact hS hv)

theorem ballChartL2Norm_sum_le {ι : Type*} (s : Finset ι) (f : ι → Space → ℂ)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    ballChartL2Norm S (∑ i ∈ s, f i) ≤ ∑ i ∈ s, ballChartL2Norm S (f i) :=
  toReal_eLpNorm_sum_le s f fun i hi => memLp_ballChart_of_isCompact hS (hf i hi)

theorem ballChartL2Norm_mul_le {a u : Space → ℂ} {Λ : ℝ} (hΛ : 0 ≤ Λ) (ha : Continuous a)
    (hu : Continuous u) (h : ∀ x ∈ S, ‖a x‖ ≤ Λ) :
    ballChartL2Norm S (a * u) ≤ Λ * ballChartL2Norm S u := by
  have hp := memLp_ballChart_of_isCompact hS hu
  have h₁ : eLpNorm (a * u) 2 (volume.restrict S) ≤
      ENNReal.ofReal Λ * eLpNorm u 2 (volume.restrict S) := by
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (ha.mul hu).aestronglyMeasurable ?_ 2
    filter_upwards [ae_restrict_mem hS.measurableSet] with x hx
    rw [Pi.mul_apply, norm_mul]
    exact mul_le_mul_of_nonneg_right (h x hx) (norm_nonneg _)
  have h₂ := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hp.eLpNorm_ne_top) h₁
  simpa only [ballChartL2Norm, ENNReal.toReal_mul, ENNReal.toReal_ofReal hΛ] using h₂

theorem ballChartL2Norm_listSum_le {β : Type*} (l : List β) (f : β → Space → ℂ) {B : ℝ}
    (hf : ∀ b ∈ l, ContDiff ℝ ∞ (f b)) (h : ∀ b ∈ l, ballChartL2Norm S (f b) ≤ B) :
    ballChartL2Norm S (l.map f).sum ≤ l.length * B := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.sum_nil, List.length_nil, Nat.cast_zero, zero_mul]
    exact (by simp [ballChartL2Norm] : ballChartL2Norm S 0 = 0).le
  | cons b l ih =>
    have hl : Continuous (l.map f).sum := (contDiff_ballChart_listSum _ fun v hv => by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hv
      exact hf c (List.mem_cons_of_mem _ hc)).continuous
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul,
      one_mul, add_comm (_ * B)]
    exact (ballChartL2Norm_add_le hS (hf b List.mem_cons_self).continuous hl).trans
      (add_le_add (h b List.mem_cons_self) (ih (fun c hc => hf c (List.mem_cons_of_mem _ hc))
        fun c hc => h c (List.mem_cons_of_mem _ hc)))

end Norm

/-- The Leibniz terms of a word in the frame come from words in the frame. -/
private theorem leibnizRemainder_map {X Y : Type*} (f : X → Y) (w : List X) :
    ballChartLeibnizRemainder (w.map f) =
      (ballChartLeibnizRemainder w).map fun v => (v.1.map f, v.2.map f) := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    simp only [List.map_cons, ballChartLeibnizRemainder, ih, List.map_append, List.map_map,
      List.map_nil]
    rfl

private theorem length_leibnizRemainder {X : Type*} (w : List X) :
    (ballChartLeibnizRemainder w).length + 1 = 2 ^ w.length := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    simp only [ballChartLeibnizRemainder, List.length_cons, List.length_append, List.length_map]
    rw [pow_succ, ← ih]
    ring

private theorem contDiff_coe {a : Space → ℝ} (ha : ContDiff ℝ ∞ a) :
    ContDiff ℝ ∞ fun x => (a x : ℂ) := Complex.ofRealCLM.contDiff.comp ha

/-- The Leibniz terms with at least one derivative on the coefficient. -/
theorem ballChartL2Norm_leibniz_le {S : Set Space} (hS : IsCompact S) {a : Space → ℝ}
    {u : Space → ℂ} (ha : ContDiff ℝ ∞ a) (hu : ContDiff ℝ ∞ u) {w : List (Fin 3)}
    {Λ A : ℝ} (hΛ : 0 ≤ Λ) (hA : 0 ≤ A) (haΛ : BallCoeffLe S w.length a Λ)
    (huA : ∀ v : List (Fin 3), v.length < w.length →
      ballChartL2Norm S (ballChartJet (v.map ballFrame) u) ≤ A) :
    ballChartL2Norm S ((ballChartLeibnizRemainder (w.map ballFrame)).map fun v =>
      ballChartJet v.1 (fun x => (a x : ℂ)) * ballChartJet v.2 u).sum ≤ 2 ^ w.length * (Λ * A) := by
  rw [leibnizRemainder_map, List.map_map]
  refine (ballChartL2Norm_listSum_le hS (B := Λ * A) _ _ (fun v _ => ?_) fun v hv => ?_).trans ?_
  · exact (contDiff_ballChartJet _ (contDiff_coe ha)).mul (contDiff_ballChartJet _ hu)
  · obtain ⟨h₁, h₂⟩ := ballChartLeibnizRemainder_orders hv
    exact (ballChartL2Norm_mul_le hS hΛ (contDiff_ballChartJet _ (contDiff_coe ha)).continuous
      (contDiff_ballChartJet _ hu).continuous (haΛ v.1 (by omega))).trans
        (mul_le_mul_of_nonneg_left (huA v.2 (by omega)) hΛ)
  · refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hΛ hA)
    have h := length_leibnizRemainder w
    exact_mod_cast (by omega : (ballChartLeibnizRemainder w).length ≤ 2 ^ w.length)

private theorem contDiff_leibniz_sum {a : Space → ℝ} {u : Space → ℂ} (ha : ContDiff ℝ ∞ a)
    (hu : ContDiff ℝ ∞ u) (ps : List Space) :
    ContDiff ℝ ∞ ((ballChartLeibnizRemainder ps).map fun v =>
      ballChartJet v.1 (fun x => (a x : ℂ)) * ballChartJet v.2 u).sum :=
  contDiff_ballChart_listSum _ fun v hv => by
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hv
    exact (contDiff_ballChartJet _ (contDiff_coe ha)).mul (contDiff_ballChartJet _ hu)

/-- The derivatives of a product with a coefficient. -/
theorem BallJetLe.coeff_mul {S : Set Space} (hS : IsCompact S) {a : Space → ℝ}
    {u : Space → ℂ} (ha : ContDiff ℝ ∞ a) (hu : ContDiff ℝ ∞ u) {n : ℕ} {Λ A : ℝ} (hΛ : 0 ≤ Λ)
    (hA : 0 ≤ A) (haΛ : BallCoeffLe S n a Λ) (huA : BallJetLe S n u A) :
    BallJetLe S n ((fun x => (a x : ℂ)) * u) (2 * 2 ^ n * (Λ * A)) := by
  intro w hw
  have hac := contDiff_coe ha
  have h₀ : ∀ x ∈ S, ‖(a x : ℂ)‖ ≤ Λ := haΛ [] (Nat.zero_le _)
  have hΛA := mul_nonneg hΛ hA
  have hp : (2 : ℝ) ^ w.length ≤ 2 ^ n := pow_le_pow_right₀ one_le_two hw
  have h1 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ one_le_two
  rw [ballChartJet_mul _ hac hu]
  refine (ballChartL2Norm_add_le hS (hac.continuous.mul (contDiff_ballChartJet _ hu).continuous)
    (contDiff_leibniz_sum ha hu _).continuous).trans ?_
  have h₁ : ballChartL2Norm S ((fun x => (a x : ℂ)) * ballChartJet (w.map ballFrame) u) ≤ Λ * A :=
    (ballChartL2Norm_mul_le hS hΛ hac.continuous (contDiff_ballChartJet _ hu).continuous h₀).trans
      (mul_le_mul_of_nonneg_left (huA w hw) hΛ)
  have h₂ := ballChartL2Norm_leibniz_le hS ha hu (w := w) hΛ hA
    (fun v hv => haΛ v (hv.trans hw)) fun v hv => huA v (hv.le.trans hw)
  have h₃ : Λ * A ≤ 2 ^ n * (Λ * A) := le_mul_of_one_le_left hΛA h1
  have h₄ : 2 ^ w.length * (Λ * A) ≤ 2 ^ n * (Λ * A) := mul_le_mul_of_nonneg_right hp hΛA
  linarith only [h₁, h₂, h₃, h₄]

/-- The derivatives of a sum. -/
theorem BallJetLe.add {S : Set Space} (hS : IsCompact S) {u v : Space → ℂ} (hu : ContDiff ℝ ∞ u)
    (hv : ContDiff ℝ ∞ v) {n : ℕ} {A B : ℝ} (h : BallJetLe S n u A) (h' : BallJetLe S n v B) :
    BallJetLe S n (u + v) (A + B) := by
  intro w hw
  have he : ballChartJet (w.map ballFrame) (u + v) =
      ballChartJet (w.map ballFrame) u + ballChartJet (w.map ballFrame) v := by
    have h := ballChartJet_sum (w.map ballFrame) (fun i : Fin 2 => if i = 0 then u else v)
      fun i => by split_ifs <;> assumption
    simpa [Fin.sum_univ_two] using h
  rw [he]
  exact (ballChartL2Norm_add_le hS (contDiff_ballChartJet _ hu).continuous
    (contDiff_ballChartJet _ hv).continuous).trans (add_le_add (h w hw) (h' w hw))

/-- The derivatives of a finite sum. -/
theorem BallJetLe.sum {S : Set Space} (hS : IsCompact S) {ι : Type*} [Fintype ι]
    {u : ι → Space → ℂ} (hu : ∀ i, ContDiff ℝ ∞ (u i)) {n : ℕ} {A : ℝ}
    (h : ∀ i, BallJetLe S n (u i) A) : BallJetLe S n (∑ i, u i) (Fintype.card ι * A) := by
  intro w hw
  rw [ballChartJet_sum _ _ hu]
  refine (ballChartL2Norm_sum_le hS _ _ fun i _ => (contDiff_ballChartJet _ (hu i)).continuous).trans
    ((Finset.sum_le_card_nsmul _ _ A fun i _ => h i w hw).trans_eq ?_)
  rw [nsmul_eq_mul, Finset.card_univ]

theorem contDiff_ballChartPrincipal {ι : Type*} [Fintype ι] {b : ι → Space → ℝ} (e d : ι → Space)
    (hb : ∀ i, ContDiff ℝ ∞ (b i)) {u : Space → ℂ} (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (ballChartPrincipal b e d u) := by
  change ContDiff ℝ ∞ fun x => ∑ i, (b i x : ℂ) *
    ballChartDerivative (e i) (ballChartDerivative (d i) u) x
  exact ContDiff.sum fun i _ => (contDiff_coe (hb i)).mul
    (contDiff_ballChartDerivative _ (contDiff_ballChartDerivative _ hu))

private theorem ballChartL2Norm_neg (S : Set Space) (u : Space → ℂ) :
    ballChartL2Norm S (-u) = ballChartL2Norm S u := by
  unfold ballChartL2Norm
  rw [eLpNorm_neg]

private theorem principal_jet_le_aux {S : Set Space} (hS : IsCompact S) {ι : Type*} [Fintype ι]
    {V W : Space → ℂ} {T : ι → Space → ℂ} (hW : Continuous W) (hT : ∀ i, Continuous (T i))
    (he : W = V + ∑ i, T i) {B : ℝ} (hB : ∀ i, ballChartL2Norm S (T i) ≤ B) :
    ballChartL2Norm S V ≤ ballChartL2Norm S W + Fintype.card ι * B := by
  have hs : Continuous (∑ i, T i) := by
    rw [show (∑ i, T i) = fun x => ∑ i, T i x from funext fun x => Finset.sum_apply _ _ _]
    exact continuous_finsetSum _ fun i _ => hT i
  have he' : V = W + -∑ i, T i := eq_add_neg_of_add_eq he.symm
  have h₁ : ballChartL2Norm S V ≤ ballChartL2Norm S W + ballChartL2Norm S (-∑ i, T i) := by
    conv_lhs => rw [he']
    exact ballChartL2Norm_add_le hS hW hs.neg
  rw [ballChartL2Norm_neg] at h₁
  have h₂ : ∑ i, ballChartL2Norm S (T i) ≤ Fintype.card ι * B := by
    refine (Finset.sum_le_card_nsmul _ _ B fun i _ => hB i).trans_eq ?_
    rw [nsmul_eq_mul, Finset.card_univ]
  exact h₁.trans (add_le_add le_rfl
    ((ballChartL2Norm_sum_le hS _ _ fun i _ => hT i).trans h₂))

/-- On a compact set, the principal part of a word `w` of derivatives of `u` is
bounded in `L²` by the word applied to the principal part plus `#ι 2 ^ |w| Λ A`, where `Λ`
bounds the derivatives of the coefficients through order `|w|` and `A` the `L²` norms of the
derivatives of `u` through order `|w| + 1`. -/
theorem ballChartL2Norm_principal_jet_le {S : Set Space} (hS : IsCompact S) {ι : Type*} [Fintype ι]
    {b : ι → Space → ℝ} (e d : ι → Fin 3) (hb : ∀ i, ContDiff ℝ ∞ (b i)) {u : Space → ℂ}
    (hu : ContDiff ℝ ∞ u) {w : List (Fin 3)} {Λ A : ℝ} (hΛ : 0 ≤ Λ) (hA : 0 ≤ A)
    (hbΛ : ∀ i, BallCoeffLe S w.length (b i) Λ) (huA : BallJetLe S (w.length + 1) u A) :
    ballChartL2Norm S (ballChartPrincipal b (fun i => ballFrame (e i)) (fun i => ballFrame (d i))
        (ballChartJet (w.map ballFrame) u)) ≤
      ballChartL2Norm S (ballChartJet (w.map ballFrame)
        (ballChartPrincipal b (fun i => ballFrame (e i)) (fun i => ballFrame (d i)) u)) +
        Fintype.card ι * (2 ^ w.length * (Λ * A)) := by
  have hD (i : ι) : ContDiff ℝ ∞ (ballChartDerivative (ballFrame (e i))
      (ballChartDerivative (ballFrame (d i)) u)) :=
    contDiff_ballChartDerivative _ (contDiff_ballChartDerivative _ hu)
  refine principal_jet_le_aux hS
    (contDiff_ballChartJet _ (contDiff_ballChartPrincipal _ _ hb hu)).continuous
    (fun i => (contDiff_leibniz_sum (hb i) (hD i) _).continuous)
    (ballChartJet_principal_eq b (fun i => ballFrame (e i)) (fun i => ballFrame (d i))
      (w.map ballFrame) hb hu) fun i => ?_
  refine ballChartL2Norm_leibniz_le hS (hb i) (hD i) hΛ hA (hbΛ i) fun v hv => ?_
  have h₁ : BallJetLe S w.length (ballChartDerivative (ballFrame (d i)) u) A := huA.derivative hu _
  have h₂ : BallJetLe S (v.length + 1) (ballChartDerivative (ballFrame (d i)) u) A :=
    fun z hz => h₁ z (hz.trans hv)
  exact h₂.derivative (contDiff_ballChartDerivative _ hu) (e i) v le_rfl

end NLW
