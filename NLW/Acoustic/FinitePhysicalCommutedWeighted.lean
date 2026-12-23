module

public import NLW.Acoustic.FinitePhysicalDiskEnergy
public import NLW.Angular.OutgoingLowEnergy
public import NLW.Angular.OutgoingHighEnergy
import all NLW.Acoustic.FinitePhysicalDiskEnergy
import all NLW.Angular.OutgoingLowEnergy
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Weighted localization of the outgoing differentiated equations

An inward cutoff can be combined with a stationary spatial weight. The
logarithmic derivative of the weight contributes to the bulk, while the
signed source and the dissipative term need not be estimated at the boundary.
-/

public section

namespace NLW

open Function MeasureTheory Set
open scoped ContDiff Matrix

local notation "X" => OuterTorus × UnitSphere
local notation "μ" => outerTransverseMeasure
local notation "L" => ShiftedAcousticTangentialLetter
local notation "flow" => finiteAcousticTangentialFlow
local notation "Vec" => Fin 6 → ℝ
local notation "Mat" => Fin 6 → Fin 6 → ℝ

/-- Section 4.4, Domains: a stationary weight on a moving disk adds only its logarithmic flux to the
bulk. The signed bulk term may contain commutator work or damping. -/
theorem finiteAcousticDisk_weighted_cutoff_energy {a b J : ℝ} {H : ℝ → ℝ}
    (hH : ContDiff ℝ 1 H) {height : X → ℝ} (hh : Continuous height)
    {hx : L → X → ℝ} (hhx : ∀ j, Continuous (hx j))
    (hflow : ∀ j s x, HasDerivAt (fun r ↦ height (flow J j r x)) (hx j (flow J j s x)) s)
    {ρ : X → ℝ} {β : L → X → ℝ} (hρ : Continuous ρ) (hρn : ∀ x, 0 ≤ ρ x)
    (hβ : ∀ j, Continuous (β j))
    (hρd : ∀ j s x, HasDerivAt (fun r ↦ ρ (flow J j r x))
      (ρ (flow J j s x) * β j (flow J j s x)) s)
    {e q B : ℝ → X → ℝ} {p d : L → ℝ → X → ℝ}
    (he : ContinuousOn (uncurry e) (Icc a b ×ˢ (univ : Set X)))
    (hq : ContinuousOn (uncurry q) (Icc a b ×ˢ (univ : Set X)))
    (htime : ∀ t ∈ Ioo a b, ∀ x, HasDerivAt (e · x) (q t x) t)
    (hp : ∀ t ∈ Ioo a b, ∀ j, Continuous (p j t))
    (hd : ∀ t ∈ Ioo a b, ∀ j, Continuous (d j t))
    (hspace : ∀ t ∈ Ioo a b, ∀ j s x,
      HasDerivAt (fun r ↦ p j t (flow J j r x)) (d j t (flow J j s x)) s)
    (hbulk : ∀ t ∈ Ioo a b, ∀ x, q t x + ∑ j, (d j t x + β j x * p j t x) ≤ B t x)
    (hB : ∀ t ∈ Ioo a b, Continuous (B t))
    (hspeed : ∀ t ∈ Ioo a b, ∀ x, H t < height x →
      ∑ j, hx j x * p j t x ≤ deriv H t * e t x)
    (k : ℕ) {t : ℝ} (ht : t ∈ Ioo a b) :
    let E := fun s ↦ ∫ x, finiteAcousticDiskCutoff k H height s x * (ρ x * e s x) ∂μ
    HasDerivAt E (deriv E t) t ∧ deriv E t ≤
      ∫ x, finiteAcousticDiskCutoff k H height t x * (ρ x * B t x) ∂μ := by
  have hρc : ContinuousOn (fun z : ℝ × X ↦ ρ z.2) (Icc a b ×ˢ (univ : Set X)) :=
    (hρ.comp continuous_snd).continuousOn
  simpa only [zero_mul, zero_add] using finiteAcousticDisk_cutoff_energy (K := 0)
    (e := fun t x ↦ ρ x * e t x) (q := fun t x ↦ ρ x * q t x)
    (p := fun j t x ↦ ρ x * p j t x)
    (d := fun j t x ↦ ρ x * (d j t x + β j x * p j t x))
    (B := fun t x ↦ ρ x * B t x) hH hh hhx hflow
    (hρc.mul he) (hρc.mul hq) (fun s hs x ↦ (htime s hs x).const_mul _)
    (fun s hs j ↦ hρ.mul (hp s hs j))
    (fun s hs j ↦ hρ.mul ((hd s hs j).add ((hβ j).mul (hp s hs j))))
    (fun s hs j r x ↦ ((hρd j r x).mul (hspace s hs j r x)).congr_deriv (by ring))
    (fun s hs x ↦ by
      simpa only [zero_mul, zero_add, mul_add, Finset.mul_sum] using
        mul_le_mul_of_nonneg_left (hbulk s hs x) (hρn x))
    (fun s hs ↦ hρ.mul (hB s hs))
    (fun s hs x hx' ↦ by
      simpa only [Finset.mul_sum, mul_left_comm _ (ρ x)] using
        mul_le_mul_of_nonneg_left (hspeed s hs x hx') (hρn x)) k ht

private theorem continuous_diskPair : Continuous (fun y : Mat × Vec × Vec ↦
    y.2.1 ⬝ᵥ (Matrix.of y.1 *ᵥ y.2.2)) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply]
  fun_prop

/-- Proposition 4.6, Step 3 of the proof: a section solving a commuted symmetric system satisfies
the weighted moving-cutoff estimate, with its commutator source retained as signed work. The
reaction matrix can include `-m Aₛ` on the velocity block. This lemma requires the commuted
equation, not an energy estimate for the section. -/
theorem finiteAcousticDisk_commuted_weighted_energy {a b J : ℝ} {H : ℝ → ℝ}
    (hH : ContDiff ℝ 1 H) {height : X → ℝ} (hh : Continuous height)
    {hx : L → X → ℝ} (hhx : ∀ j, Continuous (hx j))
    (hflow : ∀ j s x, HasDerivAt (fun r ↦ height (flow J j r x)) (hx j (flow J j s x)) s)
    {ρ : X → ℝ} {β : L → X → ℝ} (hρ : Continuous ρ) (hρn : ∀ x, 0 ≤ ρ x)
    (hβ : ∀ j, Continuous (β j))
    (hρd : ∀ j s x, HasDerivAt (fun r ↦ ρ (flow J j r x))
      (ρ (flow J j s x) * β j (flow J j s x)) s)
    {A At R : ℝ → C(X, Mat)} {S Sx : L → ℝ → C(X, Mat)}
    {u v f : ℝ → C(X, Vec)} {ux : L → ℝ → C(X, Vec)}
    (hA : ContinuousOn A (Icc a b)) (hAt : ContinuousOn At (Icc a b))
    (hu : ContinuousOn u (Icc a b)) (hv : ContinuousOn v (Icc a b))
    (hAd : ∀ t ∈ Ioo a b, ∀ x, HasDerivAt (fun r ↦ A r x) (At t x) t)
    (hud : ∀ t ∈ Ioo a b, ∀ x, HasDerivAt (fun r ↦ u r x) (v t x) t)
    (hSx : ∀ t ∈ Ioo a b, ∀ j s x, HasDerivAt (fun r ↦ S j t (flow J j r x))
      (Sx j t (flow J j s x)) s)
    (hux : ∀ t ∈ Ioo a b, ∀ j s x, HasDerivAt (fun r ↦ u t (flow J j r x))
      (ux j t (flow J j s x)) s)
    (hsym : ∀ t ∈ Ioo a b, ∀ x, (Matrix.of (A t x)).IsSymm ∧
      ∀ j, (Matrix.of (S j t x)).IsSymm)
    (heqn : ∀ t ∈ Ioo a b, ∀ x,
      Matrix.of (A t x) *ᵥ v t x + (∑ j, Matrix.of (S j t x) *ᵥ ux j t x) =
        Matrix.of (R t x) *ᵥ u t x + f t x)
    (hspeed : ∀ t ∈ Ioo a b, ∀ x, H t < height x → ∀ z : Vec,
      ∑ j, hx j x * finiteAcousticDiskDensity (S j t x) z ≤
        deriv H t * finiteAcousticDiskDensity (A t x) z)
    (n : ℕ) {t : ℝ} (ht : t ∈ Ioo a b) :
    let χ := finiteAcousticDiskCutoff n H height
    let E := fun s ↦ ∫ x, χ s x * (ρ x * finiteAcousticDiskDensity (A s x) (u s x)) ∂μ
    HasDerivAt E (deriv E t) t ∧ deriv E t ≤ ∫ x, χ t x * (ρ x *
      (finiteAcousticDiskDensity (At t x) (u t x) +
        (∑ j, (finiteAcousticDiskDensity (Sx j t x) (u t x) +
          β j x * finiteAcousticDiskDensity (S j t x) (u t x))) +
        2 * finiteAcousticDiskDensity (R t x) (u t x) + 2 * (u t x ⬝ᵥ f t x))) ∂μ := by
  let pair (M : Mat) (z w : Vec) := z ⬝ᵥ (Matrix.of M *ᵥ w)
  let e (s : ℝ) (x : X) := pair (A s x) (u s x) (u s x)
  let q (s : ℝ) (x : X) := pair (At s x) (u s x) (u s x) + 2 * pair (A s x) (u s x) (v s x)
  let p (j : L) (s : ℝ) (x : X) := pair (S j s x) (u s x) (u s x)
  let d (j : L) (s : ℝ) (x : X) := pair (Sx j s x) (u s x) (u s x) +
    2 * pair (S j s x) (u s x) (ux j s x)
  let B (s : ℝ) (x : X) := pair (At s x) (u s x) (u s x) +
    (∑ j, (pair (Sx j s x) (u s x) (u s x) + β j x * p j s x)) +
    2 * pair (R s x) (u s x) (u s x) + 2 * (u s x ⬝ᵥ f s x)
  have hc := continuous_diskPair
  have hpc {M : ℝ → C(X, Mat)} {z w : ℝ → C(X, Vec)}
      (hm : ContinuousOn M (Icc a b)) (hz : ContinuousOn z (Icc a b))
      (hw : ContinuousOn w (Icc a b)) :
      ContinuousOn (uncurry fun s x ↦ pair (M s x) (z s x) (w s x)) (Icc a b ×ˢ univ) :=
    hc.comp_continuousOn ((disk_continuousOn_eval hm).prodMk
      ((disk_continuousOn_eval hz).prodMk (disk_continuousOn_eval hw)))
  have hp' (j : L) (s : ℝ) : Continuous (p j s) := hc.comp
    ((S j s).continuous.prodMk ((u s).continuous.prodMk (u s).continuous))
  refine finiteAcousticDisk_weighted_cutoff_energy hH hh hhx hflow hρ hρn hβ hρd
    (e := e) (q := q) (p := p) (d := d) (B := B) (hpc hA hu hu)
    ((hpc hAt hu hu).add (continuousOn_const.mul (hpc hA hu hv))) ?_
    (fun s _ j ↦ hp' j s) ?_ ?_ ?_ ?_ (fun s hs x h ↦ hspeed s hs x h (u s x)) n ht
  · intro s hs x
    refine (disk_pair_hasDerivAt (hud s hs x) (hAd s hs x)).congr_deriv ?_
    rw [disk_pair_symmetric (hsym s hs x).1]
    simp only [q, pair, finiteAcousticDiskDensity]
    ring
  · intro s _ j
    exact (hc.comp ((Sx j s).continuous.prodMk ((u s).continuous.prodMk (u s).continuous))).add
      (continuous_const.mul (hc.comp ((S j s).continuous.prodMk
        ((u s).continuous.prodMk (ux j s).continuous))))
  · intro s hs j r x
    refine (disk_pair_hasDerivAt (hux s hs j r x) (hSx s hs j r x)).congr_deriv ?_
    rw [disk_pair_symmetric ((hsym s hs _).2 j)]
    simp only [d, pair, finiteAcousticDiskDensity]
    ring
  · intro s hs x
    have he := congrArg (fun y : Vec ↦ u s x ⬝ᵥ y) (heqn s hs x)
    simp only [dotProduct_add, dotProduct_sum] at he
    dsimp only [q, d, B, pair]
    simp only [add_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
    linarith only [he]
  · intro s _
    have huf : Continuous (fun x ↦ u s x ⬝ᵥ f s x) := by
      simp only [dotProduct]
      fun_prop
    exact (((hc.comp ((At s).continuous.prodMk ((u s).continuous.prodMk (u s).continuous))).add
      (continuous_finsetSum _ fun j _ ↦
        (hc.comp ((Sx j s).continuous.prodMk ((u s).continuous.prodMk (u s).continuous))).add
          ((hβ j).mul (hp' j s)))).add
      (continuous_const.mul (hc.comp ((R s).continuous.prodMk
        ((u s).continuous.prodMk (u s).continuous))))).add (continuous_const.mul huf)

/-- Section 4.4, (4.29): commuting the scalar velocity mass term with `(ε² ∂ₛ)^m` extracts exactly
`m Aₛ` times the commuted velocity. The terms with at least two derivatives on the coefficient are
kept separately. -/
theorem outgoing_scaled_time_mass_leibniz {m : ℕ} (hm : 1 ≤ m) {A w : ℝ → ℝ}
    {t ε : ℝ} (hA : ContDiffAt ℝ m A t) (hw : ContDiffAt ℝ m (deriv w) t) :
    ε ^ (2 * m) * iteratedDeriv m (fun s ↦ A s * deriv w s) t =
      A t * (ε ^ (2 * m) * iteratedDeriv (m + 1) w t) +
      (m : ℝ) * deriv A t * (ε ^ (2 * m) * iteratedDeriv m w t) +
      ε ^ (2 * m) * (∑ i ∈ (Finset.range (m + 1)).filter (2 ≤ ·),
        (m.choose i : ℝ) * iteratedDeriv i A t * iteratedDeriv (m - i) (deriv w) t) := by
  rw [iteratedDeriv_fun_mul hA hw, Finset.sum_range_succ']
  have hexpand (f : ℕ → ℝ) : (∑ i ∈ Finset.range m, f i) =
      (∑ i ∈ Finset.range (m - 1), f (i + 1)) + f 0 := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, Finset.sum_range_succ']
  rw [hexpand]
  have htail : (∑ i ∈ Finset.range (m - 1),
      (m.choose (i + 1 + 1) : ℝ) * iteratedDeriv (i + 1 + 1) A t *
        iteratedDeriv (m - (i + 1 + 1)) (deriv w) t) =
      ∑ i ∈ (Finset.range (m + 1)).filter (2 ≤ ·),
        (m.choose i : ℝ) * iteratedDeriv i A t * iteratedDeriv (m - i) (deriv w) t := by
    apply Finset.sum_bij (fun i _ ↦ i + 1 + 1)
    · intro i hi
      simp only [Finset.mem_range, Finset.mem_filter] at hi ⊢
      omega
    · intro i hi j hj hij
      omega
    · intro j hj
      simp only [Finset.mem_range, Finset.mem_filter] at hj
      exact ⟨j - 2, Finset.mem_range.mpr (by omega), by omega⟩
    · intro i hi
      rfl
  rw [htail]
  simp only [Nat.zero_add, Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one, one_mul,
    iteratedDeriv_zero, iteratedDeriv_one, Nat.sub_zero, ← iteratedDeriv_succ']
  rw [show m - 1 + 1 = m by omega]
  ring

/-- Section 4.4, (4.20): the relative mass defect from the bootstrap shrinks uniformly in the
terminal time as `R₀` grows. The power `R₀⁻⁷/⁸` comes from dividing by `s₀ = ε² R₀` and multiplying
by the factor `R₀¹/⁸` in the allowance `M_s` of Proposition 4.6. -/
theorem exists_outgoing_relative_mass_defect_bound (D : ℕ) :
    ∃ K ≥ (0 : ℝ), ∀ {ε R₀ t C A : ℝ}, 0 < ε → 1 ≤ R₀ → ε ^ 2 * R₀ ≤ t →
      0 ≤ C →
      |A - t| ≤ C * (ε ^ 2 + R₀ ^ (1 / 8 : ℝ) * ε ^ 2 *
        (1 + Real.log (t / (ε ^ 2 * R₀))) ^ D) →
      |A / t - 1| ≤ C * K * R₀ ^ (-(7 / 8) : ℝ) := by
  refine ⟨1 + logPowerConstant D, by positivity [logPowerConstant_nonneg D], ?_⟩
  intro ε R₀ t C A hε hR ht hC hA
  let a := ε ^ 2 * R₀
  let v := Real.log (t / a)
  let M := R₀ ^ (1 / 8 : ℝ)
  have hR' : 0 < R₀ := zero_lt_one.trans_le hR
  have ha : 0 < a := mul_pos (sq_pos_of_pos hε) hR'
  have ht' := ha.trans_le ht
  have hv : 0 ≤ v := Real.log_nonneg ((one_le_div ha).mpr ht)
  have hM : 1 ≤ M := Real.one_le_rpow hR (by norm_num)
  have hlog : (1 + v) ^ D * Real.exp (-v) ≤ logPowerConstant D := by
    calc
      _ ≤ (logPowerConstant D * Real.exp (v / 4)) * Real.exp (-v) :=
        mul_le_mul_of_nonneg_right (log_power_le_exp D hv) (Real.exp_nonneg _)
      _ = logPowerConstant D * Real.exp (v / 4 - v) := by
        rw [mul_assoc, ← Real.exp_add, sub_eq_add_neg]
      _ ≤ _ := mul_le_of_le_one_right (logPowerConstant_nonneg D)
        (Real.exp_le_one_iff.mpr (by linarith only [hv]))
  have he : ε ^ 2 / t = Real.exp (-v) / R₀ := by
    dsimp only [v, a]
    rw [Real.exp_neg, Real.exp_log (div_pos ht' ha)]
    field_simp
    rfl
  have hscale : M / R₀ = R₀ ^ (-(7 / 8) : ℝ) := by
    dsimp only [M]
    conv_lhs => arg 2; rw [← Real.rpow_one R₀]
    rw [← Real.rpow_sub hR']
    norm_num
  rw [show A / t - 1 = (A - t) / t by field_simp, abs_div, abs_of_pos ht']
  calc
    _ ≤ C * (ε ^ 2 + M * ε ^ 2 * (1 + v) ^ D) / t :=
      div_le_div_of_nonneg_right hA ht'.le
    _ = C * ((1 / R₀) * Real.exp (-v) + (M / R₀) * ((1 + v) ^ D * Real.exp (-v))) := by
      calc
        _ = C * (ε ^ 2 / t + M * (ε ^ 2 / t) * (1 + v) ^ D) := by ring
        _ = _ := by rw [he]; ring
    _ ≤ C * (1 * (M / R₀) + (M / R₀) * logPowerConstant D) := by
      apply mul_le_mul_of_nonneg_left _ hC
      exact add_le_add
        (mul_le_mul ((div_le_div_of_nonneg_right hM hR'.le))
          (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hv)) (Real.exp_nonneg _)
          (div_nonneg (zero_le_one.trans hM) hR'.le) |>.trans_eq (mul_comm _ _))
        (mul_le_mul_of_nonneg_left hlog (div_nonneg (zero_le_one.trans hM) hR'.le))
    _ = _ := by rw [← hscale]; ring

/-- The actual outgoing comparison forcing has only a velocity entry.
There is no inverse power of `ε` in its squared Euclidean norm. -/
theorem sum_sq_finiteAcousticPointCoefficients_outgoing_source (ε α ℓ δ γ : ℝ)
    (p : FiniteAcousticPoint) :
    (∑ i, ((finiteAcousticPointCoefficients .outgoing ε α ℓ δ γ p).2.2.2 i) ^ 2) =
      (p.speed * acousticOuterResidual α ℓ p.height δ p.prevFirst p.prevSecond) ^ 2 := by
  simp only [finiteAcousticPointCoefficients, acousticOuterSignedComparisonForcing,
    acoustic_outer_signed_comparison_source_eq, Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ,
    zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero, zero_add, Finset.sum_const_zero, neg_mul, neg_sq]

/-- Section 4.4, the known source in the differentiated equations: changing from `ε ∂ₛ` to `ε² ∂ₛ`
gains one `ε` for each time letter. -/
theorem outgoing_scaled_time_residual_le {m : ℕ} {ε C t : ℝ} {f : ℝ → ℝ}
    (hm : 1 ≤ m) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (hf : |ε ^ m * iteratedDeriv m f t| ≤ C * ε ^ 2) :
    |ε ^ (2 * m) * iteratedDeriv m f t| ≤ C * ε ^ 3 := by
  rw [two_mul, pow_add, mul_assoc, abs_mul, abs_of_nonneg (pow_nonneg hε _)]
  refine (mul_le_mul_of_nonneg_left hf (pow_nonneg hε _)).trans ?_
  have hCε : 0 ≤ C * ε ^ 2 := (abs_nonneg _).trans hf
  have hp : ε ^ m ≤ ε := by
    simpa only [pow_one] using pow_le_pow_of_le_one hε hε₁ hm
  calc
    _ ≤ ε * (C * ε ^ 2) := mul_le_mul_of_nonneg_right hp hCε
    _ = _ := by ring

/-- Section 4.4, higher radial orders: the squared differentiated forcing of size `O(ε³)`
contributes `O(ε⁶ (b-a))` to the energy plus dissipation. The differential input is the outgoing
bulk estimate *before* absorption. -/
theorem outgoing_high_energy_le_of_scaled_source {m : ℕ} {ε a b C U : ℝ}
    {E E' B w p f h : ℝ → ℝ}
    (hm : 1 ≤ m) (hab : a ≤ b) (ha : 0 ≤ a)
    (hC : 0 ≤ C) (hsmall : C * ε ≤ 1 / 16)
    (hE : ContinuousOn E (Icc a b))
    (hw : IntervalIntegrable (fun t ↦ w t ^ 2) volume a b)
    (hd : ∀ t ∈ Ioo a b, HasDerivAt E (E' t) t)
    (hB : ∀ t ∈ Ioo a b, w t ^ 2 / 4 ≤ B t)
    (hlo : ∀ t ∈ Ioo a b, (t * w t ^ 2 + p t ^ 2) / 4 ≤ E t)
    (hf : ∀ t ∈ Ioo a b, |f t| ≤ U * ε ^ 3 ∧ |h t| ≤ U * ε ^ 3)
    (hout : ∀ t ∈ Ioo a b, E' t ≤ (1 - 2 * (m : ℝ)) * B t +
      C * (t * w t ^ 2 + p t ^ 2 + w t * p t + ε * w t ^ 2 + w t * f t + p t * h t)) :
    E b + (∫ t in a..b, w t ^ 2) / 16 ≤ Real.exp ((6 * C + 16 * C ^ 2) * (b - a)) *
      (E a + (4 * C ^ 2 + C / 2) * (2 * U ^ 2 * ε ^ 6) * (b - a)) := by
  let K := 6 * C + 16 * C ^ 2
  let Q := 4 * C ^ 2 + C / 2
  let F := Q * (2 * U ^ 2 * ε ^ 6)
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
  have hF : 0 ≤ F := by dsimp only [F]; positivity
  have he := energy_add_integral_dissipation_le (D := fun t ↦ w t ^ 2 / 16)
    (G := fun _ ↦ F) hab hK hE (hw.div_const _) (continuous_const.intervalIntegrable a b)
    (fun t _ ↦ by positivity) (fun _ _ ↦ hF) hd (fun t ht ↦ by
      have hstep := outgoing_high_energy_deriv_le hm hC hsmall (hB t ht)
        (le_add_of_nonneg_left (mul_nonneg (ha.trans ht.1.le) (sq_nonneg (w t))))
        (hlo t ht) (hout t ht)
      have hf₁ := pow_le_pow_left₀ (abs_nonneg _) (hf t ht).1 2
      have hf₂ := pow_le_pow_left₀ (abs_nonneg _) (hf t ht).2 2
      rw [sq_abs] at hf₁ hf₂
      have hs : f t ^ 2 + h t ^ 2 ≤ 2 * U ^ 2 * ε ^ 6 :=
        (add_le_add hf₁ hf₂).trans_eq (by ring)
      exact hstep.trans (show K * E t + Q * (f t ^ 2 + h t ^ 2) ≤ K * E t + F from
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hs hQ)))
  simpa only [intervalIntegral.integral_div, intervalIntegral.integral_const,
    smul_eq_mul, mul_comm (b - a) F] using he

local instance : CompactSpace UnitSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)

/-- Section 4.4, approximation residual: a uniform `O(ε²)` pointwise residual costs at most `O(ε⁴
(b-a)/c)` in the weighted squared forcing budget. The spatial volume factor is the integral of the
stationary weight, not the volume of the ambient chart. -/
theorem finiteAcoustic_outgoing_weighted_residual_budget {a b ε α ℓ δ γ c U V : ℝ}
    (hab : a ≤ b) (hc : 0 < c)
    {ρ : X → ℝ} (hρ : Continuous ρ) (hρn : ∀ x, 0 ≤ ρ x)
    (hρV : (∫ x, ρ x ∂μ) ≤ V) {H : ℝ → ℝ} (hH : Continuous H)
    {height : X → ℝ} (hh : Continuous height) (n : ℕ)
    (p : ℝ → X → FiniteAcousticPoint)
    (hP : ContinuousOn (uncurry fun t x ↦ (p t x).speed *
      acousticOuterResidual α ℓ (p t x).height δ (p t x).prevFirst (p t x).prevSecond)
      (Icc a b ×ˢ (univ : Set X)))
    (hres : ∀ t ∈ Icc a b, ∀ x, |(p t x).speed *
      acousticOuterResidual α ℓ (p t x).height δ (p t x).prevFirst (p t x).prevSecond| ≤ U * ε ^ 2) :
    (∫ t in a..b, ∫ x, finiteAcousticDiskCutoff n H height t x * (ρ x *
      ((∑ i, ((finiteAcousticPointCoefficients .outgoing ε α ℓ δ γ (p t x)).2.2.2 i) ^ 2) / c)) ∂μ) ≤
      V * (U ^ 2 * ε ^ 4 / c) * (b - a) := by
  let r (t : ℝ) (x : X) := (p t x).speed *
    acousticOuterResidual α ℓ (p t x).height δ (p t x).prevFirst (p t x).prevSecond
  let χ := finiteAcousticDiskCutoff n H height
  let K := U ^ 2 * ε ^ 4 / c
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  simp_rw [sum_sq_finiteAcousticPointCoefficients_outgoing_source]
  change (∫ t in a..b, ∫ x, χ t x * (ρ x * (r t x ^ 2 / c)) ∂μ) ≤ _
  have he : ContinuousOn (uncurry fun t x ↦ ρ x * (r t x ^ 2 / c))
      (Icc a b ×ˢ (univ : Set X)) :=
    (hρ.comp continuous_snd).continuousOn.mul ((hP.pow 2).div_const c)
  have hS := disk_cutoff_continuousOn hH hh he n
  have hi : IntervalIntegrable (fun t ↦ ∫ x, χ t x * (ρ x * (r t x ^ 2 / c)) ∂μ)
      volume a b := hS.intervalIntegrable_of_Icc hab
  have hstep := intervalIntegral.integral_mono_on hab hi
    (continuous_const.intervalIntegrable a b) (g := fun _ ↦ V * K) (fun t ht ↦ by
      have hcχ : Continuous (χ t) := Real.smoothTransition.continuous.comp
        (continuous_const.mul (hh.sub continuous_const))
      have hr : Continuous (r t) := continuousOn_univ.mp (hP.uncurry_left t ht)
      calc
        (∫ x, χ t x * (ρ x * (r t x ^ 2 / c)) ∂μ) ≤ ∫ x, ρ x * K ∂μ := by
          apply integral_mono (disk_integrable (hcχ.mul (hρ.mul ((hr.pow 2).div_const c))))
            (disk_integrable (hρ.mul continuous_const))
          intro x
          have hs : r t x ^ 2 ≤ (U * ε ^ 2) ^ 2 := by
            rw [← sq_abs (r t x)]
            exact pow_le_pow_left₀ (abs_nonneg _) (hres t ht x) 2
          rw [show (U * ε ^ 2) ^ 2 = U ^ 2 * ε ^ 4 by ring] at hs
          change χ t x * (ρ x * (r t x ^ 2 / c)) ≤ ρ x * K
          refine (mul_le_of_le_one_left (mul_nonneg (hρn x)
            (div_nonneg (sq_nonneg _) hc.le)) (Real.smoothTransition.le_one _)).trans ?_
          exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hs hc.le) (hρn x)
        _ = (∫ x, ρ x ∂μ) * K := integral_mul_const _ _
        _ ≤ V * K := mul_le_mul_of_nonneg_right hρV hK)
  simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm (b - a) (V * K)] using hstep

private theorem hasDerivAt_disk_mulVec {A : ℝ → Mat} {u : ℝ → Vec} {t : ℝ}
    {A' : Mat} {u' : Vec} (hA : HasDerivAt A A' t) (hu : HasDerivAt u u' t) :
    HasDerivAt (fun s ↦ Matrix.of (A s) *ᵥ u s)
      (Matrix.of A' *ᵥ u t + Matrix.of (A t) *ᵥ u') t := by
  apply hasDerivAt_pi.mpr
  intro i
  simp only [Matrix.mulVec, Matrix.of_apply, dotProduct, Pi.add_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum (fun j _ ↦ (hasDerivAt_pi.mp (hasDerivAt_pi.mp hA i) j).mul
    (hasDerivAt_pi.mp hu j))

/-- Section 4.4, (4.29): the first scaled time commutation of an actual finite physical evolution.
The term from the derivative of the mass is moved into the reaction, rather than estimated as part
of the comparison residual. The extra time jets are required only at the point of differentiation.
-/
theorem FiniteAcousticLocalEvolution.scaled_time_commuted_equation
    {mode : FiniteGraphNormalization} {ε : ℝ} {hε : ε ≠ 0} {α ℓ δ γ J : ℝ} {Ω : ℝ × ℝ}
    {B : ℝ → C(X, FiniteAcousticBackground)} {a b c : ℝ} {k : ℕ} {g : C(X, Vec)}
    {G : List L → ℝ → C(X, Vec)} {V : ℝ → C(X, Vec)}
    (hL : FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B a b c k g G V)
    {t : ℝ} (ht : t ∈ Ioo a b) (x : X) :
    let C (s : ℝ) := finiteAcousticSectionCoefficientsOfPoint mode hε α ℓ δ γ ((B s).prodMk (G [] s))
    let S (j : L) (s : ℝ) := finiteAcousticGeneratorFlux Ω (C s).2.1 j x
    ∀ (At Rt : Mat) (St : L → Mat) (ft Vt : Vec) (Gt : L → Vec),
      HasDerivAt (fun s ↦ (C s).1 x) At t →
      HasDerivAt (fun s ↦ (C s).2.2.1 x) Rt t →
      (∀ j, HasDerivAt (S j) (St j) t) →
      HasDerivAt (fun s ↦ (C s).2.2.2 x) ft t →
      HasDerivAt (fun s ↦ V s x) Vt t →
      (∀ j, HasDerivAt (fun s ↦ G [j] s x) (Gt j) t) →
      Matrix.of ((C t).1 x) *ᵥ (ε ^ 2 • Vt) +
        (∑ j, Matrix.of (S j t) *ᵥ (ε ^ 2 • Gt j)) =
      (Matrix.of ((C t).2.2.1 x) - Matrix.of At) *ᵥ (ε ^ 2 • V t x) +
        ε ^ 2 • (Matrix.of Rt *ᵥ G [] t x + ft - ∑ j, Matrix.of (St j) *ᵥ G [j] t x) := by
  intro C S At Rt St ft Vt Gt hAt hRt hSt hft hVt hGt
  have hu := (ContinuousMap.evalCLM ℝ x).hasFDerivAt.comp_hasDerivAt t
    ((hL.2.2.2.2 t (Ioo_subset_Icc_self ht)).1.hasDerivAt (Icc_mem_nhds ht.1 ht.2))
  change HasDerivAt (fun s ↦ G [] s x) (V t x) t at hu
  have hleft := (hasDerivAt_disk_mulVec hAt hVt).fun_add (HasDerivAt.fun_sum
    (u := Finset.univ) (fun j _ ↦ hasDerivAt_disk_mulVec (hSt j) (hGt j)))
  have hright := (hasDerivAt_disk_mulVec hRt hu).add hft
  have heq := hleft.unique (hright.congr_of_eventuallyEq (by
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
    have he := ((hL.2.2.2.2 s hs).2 x).2.2
    rw [sum_physicalFlux_eq_generator] at he
    exact he))
  simp only [Finset.sum_add_distrib] at heq
  simp only [Matrix.sub_mulVec, Matrix.mulVec_smul, ← Finset.smul_sum, ← smul_add]
  congr 1
  rw [show Matrix.of ((C t).1 x) *ᵥ Vt + (∑ j, Matrix.of (S j t) *ᵥ Gt j) =
      (Matrix.of Rt *ᵥ G [] t x + Matrix.of ((C t).2.2.1 x) *ᵥ V t x + ft) -
        (Matrix.of At *ᵥ V t x + ∑ j, Matrix.of (St j) *ᵥ G [j] t x) from by
    rw [← heq]; abel]
  abel

/-- Section 4.4, zero radial order: an `O(ε²)` velocity residual gives a logarithmic normalized
forcing budget, not a uniformly small normalized budget on an order-one interval. The logarithm is
attained by a constant source of that size. -/
theorem outgoing_low_residual_budget {ε a b U : ℝ} {f : ℝ → ℝ}
    (hε : 0 < ε) (ha : 0 < a) (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hle : ∀ t ∈ Icc a b, f t ≤ U * ε ^ 2) :
    ε⁻¹ ^ 2 * (∫ t in a..b, f t / t) ≤ U * Real.log (b / a) := by
  have hc : ContinuousOn (fun t : ℝ ↦ t⁻¹) (Icc a b) :=
    continuousOn_id.inv₀ (fun _ ht ↦ (ha.trans_le ht.1).ne')
  have hfc : IntervalIntegrable (fun t ↦ f t * t⁻¹) volume a b :=
    (hf.mul hc).intervalIntegrable_of_Icc hab
  have hi := intervalIntegral.integral_mono_on hab hfc
    ((hc.const_mul (U * ε ^ 2)).intervalIntegrable_of_Icc hab) (fun t ht ↦
      mul_le_mul_of_nonneg_right (hle t ht) (inv_nonneg.mpr (ha.le.trans ht.1)))
  rw [intervalIntegral.integral_const_mul, integral_inv_of_pos ha (ha.trans_le hab)] at hi
  simp only [div_eq_mul_inv]
  refine (mul_le_mul_of_nonneg_left hi (sq_nonneg _)).trans_eq ?_
  field_simp

/-- Section 4.4, (4.20): the reciprocal velocity correction to the leading outgoing scalar mass is
Lipschitz on the positive velocity range. -/
theorem outgoing_mass_sub_time_le {ε t a R w C D : ℝ}
    (hR : 1 / 2 ≤ R) (hwR : 1 / 2 ≤ R + w)
    (ha : |a| ≤ C) (hw : |w| ≤ D) :
    |(t + ε ^ 2 * a - w / (R * (R + w))) - t| ≤ ε ^ 2 * C + 4 * D := by
  rw [show t + ε ^ 2 * a - w / (R * (R + w)) - t =
    ε ^ 2 * a - w / (R * (R + w)) by ring]
  have hp : (1 : ℝ) / 4 ≤ R * (R + w) := calc
    _ = (1 / 2) * (1 / 2) := by norm_num
    _ ≤ _ := mul_le_mul hR hwR (by norm_num) (by linarith only [hR])
  have hpos : 0 < R * (R + w) := (by norm_num : (0 : ℝ) < 1 / 4).trans_le hp
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (sq_nonneg ε), abs_div, abs_of_pos hpos]
  refine add_le_add (mul_le_mul_of_nonneg_left ha (sq_nonneg ε)) ((div_le_iff₀ hpos).2 ?_)
  calc
    |w| ≤ D := hw
    _ = (4 * D) * (1 / 4) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hp (mul_nonneg (by norm_num) ((abs_nonneg _).trans hw))

/-- The fixed-parameter continuation budget with an additive unit already
limits the horizon at zero initial energy. Smallness of the forcing cannot
by itself remove this necessary condition on that budget. -/
theorem outward_horizon_lt_of_unit_energy_budget {C a b E cap : ℝ}
    (hE : 0 ≤ E) (hbudget : (1 + E) * Real.exp (C * (b - a)) < 1 + cap) :
    C * (b - a) < Real.log (1 + cap) := by
  have h := (le_mul_of_one_le_left (Real.exp_nonneg (C * (b - a)))
    (le_add_of_nonneg_right hE)).trans_lt hbudget
  exact (Real.lt_log_iff_exp_lt (Real.exp_pos _ |>.trans h)).mpr h

end NLW
