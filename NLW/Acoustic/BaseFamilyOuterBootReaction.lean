module

public import NLW.Acoustic.BaseFamilyOuterBootGeometry
public import NLW.Acoustic.BaseFamilyOuterBootCoefficient
public import NLW.Angular.OutgoingEnergyCorrection

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Coefficients of the corrected outgoing energy

Section 4.4, (4.20) and (4.30): with `S = I + ε K` and `∂_Ω K = M - ⟨M⟩`, the term of order `ε⁻¹` of
the transport cancels the reaction and the corrected reaction form is `O(ε)`. Together with the time
coefficient this gives `BootChart.Bounds` and the time-coefficient estimates from the decomposition
(4.20) and (4.26). The control of the slow normal in the energy estimates is not derived here.
-/

public section

namespace NLW

open Filter Function MeasureTheory Set
open scoped BigOperators Topology

variable {G J ι : Type*} [Fintype ι] [Fintype J]

/-- The entries of the identity on the differentiated fields. -/
@[expose] def bootUnit [DecidableEq ι] (i k : ι) : ℝ := if i = k then 1 else 0

section Algebra

private theorem form_add_left (S S' : ι → ι → ℝ) (r : ℝ) (u v : ι → ℝ) :
    bootForm (fun i k ↦ S i k + r * S' i k) u v = bootForm S u v + r * bootForm S' u v := by
  simp only [bootForm, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

private theorem form_smul_left (S : ι → ι → ℝ) (r : ℝ) (u v : ι → ℝ) :
    bootForm (fun i k ↦ r * S i k) u v = r * bootForm S u v := by
  simp only [bootForm, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

private theorem form_sum_left (r : J → ℝ) (S : J → ι → ι → ℝ) (u v : ι → ℝ) :
    bootForm (fun i k ↦ ∑ j, r j * S j i k) u v = ∑ j, r j * bootForm (S j) u v := by
  simp only [bootForm, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm (s := (Finset.univ : Finset J))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm (s := (Finset.univ : Finset J))]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private theorem form_one [DecidableEq ι] (u v : ι → ℝ) :
    bootForm (fun i k ↦ bootUnit i k) u v = ∑ i, u i * v i := by
  simp [bootForm, bootUnit]

private theorem form_mulVec (R : ι → ι → ℝ) (u : ι → ℝ) :
    ∑ i, u i * ∑ k, R i k * u k = bootForm R u u := by
  simp only [bootForm, Finset.mul_sum, mul_assoc]

private theorem form_transpose (R : ι → ι → ℝ) (u : ι → ℝ) :
    bootForm (fun i k ↦ R k i) u u = bootForm R u u := by
  unfold bootForm
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

/-- The exact cancellation of the mean-zero reaction by the fast transport of
the correction. Here `E` is the torus mean of the symmetric reaction. -/
theorem bootReactionForm_corrected [DecidableEq ι] {ε : ℝ} (hε : ε ≠ 0) {T₀ T₁ dT : J → ℝ}
    {K E R : ι → ι → ℝ} {DK : J → ι → ι → ℝ} (W : ι → ℝ)
    (hK : ∀ i k, ∑ j, T₀ j * DK j i k =
      R i k + R k i - (∑ j, dT j) * bootUnit i k - E i k) :
    bootReactionForm (fun j ↦ T₀ j / ε + T₁ j) dT
        (fun i k ↦ bootUnit i k + ε * K i k) (fun j i k ↦ ε * DK j i k) R W =
      -bootForm E W W + ε * ((∑ j, T₁ j * bootForm (DK j) W W) +
        (∑ j, dT j) * bootForm K W W - 2 * bootForm K W fun i ↦ ∑ k, R i k * W k) := by
  have h₀ : ∑ j, T₀ j * bootForm (DK j) W W =
      2 * bootForm R W W - (∑ j, dT j) * (∑ i, W i * W i) - bootForm E W W := by
    rw [← form_sum_left]
    have e : (fun i k ↦ ∑ j, T₀ j * DK j i k) = fun i k ↦
        ((R i k + 1 * R k i) + (-(∑ j, dT j)) * bootUnit i k) + (-1) * E i k := by
      funext i k
      rw [hK]
      ring
    rw [e, form_add_left, form_add_left, form_add_left, form_one, form_transpose]
    ring
  have h₁ : ∑ j, (T₀ j / ε + T₁ j) * bootForm (fun i k ↦ ε * DK j i k) W W =
      (∑ j, T₀ j * bootForm (DK j) W W) + ε * ∑ j, T₁ j * bootForm (DK j) W W := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [form_smul_left]
    field_simp
  unfold bootReactionForm
  rw [h₁, h₀, form_add_left, form_add_left, form_one, form_one, form_mulVec]
  ring

/-- The corrected reaction form is of order `ε`, with a constant depending
only on the coefficient bound and the numbers of fields and directions. -/
theorem bootReactionForm_corrected_le [DecidableEq ι] {ε c : ℝ} (hε : 0 < ε) (hc : 0 ≤ c)
    {T₀ T₁ dT : J → ℝ} {K E R : ι → ι → ℝ} {DK : J → ι → ι → ℝ} (W : ι → ℝ)
    (hK : ∀ i k, ∑ j, T₀ j * DK j i k =
      R i k + R k i - (∑ j, dT j) * bootUnit i k - E i k)
    (hT₁ : ∀ j, |T₁ j| ≤ c) (hdT : ∀ j, |dT j| ≤ c) (hKb : ∀ i k, |K i k| ≤ c)
    (hDK : ∀ j i k, |DK j i k| ≤ c) (hR : ∀ i k, |R i k| ≤ c) (hE : ∀ i k, |E i k| ≤ c * ε) :
    let n := (Fintype.card ι : ℝ)
    let k := (Fintype.card J : ℝ)
    bootReactionForm (fun j ↦ T₀ j / ε + T₁ j) dT
        (fun i k ↦ bootUnit i k + ε * K i k) (fun j i k ↦ ε * DK j i k) R W ≤
      (n * c + 2 * (k * c * (n * c)) + 2 * (n * c * (n * c))) * ε * bootLen W ^ 2 := by
  intro n k
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hform {S : ι → ι → ℝ} {r : ℝ} (hr : 0 ≤ r) (hS : ∀ i k, |S i k| ≤ r) :
      |bootForm S W W| ≤ n * r * bootLen W ^ 2 := by
    have h := abs_bootForm_le hr hS W W
    rwa [← pow_two] at h
  have hsum : |∑ j, dT j| ≤ k * c := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ ↦ hdT j).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have b₁ := hform (mul_nonneg hc hε.le) hE
  have b₂ : |∑ j, T₁ j * bootForm (DK j) W W| ≤ k * c * (n * c) * bootLen W ^ 2 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ ↦ ?_).trans
      (b := ∑ _j : J, c * (n * c * bootLen W ^ 2)) ?_)
    · rw [abs_mul]
      exact mul_le_mul (hT₁ j) (hform hc (hDK j)) (abs_nonneg _) hc
    · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact le_of_eq (by ring)
  have b₃ : |(∑ j, dT j) * bootForm K W W| ≤ k * c * (n * c) * bootLen W ^ 2 := by
    rw [abs_mul, mul_assoc (k * c)]
    exact mul_le_mul hsum (hform hc hKb) (abs_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hc)
  have b₄ : |bootForm K W fun i ↦ ∑ k, R i k * W k| ≤ n * c * (n * c) * bootLen W ^ 2 := by
    have hlen : bootLen (fun i ↦ ∑ k, R i k * W k) ≤ n * c * bootLen W := by
      refine Real.sqrt_le_iff.mpr ⟨mul_nonneg (mul_nonneg hn hc) (bootLen_nonneg _), ?_⟩
      have hi (i : ι) : (∑ k, R i k * W k) ^ 2 ≤ n * c ^ 2 * bootLen W ^ 2 := by
        refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
        rw [sq_bootLen]
        refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        refine (Finset.sum_le_sum fun k _ ↦ sq_le_sq' (abs_le.mp (hR i k)).1
          (abs_le.mp (hR i k)).2).trans ?_
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      refine (Finset.sum_le_sum fun i _ ↦ hi i).trans ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact le_of_eq (by ring)
    have h := abs_bootForm_le hc hKb W fun i ↦ ∑ k, R i k * W k
    refine h.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlen
      (bootLen_nonneg W)) (mul_nonneg hn hc)).trans (le_of_eq (by ring)))
  rw [bootReactionForm_corrected hε.ne' W hK]
  have hin : (∑ j, T₁ j * bootForm (DK j) W W) + (∑ j, dT j) * bootForm K W W -
      2 * bootForm K W (fun i ↦ ∑ k, R i k * W k) ≤
        (2 * (k * c * (n * c)) + 2 * (n * c * (n * c))) * bootLen W ^ 2 := by
    linarith only [(abs_le.mp b₂).2, (abs_le.mp b₃).2, (abs_le.mp b₄).1]
  have h := mul_le_mul_of_nonneg_left hin hε.le
  linarith only [h, (abs_le.mp b₁).1]

end Algebra

/-- The coefficient functions of (4.20) behind a chart system: `a₁`, the background radial velocity,
`w₁` and their evolution derivatives, the correction `K` with its coordinate derivatives, the
transport `∂_Ω` and `T₁`, and the torus mean of the symmetric reaction. -/
structure BootCoefficient (G J ι : Type*) where
  a₁ : ℝ → G → ℝ
  a₁s : ℝ → G → ℝ
  U : ℝ → G → ℝ
  Us : ℝ → G → ℝ
  w : ℝ → G → ℝ
  ws : ℝ → G → ℝ
  K : ℝ → G → ι → ι → ℝ
  DK : ℝ → G → J → ι → ι → ℝ
  T₀ : J → ℝ
  T₁ : ℝ → G → J → ℝ
  mean : ℝ → G → ι → ι → ℝ

/-- The decomposition (4.20) on the disks with bounds of order one, and the time-dependent bootstrap
bounds (4.26) on `w₁` and `∂ₛ w₁`. -/
structure BootCoefficient.Represents [DecidableEq ι] (q : BootCoefficient G J ι)
    (D : BootChart G J ι) (N : ℕ) (B c ε R₀ s : ℝ) (V : ℝ → Set G) : Prop where
  time_eq : ∀ t ∈ Ioo (ε ^ 2 * R₀) s, ∀ x ∈ V t,
    D.A t x = t + ε ^ 2 * q.a₁ t x - q.w t x / (q.U t x * (q.U t x + q.w t x))
  deriv_a₁ : ∀ t ∈ Ioo (ε ^ 2 * R₀) s, ∀ x ∈ V t, HasDerivAt (q.a₁ · x) (q.a₁s t x) t
  deriv_U : ∀ t ∈ Ioo (ε ^ 2 * R₀) s, ∀ x ∈ V t, HasDerivAt (q.U · x) (q.Us t x) t
  deriv_w : ∀ t ∈ Ioo (ε ^ 2 * R₀) s, ∀ x ∈ V t, HasDerivAt (q.w · x) (q.ws t x) t
  bound_a₁ : ∀ t ∈ Ioo (ε ^ 2 * R₀) s, ∀ x ∈ V t, |q.a₁ t x| ≤ c ∧ |ε * q.a₁s t x| ≤ c
  bound_U : ∀ t ∈ Ioo (ε ^ 2 * R₀) s, ∀ x ∈ V t,
    3 / 4 ≤ q.U t x ∧ q.U t x ≤ 2 ∧ |q.Us t x| ≤ c
  boot_w : ∀ t ∈ Ioo (ε ^ 2 * R₀) s, ∀ x ∈ V t,
    |q.w t x| ≤ B * (R₀ ^ (1 / 8 : ℝ) * ε ^ 2 * (1 + Real.log (t / (ε ^ 2 * R₀))) ^ N) ∧
      |q.ws t x| ≤ B * (R₀ ^ (1 / 8 : ℝ) * ε * (1 + Real.log (t / (ε ^ 2 * R₀))) ^ N / √t)
  matrix_eq : ∀ t ∈ Icc (ε ^ 2 * R₀) s, ∀ x ∈ V t,
    D.S t x = fun i k ↦ bootUnit i k + ε * q.K t x i k
  matrix_deriv_eq : ∀ t ∈ Ioo (ε ^ 2 * R₀) s, ∀ x ∈ V t,
    D.DS t x = fun j i k ↦ ε * q.DK t x j i k
  bound_K : ∀ t ∈ Icc (ε ^ 2 * R₀) s, ∀ x ∈ V t, ∀ i k, |q.K t x i k| ≤ c
  bound_DK : ∀ t ∈ Ioo (ε ^ 2 * R₀) s, ∀ x ∈ V t, ∀ j i k, |q.DK t x j i k| ≤ c
  bound_Ss : ∀ t ∈ Ioo (ε ^ 2 * R₀) s, ∀ x ∈ V t, ∀ i k, |D.Ss t x i k| ≤ c
  transport_eq : ∀ t ∈ Ioo (ε ^ 2 * R₀) s, ∀ x ∈ V t,
    D.T t x = fun j ↦ q.T₀ j / ε + q.T₁ t x j
  bound_T₁ : ∀ t ∈ Ioo (ε ^ 2 * R₀) s, ∀ x ∈ V t, ∀ j, |q.T₁ t x j| ≤ c ∧ |D.dT t x j| ≤ c
  bound_d : ∀ t ∈ Ioo (ε ^ 2 * R₀) s, ∀ x ∈ V t, |D.d t x| ≤ 2 ∧ ∀ j, |D.dd t x j / ε| ≤ c
  bound_R : ∀ t ∈ Ioo (ε ^ 2 * R₀) s, ∀ x ∈ V t, ∀ i k, |D.R t x i k| ≤ c
  primitive : ∀ t ∈ Ioo (ε ^ 2 * R₀) s, ∀ x ∈ V t, ∀ i k,
    ∑ j, q.T₀ j * q.DK t x j i k = D.R t x i k + D.R t x k i -
      (∑ j, D.dT t x j) * bootUnit i k - q.mean t x i k
  bound_mean : ∀ t ∈ Ioo (ε ^ 2 * R₀) s, ∀ x ∈ V t, ∀ i k, |q.mean t x i k| ≤ c * ε

/-- The common coefficient constant of the energy estimates. -/
@[expose] def bootCoefficientConstant (n k c : ℝ) : ℝ :=
  2 + 2 * c + (n * c + 2 * (k * c * (n * c)) + 2 * (n * c * (n * c)))

variable [TopologicalSpace G]

omit [Fintype ι] [Fintype J] in
private theorem mass_of_interior {D : BootChart G J ι} {a b : ℝ} (hab : a < b) {H : ℝ → ℝ}
    {height : G → ℝ} (hH : ContinuousOn H (Icc a b))
    (hA : ContinuousOn (fun z : ℝ × G ↦ D.A z.1 z.2) (Icc a b ×ˢ univ))
    (h : ∀ t ∈ Ioo a b, ∀ x, H t < height x → t / 2 ≤ D.A t x ∧ D.A t x ≤ 2 * t) :
    ∀ t ∈ Icc a b, ∀ x, H t < height x → t / 2 ≤ D.A t x ∧ D.A t x ≤ 2 * t := by
  intro t ht x hx
  have : (𝓝[Ioo a b] t).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (by
    rwa [closure_Ioo hab.ne])
  have hA' : Tendsto (D.A · x) (𝓝[Ioo a b] t) (𝓝 (D.A t x)) := by
    have hs : ContinuousOn (D.A · x) (Icc a b) :=
      hA.comp (continuous_id.prodMk continuous_const).continuousOn fun r hr ↦ ⟨hr, mem_univ _⟩
    exact (hs t ht).mono_left (nhdsWithin_mono t Ioo_subset_Icc_self)
  have hid : Tendsto (fun r : ℝ ↦ r) (𝓝[Ioo a b] t) (𝓝 t) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ r in 𝓝[Ioo a b] t, r / 2 ≤ D.A r x ∧ D.A r x ≤ 2 * r := by
    have hH' := ((hH t ht).mono_left (nhdsWithin_mono t Ioo_subset_Icc_self)).eventually_lt_const hx
    filter_upwards [hH', self_mem_nhdsWithin] with r hr hr'
    exact h r hr' x hr
  exact ⟨le_of_tendsto_of_tendsto (hid.div_const 2) hA' (hev.mono fun _ hr ↦ hr.1),
    le_of_tendsto_of_tendsto hA' (hid.const_mul 2) (hev.mono fun _ hr ↦ hr.2)⟩

/-- Section 4.4, after (4.26): for `R₀` large and then `ε` small, the decomposition of the
coefficients and the bootstrap bounds (`q.Represents`), for a solution on the disks, imply
`BootChart.Bounds` and the estimates `1 / 2 ≤ Aₛ`, `t - A ≤ Q (ε² + M ε² L)`, `Aₛ - 1 ≤ Q (ε + M ε L
/ √t + M ε² L)`. The bounds on the slow normal used by the energy estimates are not derived:
`Represents` allows `T₀` to have slow components, so they are to be supplied separately. -/
theorem exists_bootCoefficient_bounds (ι J : Type*) [Fintype ι] [Fintype J] [DecidableEq ι]
    (N : ℕ) {B c : ℝ} (hB : 0 ≤ B) (hc : 0 ≤ c) :
    ∃ Q ≥ (0 : ℝ), ∃ Rmin ≥ (1 : ℝ), ∃ ε₁ > (0 : ℝ), ε₁ ≤ 1 ∧
      ∀ {ε R₀ s : ℝ}, 0 < ε → ε ≤ ε₁ → Rmin ≤ R₀ → ε ^ 2 * R₀ < s → s ≤ 3 / 2 →
      ∀ {G : Type*} [TopologicalSpace G] [Add G] {D : BootChart G J ι} {q : BootCoefficient G J ι}
        {γ : J → ℝ → G} {η : J → Fin 2 → ℝ} {m : ℝ} {H : ℝ → ℝ} {height : G → ℝ},
      ContinuousOn H (Icc (ε ^ 2 * R₀) s) →
      D.IsSolution γ η ε m (ε ^ 2 * R₀) s (fun t ↦ {x | H t < height x}) →
      q.Represents D N B c ε R₀ s (fun t ↦ {x | H t < height x}) →
      D.Bounds ε (bootCoefficientConstant (Fintype.card ι) (Fintype.card J) c) (ε ^ 2 * R₀) s
          (fun t ↦ {x | H t < height x}) ∧
        ∀ t ∈ Ioo (ε ^ 2 * R₀) s, ∀ x, H t < height x →
          let L := (1 + Real.log (t / (ε ^ 2 * R₀))) ^ N
          let M := R₀ ^ (1 / 8 : ℝ)
          1 / 2 ≤ D.As t x ∧ t - D.A t x ≤ Q * (ε ^ 2 + M * ε ^ 2 * L) ∧
            D.As t x - 1 ≤ Q * (ε + M * ε * L / √t + M * ε ^ 2 * L) := by
  obtain ⟨Q, hQ, Rmin, hRmin, ε₁, hε₁, htime⟩ := exists_boot_time_coefficient_bounds N hB hc
  set n := (Fintype.card ι : ℝ)
  set k := (Fintype.card J : ℝ)
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hk : 0 ≤ k := Nat.cast_nonneg _
  refine ⟨Q, hQ, Rmin, hRmin, min (min ε₁ 1) (1 / (2 * (n * c + 1))), by positivity,
    (min_le_left _ _).trans (min_le_right _ _), ?_⟩
  intro ε R₀ s hε hε' hR hs hs' G _ _ D q γ η m H height hH hsol hq
  have hεt : ε ≤ ε₁ := hε'.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hε1 : ε ≤ 1 := hε'.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hεn : ε * (n * c) ≤ 1 / 2 := by
    have h := (le_div_iff₀ (by positivity : 0 < 2 * (n * c + 1))).mp
      (hε'.trans (min_le_right _ _))
    linarith only [h, hε]
  let r := n * c + 2 * (k * c * (n * c)) + 2 * (n * c * (n * c))
  have hr : 0 ≤ r := by dsimp only [r]; positivity
  have hconst : bootCoefficientConstant n k c = 2 + 2 * c + r := rfl
  have hinner (t : ℝ) (ht : t ∈ Ioo (ε ^ 2 * R₀) s) (x : G) (hx : H t < height x) :
      let L := (1 + Real.log (t / (ε ^ 2 * R₀))) ^ N
      let M := R₀ ^ (1 / 8 : ℝ)
      (t / 2 ≤ D.A t x ∧ D.A t x ≤ 2 * t) ∧
        1 / 2 ≤ D.As t x ∧ t - D.A t x ≤ Q * (ε ^ 2 + M * ε ^ 2 * L) ∧
          D.As t x - 1 ≤ Q * (ε + M * ε * L / √t + M * ε ^ 2 * L) := by
    intro L M
    obtain ⟨hU₀, hU₂, hU'⟩ := hq.bound_U t ht x hx
    obtain ⟨As, hAs, h₁, h₂, h₃, h₄, h₅⟩ := htime hε hεt hR ht.1.le (ht.2.le.trans hs')
      (hq.deriv_a₁ t ht x hx) (hq.deriv_U t ht x hx) (hq.deriv_w t ht x hx)
      (hq.bound_a₁ t ht x hx).1 (hq.bound_a₁ t ht x hx).2 hU₀ hU₂ hU'
      (hq.boot_w t ht x hx).1 (hq.boot_w t ht x hx).2
    -- The disks are open in time, so the formula for `A` may be differentiated.
    have hnear : ∀ᶠ τ in 𝓝 t, D.A τ x = τ + ε ^ 2 * q.a₁ τ x -
        q.w τ x / (q.U τ x * (q.U τ x + q.w τ x)) := by
      have hHt := (hH.continuousAt (Icc_mem_nhds ht.1 ht.2)).eventually_lt_const hx
      filter_upwards [hHt, Ioo_mem_nhds ht.1 ht.2] with τ hτ hτ'
      exact hq.time_eq τ hτ' x hτ
    have hAs' : D.As t x = As :=
      (hsol.time_A t ht x).unique (hAs.congr_of_eventuallyEq hnear)
    rw [hAs', hq.time_eq t ht x hx]
    exact ⟨⟨h₁, h₂⟩, h₃, h₄, h₅⟩
  refine ⟨⟨mass_of_interior hs hH hsol.cont_A fun t ht x hx ↦ (hinner t ht x hx).1,
    ?_, ?_, ?_, ?_, ?_⟩, fun t ht x hx ↦ (hinner t ht x hx).2⟩
  · intro t ht x hx u
    have h := outgoingQuadraticForm_identity_add_smul_bounds hε.le hc
      (K := Matrix.of (q.K t x)) (hq.bound_K t ht x hx) hεn u
    have e : outgoingQuadraticForm (1 + ε • Matrix.of (q.K t x)) u = bootForm (D.S t x) u u := by
      rw [hq.matrix_eq t ht x hx]
      simp only [outgoingQuadraticForm, bootForm, bootUnit, Matrix.add_apply, Matrix.smul_apply,
        Matrix.one_apply, Matrix.of_apply, smul_eq_mul]
    rw [e] at h
    exact ⟨by linarith only [h.1], h.2⟩
  · intro t ht x hx i l
    rw [hconst]
    refine ⟨?_, (hq.bound_Ss t ht x hx i l).trans (by linarith only [hc, hr])⟩
    rw [hq.matrix_eq t (Ioo_subset_Icc_self ht) x hx]
    refine (abs_add_le _ _).trans ?_
    have h₁ : |bootUnit i l| ≤ 1 := by
      unfold bootUnit
      split_ifs <;> norm_num
    have h₂ : |ε * q.K t x i l| ≤ c := by
      rw [abs_mul, abs_of_pos hε]
      exact (mul_le_mul hε1 (hq.bound_K t (Ioo_subset_Icc_self ht) x hx i l) (abs_nonneg _)
        zero_le_one).trans_eq (one_mul c)
    linarith only [h₁, h₂, hc, hr]
  · intro t ht x hx j
    rw [hconst]
    exact ((hq.bound_d t ht x hx).2 j).trans (by linarith only [hc, hr])
  · intro t ht x hx j i l
    rw [hconst, hq.matrix_deriv_eq t ht x hx]
    have e : D.d t x / ε * (ε * q.DK t x j i l) = D.d t x * q.DK t x j i l := by
      field_simp
    change |D.d t x / ε * (ε * q.DK t x j i l)| ≤ _
    rw [e, abs_mul]
    have h := mul_le_mul (hq.bound_d t ht x hx).1 (hq.bound_DK t ht x hx j i l) (abs_nonneg _)
      zero_le_two
    linarith only [h, hr]
  · intro t ht x hx
    rw [hconst, hq.matrix_eq t (Ioo_subset_Icc_self ht) x hx, hq.matrix_deriv_eq t ht x hx,
      hq.transport_eq t ht x hx]
    have h := bootReactionForm_corrected_le hε hc (D.W t x) (hq.primitive t ht x hx)
      (fun j ↦ (hq.bound_T₁ t ht x hx j).1) (fun j ↦ (hq.bound_T₁ t ht x hx j).2)
      (hq.bound_K t (Ioo_subset_Icc_self ht) x hx) (hq.bound_DK t ht x hx)
      (hq.bound_R t ht x hx) (hq.bound_mean t ht x hx)
    refine h.trans ?_
    change r * ε * _ ≤ (2 + 2 * c + r) * ε * _
    have h₀ : 0 ≤ (2 + 2 * c) * ε * bootLen (D.W t x) ^ 2 := by positivity
    linarith only [h₀]

end NLW
