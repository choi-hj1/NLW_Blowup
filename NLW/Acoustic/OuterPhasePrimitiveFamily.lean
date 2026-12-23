module

public import NLW.Acoustic.OuterPhasePrimitiveWave
public import NLW.Acoustic.OuterPhaseExpandTerm
public import NLW.Acoustic.OuterPhasePrimitive
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The primitive of a family of waves

Theorem 2. The leading waves of one side are given by profiles `Fᵢ(κ, J y, ϑ)` and phases `φᵢ(Θ, κ,
y)` with the constant frequencies `nᵢ / ε` along the clock and the frequencies `mᵢ(κ) / ε` in `κ`.
The function `Σ ε 2 σ(κ) (mᵢ(κ)² / nᵢ) ∂_ϑ Fᵢ` of the time angles, of `κ` and of the direction is
defined on the whole space. Near a point only the waves of a finite set `s` enter, and its bounds
are those of the waves in `s`. The number of all waves does not enter. -/

public section

noncomputable section

open Filter Set
open scoped BigOperators ContDiff InnerProductSpace Topology

namespace NLW

local notation "Profile" => ℝ × ℝ × Space
local notation "Angles" => ℝ × ℝ
local notation "Seed" => Angles × ℝ × Space

/-- The function `Z_*` of one side: the sum over all waves `i` of
`ε 2 σ(κ) (mᵢ(κ)² / nᵢ) ∂_ϑ Fᵢ(κ, J y, φᵢ)`. -/
@[expose] def outerPhasePrimitiveSum {ι : Type*} [Fintype ι] (J ε : ℝ) (σ : ℝ → ℝ) (n : ι → ℝ)
    (m : ι → ℝ → ℝ) (F : ι → ℝ × Space × ℝ → ℝ) (φ : ι → Seed → ℝ) (x : Seed) : ℝ :=
  ∑ i, ε * (2 * σ x.2.1 * (m i x.2.1 ^ 2 / n i) *
    deriv (fun z ↦ F i (x.2.1, J • x.2.2, z)) (φ i x))

/-- The waves of a family at the point `(θ, κ, y)`: those in `s` are regular, satisfy the bounds
`OuterPhaseTermBound` with the constant `K` and the sizes `OuterPhaseWaveSize` with the numbers `c`,
`Λ`, `M`, `δ`, have the frequencies `n`, `m(κ)` with `|nᵢ| ≥ 1 / c` and `|mᵢ'| ≤ K`, and all others
vanish near the point. -/
structure OuterPhaseActiveWaves {ι : Type*} (J ε K c Λ M δ : ℝ) (rate : Angles) (n : ι → ℝ)
    (m : ι → ℝ → ℝ) (F : ι → ℝ × Space × ℝ → ℝ) (φ : ι → Seed → ℝ) (θ : Angles) (κ : ℝ) (y : UnitSphere)
    (s : Finset ι) : Prop where
  profile : ∀ i ∈ s, ContDiffAt ℝ 2 (F i) (κ, J • (y : Space), φ i (θ, κ, (y : Space)))
  phase : ∀ i ∈ s, ContDiffAt ℝ 1 (φ i) (θ, κ, (y : Space))
  bound : ∀ i ∈ s, OuterPhaseTermBound J ε K (outerPhaseExpandTerm J (F i))
    (rayGeomSlice rate θ (φ i)) (0, κ, (y : Space))
  waves : OuterPhaseWaveSize c Λ M δ s fun i ↦ outerPhaseWaveAt J ε (outerPhaseExpandTerm J (F i))
    (rayGeomSlice rate θ (φ i)) (0, κ, (y : Space))
  slope : ∀ i ∈ s, (outerPhaseWaveAt J ε (outerPhaseExpandTerm J (F i))
    (rayGeomSlice rate θ (φ i)) (0, κ, (y : Space))).slope = n i
  radial : ∀ i ∈ s, (outerPhaseWaveAt J ε (outerPhaseExpandTerm J (F i))
    (rayGeomSlice rate θ (φ i)) (0, κ, (y : Space))).radial = m i κ
  frequency : ∀ i ∈ s, ContDiffAt ℝ 1 (m i) κ ∧ |deriv (m i) κ| ≤ K
  slope_lower : ∀ i ∈ s, 1 / c ≤ |n i|
  inactive : ∀ i ∉ s, ∀ᶠ q : ℝ × Space in 𝓝 (κ, J • (y : Space)), ∀ z, F i (q.1, q.2, z) = 0

variable {ι : Type*} [Fintype ι] {J ε K c Λ M δ : ℝ} {rate θ : Angles} {n : ι → ℝ} {m : ι → ℝ → ℝ}
  {F : ι → ℝ × Space × ℝ → ℝ} {φ : ι → Seed → ℝ} {κ : ℝ} {y : UnitSphere} {s : Finset ι} {σ : ℝ → ℝ}

omit [Fintype ι] in
/-- The derivative of a profile in the phase through the profile of the term. -/
private theorem deriv_eq_fderiv_term {q : Profile} {z : ℝ} {i : ι}
    (h : DifferentiableAt ℝ (outerPhaseExpandTerm J (F i)) (q, z)) :
    deriv (fun z ↦ F i (q.2.1, J • q.2.2, z)) z =
      fderiv ℝ (outerPhaseExpandTerm J (F i)) (q, z) (0, 1) := by
  have hl : HasDerivAt (fun z : ℝ ↦ ((q, z) : Profile × ℝ)) (0, 1) z :=
    (hasDerivAt_const z q).prodMk (hasDerivAt_id z)
  exact (h.hasFDerivAt.comp_hasDerivAt z hl).deriv

/-- Near the point the function of the family is the sum over the active waves. -/
theorem OuterPhaseActiveWaves.eventually_sum
    (h : OuterPhaseActiveWaves J ε K c Λ M δ rate n m F φ θ κ y s) :
    rayGeomSlice rate θ (outerPhasePrimitiveSum J ε σ n m F φ) =ᶠ[𝓝 (0, κ, (y : Space))]
      fun q ↦ ∑ i ∈ s, ε * outerPhaseProfile
        (outerPhasePrimitiveProfile σ (n i) (m i) (outerPhaseExpandTerm J (F i)))
          (rayGeomSlice rate θ (φ i)) q := by
  classical
  set p : Profile := (0, κ, (y : Space)) with hp
  have h₁ : ∀ᶠ q in 𝓝 p, ∀ i ∈ s, DifferentiableAt ℝ (outerPhaseExpandTerm J (F i))
      (q, rayGeomSlice rate θ (φ i) q) := by
    rw [Filter.eventually_all_finset]
    intro i hi
    have hc : ContinuousAt (fun q ↦ (q, rayGeomSlice rate θ (φ i) q)) p :=
      continuousAt_id.prodMk ((h.bound i hi).phase.continuousAt)
    exact (hc.eventually ((h.bound i hi).profile.eventually (by simp))).mono fun q hq ↦
      hq.differentiableAt (by simp)
  have h₂ : ∀ᶠ q : Profile in 𝓝 p, ∀ i ∉ s, ∀ z, F i (q.2.1, J • q.2.2, z) = 0 := by
    have hc : ContinuousAt (fun q : Profile ↦ (q.2.1, J • q.2.2)) p := by fun_prop
    refine eventually_all.mpr fun i ↦ ?_
    by_cases hi : i ∈ s
    · exact Eventually.of_forall fun q hn ↦ absurd hi hn
    · exact (hc.eventually (h.inactive i hi)).mono fun q hq _ ↦ hq
  filter_upwards [h₁, h₂] with q hq₁ hq₂
  change ∑ i, ε * (2 * σ q.2.1 * (m i q.2.1 ^ 2 / n i) *
    deriv (fun z ↦ F i (q.2.1, J • q.2.2, z)) (rayGeomSlice rate θ (φ i) q)) = _
  rw [← Finset.sum_subset (Finset.subset_univ s) fun i _ hi ↦ ?_]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [deriv_eq_fderiv_term (hq₁ i hi)]
    rfl
  · have h₃ : (fun z ↦ F i (q.2.1, J • q.2.2, z)) = fun _ ↦ 0 := funext (hq₂ i hi)
    rw [h₃, deriv_const, mul_zero, mul_zero]

/-- The function of a family of waves has one continuous derivative. -/
theorem OuterPhaseActiveWaves.contDiffAt
    (h : OuterPhaseActiveWaves J ε K c Λ M δ rate n m F φ θ κ y s) (hσ : ContDiff ℝ ∞ σ) :
    ContDiffAt ℝ 1 (outerPhasePrimitiveSum J ε σ n m F φ) (θ, κ, (y : Space)) := by
  classical
  refine ContDiffAt.sum fun i _ ↦ ?_
  by_cases hi : i ∈ s
  · let e₃ : ℝ × Space × ℝ := (0, 0, 1)
    let R : Seed → ℝ × Space × ℝ := fun x ↦ (x.2.1, J • x.2.2, φ i x)
    have hR : ContDiffAt ℝ 1 R (θ, κ, (y : Space)) :=
      contDiffAt_snd.fst.prodMk ((contDiffAt_snd.snd.const_smul J).prodMk (h.phase i hi))
    have h₁ : ContDiffAt ℝ 1 (fun x ↦ fderiv ℝ (F i) (R x) e₃) (θ, κ, (y : Space)) :=
      ((((h.profile i hi).fderiv_right (m := 1) (by norm_num)).comp (θ, κ, (y : Space)) hR)).clm_apply
        contDiffAt_const
    have h₂ : (fun x : Seed ↦ deriv (fun z ↦ F i (x.2.1, J • x.2.2, z)) (φ i x)) =ᶠ[𝓝 (θ, κ, (y : Space))]
        fun x ↦ fderiv ℝ (F i) (R x) e₃ := by
      have h₃ := hR.continuousAt.eventually ((h.profile i hi).eventually (by simp))
      filter_upwards [h₃] with x hx
      have hl : HasDerivAt (fun z : ℝ ↦ ((x.2.1, J • x.2.2, z) : ℝ × Space × ℝ)) (0, 0, 1) (φ i x) :=
        (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _))
      exact ((hx.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (φ i x) hl).deriv
    have h₄ : ContDiffAt ℝ 1 (fun x : Seed ↦ σ x.2.1) (θ, κ, (y : Space)) :=
      ((hσ.of_le (by simp)).contDiffAt (x := κ)).comp (θ, κ, (y : Space)) contDiffAt_snd.fst
    have h₅ : ContDiffAt ℝ 1 (fun x : Seed ↦ m i x.2.1) (θ, κ, (y : Space)) :=
      ContDiffAt.comp (θ, κ, (y : Space)) (f := fun x : Seed ↦ x.2.1) (h.frequency i hi).1
        contDiffAt_snd.fst
    exact contDiffAt_const.mul (((contDiffAt_const.mul h₄).mul ((h₅.pow 2).div_const _)).mul
      (h₁.congr_of_eventuallyEq h₂))
  · have hc : ContinuousAt (fun x : Seed ↦ (x.2.1, J • x.2.2)) (θ, κ, (y : Space)) := by fun_prop
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hc.eventually (h.inactive i hi)] with x hx
    have h₃ : (fun z ↦ F i (x.2.1, J • x.2.2, z)) = fun _ ↦ 0 := funext hx
    rw [h₃, deriv_const, mul_zero, mul_zero]

/-- The bounds of the function of a family at a point: its size is at most `8 c³ σ₀ δ ε`, the radial
derivative and the gradient on the sphere of radius `J` are at most `16 c⁴ Λ² σ₀ δ` up to a small
term, and the derivative along the clock is the oscillating part of `1 + κ R_κ / R` up to a small
term. The small terms are at most `16 ε M c³ Λ⁴ (σ₀ + σ₁) (1 + 2 K) K`, where `σ₀`, `σ₁` bound
`|σ|`, `|σ'|` at `κ`. -/
theorem OuterPhaseActiveWaves.primitive_bounds
    (h : OuterPhaseActiveWaves J ε K c Λ M δ rate n m F φ θ κ y s) (hε : 0 < ε) (hc : 1 ≤ c) (hΛ : 1 ≤ Λ)
    (hM : 0 < M) (hδ : 0 ≤ δ) (hK : 0 ≤ K) (hσ : ContDiff ℝ ∞ σ) {σ₀ σ₁ : ℝ} (hσ₀ : |σ κ| ≤ σ₀)
    (hσ₁ : |deriv σ κ| ≤ σ₁) :
    let Z := rayGeomSlice rate θ (outerPhasePrimitiveSum J ε σ n m F φ)
    let p : Profile := (0, κ, (y : Space))
    let w := fun i ↦ outerPhaseWaveAt J ε (outerPhaseExpandTerm J (F i)) (rayGeomSlice rate θ (φ i)) p
    let L := 2 * c ^ 3 * Λ ^ 4 * (σ₀ + σ₁) * ((1 + 2 * K) * K)
    |Z p| ≤ 8 * c ^ 3 * (σ₀ * δ) * ε ∧
      |fderiv ℝ Z p (0, 1, 0)| + ‖phaseGraphAngularGradient J Z 0 κ y‖ ≤
        16 * c ^ 4 * Λ ^ 2 * (σ₀ * δ) + 8 * ε * M * L ∧
      |fderiv ℝ Z p (1, 0, 0) - 2 * σ κ * ∑ i ∈ s, (w i).second *
        ((w i).phase 0 1 0 * (w i).phase 0 1 0)| ≤ 4 * ε * M * L := by
  intro Z p w L
  have hc₀ : 0 < c := one_pos.trans_le hc
  have hΛ₀ : 0 < Λ := one_pos.trans_le hΛ
  have hσ₀₀ : 0 ≤ σ₀ := (abs_nonneg _).trans hσ₀
  have hσ₁₀ : 0 ≤ σ₁ := (abs_nonneg _).trans hσ₁
  have hterm (i : ι) (hi : i ∈ s) : OuterPhasePrimitiveTerm J ε L (2 * c ^ 3 * (σ₀ * δ) / M)
      (2 * c ^ 4 * Λ ^ 2 * (σ₀ * δ) / M) (σ κ)
        (outerPhasePrimitiveProfile σ (n i) (m i) (outerPhaseExpandTerm J (F i)))
          (rayGeomSlice rate θ (φ i)) (w i) p := by
    have h₁ := (h.bound i hi).primitive (σ := σ) (m := m i) hc hΛ hM hδ hK (hσ.differentiable (by simp) _)
      hσ₀ hσ₁ ((h.frequency i hi).1.differentiableAt (by simp)) (h.frequency i hi).2 (h.radial i hi)
      (by rw [h.slope i hi]; exact h.slope_lower i hi) (h.waves.radial i hi) (h.waves.space i hi)
      (h.waves.velocity i hi)
    rwa [h.slope i hi] at h₁
  obtain ⟨h₁, h₂, h₃⟩ := outerPhase_primitive_bounds (Z := Z) (K := L)
    (A := 2 * c ^ 3 * (σ₀ * δ)) (B := 2 * c ^ 4 * Λ ^ 2 * (σ₀ * δ)) hε hM (by positivity) (by positivity)
    (by positivity) h.waves.card hterm h.eventually_sum
  exact ⟨h₁.trans_eq (by ring), h₂.trans_eq (by ring), h₃⟩

/-- The numerical constant of the sizes of the waves may be increased. -/
theorem OuterPhaseWaveSize.mono_const {ι : Type*} {s : Finset ι} {w : ι → OuterPhaseWave} {c' : ℝ}
    (h : OuterPhaseWaveSize c Λ M δ s w) (hc : c ≤ c') (hΛ : 0 < Λ) (hM : 0 < M) (hδ : 0 ≤ δ) :
    OuterPhaseWaveSize c' Λ M δ s w := by
  have h₁ {x : ℝ} (hx : 0 < x) : c * δ / x ≤ c' * δ / x :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc hδ) hx.le
  exact ⟨h.card, fun i hi ↦ (h.slope i hi).trans hc,
    fun i hi ↦ (h.radial i hi).trans (mul_le_mul_of_nonneg_right hc (by positivity)),
    fun i hi ↦ (h.space i hi).trans (mul_le_mul_of_nonneg_right hc hΛ.le),
    fun i hi ↦ (h.amplitude i hi).trans (h₁ (by positivity)),
    fun i hi ↦ (h.velocity i hi).trans (h₁ (by positivity))⟩

omit [Fintype ι] in
/-- The numerical constant of the active waves may be increased. -/
theorem OuterPhaseActiveWaves.mono_const {c' : ℝ}
    (h : OuterPhaseActiveWaves J ε K c Λ M δ rate n m F φ θ κ y s) (hc₀ : 0 < c) (hc : c ≤ c')
    (hΛ : 0 < Λ) (hM : 0 < M) (hδ : 0 ≤ δ) :
    OuterPhaseActiveWaves J ε K c' Λ M δ rate n m F φ θ κ y s :=
  { h with
    waves := h.waves.mono_const hc hΛ hM hδ
    slope_lower := fun i hi ↦ (one_div_le_one_div_of_le hc₀ hc).trans (h.slope_lower i hi) }

/-- The size of the oscillating part of the radial derivative. -/
theorem OuterPhaseWaveSize.abs_oscillation_le {ι : Type*} {s : Finset ι} {w : ι → OuterPhaseWave}
    (h : OuterPhaseWaveSize c Λ M δ s w) (hc : 1 ≤ c) (hΛ : 1 ≤ Λ) (hM : 0 < M) (hδ : 0 ≤ δ) :
    |∑ i ∈ s, (w i).second * ((w i).phase 0 1 0 * (w i).phase 0 1 0)| ≤ 4 * c ^ 2 * δ := by
  have hΛ₀ : 0 < Λ := one_pos.trans_le hΛ
  have hc₀ : 0 < c := one_pos.trans_le hc
  have hterm : ∀ i ∈ s, |(w i).second * ((w i).phase 0 1 0 * (w i).phase 0 1 0)| ≤
      c ^ 2 * δ / M := fun i hi ↦ by
    have h₁ : (w i).phase 0 1 0 = (w i).radial := by simp [OuterPhaseWave.phase]
    have h₂ : |(w i).radial| * |(w i).second| ≤ c * δ / (Λ ^ 2 * M) :=
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (abs_nonneg _)).trans (h.velocity i hi)
    rw [h₁, abs_mul, abs_mul]
    calc |(w i).second| * (|(w i).radial| * |(w i).radial|) =
          |(w i).radial| * (|(w i).radial| * |(w i).second|) := by ring
      _ ≤ c * Λ ^ 2 * (c * δ / (Λ ^ 2 * M)) := mul_le_mul (h.radial i hi) h₂ (by positivity) (by positivity)
      _ = _ := by field_simp
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul]
  calc (s.card : ℝ) * (c ^ 2 * δ / M) ≤ 4 * M * (c ^ 2 * δ / M) :=
        mul_le_mul_of_nonneg_right h.card (by positivity)
    _ = _ := by field_simp

end NLW
