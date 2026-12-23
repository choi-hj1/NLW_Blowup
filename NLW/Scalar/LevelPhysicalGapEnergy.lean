module

public import NLW.Scalar.LevelGapStrongDerivative
public import NLW.Scalar.AdjointPhysicalDouble
public import NLW.Scalar.LevelGapCommutator

import all NLW.Scalar.LevelGapPhysicalEvolution
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Weighted energy of the physical Hill pair

The physical evolution is differentiated before imposing any spatial frequency
projection. The time weight acts on the spatial pairing and vanishes at the
endpoints of the time integration.
-/

public section

noncomputable section

open Filter LineDeriv MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Matrix Matrix.Norms.Elementwise SchwartzMap Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "S" => 𝓢(Space, ℂ)
local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "GapL2" => WithLp 2 (L² × L²)
local notation "T" => Lp.fourierTransformₗᵢ Space ℂ
local notation "⟪" x ", " y "⟫" => @inner ℝ GapL2 _ x y

/-- Differentiation of the physical Hill pairing on the full spatial Hilbert space.
The residual has the physical lower-order terms, the scalar source, and the
half-density drift in both rows. -/
theorem hasDerivAt_physical_gap_pairing
    {B : Fin 3 → ST → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {V w : ST → ℝ}
    {h δ b : ℝ} (hh : 0 < h) (hB : ∀ i, ContDiff ℝ ∞ (B i))
    (hg : ∀ i j, ContDiff ℝ ∞ (g i j)) (hw : ContDiff ℝ ∞ w)
    (V₀ : ℝ → ℝ) (a : ℝ) (g₀ : Fin 3 → Fin 3 → ℂ) (g₁ : Fin 3 → Fin 3 → S)
    (v z₂ : S) (hsym : ∀ i j, g₁ j i = g₁ i j)
    (hg₁ : ∀ i j y, (g i j (a, y) : ℂ) = g₀ i j + g₁ i j y)
    (hv : ∀ y, v y = (w (a, y) : ℂ))
    (p₁ p₂ : 𝓢(ST, ℂ))
    (hp₁ : ∀ t y, p₁ (t, y) = ((sourceScheduleScale h δ t)⁻¹ * w (t, y) : ℝ))
    (hp₂ : ∀ t y, p₂ (t, y) = (scalarTransport (fun j ↦ B j ∘ levelPhysicalCoordinates)
      (w ∘ levelPhysicalCoordinates) (scalarSliceMap t y) : ℝ))
    (hz₂ : ∀ y, z₂ y = p₂ (a, y))
    {M : ℝ → GapL2 →L[ℝ] GapL2} {M' : GapL2 →L[ℝ] GapL2}
    (hM : HasDerivAt M M' a)
    {r F : ℝ → ℝ} {r' F' : ℝ} (hr : HasDerivAt r r' a) (hF : HasDerivAt F F' a) :
    let H := sourceScheduleScale h δ
    let Z : ℝ → GapL2 := fun t ↦ WithLp.toLp 2 (spacetimeSchwartzSliceL2 p₁ t,
      spacetimeSchwartzSliceL2 p₂ t)
    let A := annularPhysicalHillAction (H a) (V₀ a) g₀ g₁
      ((((H a)⁻¹ : ℝ) : ℂ) • v, z₂)
    let A₂ : GapL2 := WithLp.toLp 2 ((annularRealSchwartzPart A.1).toLp 2,
      (annularRealSchwartzPart A.2).toLp 2)
    let B' := fun j ↦ B j ∘ levelPhysicalCoordinates
    let Z₁ := fun x : ScalarCoordinates 3 ↦ (H x.1)⁻¹ * w (levelPhysicalCoordinates x)
    let Z₂ := scalarTransport B' (w ∘ levelPhysicalCoordinates)
    let R (y : Space) : ℝ × ℝ :=
      let x := scalarSliceMap a y
      annularPhysicalRemainder δ b (H a) (V (a, y) - (H a)⁻¹ ^ 2 * V₀ a)
        (annularPhysicalMetricCorrection g₁ y).re (Z₁ x, Z₂ x) +
        (0, physicalLevelOperator B g V b w (a, y)) -
        (annularPhysicalDrift B' Z₁ x, annularPhysicalDrift B' Z₂ x)
    let W := fun t ↦ r t ^ 2 * Real.exp (-2 * F t) * H t ^ (1 / 2 : ℝ)
    let W' := (2 * r a * r' - r a ^ 2 * (2 * F' + δ / 2)) *
      (Real.exp (-2 * F a) * H a ^ (1 / 2 : ℝ))
    ∃ u : L² × L², (u.1 : Space → ℂ) =ᵐ[volume] (fun y ↦ ((R y).1 : ℂ)) ∧
      (u.2 : Space → ℂ) =ᵐ[volume] (fun y ↦ ((R y).2 : ℂ)) ∧
      let dZ := (H a)⁻¹ • A₂ + WithLp.toLp 2 u
      HasDerivAt (fun t ↦ W t * ⟪Z t, M t (Z t)⟫)
        (W' * ⟪Z a, M a (Z a)⟫ + W a *
          (⟪dZ, M a (Z a)⟫ + ⟪Z a, M' (Z a) + M a dZ⟫)) a := by
  intro H Z A A₂ B' Z₁ Z₂ R W W'
  obtain ⟨u, hu₁, hu₂, hZ⟩ := hasDerivAt_compressed_physical_gap
    (V := V) (b := b) (δ := δ) hh hB hg hw V₀ a (ContinuousLinearMap.id ℝ GapL2)
    g₀ g₁ v z₂ hsym hg₁ hv p₁ p₂ hp₁ hp₂ hz₂
    (contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ ↦ (1 : ℝ)))
  refine ⟨u, hu₁, hu₂, ?_⟩
  have hZ' : HasDerivAt Z ((H a)⁻¹ • A₂ + WithLp.toLp 2 u) a := by
    simpa only [ContinuousLinearMap.id_apply, one_smul, deriv_const, zero_smul, add_zero] using hZ
  have hH : HasDerivAt H (-δ * H a) a := by
    have he := (((hasDerivAt_id a).const_mul (-δ)).exp).const_mul h
    change HasDerivAt H (h * (Real.exp (-δ * a) * (-δ * 1))) a at he
    convert he using 1
    dsimp only [H, sourceScheduleScale]
    ring
  have hW : HasDerivAt W W' a :=
    hasDerivAt_annular_gap_weight hr hF hH (mul_pos hh (Real.exp_pos _))
  have hd := hW.mul (hZ'.inner ℝ (hM.clm_apply hZ'))
  convert hd using 1
  ring

/-- Squaring the physical slice bound gives the quarter-power density on the
enlarged annulus directly in terms of the displacement, velocity and source. -/
theorem smooth_annular_physical_slice_squared_cost {A t K : ℕ → ℝ}
    (ht : ∀ j, 0 < t j) (hA : ∀ j, 0 ≤ A j)
    (hB : Tendsto (fun j ↦ A j - Real.sqrt (A j)) atTop atTop)
    {C p h δ a : ℝ} (hC : 10 ≤ C) (hp : 1 ≤ p)
    (hK₀ : 100 * C < K 0) (hgap : ∀ j, 10 ^ 5 * p * C ^ 4 * K j < K (j + 1))
    (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 ≤ δ) (ha : 0 ≤ a)
    (hL : 1 ≤ Real.log (sourceScheduleScale h δ a)⁻¹)
    (γ : ℝ) (i : ℕ) (w dw U : L²)
    (hΛ : MemLp (fun ξ ↦ japaneseBracket ξ • T w ξ) 2 volume) :
    let H := sourceScheduleScale h δ a
    let levels := sourceActiveLevels (fun j ↦ A j - Real.sqrt (A j)) hB a
    let Δ := fun j ↦ smoothStageIncrement A t δ j a
    let P := enlargedThresholdProjection C H (K i)
    Real.exp (-smoothLevel γ (δ / 32) A t i a) ^ 2 * H ^ (1 / 2 : ℝ) *
      (H⁻¹ * ‖P w‖ + ‖P dw‖ + ‖P U‖) ^ 2 ≤
      16 * (H ^ (1 / 4 : ℝ) *
        (annularTailX levels K Δ (γ * a) C H (T w) (T dw) ^ 2 +
          annularTailY levels K Δ (γ * a) C H (T U) ^ 2)) := by
  intro H levels Δ P
  have hH : 0 < H := mul_pos hh (Real.exp_pos _)
  have hsmall : H ≤ 1 := by
    apply (one_le_inv₀ hH).mp
    exact (Real.log_nonneg_iff (inv_pos.mpr hH)).mp (zero_le_one.trans hL)
  exact annular_gap_local_cost hH hsmall (Real.exp_pos _).le (by positivity)
    (smooth_annular_physical_slice_cost ht hA hB hC hp hK₀ hgap hh hh₁ hδ ha hL γ i w dw U hΛ)

local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ

/-- Joint localization of a Hill test and its two square symbols. The Cholesky
symbol extends smoothly by zero across the boundary of the positivity domain. -/
theorem localized_annular_gap_square_symbols {M A : ℝ × ℝ → Mat}
    {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hM : ContDiffOn ℝ ∞ M U) (hA : ContDiffOn ℝ ∞ A U)
    (hpos : ∀ x ∈ U, (annularEnergyMatrix M A (0, 1) x).PosDef)
    {χ : ℝ × ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχK : HasCompactSupport χ)
    (hχU : tsupport χ ⊆ U) :
    ContDiff ℝ ∞ (fun x ↦ χ x ^ 2 • M x) ∧
      ContDiff ℝ ∞ (fun x ↦ χ x • (1 : Mat)) ∧
      ∃ R : ℝ × ℝ → Mat, ContDiff ℝ ∞ R ∧
        (∀ x, χ x ^ 2 • (annularEnergyMatrix M A (0, 1) x + 1) =
          (χ x • (1 : Mat))ᵀ * (χ x • (1 : Mat)) + (R x)ᵀ * R x) ∧
        ∀ m : ℕ, ∃ C ≥ (0 : ℝ), ∀ j ≤ m, ∀ x, ‖iteratedFDeriv ℝ j R x‖ ≤ C := by
  have hloc : ContDiff ℝ ∞ (fun x ↦ χ x ^ 2 • M x) := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ U
    · exact ((hχ.contDiffOn.pow 2).smul hM).contDiffAt (hU.mem_nhds hx)
    · have hz : χ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp (fun hx' => hx (hχU hx'))
      refine (contDiffAt_const (c := (0 : Mat))).congr_of_eventuallyEq ?_
      filter_upwards [hz] with y hy
      rw [show χ y = 0 from hy, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_smul]
  obtain ⟨hR, hSQ, hbound⟩ :=
    localized_cholesky2_symbol hU (contDiffOn_annularEnergyMatrix (0, 1) hU hM hA)
      hχ hχK hχU hpos
  refine ⟨hloc, hχ.smul contDiff_const, _, hR, fun x ↦ ?_, hbound⟩
  rw [hSQ, Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.mul_smul,
    one_mul, smul_smul, ← pow_two, smul_add, add_comm]

private theorem contDiff_uncurry_annular_hill_generator {V : ℝ → ℝ} (hV : ContDiff ℝ ∞ V) :
    ContDiff ℝ ∞ (fun x : ℝ × ℝ ↦ annularHillGenerator x.1 (V x.2)) := by
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  fin_cases i <;> fin_cases j
  · exact contDiff_const
  · exact contDiff_const
  · exact ((contDiff_fst.pow 2).add (hV.comp contDiff_snd)).neg
  · exact contDiff_const

/-- A fixed-frequency gap form gives a joint positive symbol on a product
neighborhood of that frequency and any compact set of oscillator angles. -/
theorem exists_joint_annular_gap_neighborhood {V : ℝ → ℝ} {M : ℝ → Mat} {k : ℝ}
    (hV : ContDiff ℝ ∞ V) (hM : ContDiff ℝ ∞ M) (hsymm : ∀ θ, (M θ).IsSymm)
    (hpos : ∀ θ, (deriv M θ + (annularHillGenerator k (V θ))ᵀ * M θ +
      M θ * annularHillGenerator k (V θ) - 1).PosDef)
    {J : Set ℝ} (hJ : IsCompact J) :
    ∃ U W : Set ℝ, IsOpen U ∧ IsOpen W ∧ k ∈ U ∧ J ⊆ W ∧
      ∀ x ∈ U ×ˢ W, (annularEnergyMatrix (fun z : ℝ × ℝ ↦ M z.2)
        (fun z ↦ annularHillGenerator z.1 (V z.2)) (0, 1) x).PosDef := by
  let M₂ := fun x : ℝ × ℝ ↦ M x.2
  let G := fun x : ℝ × ℝ ↦ annularHillGenerator x.1 (V x.2)
  let E := annularEnergyMatrix M₂ G (0, 1)
  have hM₂ : ContDiff ℝ ∞ M₂ := hM.comp contDiff_snd
  have hE : ContDiffOn ℝ ∞ E univ :=
    contDiffOn_annularEnergyMatrix (0, 1) isOpen_univ hM₂.contDiffOn
      (contDiff_uncurry_annular_hill_generator hV).contDiffOn
  have hsymE (x : ℝ × ℝ) (hx : x ∈ univ) : (E x).IsSymm :=
    isSymm_annularEnergyMatrix (0, 1) isOpen_univ (hM₂.differentiable (by simp)).differentiableOn
      (fun z _ ↦ hsymm z.2) hx
  have hopen := isOpen_posDef_fin_two isOpen_univ hE.continuousOn hsymE
  have hsub : ({k} : Set ℝ) ×ˢ J ⊆ {x | x ∈ univ ∧ (E x).PosDef} := by
    rintro ⟨q, θ⟩ ⟨hq, _⟩
    change q = k at hq
    subst q
    refine ⟨mem_univ _, ?_⟩
    have hd := (hM.differentiable (by simp) θ).hasFDerivAt.comp (k, θ)
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
    have he : fderiv ℝ M₂ (k, θ) (0, 1) = deriv M θ := by
      change HasFDerivAt M₂ _ (k, θ) at hd
      rw [hd.fderiv]
      rfl
    simpa only [E, annularEnergyMatrix, he, G, M₂] using hpos θ
  obtain ⟨U, W, hU, hW, hk, hJW, hUW⟩ := generalized_tube_lemma isCompact_singleton hJ hopen hsub
  exact ⟨U, W, hU, hW, hk (mem_singleton k), hJW, fun x hx ↦ (hUW hx).2⟩

/-- For periodic oscillator data one frequency neighborhood works for every
angle. The compact set needed in the positivity argument is one closed period. -/
theorem exists_joint_periodic_annular_gap_neighborhood {V : ℝ → ℝ} {M : ℝ → Mat}
    {k τ : ℝ} (hτ : 0 < τ) (hV : ContDiff ℝ ∞ V) (hM : ContDiff ℝ ∞ M)
    (hVper : Function.Periodic V τ) (hMper : Function.Periodic M τ)
    (hsymm : ∀ θ, (M θ).IsSymm)
    (hpos : ∀ θ, (deriv M θ + (annularHillGenerator k (V θ))ᵀ * M θ +
      M θ * annularHillGenerator k (V θ) - 1).PosDef) :
    ∃ U : Set ℝ, IsOpen U ∧ k ∈ U ∧
      ∀ q ∈ U, ∀ θ, (annularEnergyMatrix (fun z : ℝ × ℝ ↦ M z.2)
        (fun z ↦ annularHillGenerator z.1 (V z.2)) (0, 1) (q, θ)).PosDef := by
  obtain ⟨U, W, hU, _, hk, hJW, hUW⟩ :=
    exists_joint_annular_gap_neighborhood hV hM hsymm hpos (isCompact_Icc (a := 0) (b := τ))
  refine ⟨U, hU, hk, fun q hq θ ↦ ?_⟩
  let E := fun t ↦ annularEnergyMatrix (fun z : ℝ × ℝ ↦ M z.2)
    (fun z ↦ annularHillGenerator z.1 (V z.2)) (0, 1) (q, t)
  have he (t : ℝ) : E t = deriv M t + (annularHillGenerator q (V t))ᵀ * M t +
      M t * annularHillGenerator q (V t) - 1 := by
    have hd := (hM.differentiable (by simp) t).hasFDerivAt.comp (q, t)
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
    change HasFDerivAt (fun z : ℝ × ℝ ↦ M z.2) _ (q, t) at hd
    unfold E annularEnergyMatrix
    rw [hd.fderiv]
    rfl
  have hDper : Function.Periodic (deriv M) τ := by
    intro t
    exact (deriv_comp_add_const M τ t).symm.trans
      (congrArg (fun f : ℝ → Mat ↦ deriv f t) (funext hMper))
  have hEper : Function.Periodic E τ := by
    intro t
    rw [he, he, hDper t, hVper t, hMper t]
  obtain ⟨s, hs, hθ⟩ := hEper.exists_mem_Ico₀ hτ θ
  change (E θ).PosDef
  rw [hθ]
  exact hUW (q, s) ⟨hq, hJW (Ico_subset_Icc_self hs)⟩

/-- Every interior frequency of the oscillator gap sequence has a jointly
smooth positive Hill metric on a frequency neighborhood for all angles.
The metric is taken from the given oscillator form at the reference frequency. -/
theorem exists_oscillator_joint_annular_gap_neighborhoods :
    ∃ M₀ ≥ (4 : ℝ), ∃ p₀ : ℕ, 3 ≤ p₀ ∧
      ∀ {p : ℕ} {P v : ℝ → ℝ}, Odd p → p₀ ≤ p →
        (∀ θ, HasDerivAt P (v θ) θ) →
        (∀ θ, HasDerivAt v (-(P θ ^ p)) θ) → 0 < P 0 → v 0 = 0 →
        IsLeast {r : ℝ | 0 < r ∧ Function.Periodic P r} (2 * Real.pi) →
        let V := fun θ => (p : ℝ) * P θ ^ (p - 1)
        ∃ n w : ℕ → ℝ, StrictMono n ∧ Tendsto n atTop atTop ∧
          ∀ j, 0 < w j ∧ 0 < n j - 4 * w j ∧
            ∀ k ∈ Ioo (n j - 4 * w j) (n j + 4 * w j),
              ∃ M : ℝ → Mat, ContDiff ℝ ∞ M ∧ Function.Periodic M Real.pi ∧
                (∀ θ, (M θ).IsSymm) ∧
                  ∃ U : Set ℝ, IsOpen U ∧ k ∈ U ∧
                    U ⊆ Ioo (n j - 4 * w j) (n j + 4 * w j) ∧
                    ∀ q ∈ U, ∀ θ, (annularEnergyMatrix (fun z : ℝ × ℝ ↦ M z.2)
                      (fun z ↦ annularHillGenerator z.1 (V z.2)) (0, 1) (q, θ)).PosDef := by
  obtain ⟨M₀, hM₀, p₀, hp₀, hseq⟩ := exists_oscillator_annular_gap_forms_with_sequence
  refine ⟨M₀, hM₀, p₀, hp₀, ?_⟩
  intro p P v hp hpmin hP hv hP₀ hv₀ hleast V
  obtain ⟨_, _, hV, hVper, _, _, n, w, R, c, _, _, _, hmono, _, htop, _, _, _, hgap, _, hforms⟩ :=
    hseq hp hpmin hP hv hP₀ hv₀ hleast
  refine ⟨n, w, hmono, htop, fun j ↦ ⟨(hgap j).1, (hforms j).1, ?_⟩⟩
  intro k hk
  let M := fun θ ↦ annularGapForm (annularGapMultiplier (n j + 4 * w j) (c * w j)) k (R j k θ)
  obtain ⟨hM, hper, hsym, _, _, hpos⟩ := (hforms j).2.2.2 k (Ioo_subset_Icc_self hk)
  refine ⟨M, hM, hper, hsym, ?_⟩
  obtain ⟨U, hU, hkU, hposU⟩ :=
    exists_joint_periodic_annular_gap_neighborhood Real.pi_pos hV hM hVper hper hsym hpos
  exact ⟨U ∩ Ioo _ _, hU.inter isOpen_Ioo, ⟨hkU, hk⟩, inter_subset_right,
    fun q hq θ ↦ hposU q hq.1 θ⟩

/-- The integral of the differentiated squared-ramp pairing vanishes when the
ramp or the pairing vanishes at each endpoint. A compact-time input gives
the latter condition beyond its time support. -/
theorem integral_deriv_squared_ramp_pairing_eq_zero {a b : ℝ} {r F H e : ℝ → ℝ}
    (ha : r a = 0 ∨ e a = 0) (hb : r b = 0 ∨ e b = 0)
    (hd : ∀ t ∈ uIcc a b, DifferentiableAt ℝ
      (fun s ↦ r s ^ 2 * Real.exp (-2 * F s) * H s ^ (1 / 2 : ℝ) * e s) t)
    (hi : IntervalIntegrable (deriv
      (fun s ↦ r s ^ 2 * Real.exp (-2 * F s) * H s ^ (1 / 2 : ℝ) * e s)) volume a b) :
    (∫ t in a..b, deriv
      (fun s ↦ r s ^ 2 * Real.exp (-2 * F s) * H s ^ (1 / 2 : ℝ) * e s) t) = 0 := by
  rw [intervalIntegral.integral_deriv_eq_sub hd hi]
  rcases ha with ha | ha <;> rcases hb with hb | hb <;>
    simp [ha, hb]

local notation "norm₂" => (fun f : Space → ℂ => lpNorm f 2 volume)

/-- A separated Weyl kernel contributes a stage-dependent quadratic error to the
squared-ramp pairing. The bound uses the same quarter-power density as the
enlarged physical annulus. -/
theorem annular_weyl_squared_ramp_pairing_tail {S₀ : Set Space} (hS₀ : IsCompact S₀)
    {K₀ C₀ : ℝ} (hK₀ : 0 < K₀) (hC₀ : 1 ≤ C₀) {n s t d : ℕ}
    (hd : s + t + (2 * n + 20) + 5 ≤ d) :
    ∃ D : ℝ, 0 ≤ D ∧
      ∀ {H B F₀ F C r : ℝ}, 0 < H → H ≤ Real.exp (-1) → 0 ≤ B → F₀ ≤ F → |r| ≤ 1 →
      ∀ {levels : Finset ℕ}, levels.card = n →
      ∀ {K Δ : ℕ → ℝ}, (∀ i ∈ levels, Δ i ≤ Real.log H⁻¹ / 32) →
      ∀ {χ q : Space → Space → ℂ}, Measurable (Function.uncurry χ) →
      (∀ ξ η, ‖χ ξ η‖ ≤ 1) →
      (∀ ξ η, χ ξ η ≠ 0 → AnnularlySeparated H K₀ C₀ ξ η) →
      Measurable (Function.uncurry q) →
      (∀ z, ContDiff ℝ (2 * d : ℕ) (fun y ↦ q y z)) →
      (∀ z, tsupport (fun y ↦ q y z) ⊆ S₀) →
      (∀ l ≤ 2 * d, ∀ y z,
        ‖iteratedFDeriv ℝ l (fun x ↦ q x z) y‖ ≤ B * H ^ (-(d : ℤ))) →
      ∀ {w dw U u g : Space → ℂ}, Measurable u →
      MemLp (fun ξ ↦ annularTailPlus levels K Δ F₀ C H ξ •
        (japaneseBracket ξ • w ξ)) 2 volume →
      MemLp (fun ξ ↦ annularTailVelocity levels K Δ F₀ C H ξ • dw ξ) 2 volume →
      MemLp (fun ξ ↦ annularTailMinus levels K Δ F₀ C H ξ • U ξ) 2 volume →
      MemLp (fun η ↦ japaneseBracket η ^ (-(s : ℤ)) • u η) 2 volume →
      MemLp g 2 volume →
      norm₂ (fun η ↦ japaneseBracket η ^ (-(s : ℤ)) • u η) ≤ annularTailMass w dw U →
      norm₂ g ≤ annularTailMass w dw U →
      ∀ {loss : ℕ}, loss ≤ 14 →
      let v := fun ξ ↦ japaneseBracket ξ ^ t •
        ∫ η, localizedWeylFourierKernel χ q ξ η * u η
      MemLp v 2 volume ∧
        r ^ 2 * Real.exp (-2 * F) * H ^ (1 / 2 : ℝ) * (H ^ loss)⁻¹ *
          ‖∫ ξ, v ξ * star (g ξ)‖ ≤
          8 * D * B * (H ^ (1 / 4 : ℝ) *
            (annularTailX levels K Δ F₀ C H w dw ^ 2 +
              annularTailY levels K Δ F₀ C H U ^ 2)) := by
  obtain ⟨D, hD, htail⟩ := annular_weyl_quadratic_tail hS₀ hK₀ hC₀ hd
  refine ⟨D, hD, ?_⟩
  intro H B F₀ F C r hH hsmall hB hF hr levels hcard K Δ hcap χ q hχ hχ₁ hsep hq hqd hqs
    hb w dw U u g hu hw hdw hU hu₂ hg huMass hgMass loss hloss v
  obtain ⟨hv, htail⟩ := htail hH hsmall hB hF hF hcard hcap hχ hχ₁ hsep hq hqd hqs hb hu
    hw hdw hU hu₂ hg huMass hgMass hloss
  refine ⟨hv, ?_⟩
  have hH₁ : H ≤ 1 := hsmall.trans (Real.exp_le_one_iff.mpr (by norm_num))
  have hr₂ : r ^ 2 ≤ 1 := by
    simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg r) hr 2
  have hH₂ : H ^ (1 / 2 : ℝ) ≤ 1 := by
    simpa only [Real.one_rpow] using Real.rpow_le_rpow hH.le hH₁ (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  have hfrac : H ^ 2 ≤ H ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_ge hH hH₁ (by norm_num)
  have hmult : r ^ 2 * H ^ (1 / 2 : ℝ) ≤ 1 :=
    (mul_le_of_le_one_left (Real.rpow_nonneg hH.le _) hr₂).trans hH₂
  have he : Real.exp (-2 * F) = Real.exp (-F) * Real.exp (-F) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hn : ‖∫ ξ, v ξ * star (g ξ)‖ ≤ ∫ ξ, ‖v ξ‖ * ‖g ξ‖ := by
    simpa only [norm_mul, norm_star] using
      norm_integral_le_integral_norm (fun ξ ↦ v ξ * star (g ξ))
  calc
    _ ≤ r ^ 2 * Real.exp (-2 * F) * H ^ (1 / 2 : ℝ) * (H ^ loss)⁻¹ *
        (∫ ξ, ‖v ξ‖ * ‖g ξ‖) := mul_le_mul_of_nonneg_left hn (by positivity)
    _ = (r ^ 2 * H ^ (1 / 2 : ℝ)) *
        (Real.exp (-F) * Real.exp (-F) * (H ^ loss)⁻¹ * (∫ ξ, ‖v ξ‖ * ‖g ξ‖)) := by
      rw [he]
      ring
    _ ≤ _ := (mul_le_of_le_one_left
      (mul_nonneg (by positivity) (integral_nonneg (fun ξ ↦ by positivity))) hmult).trans
        (htail.trans (by
          rw [mul_assoc (8 * D * B)]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hfrac (by positivity))
            (by positivity)))

private theorem gapSchwartzProduct_apply (u v : S) (x : Space) :
    adjointSchwartzProduct u v x = u x * v x := by
  rw [adjointSchwartzProduct, SchwartzMap.smulLeftCLM_apply_apply u.hasTemperateGrowth, smul_eq_mul]

private theorem integrable_gap_schwartz_mul (u v : S) :
    Integrable (fun x ↦ u x * v x) volume := by
  rw [← show (adjointSchwartzProduct u v : Space → ℂ) = (fun x ↦ u x * v x) from
    funext (gapSchwartzProduct_apply u v)]
  exact (adjointSchwartzProduct u v).integrable

/-- Integration by parts for a symmetrized physical drift direction on Schwartz
slices. The bilinear pairing also applies to the real-valued Hill components. -/
theorem integral_mul_adjointSpatialSkewSlice_eq_neg (i : Fin 3) (b u v : S) :
    (∫ x, u x * adjointSpatialSkewSlice i b v x) =
      -∫ x, adjointSpatialSkewSlice i b u x * v x := by
  let e := (EuclideanSpace.single i 1 : Space)
  let Du : S := lineDerivOp e u
  let Dv : S := lineDerivOp e v
  let bu := adjointSchwartzProduct b u
  let bv := adjointSchwartzProduct b v
  let Dbu : S := lineDerivOp e bu
  let Dbv : S := lineDerivOp e bv
  have hl (x : Space) : adjointSpatialSkewSlice i b v x =
      (2 : ℂ)⁻¹ * (b x * Dv x + Dbv x) := by
    simp only [e, Dv, Dbv, bv, adjointSpatialSkewSlice, smul_apply,
      smul_eq_mul, add_apply, gapSchwartzProduct_apply]
  have hr (x : Space) : adjointSpatialSkewSlice i b u x =
      (2 : ℂ)⁻¹ * (b x * Du x + Dbu x) := by
    simp only [e, Du, Dbu, bu, adjointSpatialSkewSlice, smul_apply,
      smul_eq_mul, add_apply, gapSchwartzProduct_apply]
  have hleft (x : Space) : u x * adjointSpatialSkewSlice i b v x =
      (2 : ℂ)⁻¹ * (bu x * Dv x + u x * Dbv x) := by
    rw [hl, gapSchwartzProduct_apply]
    ring
  have hright (x : Space) : adjointSpatialSkewSlice i b u x * v x =
      (2 : ℂ)⁻¹ * (Du x * bv x + Dbu x * v x) := by
    rw [hr, gapSchwartzProduct_apply]
    ring
  simp_rw [hleft, hright]
  rw [integral_const_mul, integral_const_mul,
    integral_add (integrable_gap_schwartz_mul bu Dv) (integrable_gap_schwartz_mul u Dbv),
    integral_add (integrable_gap_schwartz_mul Du bv) (integrable_gap_schwartz_mul Dbu v)]
  have h₁ : (∫ x, bu x * Dv x) = -∫ x, Dbu x * v x :=
    SchwartzMap.integral_mul_lineDerivOp_right_eq_neg_left bu v e
  have h₂ : (∫ x, u x * Dbv x) = -∫ x, Du x * bv x :=
    SchwartzMap.integral_mul_lineDerivOp_right_eq_neg_left u bv e
  rw [h₁, h₂]
  ring

/-- In the differentiated pairing the negative half-density drift contributes
the commutator with the metric, with the drift acting on the metric output in
the first term. -/
theorem integral_adjointSpatialSkewSlice_metric_commutator
    (i : Fin 3) (b u v : S) (M : S →ₗ[ℂ] S) :
    -(∫ x, adjointSpatialSkewSlice i b u x * M v x) -
      (∫ x, u x * M (adjointSpatialSkewSlice i b v) x) =
      ∫ x, u x * (adjointSpatialSkewSlice i b (M v) x - M (adjointSpatialSkewSlice i b v) x) := by
  have h := integral_mul_adjointSpatialSkewSlice_eq_neg i b u (M v)
  simp_rw [mul_sub]
  rw [integral_sub (integrable_gap_schwartz_mul u (adjointSpatialSkewSlice i b (M v)))
    (integrable_gap_schwartz_mul u (M (adjointSpatialSkewSlice i b v))), h]

/-- For compact frequency tests, the Weyl square is obtained by reflecting the
shift measure and conjugating the amplitude of the outer factor. -/
theorem integral_weyl_fourier_adjoint_square {μ : Measure Space} [IsFiniteMeasure μ]
    {q : Space → Space → ℂ} {u : Space → ℂ} {C B : ℝ}
    (hq : Measurable (Function.uncurry q)) (hu : Continuous u) (huK : HasCompactSupport u)
    (hqB : ∀ z y, ‖q z y‖ ≤ C) (huB : ∀ y, ‖u y‖ ≤ B) :
    let μ' := μ.map (fun z : Space ↦ -z)
    let q' := fun z y ↦ star (q (-z) y)
    let v := weylFourierOp μ q u
    (∫ x, weylFourierOp μ' q' v x * star (u x)) = ∫ x, v x * star (v x) := by
  intro μ' q' v
  have hC : 0 ≤ C := (norm_nonneg _).trans (hqB 0 0)
  have hB : 0 ≤ B := (norm_nonneg _).trans (huB 0)
  have hv : Measurable v := by
    have hm : Measurable (fun p : Space × Space ↦ (p.2, p.1 - (1 / 2 : ℝ) • p.2)) := by
      fun_prop
    have hs : Measurable (fun p : Space × Space ↦ p.1 - p.2) := by fun_prop
    exact ((hq.comp hm).mul (hu.measurable.comp hs)).stronglyMeasurable.integral_prod_right'.measurable
  have hvB (x : Space) : ‖v x‖ ≤ (C * B) * μ.real univ := by
    apply norm_integral_le_of_norm_le_const
    exact .of_forall fun z ↦ by
      rw [norm_mul]
      exact mul_le_mul (hqB _ _) (huB _) (norm_nonneg _) hC
  have hq' : Measurable (Function.uncurry q') := by
    have hm : Measurable (fun p : Space × Space ↦ (-p.1, p.2)) := by fun_prop
    exact Complex.continuous_conj.measurable.comp (hq.comp hm)
  have hq'B (z y : Space) : ‖q' z y‖ ≤ C := (norm_star _).trans_le (hqB _ _)
  have hi : Integrable (fun z : Space ↦ (1 + ‖z‖) ^ (0 : ℕ)) μ' := by
    simp only [pow_zero, integrable_const]
  have h := weyl_fourier_op_adjoint (m := 0) hq' hv hu huK hC
    (fun z y ↦ by simpa only [pow_zero, mul_one] using hq'B z y) hvB hi
  have hμ : μ'.map (fun z : Space ↦ -z) = μ := by
    rw [show μ' = μ.map (fun z : Space ↦ -z) from rfl,
      Measure.map_map measurable_neg measurable_neg]
    simp only [Function.comp_def, neg_neg, Measure.map_id']
  rw [hμ] at h
  have hq'' : (fun z y ↦ (starRingEnd ℂ) (q' (-z) y)) = q := by
    funext z y
    change star (star (q (-(-z)) y)) = q z y
    rw [neg_neg, star_star]
  rw [hq''] at h
  exact h

/-- The midpoint defect for a product of bounded semiclassical symbols gains
one power of the scale, at the cost of a first moment of the two shifts. -/
theorem norm_annular_weyl_product_defect_le {H Q F : ℝ} {q f : Space → Space → ℂ}
    (hq : ∀ z y, ‖q z y‖ ≤ Q) (hf : ∀ z y, ‖f z y‖ ≤ F)
    (hqLip : ∀ z y y', ‖q z y - q z y'‖ ≤ H * Q * ‖y - y'‖)
    (hfLip : ∀ z y y', ‖f z y - f z y'‖ ≤ H * F * ‖y - y'‖)
    (p : Space × Space) (y : Space) :
    ‖weylComposeAmplitude q f p.1 p.2 y - q p.1 y * f p.2 y‖ ≤
      H * Q * F * (‖p.1‖ + ‖p.2‖) / 2 := by
  let x := y + (1 / 2 : ℝ) • p.2
  let z := y - (1 / 2 : ℝ) • p.1
  have h₁ : ‖q p.1 x - q p.1 y‖ ≤ H * Q * ((1 / 2 : ℝ) * ‖p.2‖) := by
    simpa only [x, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] using hqLip p.1 x y
  have h₂ : ‖f p.2 z - f p.2 y‖ ≤ H * F * ((1 / 2 : ℝ) * ‖p.1‖) := by
    simpa only [z, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] using hfLip p.2 z y
  have hQ := (norm_nonneg _).trans (hq p.1 y)
  change ‖q p.1 x * f p.2 z - q p.1 y * f p.2 y‖ ≤ _
  rw [show q p.1 x * f p.2 z - q p.1 y * f p.2 y =
    (q p.1 x - q p.1 y) * f p.2 z + q p.1 y * (f p.2 z - f p.2 y) by ring]
  calc
    _ ≤ ‖(q p.1 x - q p.1 y) * f p.2 z‖ + ‖q p.1 y * (f p.2 z - f p.2 y)‖ :=
      norm_add_le _ _
    _ ≤ (H * Q * ((1 / 2 : ℝ) * ‖p.2‖)) * F +
        Q * (H * F * ((1 / 2 : ℝ) * ‖p.1‖)) := by
      simp only [norm_mul]
      exact add_le_add (mul_le_mul h₁ (hf _ _) (norm_nonneg _) ((norm_nonneg _).trans h₁))
        (mul_le_mul (hq _ _) h₂ (norm_nonneg _) hQ)
    _ = _ := by ring

/-- A midpoint mask with both shifted endpoints in the enlarged annulus
permits insertion of both sharp projections in the product defect. The
retained operator norm gains one power of the scale. -/
theorem exists_annular_weyl_local_product_defect {μ ν : Measure Space} [SFinite μ] [SFinite ν]
    {H Q F : ℝ} {q f : Space → Space → ℂ} {J : Set Space}
    {mask : (Space × Space) → Space → ℂ}
    (hqM : Measurable (Function.uncurry q)) (hfM : Measurable (Function.uncurry f))
    (hmask : Measurable (Function.uncurry mask)) (hmask₁ : ∀ p y, ‖mask p y‖ ≤ 1)
    (hJ : ∀ p y, mask p y ≠ 0 →
      y - (1 / 2 : ℝ) • (p.1 + p.2) ∈ J ∧ y + (1 / 2 : ℝ) • (p.1 + p.2) ∈ J)
    (hq : ∀ z y, ‖q z y‖ ≤ Q) (hf : ∀ z y, ‖f z y‖ ≤ F)
    (hqLip : ∀ z y y', ‖q z y - q z y'‖ ≤ H * Q * ‖y - y'‖)
    (hfLip : ∀ z y y', ‖f z y - f z y'‖ ≤ H * F * ‖y - y'‖)
    (hshift : Integrable (fun p : Space × Space ↦ ‖p.1‖ + ‖p.2‖) (μ.prod ν)) :
    let d := fun p : Space × Space ↦ fun y : Space ↦ mask p y *
      (weylComposeAmplitude q f p.1 p.2 y - q p.1 y * f p.2 y)
    (∃ L : L² →L[ℂ] L², (∀ u : L², L u =ᵐ[volume] weylPairIntegral μ ν d u) ∧
      ‖L‖ ≤ H * Q * F / 2 * ∫ p, (‖p.1‖ + ‖p.2‖) ∂(μ.prod ν)) ∧
    ∀ (u : Space → ℂ) x, weylPairIntegral μ ν d u x =
      J.indicator (weylPairIntegral μ ν d (J.indicator u)) x := by
  intro d
  have hB : Measurable (fun p : Space × Space ↦ (H * Q * F / 2) * (‖p.1‖ + ‖p.2‖)) :=
    measurable_const.mul (measurable_fst.norm.add measurable_snd.norm)
  have hd : Measurable (Function.uncurry d) := by
    have h₁ : Measurable (fun xy : (Space × Space) × Space ↦
        (xy.1.1, xy.2 + (1 / 2 : ℝ) • xy.1.2)) := by fun_prop
    have h₂ : Measurable (fun xy : (Space × Space) × Space ↦
        (xy.1.2, xy.2 - (1 / 2 : ℝ) • xy.1.1)) := by fun_prop
    have h₃ : Measurable (fun xy : (Space × Space) × Space ↦ (xy.1.1, xy.2)) := by fun_prop
    have h₄ : Measurable (fun xy : (Space × Space) × Space ↦ (xy.1.2, xy.2)) := by fun_prop
    exact hmask.mul (((hqM.comp h₁).mul (hfM.comp h₂)).sub ((hqM.comp h₃).mul (hfM.comp h₄)))
  have hdom (p : Space × Space) (y : Space) :
      ‖d p y‖ ≤ (H * Q * F / 2) * (‖p.1‖ + ‖p.2‖) := by
    dsimp only [d]
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hmask₁ p y)).trans
      ((norm_annular_weyl_product_defect_le hq hf hqLip hfLip p y).trans_eq (by ring))
  obtain ⟨L, hL, hbound⟩ := exists_weyl_pair_integral_clm hd hB (hshift.const_mul _) hdom
  refine ⟨⟨L, hL, by simpa only [integral_const_mul] using hbound⟩, ?_⟩
  intro u x
  have he (p : Space × Space) :
      x - (1 / 2 : ℝ) • (p.1 + p.2) - (1 / 2 : ℝ) • (p.1 + p.2) = x - (p.1 + p.2) := by
    rw [sub_sub, ← add_smul, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, one_smul]
  by_cases hx : x ∈ J
  · rw [indicator_of_mem hx]
    unfold weylPairIntegral
    apply integral_congr_ae
    exact .of_forall fun p ↦ by
      by_cases hp : mask p (x - (1 / 2 : ℝ) • (p.1 + p.2)) = 0
      · simp only [d, hp, zero_mul]
      · have hp' := (hJ _ _ hp).1
        rw [he] at hp'
        simp only [indicator_of_mem hp']
  · rw [indicator_of_notMem hx]
    unfold weylPairIntegral
    apply integral_eq_zero_of_ae
    exact .of_forall fun p ↦ by
      have hp : mask p (x - (1 / 2 : ℝ) • (p.1 + p.2)) = 0 := by
        by_contra hn
        have hp' := (hJ _ _ hn).2
        rw [sub_add_cancel] at hp'
        exact hx hp'
      simp only [d, hp, zero_mul, Pi.zero_apply]

/-- The enlarged-annulus mass of the actual pair and the scalar source has
the quarter-power bound. The first row retains the physical factor H⁻¹. -/
theorem smooth_annular_hill_pair_squared_cost {A t K : ℕ → ℝ}
    (ht : ∀ j, 0 < t j) (hA : ∀ j, 0 ≤ A j)
    (hB : Tendsto (fun j ↦ A j - Real.sqrt (A j)) atTop atTop)
    {C p h δ a : ℝ} (hC : 10 ≤ C) (hp : 1 ≤ p)
    (hK₀ : 100 * C < K 0) (hgap : ∀ j, 10 ^ 5 * p * C ^ 4 * K j < K (j + 1))
    (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 ≤ δ) (ha : 0 ≤ a)
    (hL : 1 ≤ Real.log (sourceScheduleScale h δ a)⁻¹)
    (γ : ℝ) (i : ℕ) (w dw U : L²)
    (hΛ : MemLp (fun ξ ↦ japaneseBracket ξ • T w ξ) 2 volume) :
    let H := sourceScheduleScale h δ a
    let levels := sourceActiveLevels (fun j ↦ A j - Real.sqrt (A j)) hB a
    let Δ := fun j ↦ smoothStageIncrement A t δ j a
    let G := annularGapSpatialProjection C H (K i)
    let Z : GapL2 := WithLp.toLp 2 (H⁻¹ • w, dw)
    let F : GapL2 := WithLp.toLp 2 (0, U)
    Real.exp (-smoothLevel γ (δ / 32) A t i a) ^ 2 * H ^ (1 / 2 : ℝ) *
      (‖G Z‖ ^ 2 + ‖G F‖ ^ 2) ≤
      16 * (H ^ (1 / 4 : ℝ) *
        (annularTailX levels K Δ (γ * a) C H (T w) (T dw) ^ 2 +
          annularTailY levels K Δ (γ * a) C H (T U) ^ 2)) := by
  intro H levels Δ G Z F
  let P := enlargedThresholdProjection C H (K i)
  have hH : 0 < H := mul_pos hh (Real.exp_pos _)
  have hPsmul : P (H⁻¹ • w) = H⁻¹ • P w := by
    have he := G.map_smul H⁻¹ (WithLp.toLp 2 (w, (0 : L²)))
    rw [← WithLp.toLp_smul, Prod.smul_mk] at he
    dsimp only [G] at he
    simp only [annularGapSpatialProjection_apply] at he
    exact congrArg (fun z : GapL2 ↦ z.fst) he
  have hPzero : P 0 = 0 := by
    have he := congrArg (fun z : GapL2 ↦ z.fst) G.map_zero
    change (G (WithLp.toLp 2 (0, 0))).fst = 0 at he
    simpa only [G, annularGapSpatialProjection_apply, WithLp.toLp_fst, P] using he
  have hZG : ‖G Z‖ ^ 2 = (H⁻¹ * ‖P w‖) ^ 2 + ‖P dw‖ ^ 2 := by
    dsimp only [Z, G]
    rw [annularGapSpatialProjection_apply, WithLp.prod_norm_eq_of_L2,
      Real.sq_sqrt (by positivity)]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, P] at hPsmul ⊢
    rw [hPsmul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hH)]
  have hFG : ‖G F‖ ^ 2 = ‖P U‖ ^ 2 := by
    dsimp only [F, G, P]
    rw [annularGapSpatialProjection_apply, WithLp.prod_norm_eq_of_L2,
      Real.sq_sqrt (by positivity)]
    change ‖P 0‖ ^ 2 + ‖P U‖ ^ 2 = ‖P U‖ ^ 2
    simp only [hPzero, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add]
  have hm : ‖G Z‖ ^ 2 + ‖G F‖ ^ 2 ≤ (H⁻¹ * ‖P w‖ + ‖P dw‖ + ‖P U‖) ^ 2 := by
    rw [hZG, hFG]
    have h₁ : 0 ≤ H⁻¹ * ‖P w‖ := by positivity
    have h₂ := norm_nonneg (P dw)
    have h₃ := norm_nonneg (P U)
    nlinarith only [mul_nonneg h₁ h₂, mul_nonneg h₁ h₃, mul_nonneg h₂ h₃]
  exact (mul_le_mul_of_nonneg_left hm (by positivity)).trans
    (smooth_annular_physical_slice_squared_cost ht hA hB hC hp hK₀ hgap hh hh₁ hδ ha hL γ i w dw U hΛ)

/-- Reflection and conjugation give the Weyl adjoint on an uncompressed
profile when the full spatial pairing kernel is integrable. This form also
allows the volume shift measure. -/
theorem integral_weyl_fourier_op_adjoint_of_integrable
    {μ : Measure Space} [SFinite μ] (q : Space → Space → ℂ) (v w : Space → ℂ)
    (hK : Integrable (fun p : Space × Space ↦
      q p.1 (p.2 - (1 / 2 : ℝ) • p.1) * v (p.2 - p.1) * star (w p.2))
      (μ.prod (volume : Measure Space))) :
    (∫ ξ, weylFourierOp μ q v ξ * star (w ξ)) =
      ∫ η, v η * star (weylFourierOp (μ.map fun z : Space ↦ -z)
        (fun z ξ ↦ star (q (-z) ξ)) w η) := by
  let K (p : Space × Space) :=
    q p.1 (p.2 - (1 / 2 : ℝ) • p.1) * v (p.2 - p.1) * star (w p.2)
  let e := MeasurableEquiv.shearAddRight Space
  have he : MeasurePreserving e (μ.prod (volume : Measure Space)) (μ.prod volume) :=
    measurePreserving_prod_add μ volume
  have hK' := he.integrable_comp_of_integrable (show Integrable K (μ.prod volume) from hK)
  have hshift (z η : Space) :
      K (e (z, η)) = q z (η + (1 / 2 : ℝ) • z) * v η * star (w (η + z)) := by
    change K (z, z + η) = _
    have hhalf : z + η - (1 / 2 : ℝ) • z = η + (1 / 2 : ℝ) • z := by
      have hz : (1 / 2 : ℝ) • z + (1 / 2 : ℝ) • z = z := by
        rw [← add_smul, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, one_smul]
      calc
        _ = ((1 / 2 : ℝ) • z + (1 / 2 : ℝ) • z) + η - (1 / 2 : ℝ) • z := by rw [hz]
        _ = _ := by abel
    dsimp only [K]
    rw [hhalf, add_sub_cancel_left, add_comm z η]
  have hreflect (η : Space) :
      weylFourierOp (μ.map fun z : Space ↦ -z) (fun z ξ ↦ star (q (-z) ξ)) w η =
        ∫ z, star (q z (η + (1 / 2 : ℝ) • z)) * w (η + z) ∂μ := by
    change (∫ z, star (q (-z) (η - (1 / 2 : ℝ) • z)) * w (η - z)
      ∂(μ.map (MeasurableEquiv.neg Space))) = _
    rw [integral_map_equiv (MeasurableEquiv.neg Space)]
    apply integral_congr_ae
    exact .of_forall fun z ↦ by
      change star (q (-(-z)) (η - (1 / 2 : ℝ) • (-z))) * w (η - (-z)) = _
      simp only [neg_neg, smul_neg, sub_neg_eq_add]
  calc
    _ = ∫ p, K p ∂(μ.prod volume) := by
      rw [integral_prod_symm _ (show Integrable K (μ.prod volume) from hK)]
      simp only [weylFourierOp, ← integral_mul_const, K]
    _ = ∫ p, (K ∘ e) p ∂(μ.prod volume) := (he.integral_comp' K).symm
    _ = _ := by
      rw [integral_prod_symm _ hK']
      apply integral_congr_ae
      exact .of_forall fun η ↦ by
        change (∫ z, K (e (z, η)) ∂μ) =
          v η * star (weylFourierOp (μ.map fun z : Space ↦ -z)
            (fun z ξ ↦ star (q (-z) ξ)) w η)
        rw [hreflect]
        simp only [hshift, Complex.star_def, ← integral_conj,
          ← integral_const_mul, map_mul, Complex.conj_conj]
        apply integral_congr_ae
        exact .of_forall fun z ↦ by ring

/-- The Fourier commutator of the scalar drift and a metric entry consists
of the two ordered midpoint product defects. Joint integrability permits
an order-one outer factor and a volume shift measure. -/
theorem weyl_fourier_commutator_eq_product_defects_of_integrable
    {μ ν : Measure Space} [SFinite μ] [SFinite ν]
    (q f : Space → Space → ℂ) (u : Space → ℂ) (x : Space)
    (h₁ : Integrable (fun p : Space × Space ↦
      weylComposeAmplitude q f p.1 p.2 (x - (1 / 2 : ℝ) • (p.1 + p.2)) *
        u (x - (p.1 + p.2))) (μ.prod ν))
    (h₂ : Integrable (fun p : Space × Space ↦
      weylComposeAmplitude f q p.1 p.2 (x - (1 / 2 : ℝ) • (p.1 + p.2)) *
        u (x - (p.1 + p.2))) (ν.prod μ)) :
    weylFourierOp μ q (weylFourierOp ν f u) x - weylFourierOp ν f (weylFourierOp μ q u) x =
      weylPairIntegral μ ν (fun p y ↦
        (weylComposeAmplitude q f p.1 p.2 y - q p.1 y * f p.2 y) -
        (weylComposeAmplitude f q p.2 p.1 y - f p.2 y * q p.1 y)) u x := by
  rw [weyl_fourier_op_comp_of_integrable q f u x h₁,
    weyl_fourier_op_comp_of_integrable f q u x h₂]
  unfold weylPairIntegral
  rw [← integral_prod_swap (fun p : Space × Space ↦
    weylComposeAmplitude f q p.1 p.2 (x - (1 / 2 : ℝ) • (p.1 + p.2)) *
      u (x - (p.1 + p.2)))]
  have hi := h₂.swap
  change Integrable (fun p : Space × Space ↦
    weylComposeAmplitude f q p.2 p.1 (x - (1 / 2 : ℝ) • (p.2 + p.1)) *
      u (x - (p.2 + p.1))) (μ.prod ν) at hi
  simp only [Prod.fst_swap, Prod.snd_swap]
  rw [← integral_sub h₁ hi]
  apply integral_congr_ae
  exact .of_forall fun p ↦ by
    simp only [add_comm p.2 p.1]
    ring

/-- The Schwartz half-density drift represents the drift in the actual
physical Hill evolution on any slice with Schwartz coefficients and row. -/
theorem adjointSpatialDriftSlice_eq_annularPhysicalDrift
    {B : Fin 3 → ScalarCoordinates 3 → ℝ} {u : ScalarCoordinates 3 → ℝ}
    {b : Fin 3 → S} {v : S} (a : ℝ) (y : Space)
    (hB : ∀ i, DifferentiableAt ℝ (B i) (scalarSliceMap a y))
    (hu : DifferentiableAt ℝ u (scalarSliceMap a y))
    (hb : ∀ i z, b i z = (B i (scalarSliceMap a z) : ℂ))
    (hv : ∀ z, v z = (u (scalarSliceMap a z) : ℂ)) :
    adjointSpatialDriftSlice b v y = (annularPhysicalDrift B u (scalarSliceMap a y) : ℂ) := by
  let x := scalarSliceMap a y
  let U := Complex.ofRealCLM ∘ u
  have hU : DifferentiableAt ℝ U x := Complex.ofRealCLM.differentiableAt.comp x hu
  have hd (e : ScalarCoordinates 3) :
      fderiv ℝ U x e = (fderiv ℝ u x e : ℂ) := by
    rw [Complex.ofRealCLM.fderiv_comp_left hu, ContinuousLinearMap.comp_apply]
    rfl
  rw [adjointSpatialDriftSlice_eq_adjointSpatialDrift a y hB hU hb hv]
  change adjointSpatialDrift B U x = (annularPhysicalDrift B u x : ℂ)
  have he (i : Fin 3) : scalarSkewDirection (scalarSpatialDirection i) (B i) U x =
      B i x • (fderiv ℝ u x (scalarSpatialDirection i) : ℂ) +
        (fderiv ℝ (B i) x (scalarSpatialDirection i) / 2) • U x := by
    rw [scalarSkewDirection_apply (hB i) hU, hd]
  simp only [adjointSpatialDrift, Finset.sum_apply, he, Complex.real_smul, annularPhysicalDrift,
    Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat,
    Complex.ofReal_sum, Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_div, U, Function.comp_apply,
    Complex.ofRealCLM_apply]

/-- The physical radial variable is jointly smooth wherever its metric
quadratic form is positive. Both the evolving metric and the frequency
rescaling are differentiated by this statement. -/
theorem contDiffOn_annularPhysicalMagnitude
    {g : Fin 3 → Fin 3 → ST → ℝ} {H : ℝ → ℝ} {U : Set (ST × Space)}
    (hg : ∀ i j, ContDiff ℝ ∞ (g i j)) (hH : ContDiff ℝ ∞ H)
    (hpos : ∀ x ∈ U, 0 < ∑ i : Fin 3, ∑ j : Fin 3,
      g i j x.1 * (H x.1.1 * x.2 i) * (H x.1.1 * x.2 j)) :
    ContDiffOn ℝ ∞ (fun x : ST × Space ↦
      annularPhysicalMagnitude (fun i j ↦ g i j x.1) (H x.1.1) x.2) U := by
  have hcoord (i : Fin 3) : ContDiff ℝ ∞ (fun x : ST × Space ↦ x.2 i) := by
    let L := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).toContinuousLinearMap
    exact L.contDiff.comp contDiff_snd
  have hcov (i : Fin 3) : ContDiff ℝ ∞ (fun x : ST × Space ↦ H x.1.1 * x.2 i) :=
    (hH.comp (contDiff_fst.comp contDiff_fst)).mul (hcoord i)
  have hquad : ContDiff ℝ ∞ (fun x : ST × Space ↦ ∑ i : Fin 3, ∑ j : Fin 3,
      g i j x.1 * (H x.1.1 * x.2 i) * (H x.1.1 * x.2 j)) :=
    ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦
      (((hg i j).comp contDiff_fst).mul (hcov i)).mul (hcov j)
  exact hquad.contDiffOn.sqrt (fun x hx ↦ (hpos x hx).ne')

/-- Pull the smooth square symbols back to the physical time, position and
covector on the positive metric region. The first phase coordinate is the
rescaled metric radius. -/
theorem annularPhysical_gap_square_symbols
    {g : Fin 3 → Fin 3 → ST → ℝ} {H θ : ℝ → ℝ} {U : Set (ST × Space)}
    (hg : ∀ i j, ContDiff ℝ ∞ (g i j)) (hH : ContDiff ℝ ∞ H) (hθ : ContDiff ℝ ∞ θ)
    (hquad : ∀ x ∈ U, 0 < ∑ i : Fin 3, ∑ j : Fin 3,
      g i j x.1 * (H x.1.1 * x.2 i) * (H x.1.1 * x.2 j))
    {M A : ℝ × ℝ → Mat} {V : Set (ℝ × ℝ)} (hV : IsOpen V)
    (hM : ContDiffOn ℝ ∞ M V) (hA : ContDiffOn ℝ ∞ A V)
    (hpos : ∀ x ∈ V, (annularEnergyMatrix M A (0, 1) x).PosDef)
    {χ : ℝ × ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχK : HasCompactSupport χ)
    (hχV : tsupport χ ⊆ V) :
    let phase := fun x : ST × Space ↦
      (annularPhysicalMagnitude (fun i j ↦ g i j x.1) (H x.1.1) x.2, θ x.1.1)
    ContDiffOn ℝ ∞ (fun x ↦ χ (phase x) ^ 2 • M (phase x)) U ∧
      ContDiffOn ℝ ∞ (fun x ↦ χ (phase x) • (1 : Mat)) U ∧
      ∃ R : ST × Space → Mat, ContDiffOn ℝ ∞ R U ∧
        ∀ x, χ (phase x) ^ 2 • (annularEnergyMatrix M A (0, 1) (phase x) + 1) =
          (χ (phase x) • (1 : Mat))ᵀ * (χ (phase x) • (1 : Mat)) + (R x)ᵀ * R x := by
  intro phase
  have hphase : ContDiffOn ℝ ∞ phase U := (contDiffOn_annularPhysicalMagnitude hg hH hquad).prodMk
    (hθ.comp (contDiff_fst.comp contDiff_fst)).contDiffOn
  obtain ⟨hS, hChi, R, hR, hsq, _⟩ := localized_annular_gap_square_symbols hV hM hA hpos hχ hχK hχV
  exact ⟨hS.comp_contDiffOn hphase, hChi.comp_contDiffOn hphase, R ∘ phase,
    hR.comp_contDiffOn hphase, fun x ↦ hsq (phase x)⟩

/-- Integrating the enlarged-annulus contribution of the physical pair gives
the quarter-power density in the physical displacement, velocity and source. -/
theorem integral_smooth_annular_hill_pair_squared_cost {A t K : ℕ → ℝ}
    (ht : ∀ j, 0 < t j) (hA : ∀ j, 0 ≤ A j)
    (hB : Tendsto (fun j ↦ A j - Real.sqrt (A j)) atTop atTop)
    {C p h δ a b : ℝ} (hC : 10 ≤ C) (hp : 1 ≤ p)
    (hK₀ : 100 * C < K 0) (hgap : ∀ j, 10 ^ 5 * p * C ^ 4 * K j < K (j + 1))
    (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 ≤ δ) (ha : 0 ≤ a) (hab : a ≤ b)
    (hL : ∀ s ∈ Icc a b, 1 ≤ Real.log (sourceScheduleScale h δ s)⁻¹)
    (γ : ℝ) (i : ℕ) (w dw U : ℝ → L²)
    (hΛ : ∀ s ∈ Icc a b, MemLp (fun ξ ↦ japaneseBracket ξ • T (w s) ξ) 2 volume) :
    let H := sourceScheduleScale h δ
    let G := fun s ↦ annularGapSpatialProjection C (H s) (K i)
    let Z : ℝ → GapL2 := fun s ↦ WithLp.toLp 2 ((H s)⁻¹ • w s, dw s)
    let F : ℝ → GapL2 := fun s ↦ WithLp.toLp 2 (0, U s)
    let localMass := fun s ↦ Real.exp (-smoothLevel γ (δ / 32) A t i s) ^ 2 *
      H s ^ (1 / 2 : ℝ) * (‖G s (Z s)‖ ^ 2 + ‖G s (F s)‖ ^ 2)
    let density := fun s ↦
      let levels := sourceActiveLevels (fun j ↦ A j - Real.sqrt (A j)) hB s
      let Δ := fun j ↦ smoothStageIncrement A t δ j s
      H s ^ (1 / 4 : ℝ) *
        (annularTailX levels K Δ (γ * s) C (H s) (T (w s)) (T (dw s)) ^ 2 +
          annularTailY levels K Δ (γ * s) C (H s) (T (U s)) ^ 2)
    IntervalIntegrable localMass volume a b → IntervalIntegrable density volume a b →
      (∫ s in a..b, localMass s) ≤ 16 * ∫ s in a..b, density s := by
  intro H G Z F localMass density hlocal hdensity
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on hab hlocal (hdensity.const_mul 16) (fun s hs ↦
    smooth_annular_hill_pair_squared_cost ht hA hB hC hp hK₀ hgap hh hh₁ hδ (ha.trans hs.1)
      (hL s hs) γ i (w s) (dw s) (U s) (hΛ s hs))

end NLW
