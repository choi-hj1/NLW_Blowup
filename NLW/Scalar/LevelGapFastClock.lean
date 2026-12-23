module

public import NLW.Scalar.LevelGapPhysicalInterval

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Neighboring physical Hill squares at the fast phase -/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Matrix Matrix.Norms.Elementwise SchwartzMap

namespace NLW

local notation "ST" => ℝ × Space
local notation "CT" => ScalarCoordinates 3
local notation "S" => 𝓢(Space, ℂ)
local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "GapL²" => WithLp 2 (L² × L²)
local notation "Blocks" => Fin 2 → Fin 2 → L² →L[ℂ] L²
local notation "Σ" => (volume + Measure.dirac (0 : Space))
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ

/-- The physical Hill phase for the exponential schedule. -/
@[expose] def levelGapFastPhase (h δ t : ℝ) : ℝ :=
  (δ * sourceScheduleScale h δ t)⁻¹

private theorem contDiff_gap_schedule (h δ : ℝ) :
    ContDiff ℝ ∞ (sourceScheduleScale h δ) :=
  contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))

/-- The fast phase is smooth for a positive initial scale and rate. -/
theorem contDiff_levelGapFastPhase {h δ : ℝ} (hh : 0 < h) (hδ : 0 < δ) :
    ContDiff ℝ ∞ (levelGapFastPhase h δ) :=
  (contDiff_const.mul (contDiff_gap_schedule h δ)).inv fun _ ↦
    mul_ne_zero hδ.ne' (mul_pos hh (Real.exp_pos _)).ne'

private theorem hasDerivAt_gap_schedule (h δ t : ℝ) :
    HasDerivAt (sourceScheduleScale h δ) (-δ * sourceScheduleScale h δ t) t := by
  have he : -δ * sourceScheduleScale h δ t = h * (Real.exp (-δ * t) * -δ) := by
    unfold sourceScheduleScale
    ring
  rw [he]
  change HasDerivAt (fun s ↦ h * Real.exp (-δ * s)) _ t
  simpa only [id_eq, mul_one] using (((hasDerivAt_id t).const_mul (-δ)).exp.const_mul h)

/-- The fast phase has speed equal to the reciprocal physical scale. -/
theorem hasDerivAt_levelGapFastPhase {h δ : ℝ} (hh : 0 < h) (hδ : 0 < δ) (t : ℝ) :
    HasDerivAt (levelGapFastPhase h δ) (sourceScheduleScale h δ t)⁻¹ t := by
  have hH : sourceScheduleScale h δ t ≠ 0 := (mul_pos hh (Real.exp_pos _)).ne'
  have hphase := ((hasDerivAt_gap_schedule h δ t).const_mul δ).inv (mul_ne_zero hδ.ne' hH)
  change HasDerivAt (levelGapFastPhase h δ) _ t at hphase
  convert hphase using 1
  field_simp [hδ.ne', hH]

/-- At the physical fast phase the angular derivative and the two ordered
principal products of the generator give the two transpose squares. -/
theorem level_gap_fast_clock_principal_square_eq
    {V₀ : ℝ → ℝ} {P : ℝ → Mat} {χ : ℝ → ℝ} (hP : ContDiff ℝ ∞ P)
    (hpos : ∀ k, χ k ≠ 0 → ∀ θ, (annularEnergyMatrix (P ∘ Prod.snd)
      (levelGapGenerator V₀) (0, 1) (k, θ)).PosDef)
    (m : ST → LevelMetric) (h δ t : ℝ) (y ξ : Space) :
    let H := sourceScheduleScale h δ
    let θ := levelGapFastPhase h δ
    let k := levelGapAngularRadius (m (t, y)) (H t) ξ
    let A := annularHillGenerator k (V₀ (θ t))
    let Q := levelGapPhysicalProfile V₀ P χ 0 m H θ t y ξ
    let Qfast := levelGapPhysicalProfile V₀ (deriv P) χ 0 m H θ t y ξ
    let C := levelGapPhysicalProfile V₀ P χ 1 m H θ t y ξ
    let R := levelGapPhysicalProfile V₀ P χ 2 m H θ t y ξ
    Qfast + Aᵀ * Q + Q * A = Cᵀ * C + Rᵀ * R :=
  levelGapProfiles_square_eq hP hpos
    (levelGapAngularRadius (m (t, y)) (sourceScheduleScale h δ t) ξ, levelGapFastPhase h δ t)

private theorem eq_of_fast_clock_weyl_rep
    {q : Space → Space → ℂ} {Q R : L² →L[ℂ] L²}
    (hQ : ∀ v : L², Q v =ᵐ[volume] weylFourierOp Σ q v)
    (hR : ∀ v : L², R v =ᵐ[volume] weylFourierOp Σ q v) : Q = R :=
  ContinuousLinearMap.ext fun v ↦ Lp.ext ((hQ v).trans (hR v).symm)

/-- The compact test yields neighboring physical Weyl squares on an interval
containing its time support. The generator, source remainder, and Weyl
symbols all evaluate the Hill potential at the physical fast phase.
The signed error retains the ordered operator and principal-product pairings. -/
theorem integral_compact_test_physical_gap_fast_clock_neighboring_squares_le
    {B : Fin 3 → ST → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {V : ST → ℝ}
    {Ω : Set ST} (w : weightedLevelCompactTests Ω) {a h δ γ R b₀ : ℝ}
    (hstart : ∀ x ∈ tsupport (w : ST → ℝ), a < x.1) (hh : 0 < h) (hδ : 0 < δ)
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (hsym : ∀ i j, g j i = g i j)
    {A widths : ℕ → ℝ} (ht : ∀ j, 0 < widths j) (i : ℕ)
    {V₀ : ℝ → ℝ} {P : ℝ → Mat} {χ : ℝ → ℝ}
    {l u₀ ε : ℝ} (hl : 0 < l) (hε : 0 < ε)
    (hP : ContDiff ℝ ∞ P) (hχ : ContDiff ℝ ∞ χ)
    (hprofiles : ∀ n, ContDiff ℝ ∞ (levelGapProfiles V₀ P χ n))
    (hχs : ∀ k ∉ Icc l u₀, χ k = 0)
    {K : Set Space} (hK : IsCompact K) (y₀ : Space)
    {m : ST → LevelMetric} (hm : ContDiff ℝ ∞ m)
    (hmetric : ∀ i j x, g i j x = m x (EuclideanSpace.single j 1) i)
    (hell : ∀ t y ξ, ε * ‖ξ‖ ^ 2 ≤ levelMetricSq (m (t, y)) ξ)
    (hExt : ∀ t y, y ∉ K → m (t, y) = m (t, y₀))
    (Q Qfast Qslow C Sroot : ℝ → Blocks)
    (hQ : ∀ t i j (v : L²), Q t i j v =ᵐ[volume] weylFourierOp Σ
      (levelGapPhysicalAmplitude V₀ P χ 0 m (sourceScheduleScale h δ) (levelGapFastPhase h δ) y₀ i j t) v)
    (hC : ∀ t i j (v : L²), C t i j v =ᵐ[volume] weylFourierOp Σ
      (levelGapPhysicalAmplitude V₀ P χ 1 m (sourceScheduleScale h δ) (levelGapFastPhase h δ) y₀ i j t) v)
    (hS : ∀ t i j (v : L²), Sroot t i j v =ᵐ[volume] weylFourierOp Σ
      (levelGapPhysicalAmplitude V₀ P χ 2 m (sourceScheduleScale h δ) (levelGapFastPhase h δ) y₀ i j t) v)
    (hQfast : ∀ t i j (v : L²), Qfast t i j v =ᵐ[volume] weylFourierOp Σ
      (levelGapPhysicalAmplitude V₀ (deriv P) χ 0 m (sourceScheduleScale h δ) (levelGapFastPhase h δ) y₀ i j t) v)
    (hQslow : ∀ t i j (v : L²), Qslow t i j v =ᵐ[volume] weylFourierOp Σ
      (levelGapShiftAmplitude
        (fun y ξ ↦
          let k := fun a ↦ levelGapAngularRadius (m (a, y)) (sourceScheduleScale h δ a) ξ
          (2 * χ (k t) * deriv χ (k t) * deriv k t) • (P (levelGapFastPhase h δ t) i j : ℂ))
        (fun ξ ↦
          let k := fun a ↦ levelGapAngularRadius (m (a, y₀)) (sourceScheduleScale h δ a) ξ
          (2 * χ (k t) * deriv χ (k t) * deriv k t) • (P (levelGapFastPhase h δ t) i j : ℂ))) v) :
    ∃ (b : ℝ) (p₁ p₂ : 𝓢(ST, ℂ)) (g₁ : ℝ → Fin 3 → Fin 3 → S)
      (d u : ℝ → L² × L²),
      a < b ∧ (∀ x ∈ tsupport (w : ST → ℝ), x.1 < b) ∧
      (∀ t y, p₁ (t, y) = ((sourceScheduleScale h δ t)⁻¹ * (w : ST → ℝ) (t, y) : ℝ)) ∧
      (∀ t y, p₂ (t, y) = (scalarTransport (fun j ↦ B j ∘ levelPhysicalCoordinates)
        (w ∘ levelPhysicalCoordinates) (scalarSliceMap t y) : ℝ)) ∧
      (∀ t i j, g₁ t j i = g₁ t i j) ∧
      (∀ t i j y, (g i j (t, y) : ℂ) = (g i j (t, y₀) : ℂ) + g₁ t i j y) ∧
      let H := sourceScheduleScale h δ
      let z (t : ℝ) : GapL² := WithLp.toLp 2 (spacetimeSchwartzSliceL2 p₁ t, spacetimeSchwartzSliceL2 p₂ t)
      let M (t : ℝ) := annularPhysicalHillAction (H t) (V₀ (levelGapFastPhase h δ t)) (fun i j ↦ (g i j (t, y₀) : ℂ))
        (g₁ t) (physicalGapSchwartzSlice p₁ t, physicalGapSchwartzSlice p₂ t)
      let Az (t : ℝ) : GapL² := WithLp.toLp 2 ((annularRealSchwartzPart (M t).1).toLp 2,
        (annularRealSchwartzPart (M t).2).toLp 2)
      let B' := fun j ↦ B j ∘ levelPhysicalCoordinates
      let Z₁ := fun x : CT ↦ (H x.1)⁻¹ * (w : ST → ℝ) (levelPhysicalCoordinates x)
      let Z₂ := scalarTransport B' (w ∘ levelPhysicalCoordinates)
      let res (t : ℝ) (y : Space) :=
        let x := scalarSliceMap t y
        annularPhysicalRemainder δ b₀ (H t) (V (t, y) - (H t)⁻¹ ^ 2 * V₀ (levelGapFastPhase h δ t))
          (annularPhysicalMetricCorrection (g₁ t) y).re (Z₁ x, Z₂ x) +
          (0, physicalLevelOperator B g V b₀ w (t, y))
      (∀ t, ((d t).1 : Space → ℂ) =ᵐ[volume] (fun y ↦
        (annularPhysicalDrift B' Z₁ (scalarSliceMap t y) : ℝ))) ∧
      (∀ t, ((d t).2 : Space → ℂ) =ᵐ[volume] (fun y ↦
        (annularPhysicalDrift B' Z₂ (scalarSliceMap t y) : ℝ))) ∧
      (∀ t, ((u t).1 : Space → ℂ) =ᵐ[volume] (fun y ↦ ((res t y).1 : ℂ))) ∧
      (∀ t, ((u t).2 : Space → ℂ) =ᵐ[volume] (fun y ↦ ((res t y).2 : ℂ))) ∧
      (∀ t, HasDerivAt z ((H t)⁻¹ • Az t + WithLp.toLp 2 (u t) - WithLp.toLp 2 (d t)) t) ∧
      z a = 0 ∧ z b = 0 ∧
      let r := levelRamp (A i) R
      let F := smoothLevel γ (δ / 32) A widths i
      let G := smoothLevel γ (δ / 32) A widths (i + 1)
      let q := fun t ↦ levelGapWeylBlock (Q t)
      let qf := fun t ↦ levelGapWeylBlock (Qfast t)
      let qs := fun t ↦ levelGapWeylBlock (Qslow t)
      let c := fun t ↦ levelGapWeylBlock (C t)
      let s := fun t ↦ levelGapWeylBlock (Sroot t)
      let Bz := fun t ↦ WithLp.toLp 2 (d t)
      let uz := fun t ↦ WithLp.toLp 2 (u t)
      ∀ (AstarQz BQz : ℝ → GapL²) (p : Fin 4 → ℝ → GapL²),
        (∀ t ∈ uIcc a b, inner ℝ (Az t) (q t (z t)) = inner ℝ (z t) (AstarQz t)) →
        (∀ t ∈ uIcc a b, inner ℝ (Bz t) (q t (z t)) = -inner ℝ (z t) (BQz t)) →
        (∀ t ∈ uIcc a b, inner ℝ (z t) (qf t (z t) + p 0 t + p 1 t) =
          inner ℝ (z t) (p 2 t + p 3 t)) →
        let errors := physicalGapSignedError H r F δ z Az AstarQz Bz BQz uz p q qs c s
        let square (J : ℝ → ℝ) (t : ℝ) :=
          (r t * Real.exp (-J t) * H t ^ (-(1 / 4) : ℝ)) ^ 2
        let squares (t : ℝ) := square F t * (‖c t (z t)‖ ^ 2 + ‖s t (z t)‖ ^ 2)
        IntervalIntegrable errors volume a b ∧
          IntervalIntegrable squares volume a b ∧
          (∫ t in a..b, squares t) = -(∫ t in a..b, errors t) ∧
          ∀ J ∈ ({F, G} : Set (ℝ → ℝ)),
            (∫ t in a..b, square J t * ‖c t (z t)‖ ^ 2) ≤ -(∫ t in a..b, errors t) := by
  have hw := w.property.1
  have hwc := w.property.2.1
  obtain ⟨p₁, p₂, hp₁, hp₂⟩ := exists_physical_gap_schwartz_rows hw hwc hB h δ
  obtain ⟨b, hab, hb, hend⟩ := exists_physical_gap_time_endpoints hw hwc hB hstart h δ p₁ p₂ hp₁ hp₂
  have hext (t : ℝ) (i j : Fin 3) (y : Space) (hy : y ∉ K) :
      g i j (t, y) = g i j (t, y₀) := by
    rw [hmetric, hmetric, hExt t y hy]
  obtain ⟨g₁, hg₁sym, hg₁⟩ := exists_physical_gap_metric_schwartz hK hg hsym y₀ hext
  choose d u hd₁ hd₂ hu₁ hu₂ hdu using fun t ↦
    exists_physical_gap_interval_row_derivative (V := V) (b := b₀) hh hB hg hw hwc (V₀ ∘ levelGapFastPhase h δ) t
      (fun i j ↦ (g i j (t, y₀) : ℂ)) (g₁ t) (hg₁sym t) (hg₁ t) p₁ p₂ hp₁ hp₂
  have ha (y : Space) : (a, y) ∉ tsupport (w : ST → ℝ) :=
    fun hy ↦ lt_irrefl a (hstart (a, y) hy)
  have hb' (y : Space) : (b, y) ∉ tsupport (w : ST → ℝ) :=
    fun hy ↦ lt_irrefl b (hb (b, y) hy)
  refine ⟨b, p₁, p₂, g₁, d, u, hab, hb, hp₁, hp₂, hg₁sym, hg₁, hd₁, hd₂, hu₁, hu₂,
    hdu, hend a (Or.inl le_rfl), hend b (Or.inr le_rfl), ?_⟩
  intro r F G q qf qs c s Bz uz AstarQz BQz p hA hD hp
  have hHp (t : ℝ) : 0 < sourceScheduleScale h δ t := mul_pos hh (Real.exp_pos _)
  have hH := contDiff_gap_schedule h δ
  have hθ := contDiff_levelGapFastPhase hh hδ
  have hθd := hasDerivAt_levelGapFastPhase hh hδ
  obtain ⟨Q₁, C₁, S₁, Qf₁, Qs₁, hQ₁, _, _, hQf₁, hQs₁, hQd⟩ :=
    exists_levelGapPhysicalWeylBlocks hl hε hP hχ hprofiles hχs hK y₀ hm hH hθ hHp hθd hell hExt
  have heQ : Q₁ = Q := funext fun t ↦ funext fun i ↦ funext fun j ↦
    eq_of_fast_clock_weyl_rep (hQ₁ t i j) (hQ t i j)
  have heQf : Qf₁ = Qfast := funext fun t ↦ funext fun i ↦ funext fun j ↦
    eq_of_fast_clock_weyl_rep (hQf₁ t i j) (hQfast t i j)
  have heQs : Qs₁ = Qslow := funext fun t ↦ funext fun i ↦ funext fun j ↦
    eq_of_fast_clock_weyl_rep (hQs₁ t i j) (hQslow t i j)
  rw [heQ, heQf, heQs] at hQd
  have hz {n : Fin 3} (k : ℝ) (hk : k ∉ Icc l u₀) (ϑ : ℝ) :
      levelGapProfiles V₀ P χ n (k, ϑ) = 0 :=
    levelGapProfiles_eq_zero_of_cutoff_zero (hχs k hk) n ϑ
  have hreg {n : Fin 3} {T : ℝ → Blocks}
      (hT : ∀ t i j (v : L²), T t i j v =ᵐ[volume] weylFourierOp Σ
        (levelGapPhysicalAmplitude V₀ P χ n m (sourceScheduleScale h δ) (levelGapFastPhase h δ) y₀ i j t) v)
      (i j : Fin 2) : Differentiable ℝ (fun t ↦ T t i j) ∧
        Continuous (deriv (fun t ↦ T t i j)) :=
    differentiable_levelGapPhysicalWeylCurve hl hε (hprofiles n) hz hK y₀
      hm hH hθ hHp hell hExt i j (fun t ↦ hT t i j)
  obtain ⟨herr, hbound⟩ :=
    integral_physical_gap_neighboring_squares_le_of_weyl_blocks hw hB hab.le hh hδ.le ht i
      ha hb' p₁ p₂ hp₁ hp₂
      _ AstarQz Bz BQz uz p Q Qfast Qslow C Sroot (hreg hQ)
      (fun i j ↦ (hreg hC i j).1.continuous) (fun i j ↦ (hreg hS i j).1.continuous)
      (fun t _ ↦ hdu t) hQd hA hD hp
  intro errors square squares
  have hzcont := continuous_iff_continuousAt.mpr fun t ↦ (hdu t).continuousAt
  have hblock {T : ℝ → Blocks}
      (hT : ∀ i j, Differentiable ℝ (fun t ↦ T t i j)) :
      Continuous (fun t ↦ levelGapWeylBlock (T t)) :=
    continuous_iff_continuousAt.mpr fun t ↦
      (hasDerivAt_levelGapWeylBlock (fun i j ↦ (hT i j t).hasDerivAt)).continuousAt
  have hc := (hblock (fun i j ↦ (hreg hC i j).1)).clm_apply hzcont
  have hs := (hblock (fun i j ↦ (hreg hS i j).1)).clm_apply hzcont
  have hr := contDiff_levelRamp (A i) R
  have hF := contDiff_smoothLevel γ (δ / 32) A widths i
  have hweight : Continuous (square F) :=
    ((hr.continuous.mul (Real.continuous_exp.comp hF.continuous.neg)).mul
      (hH.continuous.rpow_const fun t ↦ Or.inl (hHp t).ne')).pow 2
  have hsquares : IntervalIntegrable squares volume a b :=
    (hweight.mul ((hc.norm.pow 2).add (hs.norm.pow 2))).intervalIntegrable a b
  refine ⟨herr, hsquares, ?_, hbound⟩
  exact integral_annular_gap_weighted_squares_eq (Qfast := qf) (Qslow := qs)
    (Or.inr (by rw [hend a (Or.inl le_rfl), inner_zero_left]))
    (Or.inr (by rw [hend b (Or.inr le_rfl), inner_zero_left]))
    (fun t _ ↦ hHp t) (fun t _ ↦ hasDerivAt_gap_schedule h δ t)
    (fun t _ ↦ ((hr.differentiable (by simp)) t).hasDerivAt)
    (fun t _ ↦ ((hF.differentiable (by simp)) t).hasDerivAt)
    (fun t _ ↦ hdu t) (fun t _ ↦ hQd t)
    (fun t _ ↦ by
      let zt : GapL² := WithLp.toLp 2 (spacetimeSchwartzSliceL2 p₁ t, spacetimeSchwartzSliceL2 p₂ t)
      have hEval := (ContinuousLinearMap.apply ℝ GapL² zt).hasFDerivAt.comp_hasDerivAt t (hQd t)
      exact hEval.unique (level_gap_physical_weyl_blocks_derivative_apply hQd t zt))
    hA hD hp hsquares herr

end NLW
