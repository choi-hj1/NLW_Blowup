module

public import NLW.Angular.AdjustedEquation
public import NLW.Angular.TraceTime

import NLW.Angular.InverseBounds

/-! # Uniform time derivative bounds for the corrected spherical heat inverse -/

public section

open Function Set
open scoped ContDiff

namespace NLW

/-- Taking the spherical Laplacian of each spatial slice preserves joint smoothness. -/
theorem contDiff_uncurry_sphericalLaplaceAt {f : ℝ → Space → ℝ}
    (hf : ContDiff ℝ ∞ (uncurry f)) :
    ContDiff ℝ ∞ (uncurry fun t => sphericalLaplaceAt (f t)) := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  have hpartial {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : ℝ → Space → E}
      (hg : ContDiff ℝ ∞ (uncurry g)) :
      ContDiff ℝ ∞ (uncurry fun t => fderiv ℝ (g t)) := by
    have hs : ContDiffOn ℝ (∞ + 1) (uncurry g) (univ ×ˢ univ) := by
      simpa only [ENat.coe_top_add_one] using hg.contDiffOn
    simpa only [univ_prod_univ, contDiffOn_univ, uncurry_def] using hs.fderiv_right isOpen_univ
  have h₁ := hpartial (g := f) hf
  have h₂ := hpartial (g := fun t => fderiv ℝ (f t)) h₁
  have heq : (uncurry fun t => Laplacian.laplacian (f t)) =
      fun z : ℝ × Space => ∑ i, fderiv ℝ (fderiv ℝ (f z.1)) z.2 (e i) (e i) := by
    funext z
    change Laplacian.laplacian (f z.1) z.2 = _
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ e]
    simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hL : ContDiff ℝ ∞ (uncurry fun t => Laplacian.laplacian (f t)) := by
    rw [heq]
    exact ContDiff.sum fun _ _ => (h₂.clm_apply contDiff_const).clm_apply contDiff_const
  exact (hL.sub ((h₂.clm_apply contDiff_snd).clm_apply contDiff_snd)).sub
    (contDiff_const.mul (h₁.clm_apply contDiff_snd))

private theorem contDiff_heat_spatial_slice {g : ℝ → Space → ℝ}
    (hg : ContDiff ℝ ∞ (uncurry g)) (t : ℝ) : ContDiff ℝ ∞ (g t) :=
  hg.comp (contDiff_const.prodMk contDiff_id)

/-- The first time derivative of a scaled word of the corrected inverse has
arbitrary polynomial decay on scale `D₁²`. The constant depends only on the
decay order. At the base time the derivative is taken from the right. -/
theorem exists_abs_time_deriv_angularHeatAdjusted_word_le (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {J D₁ a M : ℝ} {f : ℝ → Space → ℝ} {F Uₐ : Space → ℝ},
        ContDiff ℝ ∞ (uncurry f) → ContDiff ℝ ∞ F → ContDiff ℝ ∞ Uₐ →
        0 < J → 0 ≤ a → a ≤ 1 → 1 ≤ D₁ ^ 2 → 0 ≤ M →
        (∀ w, ∃ A, 0 ≤ A ∧ HasHeatSourceDecay A a (D₁ ^ 2)
          (fun t => scaledAngularWord J w (f t))) →
        ∀ w : List (Fin 3 × Fin 3),
          let r := 1 / (2 * J)
          let b := D₁ ^ 2
          let G := fun z => F z - (J ^ 2)⁻¹ * sphericalLaplaceAt Uₐ z
          let g := fun t => scaledAngularWord J w (f t)
          let gLap := fun t z => r ^ 2 * sphericalLaplaceAt (g t) z
          (∃ A, 0 ≤ A ∧ HasHeatSourceDecay A a b gLap) →
          (∀ t ≥ a, ∀ z : UnitSphere, |g t (z : Space)| ≤ M * ((1 + t) ^ (j + 2))⁻¹) →
          (∀ t ≥ a, ∀ z : UnitSphere, |gLap t (z : Space)| ≤ M * ((1 + t) ^ (j + 2))⁻¹) →
          (∀ z : UnitSphere, |scaledAngularWord J w G (z : Space)| ≤ M) →
          ∀ x ≥ a, ∀ y : UnitSphere, ∃ d : ℝ,
            HasDerivWithinAt (fun t => scaledSphereWord J w (angularHeatAdjusted J D₁ a f F Uₐ t) y)
              d (Ici a) x ∧ |d| ≤ C * M * ((1 + x / b) ^ j)⁻¹ := by
  obtain ⟨C₁, hC₁, hu⟩ := exists_abs_angularHeatInverse_le_of_unit_time_decay j
  obtain ⟨C₂, hC₂, hv⟩ := exists_abs_derivWithin_angularHeatTraceAdjustment_le j
  refine ⟨1 + C₁ + C₂, add_nonneg (add_nonneg zero_le_one hC₁) hC₂, ?_⟩
  intro J D₁ a M f F Uₐ hf hF hUₐ hJ ha ha₁ hb hM hdec w r b G g gLap
    hdeclap hsize hsizeLap hsizeG x hx y
  obtain ⟨A, hA, hAlap⟩ := hdeclap
  have hb' := zero_lt_one.trans_le hb
  have hr : 0 < r := one_div_pos.mpr (mul_pos zero_lt_two hJ)
  have hg : ContDiff ℝ ∞ (uncurry g) := contDiff_uncurry_scaledAngularWord J w hf
  have hgLap : ContDiff ℝ ∞ (uncurry gLap) := by
    change ContDiff ℝ ∞ (fun p : ℝ × Space => r ^ 2 * sphericalLaplaceAt (g p.1) p.2)
    have hLap := contDiff_uncurry_sphericalLaplaceAt (f := g) hg
    exact (contDiff_const (c := r ^ 2)).mul hLap
  have hgLapSlice := contDiff_heat_spatial_slice (g := gLap) hgLap
  have hG : ContDiff ℝ ∞ G := hF.sub (contDiff_const.mul (contDiff_sphericalLaplaceAt hUₐ))
  have hGword := contDiff_scaledAngularWord J w hG
  let U := angularHeatInverse r b a gLap x y
  let V := r ^ 2 * angularHeatTraceAdjustment r b a (sphericalLaplaceAt (scaledAngularWord J w G)) x y
  let q := ((1 + x / b) ^ j)⁻¹
  have hU : |U| ≤ C₁ * M * q :=
    hu (f := gLap) (b := b) (x := x) y hr hb ha hx hgLap.continuous hgLapSlice hA hAlap hsizeLap
  have hV : |V| ≤ C₂ * M * q := by
    have h := hv (b := b) (x := x) hr ha ha₁ hb hx hM hGword hsizeG y
    rw [(angularHeatTraceAdjustment_solves_on_Ici (r := r) hGword hb' hx y).derivWithin
      (uniqueDiffOn_Ici a x hx)] at h
    exact h
  have hgx : |g x (y : Space)| ≤ M * ((1 + x / b) ^ j)⁻¹ := by
    have hx₀ := ha.trans hx
    have hbpos : 0 < b := hb'
    have hbase : 1 + x / b ≤ 1 + x := add_le_add le_rfl (div_le_self hx₀ hb)
    have hpow : (1 + x / b) ^ j ≤ (1 + x) ^ (j + 2) :=
      (pow_le_pow_left₀ (add_nonneg zero_le_one (div_nonneg hx₀ hbpos.le)) hbase j).trans
        (pow_le_pow_right₀ (le_add_of_nonneg_right hx₀) (Nat.le_add_right j 2))
    have hpos : 0 < (1 + x / b) ^ j :=
      pow_pos (add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg hx₀ hbpos.le)) _
    exact (hsize x hx y).trans (mul_le_mul_of_nonneg_left (inv_anti₀ hpos hpow) hM)
  have hsum : |g x (y : Space) + (U + V)| ≤ (1 + C₁ + C₂) * M * q :=
    calc
      _ ≤ |g x (y : Space)| + (|U| + |V|) :=
        (abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))
      _ ≤ M * q + (C₁ * M * q + C₂ * M * q) := add_le_add hgx (add_le_add hU hV)
      _ = _ := by rw [add_mul, add_mul, add_mul, add_mul, one_mul, add_assoc]
  refine ⟨g x (y : Space) + (U + V), ?_, hsum⟩
  have h := hasDerivWithinAt_scaledSphereWord_angularHeatAdjusted hf hF hUₐ hJ ha hb hx hdec w y
  have hEq : U = r ^ 2 * angularHeatInverse r b a (fun t => sphericalLaplaceAt (g t)) x y :=
    angularHeatInverse_const_mul r b a (r ^ 2) _ x y
  rw [hEq]
  change HasDerivWithinAt (fun t => scaledSphereWord J w (angularHeatAdjusted J D₁ a f F Uₐ t) y)
    (g x (y : Space) + (r ^ 2 * angularHeatInverse r b a (fun t => sphericalLaplaceAt (g t)) x y +
      r ^ 2 * angularHeatTraceAdjustment r b a (sphericalLaplaceAt (scaledAngularWord J w G)) x y))
    (Ici a) x
  rw [← mul_add]
  exact h

/-- On the closed interval from the base time to one, every scaled word of
the corrected inverse has a time derivative bounded by a uniform multiple
of the size bound `M`. -/
theorem exists_abs_time_deriv_angularHeatAdjusted_word_le_on_Icc :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {J D₁ a M : ℝ} {f : ℝ → Space → ℝ} {F Uₐ : Space → ℝ},
        ContDiff ℝ ∞ (uncurry f) → ContDiff ℝ ∞ F → ContDiff ℝ ∞ Uₐ →
        0 < J → 0 ≤ a → a ≤ 1 → 1 ≤ D₁ ^ 2 → 0 ≤ M →
        (∀ w, ∃ A, 0 ≤ A ∧ HasHeatSourceDecay A a (D₁ ^ 2)
          (fun t => scaledAngularWord J w (f t))) →
        ∀ w : List (Fin 3 × Fin 3),
          let r := 1 / (2 * J)
          let b := D₁ ^ 2
          let G := fun z => F z - (J ^ 2)⁻¹ * sphericalLaplaceAt Uₐ z
          let g := fun t => scaledAngularWord J w (f t)
          let gLap := fun t z => r ^ 2 * sphericalLaplaceAt (g t) z
          (∃ A, 0 ≤ A ∧ HasHeatSourceDecay A a b gLap) →
          (∀ t ≥ a, ∀ z : UnitSphere, |g t (z : Space)| ≤ M * ((1 + t) ^ 2)⁻¹) →
          (∀ t ≥ a, ∀ z : UnitSphere, |gLap t (z : Space)| ≤ M * ((1 + t) ^ 2)⁻¹) →
          (∀ z : UnitSphere, |scaledAngularWord J w G (z : Space)| ≤ M) →
          ∀ y : UnitSphere, ∃ d : ℝ → ℝ,
            (∀ x ∈ Icc a 1, HasDerivWithinAt
              (fun t => scaledSphereWord J w (angularHeatAdjusted J D₁ a f F Uₐ t) y)
              (d x) (Icc a 1) x) ∧
            ∀ x ∈ Icc a 1, |d x| ≤ C * M := by
  obtain ⟨C, hC, hbound⟩ := exists_abs_time_deriv_angularHeatAdjusted_word_le 0
  refine ⟨C, hC, ?_⟩
  intro J D₁ a M f F Uₐ hf hF hUₐ hJ ha ha₁ hb hM hdec w r b G g gLap hdeclap hsize hsizeLap hsizeG y
  let u (t : ℝ) := scaledSphereWord J w (angularHeatAdjusted J D₁ a f F Uₐ t) y
  have h (x : ℝ) (hx : x ∈ Icc a 1) :=
    hbound hf hF hUₐ hJ ha ha₁ hb hM hdec w hdeclap hsize hsizeLap hsizeG x hx.1 y
  refine ⟨fun x => derivWithin u (Ici a) x, ?_, ?_⟩
  · intro x hx
    obtain ⟨d, hd, _⟩ := h x hx
    have hEq := hd.derivWithin (uniqueDiffOn_Ici a x hx.1)
    change HasDerivWithinAt u (derivWithin u (Ici a) x) (Icc a 1) x
    rw [hEq]
    exact hd.mono Icc_subset_Ici_self
  · intro x hx
    obtain ⟨d, hd, hle⟩ := h x hx
    have hEq := hd.derivWithin (uniqueDiffOn_Ici a x hx.1)
    change |derivWithin u (Ici a) x| ≤ C * M
    rw [hEq]
    simpa only [pow_zero, inv_one, mul_one] using hle

end NLW
