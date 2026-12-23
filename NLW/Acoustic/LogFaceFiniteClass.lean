module

public import NLW.Acoustic.LogFaceFiniteMagnitude
public import NLW.Acoustic.GraphJoinPathGeometry

/-! # Class growth at finite magnitude on the logarithmic face

Steps 1 and 3 of the proof of Proposition 8.1, at finite `k` and at bounded finite `k̂`.
`finiteMagnitude_measure_eq_zero` assumes `hclass`: positive linear growth of the control `∫ w` at
one end of every admissible ray contained in a compact set `K` where the magnitude coordinate is
bounded below by `k₀ > 0`.

This module derives `hclass` from `torusBandPathGeometry` by lifting a ray in `K` via a
`C¹` coordinate map `φ : (Fin n → ℝ) → TorusRayPhase E`, following the argument of
`high_compact_ray_action_limsup_pos_of_path_geometry`.

Two differences arise between the abstract finite-magnitude ray equation
`x'(t) = (A (x t) (w t)).1` and the high-magnitude torus ray equation
`y'(t) = Z (y t) (w t)`:

1. The pushed-forward ray satisfies `y'(t) = Z (y t) (w t) + finiteMagnitudeVelocityDefect φ A Z (x t) (w t)`.
   When this velocity defect vanishes on `K × [-C, C]` and `C ≤ 1`, the lifted ray is
   directly a `single_band_admissible_path` for `Z`.
2. When the defect is nonzero, `torusBandPathGeometry` for the unperturbed velocity `Z`
   does not apply directly; one instead needs the regional estimates
   `rayPathRegionalEstimates` along the perturbed ray.

In addition, when the magnitude coordinate `k ∘ φ` stays at or below the fixed-sign
threshold `M` on `K`, the `rayFixedSignAbove` hypothesis holds vacuously.

* `finiteMagnitudeVelocityDefect`: the explicit extra term comparing the finite-magnitude
  ray velocity with the high-magnitude torus ray velocity `Z`.
* `finiteMagnitude_class_of_torusBandPathGeometry`: proves `hclass` when the velocity defect
  vanishes and `rayFixedSignAbove` holds along admissible rays.
* `finiteMagnitude_class_of_torusBandPathGeometry_of_le`: drops `rayFixedSignAbove` when
  `Cp ≤ M`.
* `finiteMagnitude_class_of_perturbed_regional_estimates`: proves `hclass` when the defect is
  nonzero, given `rayPathRegionalEstimates` for the perturbed ray.
* `finiteMagnitude_measure_eq_zero_of_torusBandPathGeometry`: discharges `hclass` in
  `finiteMagnitude_measure_eq_zero`.
-/

public section

open Filter MeasureTheory Set
open scoped NNReal Topology ContDiff

namespace NLW

section FiniteClass

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- If the magnitude stays at or below the threshold `M`, then `rayFixedSignAbove`
holds vacuously because every preconnected set on which `M < l` is empty. -/
theorem rayFixedSignAbove_of_le {l v : ℝ → ℝ} {M : ℝ} (h : ∀ t, l t ≤ M) :
    rayFixedSignAbove l v M := by
  intro I _ hhigh
  have hI : I = ∅ := eq_empty_iff_forall_notMem.mpr fun t ht ↦
    (h t).not_gt (hhigh t ht)
  rw [hI, Measure.restrict_empty]
  exact Or.inl (ae_zero.symm ▸ Filter.eventually_bot)

/-- Difference between the pushed-forward finite-magnitude ray velocity and the
high-magnitude torus ray velocity `Z`. -/
@[expose] noncomputable def finiteMagnitudeVelocityDefect
    (φ : (Fin n → ℝ) → TorusRayPhase E)
    (A : (Fin n → ℝ) → ℝ →ᵃ[ℝ] ((Fin n → ℝ) × ℝ))
    (Z : TorusRayPhase E → ℝ →ᵃ[ℝ] TorusRayPhase E)
    (x : Fin n → ℝ) (w : ℝ) : TorusRayPhase E :=
  fderiv ℝ φ x (A x w).1 - Z (φ x) w

/-- Along any finite-magnitude ray, the lifted curve satisfies the high-magnitude
torus ray equation plus the explicit term `finiteMagnitudeVelocityDefect`. -/
theorem finiteMagnitude_hasDerivAt_eq_add_defect
    {φ : (Fin n → ℝ) → TorusRayPhase E}
    {A : (Fin n → ℝ) → ℝ →ᵃ[ℝ] ((Fin n → ℝ) × ℝ)}
    {Z : TorusRayPhase E → ℝ →ᵃ[ℝ] TorusRayPhase E}
    {x : ℝ → (Fin n → ℝ)} {w : ℝ → ℝ} {t : ℝ}
    (hφ : ContDiffAt ℝ 1 φ (x t))
    (hd : HasDerivAt x (A (x t) (w t)).1 t) :
    HasDerivAt (φ ∘ x)
      (Z (φ (x t)) (w t) + finiteMagnitudeVelocityDefect φ A Z (x t) (w t)) t := by
  have hcomp : HasDerivAt (φ ∘ x) (fderiv ℝ φ (x t) (A (x t) (w t)).1) t :=
    (hφ.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t hd
  exact hcomp.congr_deriv (by
    simp only [finiteMagnitudeVelocityDefect, add_sub_cancel])

/-- A `C¹` lift from a compact set pulls a Lipschitz ray back to an absolutely
continuous curve on every compact time interval. -/
theorem finiteMagnitude_ray_ac_of_contDiffAt
    {K : Set (Fin n → ℝ)} (hK : IsCompact K)
    {φ : (Fin n → ℝ) → TorusRayPhase E}
    (hφ : ∀ x ∈ K, ContDiffAt ℝ 1 φ x)
    {L : ℝ≥0} {x : ℝ → (Fin n → ℝ)}
    (hLip : LipschitzWith L x) (hxK : MapsTo x univ K) (a b : ℝ) :
    AbsolutelyContinuousOnInterval (φ ∘ x) a b := by
  have hloc : LocallyLipschitzOn K φ := fun q hq ↦ by
    obtain ⟨Lφ, V, hV, hLφ⟩ := (hφ q hq).exists_lipschitzOnWith
    exact ⟨Lφ, V, mem_nhdsWithin_of_mem_nhds hV, hLφ⟩
  obtain ⟨Lφ, hLφ⟩ := hloc.exists_lipschitzOnWith_of_compact hK
  exact hLφ.comp_absolutelyContinuousOnInterval (fun t _ ↦ hxK (mem_univ t))
    hLip.lipschitzOnWith.absolutelyContinuousOnInterval

/-- Positive control growth along finite-magnitude rays from `torusBandPathGeometry` (Proposition
7.1, class (i), used in steps 1 and 3 of the proof of Proposition 8.1). This is the finite-magnitude
counterpart of `high_control_liminf_of_torus_band_path_geometry` and
`high_compact_ray_action_limsup_pos_of_path_geometry`. -/
theorem finiteMagnitude_class_of_torusBandPathGeometry
    {K : Set (Fin n → ℝ)} (hK : IsCompact K)
    {S : Set (TorusRayPhase E)} {k : TorusRayPhase E → ℝ}
    {φ : (Fin n → ℝ) → TorusRayPhase E}
    {A : (Fin n → ℝ) → ℝ →ᵃ[ℝ] ((Fin n → ℝ) × ℝ)}
    {Z : TorusRayPhase E → ℝ →ᵃ[ℝ] TorusRayPhase E}
    {Cp M C : ℝ}
    (hC : C ≤ 1)
    (hφ : ∀ x ∈ K, ContDiffAt ℝ 1 φ x)
    (hS : MapsTo φ K S)
    (hmag : ∀ x ∈ K, k (φ x) ∈ Icc 1 Cp)
    (hdefect : ∀ x ∈ K, ∀ w, |w| ≤ C → finiteMagnitudeVelocityDefect φ A Z x w = 0)
    (geo : torusBandPathGeometry S k Z M)
    {L : ℝ≥0} {x : ℝ → (Fin n → ℝ)} {w : ℝ → ℝ}
    (hLip : LipschitzWith L x) (hxK : MapsTo x univ K) (hw : Measurable w)
    (hd : ∀ᵐ t ∂volume, |w t| ≤ C ∧ HasDerivAt x (A (x t) (w t)).1 t)
    (hsign : rayFixedSignAbove (k ∘ (φ ∘ x)) w M) :
    0 < liminf (fun T ↦ (∫ t in 0..T, w t) / T) atTop ∨
      0 < liminf (fun T ↦ (∫ t in 0..(-T), w t) / T) atTop := by
  let y : ℝ → TorusRayPhase E := φ ∘ x
  have hac (a b : ℝ) : AbsolutelyContinuousOnInterval y a b :=
    finiteMagnitude_ray_ac_of_contDiffAt hK hφ hLip hxK a b
  have hderiv : ∀ᵐ t ∂volume, HasDerivAt y (Z (y t) (w t)) t := by
    filter_upwards [hd] with t ht
    have h := finiteMagnitude_hasDerivAt_eq_add_defect (Z := Z)
      (hφ (x t) (hxK (mem_univ t))) ht.2
    rw [hdefect (x t) (hxK (mem_univ t)) (w t) ht.1, add_zero] at h
    exact h
  have hwb : ∀ᵐ t ∂volume, |w t| ≤ 1 := hd.mono fun _ ht ↦ ht.1.trans hC
  have hpath : single_band_admissible_path S k Cp 1 Z y w :=
    ⟨fun t _ ↦ hS (hxK (mem_univ t)), fun t ↦ hmag (x t) (hxK (mem_univ t)),
      hw, hac, hderiv, hwb⟩
  obtain ⟨n', escape, P, n₀, γ, c₄, Bescape, BP, hg⟩ := geo Cp y w hpath hsign
  exact hg.positive_oriented_control_liminf hw.aemeasurable hwb

/-- When the compact magnitude cap `Cp` lies at or below the fixed-sign threshold `M`,
`rayFixedSignAbove` holds vacuously and is not needed as a hypothesis. -/
theorem finiteMagnitude_class_of_torusBandPathGeometry_of_le
    {K : Set (Fin n → ℝ)} (hK : IsCompact K)
    {S : Set (TorusRayPhase E)} {k : TorusRayPhase E → ℝ}
    {φ : (Fin n → ℝ) → TorusRayPhase E}
    {A : (Fin n → ℝ) → ℝ →ᵃ[ℝ] ((Fin n → ℝ) × ℝ)}
    {Z : TorusRayPhase E → ℝ →ᵃ[ℝ] TorusRayPhase E}
    {Cp M C : ℝ}
    (hC : C ≤ 1) (hCpM : Cp ≤ M)
    (hφ : ∀ x ∈ K, ContDiffAt ℝ 1 φ x)
    (hS : MapsTo φ K S)
    (hmag : ∀ x ∈ K, k (φ x) ∈ Icc 1 Cp)
    (hdefect : ∀ x ∈ K, ∀ w, |w| ≤ C → finiteMagnitudeVelocityDefect φ A Z x w = 0)
    (geo : torusBandPathGeometry S k Z M)
    {L : ℝ≥0} {x : ℝ → (Fin n → ℝ)} {w : ℝ → ℝ}
    (hLip : LipschitzWith L x) (hxK : MapsTo x univ K) (hw : Measurable w)
    (hd : ∀ᵐ t ∂volume, |w t| ≤ C ∧ HasDerivAt x (A (x t) (w t)).1 t) :
    0 < liminf (fun T ↦ (∫ t in 0..T, w t) / T) atTop ∨
      0 < liminf (fun T ↦ (∫ t in 0..(-T), w t) / T) atTop :=
  finiteMagnitude_class_of_torusBandPathGeometry hK hC hφ hS hmag hdefect geo
    hLip hxK hw hd
    (rayFixedSignAbove_of_le fun t ↦ (hmag (x t) (hxK (mem_univ t))).2.trans hCpM)

/-- General finite-magnitude class growth when `finiteMagnitudeVelocityDefect` is
nonzero: the exact additional requirement on the geometry is that the regional
estimates `rayPathRegionalEstimates` hold along the perturbed ray
`y' = Z y w + finiteMagnitudeVelocityDefect φ A Z x w`. -/
theorem finiteMagnitude_class_of_perturbed_regional_estimates
    {K : Set (Fin n → ℝ)} {φ : (Fin n → ℝ) → TorusRayPhase E}
    {A : (Fin n → ℝ) → ℝ →ᵃ[ℝ] ((Fin n → ℝ) × ℝ)}
    {Z : TorusRayPhase E → ℝ →ᵃ[ℝ] TorusRayPhase E}
    {C : ℝ} {x : ℝ → (Fin n → ℝ)} {w : ℝ → ℝ}
    (hφ : ∀ q ∈ K, ContDiffAt ℝ 1 φ q)
    (hxK : MapsTo x univ K) (hw : Measurable w)
    (hd : ∀ᵐ t ∂volume, |w t| ≤ C ∧ HasDerivAt x (A (x t) (w t)).1 t)
    (hgeo : (∀ᵐ t ∂volume, HasDerivAt (φ ∘ x)
      (Z (φ (x t)) (w t) + finiteMagnitudeVelocityDefect φ A Z (x t) (w t)) t) →
      ∃ (n' escape P : ℝ → ℝ) (n₀ γ c₄ Bescape BP : ℝ),
        rayPathRegionalEstimates {t | (φ (x t)).2.1 = 0} n' escape P w n₀ γ c₄ Bescape BP) :
    0 < liminf (fun T ↦ (∫ t in 0..T, w t) / T) atTop ∨
      0 < liminf (fun T ↦ (∫ t in 0..(-T), w t) / T) atTop := by
  have hderiv : ∀ᵐ t ∂volume, HasDerivAt (φ ∘ x)
      (Z (φ (x t)) (w t) + finiteMagnitudeVelocityDefect φ A Z (x t) (w t)) t :=
    hd.mono fun t ht ↦ finiteMagnitude_hasDerivAt_eq_add_defect (Z := Z)
      (hφ (x t) (hxK (mem_univ t))) ht.2
  obtain ⟨n', escape, P, n₀, γ, c₄, Bescape, BP, hg⟩ := hgeo hderiv
  exact hg.positive_oriented_control_liminf hw.aemeasurable (hd.mono fun _ ht ↦ ht.1)

/-- Exclusion of finite magnitudes with `hclass` discharged from `torusBandPathGeometry` (steps 1
and 3 of the proof of Proposition 8.1). -/
theorem finiteMagnitude_measure_eq_zero_of_torusBandPathGeometry
    {μ : Measure (Fin n → ℝ)} [IsFiniteMeasure μ]
    (i₀ : Fin n) {K : Set (Fin n → ℝ)} (hK : IsCompact K) {k₀ : ℝ} (hk₀ : 0 < k₀)
    (hKk : ∀ x ∈ K, k₀ ≤ x i₀)
    {A : (Fin n → ℝ) → ℝ →ᵃ[ℝ] ((Fin n → ℝ) × ℝ)}
    (hA : Continuous (fun z : (Fin n → ℝ) × ℝ ↦ A z.1 z.2))
    {e : (Fin n → ℝ) → ℝ} {δ c C : ℝ} (hcoeff : 0 < 2 * c - δ) (hC : C ≤ 1)
    (hrad : ∀ x ∈ K, ∀ w, (A x w).1 i₀ = x i₀ * ((δ + e x) * w))
    (hact : ∀ x w, (A x w).2 = (2 * c + e x) * w)
    {v : (Fin n → ℝ) → ℝ} (hv : AEMeasurable v μ)
    (hsupp : ∀ᵐ x ∂μ, x ∈ K ∧ |v x| ≤ C)
    (hweak : ∀ f : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ f →
      ∫ x, fderiv ℝ f x (A x (v x)).1 + (A x (v x)).2 * f x ∂μ = 0)
    {S : Set (TorusRayPhase E)} {k : TorusRayPhase E → ℝ}
    {φ : (Fin n → ℝ) → TorusRayPhase E}
    {Z : TorusRayPhase E → ℝ →ᵃ[ℝ] TorusRayPhase E}
    {Cp M : ℝ}
    (hφ : ∀ x ∈ K, ContDiffAt ℝ 1 φ x)
    (hS : MapsTo φ K S)
    (hmag : ∀ x ∈ K, k (φ x) ∈ Icc 1 Cp)
    (hdefect : ∀ x ∈ K, ∀ w, |w| ≤ C → finiteMagnitudeVelocityDefect φ A Z x w = 0)
    (geo : torusBandPathGeometry S k Z M)
    (hsign : ∀ (L : ℝ≥0) (x : ℝ → (Fin n → ℝ)) (w : ℝ → ℝ),
      LipschitzWith L x → MapsTo x univ K → Measurable w →
      (∀ᵐ t ∂volume, |w t| ≤ C ∧ HasDerivAt x (A (x t) (w t)).1 t) →
      rayFixedSignAbove (k ∘ (φ ∘ x)) w M) :
    μ = 0 :=
  finiteMagnitude_measure_eq_zero i₀ hK hk₀ hKk hA hcoeff hrad hact hv hsupp hweak
    fun L x w hLip hxK hw hd ↦
      finiteMagnitude_class_of_torusBandPathGeometry hK hC hφ hS hmag hdefect geo
        hLip hxK hw hd (hsign L x w hLip hxK hw hd)

end FiniteClass

end NLW
