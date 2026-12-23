module

public import NLW.Acoustic.LogFaceRescaledMeasure
public import NLW.Scalar.TorusBandGrowth
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.Tactic.Linarith

/-! # Band sums on the logarithmic face

Step 2 of the proof of Proposition 8.1. `NLW.Acoustic.LogFaceRescaledMeasure` excludes the
band-rescaled measure (the image of `χ₀(k̂) μ` on `{k = ∞}` under normalization of the covector)
from two hypotheses: the band transport identity `hweak` and the class (i) growth `hclass`. This
module derives both.

* `eq_zero_of_logBand_balance`: the limit passage `h → 0`, then `J → ∞`, in the integrated
  derivative of the pairing with `𝖩 Op_h(Q_J)`. The finite-scale row splits into the principal
  band-sum pairing, the transition terms from `𝒯_H ω_j`, the top cutoff term from the derivative of
  `φ(n_j / N)` (bounded by `D / N`), the replacement errors (`C n_J⁻² + o(1)`) and the
  product/remainder terms (`o(1)`).
* `logFace_weak_transport_of_band_balance`: this gives `hweak` for every smooth test, once the
  principal pairing has the band limit (8.34).
* `logFace_class_of_torusBandGeometry`: `hclass` from
  `TorusBandGeometry.positive_oriented_control_liminf` after the change `Φ` to ray
  coordinates, which intertwines the two controlled fields on the support.
* `logFace_band_measure_eq_zero_of_band_balance`: step 2 of the proof of Proposition 8.1 for this
  measure from the finite-scale rows and the torus geometry.

The rows themselves (the finite-scale current balance for the actual sequence and the
operator estimates for each row) are explicit hypotheses; they are not constructed here.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Topology NNReal

namespace NLW

/-- The double limit of the band balance ((8.34) and (8.35)). For each band index `J` the
finite-scale row `V + trans + top + repl + rem = 0` holds eventually in the scale index. The
principal pairings `V J n` have inner limits `v J` with outer limit `L`; the transition and
remainder rows vanish in the inner limit, the top cutoff row is at most `D / N n` with `N n → ∞`,
and the replacement row is at most `c J + o(1)` with `c J → 0`. Then `L = 0`. -/
theorem eq_zero_of_logBand_balance {V trans top repl rem r : ℕ → ℕ → ℝ} {v c N : ℕ → ℝ}
    {D L : ℝ}
    (hV : ∀ J, Tendsto (V J) atTop (𝓝 (v J))) (hv : Tendsto v atTop (𝓝 L))
    (hbal : ∀ J, ∀ᶠ n in atTop, V J n + trans J n + top J n + repl J n + rem J n = 0)
    (htrans : ∀ J, Tendsto (trans J) atTop (𝓝 0))
    (hN : Tendsto N atTop atTop) (htop : ∀ J, ∀ᶠ n in atTop, |top J n| ≤ D / N n)
    (hc : Tendsto c atTop (𝓝 0)) (hr : ∀ J, Tendsto (r J) atTop (𝓝 0))
    (hrepl : ∀ J, ∀ᶠ n in atTop, |repl J n| ≤ c J + r J n)
    (hrem : ∀ J, Tendsto (rem J) atTop (𝓝 0)) :
    L = 0 := by
  have hb (J : ℕ) : |v J| ≤ c J := by
    have hlim : Tendsto (fun n ↦ |trans J n| + D / N n + (c J + r J n) + |rem J n|) atTop
        (𝓝 (c J)) := by
      simpa only [abs_zero, add_zero, zero_add] using
        (((htrans J).abs.add (tendsto_const_nhds.div_atTop hN)).add
          (tendsto_const_nhds.add (hr J))).add (hrem J).abs
    refine le_of_tendsto_of_tendsto (hV J).abs hlim ?_
    filter_upwards [hbal J, htop J, hrepl J] with n hbn htn hpn
    have he : V J n = -(trans J n + top J n + repl J n + rem J n) := by linarith only [hbn]
    rw [he, abs_neg]
    have e₁ := abs_add_le (trans J n + top J n + repl J n) (rem J n)
    have e₂ := abs_add_le (trans J n + top J n) (repl J n)
    have e₃ := abs_add_le (trans J n) (top J n)
    linarith only [e₁, e₂, e₃, htn, hpn]
  have h := le_of_tendsto_of_tendsto hv.abs hc (Eventually.of_forall hb)
  exact abs_nonpos_iff.mp h

section Transport

variable {n : ℕ}

/-- The band transport identity `hweak` of `logFace_band_measure_eq_zero` from the band balance
((8.14), used in step 2 of the proof of Proposition 8.1). The rows are indexed by the smooth test
`f`; the principal pairing has inner limits `v f J` whose outer limit is the transport integral
against `μ` (the band limit (8.34)). -/
theorem logFace_weak_transport_of_band_balance {μ : Measure (Fin n → ℝ)}
    {A : (Fin n → ℝ) → ℝ →ᵃ[ℝ] ((Fin n → ℝ) × ℝ)} {u : (Fin n → ℝ) → ℝ}
    {V trans top repl rem r : ((Fin n → ℝ) → ℝ) → ℕ → ℕ → ℝ}
    {v c : ((Fin n → ℝ) → ℝ) → ℕ → ℝ} {N : ℕ → ℝ} {D : ((Fin n → ℝ) → ℝ) → ℝ}
    (hN : Tendsto N atTop atTop)
    (hV : ∀ f, ContDiff ℝ ∞ f → ∀ J, Tendsto (V f J) atTop (𝓝 (v f J)))
    (hv : ∀ f, ContDiff ℝ ∞ f → Tendsto (v f) atTop
      (𝓝 (∫ x, fderiv ℝ f x (A x (u x)).1 + (A x (u x)).2 * f x ∂μ)))
    (hbal : ∀ f, ContDiff ℝ ∞ f → ∀ J, ∀ᶠ m in atTop,
      V f J m + trans f J m + top f J m + repl f J m + rem f J m = 0)
    (htrans : ∀ f, ContDiff ℝ ∞ f → ∀ J, Tendsto (trans f J) atTop (𝓝 0))
    (htop : ∀ f, ContDiff ℝ ∞ f → ∀ J, ∀ᶠ m in atTop, |top f J m| ≤ D f / N m)
    (hc : ∀ f, ContDiff ℝ ∞ f → Tendsto (c f) atTop (𝓝 0))
    (hr : ∀ f, ContDiff ℝ ∞ f → ∀ J, Tendsto (r f J) atTop (𝓝 0))
    (hrepl : ∀ f, ContDiff ℝ ∞ f → ∀ J, ∀ᶠ m in atTop, |repl f J m| ≤ c f J + r f J m)
    (hrem : ∀ f, ContDiff ℝ ∞ f → ∀ J, Tendsto (rem f J) atTop (𝓝 0)) :
    ∀ f : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ f →
      ∫ x, fderiv ℝ f x (A x (u x)).1 + (A x (u x)).2 * f x ∂μ = 0 := fun f hf ↦
  eq_zero_of_logBand_balance (hV f hf) (hv f hf) (hbal f hf) (htrans f hf) hN (htop f hf)
    (hc f hf) (hr f hf) (hrepl f hf) (hrem f hf)

end Transport

section RayCoordinates

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Class (i) growth `hclass` of `logFace_band_measure_eq_zero` from the torus band geometry
(Corollary 7.2, class (i), used in step 2 of the proof of Proposition 8.1). The change `Φ` from the
coordinates of the band-rescaled measure to torus ray coordinates is `C¹` near the compact support
`K`, maps `K` into the geometry set `S` and intertwines the fields: `DΦ (A y w).1 = Z (Φ y) w` for
`|w| ≤ 1`. -/
theorem logFace_class_of_torusBandGeometry {K : Set (Fin n → ℝ)} (hK : IsCompact K)
    {A : (Fin n → ℝ) → ℝ →ᵃ[ℝ] ((Fin n → ℝ) × ℝ)}
    {S : Set (TorusRayPhase E)} {Z : TorusRayPhase E → ℝ →ᵃ[ℝ] TorusRayPhase E}
    {Φ : (Fin n → ℝ) → TorusRayPhase E} (hΦ : ∀ y ∈ K, ContDiffAt ℝ 1 Φ y)
    (hΦS : MapsTo Φ K S)
    (hZ : ∀ y ∈ K, ∀ w, |w| ≤ 1 → fderiv ℝ Φ y (A y w).1 = Z (Φ y) w)
    (g : TorusBandGeometry S Z 1) :
    ∀ (L : ℝ≥0) (x : ℝ → (Fin n → ℝ)) (w : ℝ → ℝ),
      LipschitzWith L x → MapsTo x univ K → Measurable w →
      (∀ᵐ t ∂volume, |w t| ≤ 1 ∧ HasDerivAt x (A (x t) (w t)).1 t) →
      0 < liminf (fun T ↦ (∫ t in 0..T, w t) / T) atTop ∨
        0 < liminf (fun T ↦ (∫ t in 0..(-T), w t) / T) atTop := by
  intro L x w hlip hx hw hd
  have hloc : LocallyLipschitzOn K Φ := by
    intro y hy
    obtain ⟨C, W, hW, hC⟩ := (hΦ y hy).exists_lipschitzOnWith
    exact ⟨C, W, mem_nhdsWithin_of_mem_nhds hW, hC⟩
  obtain ⟨C, hC⟩ := hloc.exists_lipschitzOnWith_of_compact hK
  have hxK (t : ℝ) : x t ∈ K := hx (mem_univ t)
  have hpath : single_band_admissible_path S (fun _ ↦ (1 : ℝ)) 1 1 Z (fun t ↦ Φ (x t)) w := by
    refine ⟨fun t _ ↦ hΦS (hxK t), fun _ ↦ ⟨le_rfl, le_rfl⟩, hw, fun a b ↦ ?_, ?_,
      hd.mono fun _ ht ↦ ht.1⟩
    · exact hC.comp_absolutelyContinuousOnInterval (fun t _ ↦ hxK t)
        (hlip.lipschitzOnWith.absolutelyContinuousOnInterval)
    · filter_upwards [hd] with t ht
      have h := ((hΦ _ (hxK t)).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t ht.2
      rwa [hZ _ (hxK t) _ ht.1] at h
  exact g.positive_oriented_control_liminf hpath

end RayCoordinates

section Exclusion

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Step 2 of the proof of Proposition 8.1 for the band-rescaled measure. The hypotheses of
`logFace_band_measure_eq_zero` other than `hweak` and `hclass` are kept; `hweak` is derived from the
finite-scale band rows (`logFace_weak_transport_of_band_balance`) and `hclass` from the torus band
geometry through the ray coordinate change `Φ` (`logFace_class_of_torusBandGeometry`). -/
theorem logFace_band_measure_eq_zero_of_band_balance {μ : Measure (Fin n → ℝ)}
    [IsFiniteMeasure μ] (i₀ : Fin n) {K : Set (Fin n → ℝ)} (hK : IsCompact K)
    {A : (Fin n → ℝ) → ℝ →ᵃ[ℝ] ((Fin n → ℝ) × ℝ)}
    (hA : Continuous (fun z : (Fin n → ℝ) × ℝ ↦ A z.1 z.2)) (hinj : ∀ x, A x 1 ≠ A x 0)
    {e : (Fin n → ℝ) → ℝ} (he : Continuous e) {δ c₀ : ℝ} (hcoeff : 0 < 2 * c₀ - δ)
    (hrad : ∀ x w, x i₀ = 1 → (A x w).1 i₀ = (δ + e x) * w)
    (hact : ∀ x w, (A x w).2 = (2 * c₀ + e x) * w)
    {u : (Fin n → ℝ) → ℝ} (hu : AEMeasurable u μ)
    (hsupp : ∀ᵐ x ∂μ, x ∈ K ∧ x i₀ = 1 ∧ |u x| ≤ 1)
    {V trans top repl rem r : ((Fin n → ℝ) → ℝ) → ℕ → ℕ → ℝ}
    {v c : ((Fin n → ℝ) → ℝ) → ℕ → ℝ} {N : ℕ → ℝ} {D : ((Fin n → ℝ) → ℝ) → ℝ}
    (hN : Tendsto N atTop atTop)
    (hV : ∀ f, ContDiff ℝ ∞ f → ∀ J, Tendsto (V f J) atTop (𝓝 (v f J)))
    (hv : ∀ f, ContDiff ℝ ∞ f → Tendsto (v f) atTop
      (𝓝 (∫ x, fderiv ℝ f x (A x (u x)).1 + (A x (u x)).2 * f x ∂μ)))
    (hbal : ∀ f, ContDiff ℝ ∞ f → ∀ J, ∀ᶠ m in atTop,
      V f J m + trans f J m + top f J m + repl f J m + rem f J m = 0)
    (htrans : ∀ f, ContDiff ℝ ∞ f → ∀ J, Tendsto (trans f J) atTop (𝓝 0))
    (htop : ∀ f, ContDiff ℝ ∞ f → ∀ J, ∀ᶠ m in atTop, |top f J m| ≤ D f / N m)
    (hc : ∀ f, ContDiff ℝ ∞ f → Tendsto (c f) atTop (𝓝 0))
    (hr : ∀ f, ContDiff ℝ ∞ f → ∀ J, Tendsto (r f J) atTop (𝓝 0))
    (hrepl : ∀ f, ContDiff ℝ ∞ f → ∀ J, ∀ᶠ m in atTop, |repl f J m| ≤ c f J + r f J m)
    (hrem : ∀ f, ContDiff ℝ ∞ f → ∀ J, Tendsto (rem f J) atTop (𝓝 0))
    {S : Set (TorusRayPhase E)} {Z : TorusRayPhase E → ℝ →ᵃ[ℝ] TorusRayPhase E}
    {Φ : (Fin n → ℝ) → TorusRayPhase E} (hΦ : ∀ y ∈ K, ContDiffAt ℝ 1 Φ y)
    (hΦS : MapsTo Φ K S)
    (hZ : ∀ y ∈ K, ∀ w, |w| ≤ 1 → fderiv ℝ Φ y (A y w).1 = Z (Φ y) w)
    (g : TorusBandGeometry S Z 1) :
    μ = 0 :=
  logFace_band_measure_eq_zero i₀ hK hA hinj he hcoeff hrad hact hu hsupp
    (logFace_weak_transport_of_band_balance hN hV hv hbal htrans htop hc hr hrepl hrem)
    (logFace_class_of_torusBandGeometry hK hΦ hΦS hZ g)

end Exclusion

end NLW
