module

public import NLW.Scalar.SourceNeumann
public import NLW.Scalar.SourceFieldData

import NLW.Scalar.FieldControl
import NLW.Scalar.ThresholdSchedule
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Regular Fourier observations of corrected sources

The two branches of the regular inverse are estimated on the corrected source. Adding their Fourier
profiles and weak time derivatives gives the input to the field estimates of Section 9.4.
-/

public section

namespace NLW

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal

section

variable {h δ C t₀ : ℝ} {levels : ℝ → Finset ℕ} {K : ℕ → ℝ} {Δ : ℕ → ℝ → ℝ}

local notation "E[" t "]" => Lp ℂ 2 (sourceTailMeasure t)
local notation "μ[" t "]" => (volume.restrict (Ioi t) : Measure ℝ)
local notation "FourierL2" => Lp ℂ 2 (volume : Measure Space)
local notation "H" => (fun a : ℝ ↦ h * Real.exp (-δ * a))
local notation "A" => fieldTimeWeight h δ
local notation "V" => (fun a (x : Space) ↦
  thresholdWeightOut (levels a) K (fun i ↦ Δ i a) (100 * δ * a) C (H a)
    (japaneseBracket x) * thresholdD4 (H a) (japaneseBracket x))
local notation "derivWeight" => (fun a (x : Space) ↦
  V a x * (japaneseBracket x + (H a)⁻¹)⁻¹)
local notation "J" => (fun a x ↦ A a * fourierSobolevWeight x)

private theorem locallyIntegrableOn_of_fourier_norm
    {t : ℝ} {u : ℝ → Space → ℂ} {F : ℝ → FourierL2}
    (hu : Measurable (uncurry u)) (hrep : ∀ᵐ a ∂μ[t], F a =ᵐ[volume] u a)
    (h₂ : MemLp (fun a ↦ lpNorm (u a) 2 volume) 2 μ[t]) :
    LocallyIntegrableOn F (Ioi t) := by
  have heq : (fun a ↦ ‖F a‖) =ᵐ[μ[t]] fun a ↦ lpNorm (u a) 2 volume :=
    hrep.mono fun a ha ↦ (Lp.norm_def (F a)).trans
      (congrArg ENNReal.toReal (eLpNorm_congr_ae ha))
  have hF := (memLp_norm_iff (aestronglyMeasurable_of_ae_fourier_slice hu hrep)).1
    (h₂.ae_eq heq.symm)
  apply (locallyIntegrableOn_iff isOpen_Ioi.isLocallyClosed).2
  intro S hSt hS
  have : IsFiniteMeasure (volume.restrict S) := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact hS.measure_lt_top⟩
  exact (hF.mono_measure (Measure.restrict_mono hSt le_rfl)).integrable (by norm_num)

private theorem locallyIntegrableOn_of_regular_fourier_pair
    {t : ℝ} {q q' : ℝ → Space → ℂ} {F G : ℝ → FourierL2}
    (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 ≤ δ) (ht : 0 ≤ t)
    (hactive : ∀ i, Measurable (fun a ↦ if i ∈ levels a then Δ i a else 0))
    (hΔ : ∀ᵐ a ∂μ[t], ∀ i ∈ levels a, 0 ≤ Δ i a)
    (hq : Measurable (uncurry q)) (hq' : Measurable (uncurry q'))
    (hw : MemLp (fun z : ℝ × Space ↦ V z.1 z.2 • q z.1 z.2) 2 (sourceTailMeasure t))
    (hw' : MemLp (fun z : ℝ × Space ↦ derivWeight z.1 z.2 • q' z.1 z.2) 2 (sourceTailMeasure t))
    (hF : ∀ᵐ a ∂μ[t], F a =ᵐ[volume] fun x ↦ J a x • q a x)
    (hG : ∀ᵐ a ∂μ[t], G a =ᵐ[volume] fun x ↦ J a x • (q' a x + (80 * δ) • q a x)) :
    LocallyIntegrableOn F (Ioi t) ∧ LocallyIntegrableOn G (Ioi t) := by
  have hH : Measurable H := by fun_prop
  have hj : Measurable (fun z : ℝ × Space ↦ japaneseBracket z.2) :=
    (lipschitzWith_japaneseBracket (E := Space)).continuous.measurable.comp measurable_snd
  have hV : Measurable (fun z : ℝ × Space ↦ V z.1 z.2) :=
    (measurable_thresholdWeightOut_schedule_of_finite_levels levels K C hactive
      (by fun_prop) hH).mul
      (measurable_const.add ((((hH.comp measurable_fst).pow_const 5).mul hj).pow_const 4))
  have hV' : Measurable (fun z : ℝ × Space ↦ derivWeight z.1 z.2) :=
    hV.mul ((hj.add (hH.comp measurable_fst).inv).inv)
  obtain ⟨hs, hg, _⟩ := memLp_slice_two_and_lpNorm_eq_of_prod (hV.smul hq) hw
  obtain ⟨hs', hg', _⟩ := memLp_slice_two_and_lpNorm_eq_of_prod (hV'.smul hq') hw'
  obtain ⟨_, h₂, _, h₂', _⟩ :=
    fieldControl_memLp_and_lpNorm_le hh hh₁ hδ ht hq hq' hΔ (hs.and hs') hg hg'
  have hA : Measurable A := by
    change Measurable (fun a : ℝ ↦ Real.exp (100 * δ * a) * (H a) ^ 20)
    fun_prop
  have hJ : Measurable (fun z : ℝ × Space ↦ J z.1 z.2) := by
    have hSob : Continuous fourierSobolevWeight := by unfold fourierSobolevWeight; fun_prop
    exact (hA.comp measurable_fst).mul (hSob.measurable.comp measurable_snd)
  exact ⟨locallyIntegrableOn_of_fourier_norm (u := fun a x ↦ J a x • q a x)
      (hJ.smul hq) hF h₂,
    locallyIntegrableOn_of_fourier_norm
      (u := fun a x ↦ J a x • (q' a x + (80 * δ) • q a x))
      (hJ.smul (hq'.add ((measurable_const (a := (80 * δ : ℝ))).smul hq))) hG h₂'⟩

private theorem integrable_smul_test {u : ℝ → FourierL2} {g : ℝ → ℝ} {t : ℝ}
    (hu : LocallyIntegrableOn u (Ioi t)) (hg : Continuous g) (hc : HasCompactSupport g)
    (hs : tsupport g ⊆ Ioi t) : Integrable (fun a ↦ g a • u a) := by
  have hi := (hu.integrableOn_compact_subset hs hc).continuousOn_smul hg.continuousOn hc
  exact hi.integrable_of_forall_notMem_eq_zero fun a ha ↦
    by rw [image_eq_zero_of_notMem_tsupport ha, zero_smul]

variable {f : ℝ → ℝ} {W : ℝ × Space → ℝ}
local notation "X[" t "]" => sourceXNorm (sourceTailMeasure t) H f W

/-- The sum of the two regular Fourier observations on the Neumann-corrected source
satisfies the measurability, coordinate, regular norm and scaled weak derivative
premises of `source_field_data_of_regular_of_weak_deriv`. The constants of the two
separate estimates add, and the correction costs a factor of two in `sourceXNorm`.
The coordinate-norm bound uses the additional factor from `sourceXNorm_bounds`.
The correction is extended by the identity for earlier starting times so that
the observations are indexed by all real starting times. -/
theorem sourceNeumann_regular_input_of_separate_bounds
    (hH : Measurable H) (hf : Measurable f) (hW : Measurable W)
    (hpos : ∀ t ≥ t₀, ∀ᵐ z ∂sourceTailMeasure t, 0 < H z.1 ∧ H z.1 < 1 ∧ 0 < W z)
    (E₁ E₂ : ∀ t, E[t] →ₗ[ℝ] E[t]) {ε₁ ε₂ : ℝ}
    (he₁ : ∀ t ≥ t₀, ∀ u, X[t] (E₁ t u) ≤ ε₁ * X[t] u)
    (he₂ : ∀ t ≥ t₀, ∀ u, X[t] (E₂ t u) ≤ ε₂ * X[t] u)
    (hε : ε₁ + ε₂ ≤ 1 / 2)
    (q q' : Fin 2 → ∀ t, E[t] → ℝ → Space → ℂ)
    (Q : Fin 2 → ∀ t, E[t] →ₗ[ℝ] E[t])
    (F G : Fin 2 → ∀ t, E[t] → ℝ → FourierL2)
    (D : Fin 2 → ℝ) (hD : 0 ≤ D 0 + D 1)
    (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 ≤ δ) (ht₀ : 0 ≤ t₀)
    (hactive : ∀ i, Measurable (fun a ↦ if i ∈ levels a then Δ i a else 0))
    (hΔ : ∀ᵐ a ∂μ[t₀], ∀ i ∈ levels a, 0 ≤ Δ i a)
    (hq : ∀ i t, t₀ ≤ t → ∀ u, Measurable (uncurry (q i t u)))
    (hq' : ∀ i t, t₀ ≤ t → ∀ u, Measurable (uncurry (q' i t u)))
    (hQ : ∀ i t, t₀ ≤ t → ∀ u, Q i t u =ᵐ[sourceTailMeasure t]
      fun z ↦ V z.1 z.2 • q i t u z.1 z.2)
    (hregular : ∀ i t, t₀ ≤ t → ∀ u,
      let d := fun z : ℝ × Space ↦ derivWeight z.1 z.2 • q' i t u z.1 z.2
      MemLp d 2 (sourceTailMeasure t) ∧
        ‖Q i t u‖ + lpNorm d 2 (sourceTailMeasure t) ≤ D i * X[t] u)
    (hF : ∀ i t, t₀ ≤ t → ∀ u, ∀ᵐ a ∂μ[t], F i t u a =ᵐ[volume]
      fun x ↦ J a x • q i t u a x)
    (hG : ∀ i t, t₀ ≤ t → ∀ u, ∀ᵐ a ∂μ[t], G i t u a =ᵐ[volume]
      fun x ↦ J a x • (q' i t u a x + (80 * δ) • q i t u a x))
    (hweak : ∀ i t, t₀ ≤ t → ∀ u (φ : ℝ → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioi t → (∫ a, deriv φ a • F i t u a) = -(∫ a, φ a • G i t u a)) :
    let R : ∀ t, E[t] →L[ℝ] E[t] := fun t ↦ if ht : t₀ ≤ t then
      sourceNeumann hH hf hW (hpos t ht) (E₁ t) (E₂ t) (he₁ t ht) (he₂ t ht) hε
      else ContinuousLinearMap.id ℝ E[t]
    let qSum := fun t (u : E[t]) a x ↦ q 0 t (R t u) a x + q 1 t (R t u) a x
    let qSum' := fun t (u : E[t]) a x ↦ q' 0 t (R t u) a x + q' 1 t (R t u) a x
    let FSum := fun t (u : E[t]) a ↦ F 0 t (R t u) a + F 1 t (R t u) a
    let GSum := fun t (u : E[t]) a ↦ G 0 t (R t u) a + G 1 t (R t u) a
    ∃ QSum : ∀ t, E[t] →L[ℝ] E[t],
    (∀ t ≥ t₀, ∀ u, QSum t u = Q 0 t (R t u) + Q 1 t (R t u)) ∧
    (∀ t ≥ t₀, ∀ u, Measurable (uncurry (qSum t u))) ∧
    (∀ t ≥ t₀, ∀ u, Measurable (uncurry (qSum' t u))) ∧
    (∀ t ≥ t₀, ∀ u, QSum t u =ᵐ[sourceTailMeasure t] fun z ↦ V z.1 z.2 • qSum t u z.1 z.2) ∧
    (∀ t ≥ t₀, ∀ u,
      let d := fun z : ℝ × Space ↦ derivWeight z.1 z.2 • qSum' t u z.1 z.2
      MemLp d 2 (sourceTailMeasure t) ∧
        ‖QSum t u‖ + lpNorm d 2 (sourceTailMeasure t) ≤ (4 * (D 0 + D 1)) * ‖u‖) ∧
    (∀ t ≥ t₀, ∀ u, ∀ᵐ a ∂μ[t], FSum t u a =ᵐ[volume] fun x ↦ J a x • qSum t u a x) ∧
    (∀ t ≥ t₀, ∀ u, ∀ᵐ a ∂μ[t], GSum t u a =ᵐ[volume]
      fun x ↦ J a x • (qSum' t u a x + (80 * δ) • qSum t u a x)) ∧
    (∀ t ≥ t₀, ∀ u (φ : ℝ → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioi t →
      (∫ a, deriv φ a • FSum t u a) = -(∫ a, φ a • GSum t u a)) ∧
    (∀ t ≥ t₀, ∀ u,
      ‖QSum t u‖ + lpNorm (fun z : ℝ × Space ↦ derivWeight z.1 z.2 • qSum' t u z.1 z.2) 2
          (sourceTailMeasure t)
        ≤ (2 * (D 0 + D 1)) * X[t] u) := by
  intro R qSum qSum' FSum GSum
  have hR (t : ℝ) (ht : t₀ ≤ t) (u : E[t]) : X[t] (R t u) ≤ 2 * X[t] u := by
    simpa only [R, dite_eq_left ht] using
      sourceXNorm_sourceNeumann_le hH hf hW (hpos t ht) (E₁ t) (E₂ t) (he₁ t ht) (he₂ t ht) hε u
  let Qlin (t : ℝ) := (Q 0 t + Q 1 t).comp (R t).toLinearMap
  have hsum (t : ℝ) (ht : t₀ ≤ t) (u : E[t]) :
      let d := fun z : ℝ × Space ↦ derivWeight z.1 z.2 • qSum' t u z.1 z.2
      MemLp d 2 (sourceTailMeasure t) ∧
        ‖Qlin t u‖ + lpNorm d 2 (sourceTailMeasure t) ≤ (2 * (D 0 + D 1)) * X[t] u := by
    let v := R t u
    let d (i : Fin 2) (z : ℝ × Space) := derivWeight z.1 z.2 • q' i t v z.1 z.2
    obtain ⟨hm₀, hb₀⟩ := hregular 0 t ht v
    obtain ⟨hm₁, hb₁⟩ := hregular 1 t ht v
    have hd : (fun z : ℝ × Space ↦ derivWeight z.1 z.2 • qSum' t u z.1 z.2) = d 0 + d 1 :=
      funext fun z ↦ smul_add _ _ _
    simp only [hd]
    refine ⟨hm₀.add hm₁, ?_⟩
    change ‖Q 0 t v + Q 1 t v‖ + lpNorm (d 0 + d 1) 2 (sourceTailMeasure t) ≤ _
    calc
      _ ≤ (‖Q 0 t v‖ + ‖Q 1 t v‖) +
          (lpNorm (d 0) 2 (sourceTailMeasure t) + lpNorm (d 1) 2 (sourceTailMeasure t)) :=
        add_le_add (norm_add_le _ _) (lpNorm_add_le hm₀ (by norm_num))
      _ ≤ (D 0 + D 1) * X[t] v := by
        rw [add_add_add_comm, add_mul]
        exact add_le_add hb₀ hb₁
      _ ≤ (D 0 + D 1) * (2 * X[t] u) :=
        mul_le_mul_of_nonneg_left (hR t ht u) hD
      _ = (2 * (D 0 + D 1)) * X[t] u := by ring
  have hcoord (t : ℝ) (ht : t₀ ≤ t) (u : E[t]) :
      (2 * (D 0 + D 1)) * X[t] u ≤ (4 * (D 0 + D 1)) * ‖u‖ := calc
    _ ≤ (2 * (D 0 + D 1)) * (2 * ‖u‖) :=
      mul_le_mul_of_nonneg_left (sourceXNorm_bounds hH hf hW (hpos t ht) u).2
        (mul_nonneg (by norm_num) hD)
    _ = (4 * (D 0 + D 1)) * ‖u‖ := by ring
  have hbounded (t : ℝ) (ht : t₀ ≤ t) (u : E[t]) :
      ‖Qlin t u‖ ≤ (4 * (D 0 + D 1)) * ‖u‖ :=
    (le_add_of_nonneg_right lpNorm_nonneg).trans ((hsum t ht u).2.trans (hcoord t ht u))
  let QSum (t : ℝ) : E[t] →L[ℝ] E[t] := if ht : t₀ ≤ t then
    (Qlin t).mkContinuous (4 * (D 0 + D 1)) (hbounded t ht) else 0
  have hQSum (t : ℝ) (ht : t₀ ≤ t) (u : E[t]) : QSum t u = Qlin t u := by
    rw [show QSum t = (Qlin t).mkContinuous _ (hbounded t ht) from dite_eq_left ht]
    rfl
  refine ⟨QSum, hQSum,
    fun t ht u ↦ (hq 0 t ht (R t u)).add (hq 1 t ht (R t u)),
    fun t ht u ↦ (hq' 0 t ht (R t u)).add (hq' 1 t ht (R t u)),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht u
    let v := R t u
    rw [hQSum t ht u]
    change ⇑(Q 0 t v + Q 1 t v) =ᵐ[sourceTailMeasure t] _
    filter_upwards [Lp.coeFn_add (Q 0 t v) (Q 1 t v), hQ 0 t ht v, hQ 1 t ht v]
      with z hz hz₀ hz₁
    simpa only [Pi.add_apply, hz₀, hz₁, qSum, smul_add] using hz
  · intro t ht u
    obtain ⟨hm, hb⟩ := hsum t ht u
    exact ⟨hm, (hQSum t ht u).symm ▸ hb.trans (hcoord t ht u)⟩
  · intro t ht u
    let v := R t u
    filter_upwards [hF 0 t ht v, hF 1 t ht v] with a ha₀ ha₁
    exact (Lp.coeFn_add (F 0 t v a) (F 1 t v a)).trans (by
      filter_upwards [ha₀, ha₁] with x hx₀ hx₁
      simp only [Pi.add_apply, hx₀, hx₁, qSum, smul_add, v])
  · intro t ht u
    let v := R t u
    filter_upwards [hG 0 t ht v, hG 1 t ht v] with a ha₀ ha₁
    exact (Lp.coeFn_add (G 0 t v a) (G 1 t v a)).trans (by
      filter_upwards [ha₀, ha₁] with x hx₀ hx₁
      rw [Pi.add_apply, hx₀, hx₁, ← smul_add, add_add_add_comm]
      simp only [qSum, qSum', smul_add, v])
  · intro t ht u φ hφ hc hs
    let v := R t u
    have htail : μ[t] ≤ μ[t₀] := Measure.restrict_mono_set volume (Ioi_subset_Ioi ht)
    have hloc (i : Fin 2) :
        LocallyIntegrableOn (F i t v) (Ioi t) ∧ LocallyIntegrableOn (G i t v) (Ioi t) :=
      locallyIntegrableOn_of_regular_fourier_pair hh hh₁ hδ (ht₀.trans ht) hactive
        (ae_mono htail hΔ) (hq i t ht v) (hq' i t ht v)
        ((Lp.memLp (Q i t v)).ae_eq (hQ i t ht v)) (hregular i t ht v).1
        (hF i t ht v) (hG i t ht v)
    have hd := (contDiff_infty_iff_deriv.mp hφ).2.continuous
    have hFi (i : Fin 2) := integrable_smul_test (hloc i).1 hd hc.deriv
      (tsupport_deriv_subset.trans hs)
    have hGi (i : Fin 2) := integrable_smul_test (hloc i).2 hφ.continuous hc hs
    simp only [FSum, GSum, smul_add]
    rw [integral_add (hFi 0) (hFi 1), integral_add (hGi 0) (hGi 1),
      hweak 0 t ht v φ hφ hc hs, hweak 1 t ht v φ hφ hc hs, neg_add]
  · intro t ht u
    rw [hQSum t ht u]
    exact (hsum t ht u).2

end

end NLW
