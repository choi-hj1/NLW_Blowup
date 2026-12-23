module

public import NLW.Scalar.SobolevSpacetime
import NLW.Scalar.BoxSolution
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! # Local wave polynomials on spacetime slabs

A common smooth cutoff turns coefficients defined near a spacetime point into global coefficients
for the Cartesian polynomial used in Section 9.4.
-/

public section

namespace NLW

open Filter Function MeasureTheory Set
open scoped ContDiff FourierTransform Topology

local notation "Spacetime" => ℝ × Space
local notation "JetFamily" => List (Fin 3) → Spacetime → ℝ

/-- The open product of a time interval and a spatial ball, with a common radius. -/
@[expose] noncomputable def spacetimeSlab (z : Spacetime) (r : ℝ) : Set Spacetime :=
  Ioo (z.1 - r) (z.1 + r) ×ˢ Metric.ball z.2 r

/-- For the product metric, the centered spacetime slab is a metric ball. -/
theorem spacetimeSlab_eq_ball (z : Spacetime) (r : ℝ) :
    spacetimeSlab z r = Metric.ball z r := by
  ext y
  simp only [spacetimeSlab, ← Real.ball_eq_Ioo, mem_prod, Metric.mem_ball, Prod.dist_eq,
    max_lt_iff]

/-- Every spacetime point in an open set has a smaller open slab on which a common
smooth cutoff equals one, with the cutoff's support contained in the open set. -/
theorem exists_spacetime_slab_cutoff {D : Set Spacetime} (hD : IsOpen D)
    {z : Spacetime} (hz : z ∈ D) :
    ∃ (r : ℝ) (χ : Spacetime → ℝ), 0 < r ∧ spacetimeSlab z r ⊆ D ∧
      ContDiff ℝ ∞ χ ∧ tsupport χ ⊆ D ∧ EqOn χ (fun _ ↦ 1) (spacetimeSlab z r) := by
  obtain ⟨ε, hε, hεD⟩ := Metric.mem_nhds_iff.mp (hD.mem_nhds hz)
  have hhalf : ε / 2 < ε := half_lt_self hε
  have hquarter : ε / 2 / 2 < ε / 2 := half_lt_self (half_pos hε)
  obtain ⟨χ, hχ, _, hsupport, hone⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := (⊤ : ENat)) (s := Metric.ball z (ε / 2)) (t := Metric.closedBall z (ε / 2 / 2))
    Metric.isOpen_ball Metric.isClosed_closedBall (Metric.closedBall_subset_ball hquarter)
  have hball : Metric.ball z (ε / 2 / 2) ⊆ Metric.ball z (ε / 2) :=
    Metric.ball_subset_ball hquarter.le
  refine ⟨ε / 2 / 2, χ, half_pos (half_pos hε), ?_, hχ, ?_, ?_⟩
  · rw [spacetimeSlab_eq_ball]
    exact hball.trans ((Metric.ball_subset_ball hhalf.le).trans hεD)
  · change closure (support χ) ⊆ D
    rw [hsupport]
    exact (closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall).trans
      ((Metric.closedBall_subset_ball hhalf).trans hεD)
  · intro y hy
    rw [spacetimeSlab_eq_ball] at hy
    exact (hone y).mp (Metric.ball_subset_closedBall hy)

/-- Multiplying a coefficient by a smooth cutoff supported inside its open
smoothness domain gives a globally smooth extension wherever the cutoff is one. -/
theorem contDiff_spacetime_cutoff_mul {D : Set Spacetime} (hD : IsOpen D)
    {χ g : Spacetime → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχD : tsupport χ ⊆ D)
    (hg : ContDiffOn ℝ ∞ g D) : ContDiff ℝ ∞ (fun y ↦ χ y * g y) := by
  apply contDiff_iff_contDiffAt.mpr
  intro y
  by_cases hy : y ∈ D
  · exact hχ.contDiffAt.mul (hg.contDiffAt (hD.mem_nhds hy))
  · have he : (fun w ↦ χ w * g w) =ᶠ[𝓝 y] (fun _ ↦ (0 : ℝ)) := by
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds
        (show y ∉ tsupport χ from fun h ↦ hy (hχD h))] with w hw
      rw [image_eq_zero_of_notMem_tsupport hw, zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq he

/-- The physical wave source on two spatial jet families, the second family
consisting of spatial jets of the velocity. Degree zero includes the forcing. -/
@[expose] def spacetimeWaveSource {N : ℕ}
    (a : Fin 3 → Fin 3 → Spacetime → ℝ) (b c : Fin 3 → Spacetime → ℝ)
    (d : Spacetime → ℝ) (f : Fin N → Spacetime → ℝ) (U V : JetFamily)
    (y : Spacetime) : ℝ :=
  (∑ i, ∑ j, a i j y * U [i, j] y) + (∑ i, b i y * V [i] y) +
    (∑ i, c i y * U [i] y) + d y * V [] y + ∑ l, f l y * U [] y ^ l.val

/-- Coefficients smooth on an open domain give a genuine Cartesian wave
polynomial on a smaller open slab around any point. A single cutoff supplies
all the global extensions. Evaluation agrees for arbitrary physical jet
families, in particular for both real inverse Fourier jet families. -/
theorem exists_local_box_wave_polynomial {N : ℕ} {D : Set Spacetime} (hD : IsOpen D)
    (a : Fin 3 → Fin 3 → Spacetime → ℝ) (b c : Fin 3 → Spacetime → ℝ)
    (d : Spacetime → ℝ) (f : Fin N → Spacetime → ℝ)
    (ha : ∀ i j, ContDiffOn ℝ ∞ (a i j) D) (hb : ∀ i, ContDiffOn ℝ ∞ (b i) D)
    (hc : ∀ i, ContDiffOn ℝ ∞ (c i) D) (hd : ContDiffOn ℝ ∞ d D)
    (hf : ∀ l, ContDiffOn ℝ ∞ (f l) D) {z : Spacetime} (hz : z ∈ D) :
    ∃ r : ℝ, 0 < r ∧ spacetimeSlab z r ⊆ D ∧
      ∃ p : BoxSemilinearPolynomial (boxCoordinates.symm ⁻¹' spacetimeSlab z r),
        ∀ U V : JetFamily, EqOn (p.evalSpacetime U V)
          (spacetimeWaveSource a b c d f U V) (spacetimeSlab z r) := by
  obtain ⟨r, χ, hr, hsub, hχ, hχD, hone⟩ := exists_spacetime_slab_cutoff hD hz
  let lift (g : Spacetime → ℝ) := (fun y ↦ χ y * g y) ∘ boxCoordinates.symm
  have hs {g : Spacetime → ℝ} (hg : ContDiffOn ℝ ∞ g D) : ContDiff ℝ ∞ (lift g) :=
    (contDiff_spacetime_cutoff_mul hD hχ hχD hg).comp
      boxCoordinates.symm.toContinuousLinearMap.contDiff
  let p : BoxSemilinearPolynomial (boxCoordinates.symm ⁻¹' spacetimeSlab z r) :=
    boxWavePolynomial (fun i j ↦ lift (a i j)) (fun i ↦ lift (b i)) (fun i ↦ lift (c i))
      (lift d) (fun l ↦ lift (f l)) (fun i j ↦ hs (ha i j)) (fun i ↦ hs (hb i))
      (fun i ↦ hs (hc i)) (hs hd) (fun l ↦ hs (hf l))
  refine ⟨r, hr, hsub, p, fun U V y hy ↦ ?_⟩
  have hOne : χ y = 1 := hone hy
  simp only [p, BoxSemilinearPolynomial.evalSpacetime, comp_apply, eval_boxWavePolynomial,
    lift, ContinuousLinearEquiv.symm_apply_apply, hOne, one_mul, spacetimeWaveSource, add_assoc]

/-- On the smaller slab the Cartesian polynomial evaluates to the prescribed
physical sum of the real inverse Fourier jets of the root and velocity. -/
theorem exists_local_box_wave_polynomial_eval_realSpatialJet {N : ℕ}
    {D : Set Spacetime} (hD : IsOpen D)
    (a : Fin 3 → Fin 3 → Spacetime → ℝ) (b c : Fin 3 → Spacetime → ℝ)
    (d : Spacetime → ℝ) (f : Fin N → Spacetime → ℝ)
    (ha : ∀ i j, ContDiffOn ℝ ∞ (a i j) D) (hb : ∀ i, ContDiffOn ℝ ∞ (b i) D)
    (hc : ∀ i, ContDiffOn ℝ ∞ (c i) D) (hd : ContDiffOn ℝ ∞ d D)
    (hf : ∀ l, ContDiffOn ℝ ∞ (f l) D) {z : Spacetime} (hz : z ∈ D) :
    ∃ r : ℝ, 0 < r ∧ spacetimeSlab z r ⊆ D ∧
      ∃ p : BoxSemilinearPolynomial (boxCoordinates.symm ⁻¹' spacetimeSlab z r),
        ∀ (u v : ℝ → Space → ℂ) y, y ∈ spacetimeSlab z r →
          p.evalSpacetime (realSpatialJet u) (realSpatialJet v) y =
            (∑ i, ∑ j, a i j y * realSpatialJet u [i, j] y) +
              (∑ i, b i y * realSpatialJet v [i] y) + (∑ i, c i y * realSpatialJet u [i] y) +
                d y * realSpatialJet v [] y + ∑ l, f l y * realSpatialJet u [] y ^ l.val := by
  obtain ⟨r, hr, hsub, p, hp⟩ := exists_local_box_wave_polynomial hD a b c d f ha hb hc hd hf hz
  exact ⟨r, hr, hsub, p, fun u v _ hy ↦ hp (realSpatialJet u) (realSpatialJet v) hy⟩

private theorem locallyIntegrableOn_box_eval {Ω : Set (Fin 4 → ℝ)}
    (p : BoxSemilinearPolynomial Ω) (hΩ : IsOpen Ω)
    {U V : List (Fin 3) → (Fin 4 → ℝ) → ℝ}
    (hU : ∀ w, ContinuousOn (U w) Ω) (hV : ∀ w, LocallyIntegrableOn (V w) Ω volume) :
    LocallyIntegrableOn (p.eval U V) Ω volume := by
  induction p with
  | base p =>
    rw [BoxSemilinearPolynomial.eval_base]
    exact (p.continuousOn_eval hU).locallyIntegrableOn hΩ.measurableSet
  | v w => exact hV w
  | add p q hp hq => exact hp.add hq
  | scale a ha p hp => exact hp.continuousOn_mul ha.continuous.continuousOn hΩ.isLocallyClosed

private theorem locallyIntegrableOn_spacetime_eval {W : Set Spacetime}
    (p : BoxSemilinearPolynomial (boxCoordinates.symm ⁻¹' W)) (hW : IsOpen W)
    {U V : JetFamily}
    (hsU : ∀ (i : Fin 3) w, HasWeakSpacetimePartialOn W i.succ (U w) (U (i :: w)))
    (hsV : ∀ (i : Fin 3) w, HasWeakSpacetimePartialOn W i.succ (V w) (V (i :: w)))
    (htU : HasWeakSpacetimePartialOn W 0 (U []) (V [])) :
    LocallyIntegrableOn (p.evalSpacetime U V) W volume := by
  have hΩ := hW.preimage boxCoordinates.symm.continuous
  obtain ⟨Uc, hc, he, _, _⟩ := exists_continuousOn_spatial_family_of_weak_time hΩ
    (fun i w ↦ hasWeakPartialOn_boxCoordinates_symm_iff.mpr (hsU i w))
    (fun i w ↦ hasWeakPartialOn_boxCoordinates_symm_iff.mpr (hsV i w))
    (hasWeakPartialOn_boxCoordinates_symm_iff.mpr htU)
  have hInt := locallyIntegrableOn_box_eval p hΩ hc
    (fun w ↦ locallyIntegrableOn_boxCoordinates_symm_iff.mpr (hsV 0 w).1)
  have h := hInt.congr (p.eval_ae_eq he (fun _ ↦ EventuallyEq.rfl)).symm
  apply locallyIntegrableOn_boxCoordinates_symm_iff.mp
  simpa only [BoxSemilinearPolynomial.evalSpacetime, comp_def,
    ContinuousLinearEquiv.apply_symm_apply] using h

private theorem spatialSliceWord_eq_spacetime_family {W : Set Spacetime} (hW : IsOpen W)
    {U : JetFamily} (hU : ∀ w, DifferentiableOn ℝ (U w) W)
    (hs : ∀ (i : Fin 3) w, EqOn (spacetimeBasisPartial i.succ (U w)) (U (i :: w)) W)
    (w : List (Fin 3)) : EqOn (spatialSliceWord (U []) w) (U w) W := by
  induction w with
  | nil => exact fun _ _ ↦ rfl
  | cons i w ih =>
    intro z hz
    have he := spatialSliceWord_congr hW ih [i] hz
    simp only [spatialSliceWord_cons, spatialSliceWord_nil] at he
    rw [spatialSliceWord_cons, he,
      spatialSlicePartial_eq_spacetimeBasisPartial ((hU w).differentiableAt (hW.mem_nhds hz))]
    exact hs i w hz

/-- The prescribed continuous inverse Fourier root is smooth and obeys the
classical wave equation when the two profiles have every local spatial Sobolev
order and obey the base weak time equations. The coefficients need only be
smooth on the open spacetime domain. -/
theorem smooth_prescribed_inverse_fourier_wave_of_contDiffOn {N : ℕ}
    {I : Set ℝ} (hI : IsOpen I) {D : Set Spacetime} (hD : IsOpen D) (hDI : D ⊆ I ×ˢ univ)
    (a : Fin 3 → Fin 3 → Spacetime → ℝ) (b c : Fin 3 → Spacetime → ℝ)
    (d : Spacetime → ℝ) (f : Fin N → Spacetime → ℝ)
    (ha : ∀ i j, ContDiffOn ℝ ∞ (a i j) D) (hb : ∀ i, ContDiffOn ℝ ∞ (b i) D)
    (hc : ∀ i, ContDiffOn ℝ ∞ (c i) D) (hd : ContDiffOn ℝ ∞ d D)
    (hf : ∀ l, ContDiffOn ℝ ∞ (f l) D)
    {u v : ℝ → Space → ℂ} {q : Spacetime → ℝ}
    (hu : Measurable (uncurry u)) (hv : Measurable (uncurry v))
    (hU : ∀ (n : ℕ) (K : Set ℝ), K ⊆ I → IsCompact K →
      MemLp (fun z : Spacetime ↦ japaneseBracket z.2 ^ n • u z.1 z.2) 2
        ((volume.restrict K).prod volume))
    (hV : ∀ (n : ℕ) (K : Set ℝ), K ⊆ I → IsCompact K →
      MemLp (fun z : Spacetime ↦ japaneseBracket z.2 ^ n • v z.1 z.2) 2
        ((volume.restrict K).prod volume))
    (htU : ∀ φ : Spacetime → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ D →
      (∫ z, realSpatialJet u [] z * spacetimeBasisPartial 0 φ z) =
        -∫ z, realSpatialJet v [] z * φ z)
    (htV : ∀ φ : Spacetime → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ D →
      (∫ z, realSpatialJet v [] z * spacetimeBasisPartial 0 φ z) =
        -∫ z, spacetimeWaveSource a b c d f (realSpatialJet u) (realSpatialJet v) z * φ z)
    (hq : ContinuousOn q D)
    (heq : (fun z : Spacetime ↦ (𝓕⁻ (u z.1) z.2).re) =ᵐ[volume.restrict D] q) :
    ContDiffOn ℝ ∞ q D ∧
      ∀ t x, (t, x) ∈ D →
        HasDerivAt (deriv (fun s ↦ q (s, x)))
          (spacetimeWaveSource a b c d f (spatialSliceWord q)
            (spatialSliceWord (spacetimeBasisPartial 0 q)) (t, x)) t := by
  have hlocal (t : ℝ) (x : Space) (hz : (t, x) ∈ D) :
      ContDiffAt ℝ ∞ q (t, x) ∧
      HasDerivAt (deriv (fun s ↦ q (s, x)))
        (spacetimeWaveSource a b c d f (spatialSliceWord q)
          (spatialSliceWord (spacetimeBasisPartial 0 q)) (t, x)) t := by
    obtain ⟨r, hr, hWD, p, hp⟩ := exists_local_box_wave_polynomial hD a b c d f ha hb hc hd hf hz
    let W := spacetimeSlab (t, x) r
    have hW : IsOpen W := by
      rw [show W = Metric.ball (t, x) r from spacetimeSlab_eq_ball _ _]
      exact Metric.isOpen_ball
    have hzw : (t, x) ∈ W := by
      rw [show W = Metric.ball (t, x) r from spacetimeSlab_eq_ball _ _]
      exact Metric.mem_ball_self hr
    have hsU := realSpatialJet_weak_partials_and_locallyIntegrableOn hI (hWD.trans hDI) hu
      (fun n K hKI hK ↦ integrable_fourier_moment_on_compact hu hK n (hU (n + 3) K hKI hK))
    have hsV := realSpatialJet_weak_partials_and_locallyIntegrableOn hI (hWD.trans hDI) hv
      (fun n K hKI hK ↦ integrable_fourier_moment_on_compact hv hK n (hV (n + 3) K hKI hK))
    have hTimeU : HasWeakSpacetimePartialOn W 0 (realSpatialJet u []) (realSpatialJet v []) :=
      ⟨hsU.2 [], hsV.2 [], fun φ hφ hc hs ↦ htU φ hφ hc (hs.trans hWD)⟩
    have hTimeV : HasWeakSpacetimePartialOn W 0 (realSpatialJet v [])
        (p.evalSpacetime (realSpatialJet u) (realSpatialJet v)) := by
      refine ⟨hsV.2 [], locallyIntegrableOn_spacetime_eval p hW hsU.1 hsV.1 hTimeU, ?_⟩
      intro φ hφ hcompact hs
      rw [htV φ hφ hcompact (hs.trans hWD)]
      congr 1
      apply integral_congr_ae
      filter_upwards with y
      by_cases hy : y ∈ W
      · rw [hp _ _ hy]
      · rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hy (hs h)), mul_zero, mul_zero]
    obtain ⟨Uc, Vc, heU, _, hs, ht⟩ :=
      p.exists_smooth_spacetime_representatives hW hsU.1 hsV.1 hTimeU hTimeV
    have hqJet : realSpatialJet u [] =ᵐ[volume.restrict W] q :=
      (ae_restrict_of_ae_restrict_of_subset hWD heq).mono fun y hy ↦
        (realSpatialJet_nil u y).trans hy
    have hqU := eqOn_continuous_spacetime_representatives hW (hq.mono hWD)
      (ht []).1.continuousOn hqJet (heU [])
    have hqV : EqOn (spacetimeBasisPartial 0 q) (Vc []) W := by
      intro y hy
      have he := (hqU.eventuallyEq_of_mem (hW.mem_nhds hy)).fderiv_eq (𝕜 := ℝ)
      rw [spacetimeBasisPartial, he, ← spacetimeBasisPartial]
      exact (ht []).2.2.1 hy
    have hdU (w : List (Fin 3)) := (ht w).1.differentiableOn (by simp)
    have hdV (w : List (Fin 3)) := (ht w).2.1.differentiableOn (by simp)
    have hEqU (w : List (Fin 3)) : EqOn (spatialSliceWord q w) (Uc w) W :=
      (spatialSliceWord_congr hW hqU w).trans
        (spatialSliceWord_eq_spacetime_family hW hdU (fun i s ↦ (hs i s).1) w)
    have hEqV (w : List (Fin 3)) :
        EqOn (spatialSliceWord (spacetimeBasisPartial 0 q) w) (Vc w) W :=
      (spatialSliceWord_congr hW hqV w).trans
        (spatialSliceWord_eq_spacetime_family hW hdV (fun i s ↦ (hs i s).2) w)
    have hSecond := (hasDerivAt_spacetime_time_slice_and_deriv hW (hdU []) (hdV [])
      (ht []).2.2.1 (ht []).2.2.2.1 hzw).2
    have hslice : Continuous (fun s : ℝ ↦ (s, x)) := continuous_id.prodMk continuous_const
    have he {s : ℝ} (h : (s, x) ∈ W) : (fun a ↦ q (a, x)) =ᶠ[𝓝 s] (fun a ↦ Uc [] (a, x)) :=
      Filter.Eventually.mono ((hslice.tendsto s) (hW.mem_nhds h)) fun _ hy ↦ hqU hy
    have heDeriv : deriv (fun s ↦ q (s, x)) =ᶠ[𝓝 t] deriv (fun s ↦ Uc [] (s, x)) :=
      Filter.Eventually.mono ((hslice.tendsto t) (hW.mem_nhds hzw)) fun _ hy ↦ (he hy).deriv_eq
    have hsource := (p.evalSpacetime_congr hEqU hEqV hzw).symm.trans
      (hp (spatialSliceWord q) (spatialSliceWord (spacetimeBasisPartial 0 q)) hzw)
    refine ⟨((ht []).1.congr hqU).contDiffAt (hW.mem_nhds hzw), ?_⟩
    change HasDerivAt _ (p.evalSpacetime Uc Vc (t, x)) _ at hSecond
    exact (hSecond.congr_of_eventuallyEq heDeriv).congr_deriv hsource
  refine ⟨?_, fun t x hz ↦ (hlocal t x hz).2⟩
  rintro ⟨t, x⟩ hz
  exact (hlocal t x hz).1.contDiffWithinAt

end NLW
