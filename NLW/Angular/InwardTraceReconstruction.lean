module

public import NLW.Angular.InwardRealization
public import NLW.Angular.InwardTraceBounds

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Real reconstruction of inward matching traces -/

public section

open Filter Set
open scoped BigOperators ContDiff Topology

namespace NLW

private theorem contDiffOn_tsum_of_jet_majorant {ι E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E} (hs : Convex ℝ s)
    (hu : UniqueDiffOn ℝ s) {g : ι → E → ℂ} (hg : ∀ q, ContDiffOn ℝ ∞ (g q) s)
    {U : ℕ → ι → ℝ} (hU : ∀ n, Summable (U n))
    (hb : ∀ n q z, z ∈ s → ‖iteratedFDerivWithin ℝ n (g q) s z‖ ≤ U n q) :
    ContDiffOn ℝ ∞ (fun z ↦ ∑' q, g q z) s := by
  let P (q : ι) := ftaylorSeriesWithin ℝ (g q) s
  have hP (q : ι) : HasFTaylorSeriesUpToOn ∞ (g q) (P q) s :=
    (hg q).ftaylorSeriesWithin hu
  have habs (n : ℕ) (z : E) (hz : z ∈ s) : Summable (fun q ↦ ‖P q z n‖) :=
    (hU n).of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun q ↦ hb n q z hz)
  let T : E → FormalMultilinearSeries ℝ E ℂ := fun z n ↦ ∑' q, P q z n
  suffices hT : HasFTaylorSeriesUpToOn ∞ (fun z ↦ ∑' q, g q z) T s from hT.contDiffOn
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    let L := (continuousMultilinearCurryFin0 ℝ E ℂ).toContinuousLinearEquiv.toContinuousLinearMap
    change L (∑' q, P q z 0) = _
    rw [L.map_tsum (habs 0 z hz).of_norm]
    exact tsum_congr fun q ↦ (hP q).zero_eq z hz
  · intro n hn z hz
    let L := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) ↦ E) ℂ
    let L' := L.toContinuousLinearEquiv.toContinuousLinearMap
    change HasFDerivWithinAt (fun w ↦ ∑' q, P q w n) (L' (∑' q, P q z (n + 1))) s z
    rw [L'.map_tsum (habs (n + 1) z hz).of_norm]
    exact hasFDerivWithinAt_tsum_of_convex hs (hU (n + 1))
      (fun q w hw ↦ (hP q).fderivWithin n hn w hw)
      (fun q w hw ↦ (L.norm_map _).trans_le (hb (n + 1) q w hw)) (habs n) hz
  · intro n hn
    exact continuousOn_tsum (fun q ↦ (hP q).cont n hn) (hU n) (hb n)

private theorem axial_character_jet_bound (d : ℕ) (θ : ℝ × ℝ) (q : WaveLattice)
    (n : ℕ) (x : ℝ) :
    ‖iteratedFDeriv ℝ n (fun t ↦ latticeChar d θ t q) x‖ ≤
      |(d : ℝ)⁻¹| ^ n * latticeWeight q ^ n := by
  let m := latticeCharDerivativeMultiplier d 0 1 q
  have hd (t : ℝ) :
      HasDerivAt (fun u ↦ latticeChar d θ u q) (m * latticeChar d θ t q) t := by
    simpa only [smul_zero, add_zero, mul_one, zero_add, m] using
      hasDerivAt_lattice_char d θ 0 0 1 t q
  have hj (k : ℕ) :
      iteratedDeriv k (fun t ↦ latticeChar d θ t q) =
        fun t ↦ m ^ k * latticeChar d θ t q := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [iteratedDeriv_succ, ih]
      funext t
      rw [((hd t).const_mul (m ^ k)).deriv, pow_succ, mul_assoc]
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, hj, Complex.norm_mul, norm_lattice_char,
    mul_one, norm_pow, ← mul_pow]
  apply pow_le_pow_left₀ (norm_nonneg _) _ n
  simpa only [Prod.fst_zero, Prod.snd_zero, abs_zero, zero_add, one_div, m] using
    norm_lattice_char_derivative_multiplier_le d 0 1 q

/-- Rapid coefficient jets give smooth reconstruction jointly in the slow variables
and the independent axial variable, at each fixed torus angle. -/
theorem RapidProfile.contDiffOn_reconstruct_axial {a : ℝ} {S : Set (ℝ × ℝ)}
    {f : ProfilePoint → WaveLattice → ℂ} (hf : RapidProfile a S f) (d : ℕ) (θ : ℝ × ℝ) :
    ContDiffOn ℝ ∞
      (fun z : ProfilePoint × ℝ ↦ latticeReconstruct d (f z.1) θ z.2)
      (profileDomain a ×ˢ (univ : Set ℝ)) := by
  let s := profileDomain a ×ˢ (univ : Set ℝ)
  let L := ContinuousLinearMap.fst ℝ ProfilePoint ℝ
  let R := ContinuousLinearMap.snd ℝ ProfilePoint ℝ
  have hs : UniqueDiffOn ℝ s := (uniqueDiffOn_profile_domain a).prod uniqueDiffOn_univ
  have hcv : Convex ℝ s := ((convex_Ici a).prod convex_univ).prod convex_univ
  let g (q : WaveLattice) (z : ProfilePoint × ℝ) := f z.1 q
  let h (q : WaveLattice) (z : ProfilePoint × ℝ) := latticeChar d θ z.2 q
  have hchar (q : WaveLattice) : ContDiff ℝ ∞ (fun x ↦ latticeChar d θ x q) :=
    (contDiff_lattice_char d q).comp (contDiff_const.prodMk contDiff_id)
  have hg (q : WaveLattice) : ContDiffOn ℝ ∞ (g q) s :=
    (hf.1 q).comp L.contDiff.contDiffOn (fun _ hz ↦ hz.1)
  have hh (q : WaveLattice) : ContDiff ℝ ∞ (h q) := (hchar q).comp R.contDiff
  have hproj {k : ℕ} (q : WaveLattice) (z : ProfilePoint × ℝ) (hz : z ∈ s) :
      ‖iteratedFDerivWithin ℝ k (g q) s z‖ ≤
        ‖iteratedFDerivWithin ℝ k (fun w ↦ f w q) (profileDomain a) z.1‖ := by
    have he : L ⁻¹' profileDomain a = s := by ext w; simp [L, s]
    have hL := L.iteratedFDerivWithin_comp_right (hf.1 q) (uniqueDiffOn_profile_domain a)
      (he ▸ hs) (show L z ∈ profileDomain a from hz.1) (i := k) (by simp)
    rw [he] at hL
    change iteratedFDerivWithin ℝ k (g q) s z =
      (iteratedFDerivWithin ℝ k (fun w ↦ f w q) (profileDomain a) z.1).compContinuousLinearMap
        (fun _ ↦ L) at hL
    rw [hL]
    exact (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) (by
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        exact pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_fst_le ..)))
  have hax (k : ℕ) (q : WaveLattice) (z : ProfilePoint × ℝ) (hz : z ∈ s) :
      ‖iteratedFDerivWithin ℝ k (h q) s z‖ ≤ |(d : ℝ)⁻¹| ^ k * latticeWeight q ^ k := by
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hs ((hh q).contDiffAt.of_le (by simp)) hz]
    change ‖iteratedFDeriv ℝ k ((fun x ↦ latticeChar d θ x q) ∘ R) z‖ ≤ _
    rw [R.iteratedFDeriv_comp_right (hchar q) z (by simp)]
    exact ((ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) (by
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        exact pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_snd_le ..)))).trans
      (axial_character_jet_bound d θ q k z.2)
  choose C hC₀ hC using fun n j ↦ hf.exists_jet_majorant n j 0 0
  let B (n : ℕ) := ∑ i ∈ Finset.range (n + 1),
    (n.choose i : ℝ) * |(d : ℝ)⁻¹| ^ (n - i) * C i (n - i)
  change ContDiffOn ℝ ∞ (fun z ↦ ∑' q, g q z * h q z) s
  refine contDiffOn_tsum_of_jet_majorant hcv hs (fun q ↦ (hg q).mul (hh q).contDiffOn)
    (fun n ↦ summable_inv_lattice_weight_pow_eight.mul_left (B n)) ?_
  intro n q z hz
  refine (norm_iteratedFDerivWithin_mul_le (hg q) (hh q).contDiffOn hs hz
    (n := n) (by simp)).trans ?_
  simp only [B, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hc := hC i (n - i) z.1 hz.1 q
  simp only [profileSlowWeight, pow_zero, mul_one] at hc
  calc
    _ ≤ (n.choose i : ℝ) *
          ‖iteratedFDerivWithin ℝ i (fun w ↦ f w q) (profileDomain a) z.1‖ *
          (|(d : ℝ)⁻¹| ^ (n - i) * latticeWeight q ^ (n - i)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hproj q z hz) (Nat.cast_nonneg _))
        (hax _ q z hz) (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _))
    _ = ((n.choose i : ℝ) * |(d : ℝ)⁻¹| ^ (n - i)) *
          (latticeWeight q ^ (n - i) *
            ‖iteratedFDerivWithin ℝ i (fun w ↦ f w q) (profileDomain a) z.1‖) := by ring
    _ ≤ _ := by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hc
        (mul_nonneg (Nat.cast_nonneg (n.choose i))
          (pow_nonneg (abs_nonneg ((d : ℝ)⁻¹)) (n - i)))

section Packet

variable {N Λ : ℕ} {aStar J D d a D₁ : ℝ} {A : IncidentLabels N Λ}
variable (P : InwardPacketData N Λ aStar J D d)
variable {p : ∀ i, InitialProfile a A (P.envelope i)} {c : ℕ → ℝ} {M : ℕ}
variable {F : Fin P.count → ℕ → SlowProfile a} {H : ℕ → InwardSmoothBackground a}

/-- The real potential coefficient is the oscillatory lattice reconstruction plus
the cut-off spherical background evaluated in the same packet chart. -/
@[expose] noncomputable def inwardPacketTraceCoeff (A : IncidentLabels N Λ)
    (F : Fin P.count → ℕ → SlowProfile a) (H : ℕ → InwardSmoothBackground a)
    (i : Fin P.count) (j : ℕ) (y θ : ℝ × ℝ) : ℝ × ℝ → ℝ :=
  inwardTraceRealCoeff A.d (F i j)
    (fun t ↦ (inwardChartSlowPotential (P.centers i) J P.chart_pos P.chart_lt
      (fun z ↦ ((H j).value z : ℂ)) (t, y)).re) y θ

/-- The real coefficient uses the stage's bundled oscillations and the real value
of its chart background at the joint Fourier label. -/
theorem inwardPacketTraceCoeff_apply {κ : ℝ} (hκ : a ≤ κ)
    (i : Fin P.count) (j : ℕ) (y θ : ℝ × ℝ) (x : ℝ) :
    let z : profileDomain a := ⟨(κ, y), hκ, mem_univ _⟩
    inwardPacketTraceCoeff P A F H i j y θ (κ, x) =
      ((H j).chart (P.centers i) P.chart_pos P.chart_lt P.chart_inside z 0).re +
        (latticeReconstruct A.d (F i j z) θ x).re := by
  intro z
  rw [inwardPacketTraceCoeff, inwardTraceRealCoeff_apply hκ]
  unfold InwardSmoothBackground.chart
  rw [inwardBackgroundProfile_apply, latticeDelta, ite_eq_left rfl, mul_one,
    inwardChartSlowPotential, Complex.ofReal_mul]

/-- The actual packet coefficient is jointly smooth in its two radial coordinates
throughout the interior of the slow slab. -/
theorem InwardPacketStage.contDiffOn_traceCoeff (stage : InwardPacketStage P p c M F H D₁)
    (i : Fin P.count) (j : ℕ) (y θ : ℝ × ℝ) :
    ContDiffOn ℝ ∞ (inwardPacketTraceCoeff P A F H i j y θ) (Ioi a ×ˢ (univ : Set ℝ)) := by
  let U := Ioi a ×ˢ (univ : Set ℝ)
  let L := fun z : ℝ × ℝ ↦ (z.1, y)
  have hL : ContDiff ℝ ∞ L := contDiff_fst.prodMk contDiff_const
  have hmap : MapsTo L U (profileDomain a) := fun _ hz ↦ ⟨hz.1.le, mem_univ _⟩
  have hslow := contDiffOn_inwardChartSlowPotential (P.centers i) P.chart_pos P.chart_lt
    P.chart_inside (Complex.ofRealCLM.contDiff.comp_contDiffOn (H j).smooth)
  have hfast := ((stage.defect i).regular j).1.contDiffOn_reconstruct_axial A.d θ
  have hpair : MapsTo (fun z : ℝ × ℝ ↦ (L z, z.2)) U
      (profileDomain a ×ˢ (univ : Set ℝ)) := fun z hz ↦ ⟨hmap hz, mem_univ _⟩
  exact (Complex.reCLM.contDiff.comp_contDiffOn (hslow.comp hL.contDiffOn hmap)).add
    (Complex.reCLM.contDiff.comp_contDiffOn
      (hfast.comp (hL.prodMk contDiff_snd).contDiffOn hpair))

/-- In particular the reconstructed packet has a smooth germ at every axial
point over the matching time. -/
theorem InwardPacketStage.contDiffAt_traceCoeff (stage : InwardPacketStage P p c M F H D₁)
    (ha : a < 1) (i : Fin P.count) (j : ℕ) (y θ : ℝ × ℝ) (x : ℝ) :
    ContDiffAt ℝ ∞ (inwardPacketTraceCoeff P A F H i j y θ) (1, x) :=
  (stage.contDiffOn_traceCoeff P i j y θ (1, x) ⟨ha, mem_univ _⟩).contDiffAt
    ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨ha, mem_univ _⟩)

/-- The matching-slice potential is the reconstructed incident primitive plus
the joint coefficient of the slow chart background. -/
theorem InwardPacketStage.traceCoeff_zero_at_one (stage : InwardPacketStage P p c M F H D₁)
    (ha : a ≤ 1) (i : Fin P.count) (y θ : ℝ × ℝ) (x : ℝ) :
    let z : profileDomain a := ⟨(1, y), ha, mem_univ _⟩
    inwardPacketTraceCoeff P A F H i 0 y θ (1, x) =
      ((H 0).chart (P.centers i) P.chart_pos P.chart_lt P.chart_inside z 0).re +
        (latticeReconstruct A.d ((p i).F0 z) θ x).re := by
  intro z
  rw [inwardPacketTraceCoeff_apply P ha, (stage.defect i).leading]

/-- The local trace of the leading packet coefficient is the incident wave at
every axial phase. The chart background is constant in the axial derivative. -/
theorem InwardPacketStage.traceFast_one_eq_qIn (stage : InwardPacketStage P p c M F H D₁)
    (ha : a < 1) (i : Fin P.count) (y θ : ℝ × ℝ) :
    (fun x ↦ inwardTraceFast (inwardPacketTraceCoeff P A F H i 0 y θ) (1, x)) =
      qIn N Λ (P.envelope i) 1 y θ := by
  apply inwardTraceFast_one_eq_qIn (p i) ha.le y θ
    (fun x ↦ (stage.contDiffAt_traceCoeff P ha i 0 y θ x).differentiableAt (by simp))
  exact stage.traceCoeff_zero_at_one P ha.le i y θ

private theorem deriv_axial_restrict {f : ℝ × ℝ → ℝ} {κ x : ℝ}
    (hf : DifferentiableAt ℝ f (κ, x)) :
    deriv (fun t ↦ f (κ, t)) x = fderiv ℝ f (κ, x) (0, 1) := by
  have hline : HasDerivAt (fun t : ℝ ↦ (κ, t)) (0, 1) x :=
    (hasDerivAt_const x κ).prodMk (hasDerivAt_id' x)
  exact (hf.hasFDerivAt.comp_hasDerivAt x hline).deriv

/-- The actual packet gives the incident value and the axial derivative
at zero phase. Smoothness is needed only on the interior of the slow slab. -/
theorem InwardPacketStage.trace_incident_value_and_phase
    (stage : InwardPacketStage P p c M F H D₁)
    (hN : 56033280 ≤ N) (hΛ : 4 ≤ Λ) (ha : a < 1) (i : Fin P.count) (y θ : ℝ × ℝ) :
    let Q := angularPotential N (incidentAmplitude N Λ (P.envelope i) y)
    let V := inwardTraceFast (inwardPacketTraceCoeff P A F H i 0 y θ)
    V (1, 0) = fderiv ℝ Q θ (angularTime N) ∧
      fderiv ℝ V (1, 0) (0, 1) =
        -(angularSecond Q (angularX N Λ) θ + angularSecond Q (angularY N Λ) θ) / 4 := by
  intro Q V
  obtain ⟨δ, _, hwave⟩ := exists_incident_wave_family (Λ := (Λ : ℝ)) (Nat.cast_le.mpr hΛ) hN
  have hw : ∀ k, IsIncidentWave N (Λ : ℝ) δ (P.envelope i) k
      (incidentWave N Λ (P.envelope i) k) :=
    hwave (P.envelope i) (P.envelope_smooth i) (P.envelope_range i)
  have he : (fun x ↦ V (1, x)) = qIn N Λ (P.envelope i) 1 y θ :=
    stage.traceFast_one_eq_qIn P ha i y θ
  have hN₁ : 1 ≤ N := (by decide : 1 ≤ (56033280 : ℕ)).trans hN
  have hF := stage.contDiffAt_traceCoeff P ha i 0 y θ 0
  have hV : ContDiffAt ℝ 1 V (1, 0) :=
    contDiffAt_const.mul ((hF.fderiv_right (m := 1) (by simp)).clm_apply contDiffAt_const)
  refine ⟨(congrFun he 0).trans (qIn_one_zero hN₁ hw y θ), ?_⟩
  rw [← deriv_axial_restrict hV.differentiableAt_one, he]
  exact deriv_qIn_one_zero hw y θ

private theorem traceFast_one_zero_eq_source (stage : InwardPacketStage P p c M F H D₁)
    (ha : a < 1) (i : Fin P.count) (y : ℝ × ℝ) :
    (fun θ ↦ inwardTraceFast (inwardPacketTraceCoeff P A F H i 0 y θ) (1, 0)) =
      fun θ ↦ ∑ k : AngularIndex N, incidentAmplitude N Λ (P.envelope i) y *
        angularCos N k θ := by
  funext θ
  rw [congrFun (stage.traceFast_one_eq_qIn P ha i y θ) 0]
  simp only [qIn, mul_zero, sub_zero, incidentWave, burgWave_one, angularCos]

/-- The fast trace has the exact directional derivative of the incident cosine
sum, with the actual packet amplitude. -/
theorem InwardPacketStage.fderiv_traceFast_angles (stage : InwardPacketStage P p c M F H D₁)
    (ha : a < 1) (i : Fin P.count) (y θ u : ℝ × ℝ) :
    fderiv ℝ (fun α ↦ inwardTraceFast (inwardPacketTraceCoeff P A F H i 0 y α) (1, 0)) θ u =
      ∑ k : AngularIndex N, -(incidentAmplitude N Λ (P.envelope i) y * angularSin N k θ) *
        (((angularLabel N k).1 : ℝ) * u.1 + ((angularLabel N k).2 : ℝ) * u.2) := by
  rw [traceFast_one_zero_eq_source P stage ha i y]
  let b := incidentAmplitude N Λ (P.envelope i) y
  have h (k : AngularIndex N) : DifferentiableAt ℝ (angularCos N k) θ :=
    (contDiff_angularCos N k).differentiable (by simp) θ
  have hd := HasFDerivAt.fun_sum (u := Finset.univ) (fun (k : AngularIndex N) _ ↦
    (h k).hasFDerivAt.const_mul b)
  change fderiv ℝ (fun α ↦ ∑ k : AngularIndex N, b * angularCos N k α) θ u = _
  rw [hd.fderiv]
  simp only [sum_apply, smul_apply, smul_eq_mul,
    fderiv_angularCos_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [b]; ring

/-- The time direction and the two planar angular directions multiply each mode
by its temporal frequency or the corresponding planar frequency component. -/
theorem InwardPacketStage.traceFast_time_and_planar_derivatives
    (stage : InwardPacketStage P p c M F H D₁)
    (ha : a < 1) (i : Fin P.count) (y θ : ℝ × ℝ) :
    let b := incidentAmplitude N Λ (P.envelope i) y
    let V := fun α ↦ inwardTraceFast (inwardPacketTraceCoeff P A F H i 0 y α) (1, 0)
    fderiv ℝ V θ (angularTime N) =
      ∑ k : AngularIndex N, -(b * angularSin N k θ) * angularTemporal N k ∧
    fderiv ℝ V θ (angularX N Λ) =
      ∑ k : AngularIndex N, -(b * angularSin N k θ) * (angularWaveVector N Λ k).1 ∧
    fderiv ℝ V θ (angularY N Λ) =
      ∑ k : AngularIndex N, -(b * angularSin N k θ) * (angularWaveVector N Λ k).2 := by
  intro b V
  exact ⟨by simpa only [angular_label_pair_time] using stage.fderiv_traceFast_angles P ha i y θ (angularTime N),
    by simpa only [angular_label_pair_x] using stage.fderiv_traceFast_angles P ha i y θ (angularX N Λ),
    by simpa only [angular_label_pair_y] using stage.fderiv_traceFast_angles P ha i y θ (angularY N Λ)⟩

/-- At fixed torus angle the slow spatial derivative differentiates the actual
packet envelope in the incident amplitude. -/
theorem InwardPacketStage.fderiv_traceFast_slow_space (stage : InwardPacketStage P p c M F H D₁)
    (ha : a < 1) (i : Fin P.count) (y θ v : ℝ × ℝ) :
    fderiv ℝ (fun w ↦ inwardTraceFast (inwardPacketTraceCoeff P A F H i 0 w θ) (1, 0)) y v =
      ∑ k : AngularIndex N, fderiv ℝ (incidentAmplitude N Λ (P.envelope i)) y v *
        angularCos N k θ := by
  have he : (fun w ↦ inwardTraceFast (inwardPacketTraceCoeff P A F H i 0 w θ) (1, 0)) =
      fun w ↦ ∑ k : AngularIndex N, incidentAmplitude N Λ (P.envelope i) w * angularCos N k θ :=
    funext fun w ↦ congrFun (traceFast_one_zero_eq_source P stage ha i w) θ
  have hb : ContDiff ℝ ∞ (incidentAmplitude N Λ (P.envelope i)) :=
    (contDiff_const.mul (P.envelope_smooth i)).div_const _
  have hd := (hb.differentiable (by simp) y).hasFDerivAt
  rw [he, (HasFDerivAt.fun_sum (u := Finset.univ) (fun (k : AngularIndex N) _ ↦
    hd.mul_const (angularCos N k θ))).fderiv]
  simp only [sum_apply, smul_apply, smul_eq_mul,
    mul_comm]

end Packet

end NLW
