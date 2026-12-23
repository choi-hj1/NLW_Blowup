module

public import NLW.Radial.BasicBCloseConnectModes

import all NLW.Radial.JoinedPhysicalIntegral
import NLW.Radial.OuterCoefficientExtension
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The physical Green inequality for the matched Dirichlet shoots

Section 5.2, (5.20), Proposition 5.4. Finite sums of the matched Dirichlet shoots of the actual base
operator give smooth matched fields, whose value and normal derivative agree at the interface by the
matching of the shoots. They satisfy the physical Green inequality for all small `ε`.
-/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "Z" => OuterTorus × UnitSphere

variable {ι : Type*}

/-- Section 5.2: radial amplitudes that equal the conjugated ball amplitudes, the shell amplitudes
and their radial derivatives on the closed intervals. -/
structure IsMatchedModalAmplitude {ε α a R K S : ℝ} {v : ℝ → ℝ} {c : OuterCoefficients}
    {m : ι → ℤ × ℤ} {Ω : ℝ × ℝ} {l : ι → ℕ} {Y : ι → Space → ℝ} {h g : ι → ℝ → ℂ}
    (f : ∀ i, PhysicalJoinedDirichletMode ε α a R K S v c (m i) Ω (l i) (Y i) (h i) (g i))
    (ξ q : ℝ → ℝ) (rc : ℝ) (B U X J : ι → ℝ → ℂ) : Prop where
  ball : ∀ i, EqOn (B i) ((f i).ballClockAmplitude rc ξ q (radialConjugationShift α rc (v ∘ ξ)))
    (Icc 0 rc)
  ball_slope : ∀ i, EqOn (U i) (derivWithin ((f i).ballClockAmplitude rc ξ q
    (radialConjugationShift α rc (v ∘ ξ))) (Icc 0 rc)) (Icc 0 rc)
  shell : ∀ i, EqOn (X i) (f i).shellAmplitude (Icc a c.xc)
  shell_slope : ∀ i, EqOn (J i) (fun x => (f i).shellFlux x / (c.P x : ℂ)) (Icc a c.xc)

/-- Section 5.2: the matching of the multiplier fields at the interface. -/
private theorem modalTorusField_interface {α a R K S : ℝ} {ε : ℝ} {v ξ q : ℝ → ℝ}
    {c : OuterCoefficients} {m : ι → ℤ × ℤ} {Ω : ℝ × ℝ} {l : ι → ℕ} {Y : ι → Space → ℝ}
    {h g : ι → ℝ → ℂ} {rc : ℝ}
    (f : ∀ i, PhysicalJoinedDirichletMode ε α a R K S v c (m i) Ω (l i) (Y i) (h i) (g i))
    {B U X J : ι → ℝ → ℂ} (hamp : IsMatchedModalAmplitude f ξ q rc B U X J) (s : Finset ι)
    (hε : ε ≠ 0) (hK : K ≠ 0) (hrc : 0 < rc) (hR : 0 < R) (hab : a < c.xc)
    (hξc : ξ rc = R) (hmap : MapsTo ξ (Icc 0 rc) (Icc (-R) R)) (hv : ContDiff ℝ ∞ v)
    (hξ : ContDiff ℝ ∞ ξ) (hq : ContDiff ℝ ∞ q) (hclock : HasDerivAt ξ (radialA α (v (ξ rc))) rc)
    (hqc : q rc = (1 - radialA α (v (ξ rc))) * Real.coth (ξ rc) + radialA α (v (ξ rc)) -
      radialConjugationB α)
    (hA : radialA α (v R) ≠ 0) (hP : c.P c.xc ≠ 0) (hPc : c.P c.xc = K * radialA α (v R))
    (θ : OuterTorus) (y : Space) :
    modalTorusField s m Y B rc θ y = modalTorusField s m Y X c.xc θ y ∧
      modalTorusField s m Y U rc θ y =
        -(2 * c.P c.xc / ε) * modalTorusField s m Y J c.xc θ y := by
  have hrcmem : rc ∈ Icc 0 rc := ⟨hrc.le, le_rfl⟩
  have hxc : c.xc ∈ Icc a c.xc := ⟨hab.le, le_rfl⟩
  have hHa : HasDerivAt (radialConjugationShift α rc (v ∘ ξ))
      (radialConjugationShiftRate α (v (ξ rc))) rc :=
    hasDerivAt_radialConjugationShift (R := rc + 1)
      (hv.continuous.comp hξ.continuous).continuousOn ⟨hrc, lt_add_one _⟩ ⟨hrc, lt_add_one _⟩
  have htrace (i : ι) :
      matchedTorusPair (m i) θ (Y i y) (B i rc) = matchedTorusPair (m i) θ (Y i y) (X i c.xc) ∧
      matchedTorusPair (m i) θ (Y i y) (U i rc) =
        -(2 * c.P c.xc / ε) * matchedTorusPair (m i) θ (Y i y) (J i c.xc) := by
    obtain ⟨hF, hD⟩ := (f i).ballClockAmplitude_interface hrc hξc hR.ne' hmap hq.continuous
      hclock hqc hHa (radialConjugationShift_base α rc (v ∘ ξ)) hA
    obtain ⟨hM, hN, -⟩ := (f i).multiplier_interface_amplitudes hε hK hP hPc
    rw [hamp.ball i hrcmem, hamp.ball_slope i hrcmem, hamp.shell i hxc, hamp.shell_slope i hxc, hD,
      hF, hN]
    exact ⟨congrArg _ hM, matchedTorusPair_real_mul _ _ _ _ _⟩
  refine ⟨Finset.sum_congr rfl fun i _ => (htrace i).1, ?_⟩
  unfold modalTorusField
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => (htrace i).2

/-- Section 5.2: the multiplier fields of a finite family of matched Dirichlet shoots along the
actual clock are smooth up to both ends of both intervals, and their values and radial derivatives
match at the interface. -/
theorem exists_smoothMatched_modalFields {ε ℓ α a₀ Cρ rc : ℝ} {v ξ q : ℝ → ℝ} (hε : 0 < ε)
    (hα : 0 < α) (hv : IsActualRadialSlope α v) (H : IsActualRadialClock ε ℓ α a₀ Cρ v ξ q rc)
    (hcoeff : ∀ x ∈ Icc (-3 * radialCut ε / ε) (radialOuterCoefficients ε ℓ α v).xc,
      ContDiffAt ℝ 1 (radialOuterCoefficients ε ℓ α v).P x ∧
      ContDiffAt ℝ 1 (radialOuterCoefficients ε ℓ α v).b x ∧
      ContDiffAt ℝ 1 (radialOuterCoefficients ε ℓ α v).q x)
    (hP₀ : ∀ x ∈ Icc (-3 * radialCut ε / ε) (radialOuterCoefficients ε ℓ α v).xc,
      (radialOuterCoefficients ε ℓ α v).P x ≠ 0)
    (hab : -3 * radialCut ε / ε < (radialOuterCoefficients ε ℓ α v).xc)
    (hPc : (radialOuterCoefficients ε ℓ α v).P (radialOuterCoefficients ε ℓ α v).xc =
      radialCut ε * radialA α (v (radialXi α (ε ^ 2 * ℓ) (radialCut ε)))) {S : ℝ}
    (s : Finset ι) {m : ι → ℤ × ℤ} {Ω : ℝ × ℝ} {l : ι → ℕ} {Y : ι → Space → ℝ} {h g : ι → ℝ → ℂ}
    (f : ∀ i, PhysicalJoinedDirichletMode ε α (-3 * radialCut ε / ε)
      (radialXi α (ε ^ 2 * ℓ) (radialCut ε)) (radialCut ε) S v (radialOuterCoefficients ε ℓ α v)
      (m i) Ω (l i) (Y i) (h i) (g i)) (hY : ∀ i, IsSolidHarmonic (l i) (Y i))
    (hh : ∀ i, ContDiffOn ℝ ∞ (h i) (Icc (-radialXi α (ε ^ 2 * ℓ) (radialCut ε))
      (radialXi α (ε ^ 2 * ℓ) (radialCut ε))))
    (hg : ∀ i, ContinuousOn (g i)
      (Icc (-3 * radialCut ε / ε) (radialOuterCoefficients ε ℓ α v).xc)) :
    ∃ B U X J : ι → ℝ → ℂ, IsMatchedModalAmplitude f ξ q rc B U X J ∧
      IsSmoothBallField rc (ballPhysicalTorusVelocity Ω ε) (modalTorusField s m Y B)
        (modalTorusField s m Y U) (modalTorusField s m Y (modalBallTime m Ω ε B)) ∧
      IsSmoothShellField (radialOuterCoefficients ε ℓ α v) (-3 * radialCut ε / ε) S
        (ε • ballPhysicalTorusVelocity Ω ε) (modalTorusField s m Y X) (modalTorusField s m Y J)
        (modalTorusField s m Y (modalShellTime m Ω ε X)) ∧
      ∀ θ y, modalTorusField s m Y B rc θ y =
          modalTorusField s m Y X (radialOuterCoefficients ε ℓ α v).xc θ y ∧
        modalTorusField s m Y U rc θ y = -(2 * (radialOuterCoefficients ε ℓ α v).P
          (radialOuterCoefficients ε ℓ α v).xc / ε) *
            modalTorusField s m Y J (radialOuterCoefficients ε ℓ α v).xc θ y := by
  have hR : 0 < radialXi α (ε ^ 2 * ℓ) (radialCut ε) := by
    rw [← H.seam]
    linarith only [H.two_le_seam]
  have hden (y : ℝ) : 1 - v y ^ 2 ≠ 0 := (H.coefficient y).1.ne'
  have hA (y : ℝ) : radialA α (v y) ≠ 0 := (H.coefficient y).2.1.ne'
  have hξpos (r : ℝ) (hr : 0 < r) : 0 < ξ r := by
    rw [← H.zero]
    exact H.strictMono hr
  have hmap : MapsTo ξ (Icc 0 rc) (Icc (-radialXi α (ε ^ 2 * ℓ) (radialCut ε))
      (radialXi α (ε ^ 2 * ℓ) (radialCut ε))) := fun r hr =>
    ⟨(neg_nonpos.mpr hR.le).trans (H.zero ▸ H.strictMono.monotone hr.1),
      (H.strictMono.monotone hr.2).trans_eq H.seam⟩
  choose B U hB hU hB₀ hball using fun i =>
    (f i).exists_ballMultiplierSolution (T := rc + 1) hε.ne' (hY i) (hh i) hα hR
      ⟨H.time_pos, lt_add_one _⟩ hv.smooth hv.odd H.smooth H.zero H.seam
      (fun r hr => hξpos r hr.1) (H.strictMono.strictMonoOn _) hmap (fun y _ => hden y)
      (fun y _ => hA y) (fun r _ => hden (ξ r)) (fun r _ => H.hasDerivAt r)
      (fun r hr => hv.ode _ (hξpos r hr.1)) H.remainder_smooth (fun u hu => H.remainder_eq u hu.1)
  choose X J hX hJ hX₀ hshell using fun i =>
    PhysicalJoinedDirichletMode.exists_shellMultiplierSolution
      (c := radialOuterCoefficients ε ℓ α v) (f i) hε.ne' hab (hY i)
      (fun x hx => ⟨(hcoeff x hx).1.differentiableAt_one, hP₀ x hx⟩)
      (fun x hx => (hcoeff x hx).2.1.differentiableAt_one)
      (fun x hx => (hcoeff x hx).2.2.differentiableAt_one)
  have hsmoothB (i : ι) : ContDiffOn ℝ ∞ ((f i).ballClockAmplitude rc ξ q
      (radialConjugationShift α rc (v ∘ ξ))) (Icc 0 rc) :=
    (f i).contDiffOn_ballClockAmplitude hR hv.smooth (fun y _ => hden y) (fun y _ => hA y) (hh i)
      H.smooth H.remainder_smooth (contDiff_radialConjugationShift (hv.smooth.comp H.smooth)) hmap
  have hsmoothU (i : ι) :=
    ((contDiffOn_infty_iff_derivWithin (uniqueDiffOn_Icc H.time_pos)).mp (hsmoothB i)).2
  have hPcont := (joined_continuousOn_coefficients hab fun x hx => (hcoeff x hx).1).1
  have hXc (i : ι) : ContinuousOn (X i)
      (Icc (-3 * radialCut ε / ε) (radialOuterCoefficients ε ℓ α v).xc) :=
    ContinuousOn.congr (fun x hx =>
      ((f i).matched.shell.hasDerivWithinAt_position x hx).continuousWithinAt) (hX i)
  have hJc (i : ι) : ContinuousOn (J i)
      (Icc (-3 * radialCut ε / ε) (radialOuterCoefficients ε ℓ α v).xc) := by
    have hflux : ContinuousOn (f i).shellFlux
        (Icc (-3 * radialCut ε / ε) (radialOuterCoefficients ε ℓ α v).xc) := fun x hx =>
      ((f i).matched.shell.hasDerivWithinAt_flux x hx).continuousWithinAt
    exact (hflux.div (Complex.continuous_ofReal.comp_continuousOn hPcont)
      fun x hx => Complex.ofReal_ne_zero.mpr (hP₀ x hx)).congr (hJ i)
  have hamp : IsMatchedModalAmplitude f ξ q rc B U X J := ⟨hB, hU, hX, hJ⟩
  refine ⟨B, U, X, J, hamp, ?_, ?_, ?_⟩
  · exact isSmoothBallField_modal s H.time_pos hε.ne' hY (fun i => (hsmoothB i).congr (hB i))
      (fun i => (hsmoothU i).congr (hU i)) hB₀ fun i r hr θ y => (hball i r hr θ y 0).1
  · refine isSmoothShellField_modal (c := radialOuterCoefficients ε ℓ α v) s hab hε.ne' hY hP₀
      hcoeff hXc hJc hg hX₀ fun i x hx θ y => ?_
    have hs := hshell i x hx θ y 0
    simp only [joined_phase_zero] at hs
    exact hs
  · have hK : radialCut ε ≠ 0 := (radialCut_pos hε).ne'
    exact modalTorusField_interface f hamp s hε.ne' hK H.time_pos hR hab H.seam hmap hv.smooth
      H.smooth H.remainder_smooth (H.hasDerivAt rc) (H.remainder_eq rc H.time_pos) (hA _)
      (hP₀ _ ⟨hab.le, le_rfl⟩) hPc

/-- Section 5.2, (5.20), Proposition 5.4: the physical Green inequality for finite sums of the
matched Dirichlet shoots of the actual base operator. For all small `ε`, the outer multiplier
pairing minus the physical ball pairing is at most minus the ball bulk and minus the outer energy.
-/
theorem eventually_matchedModes_pairing_le {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ α : ℝ, 0 < α → α ≤ ε ^ 5 / 100 →
      |1 / α - ε ^ 2 * ℓ * Real.exp (1 / ε)| ≤ 1 / 2 →
      ∀ v : ℝ → ℝ, IsActualRadialSlope α v →
      ∀ {a₀ Cρ rc : ℝ} {ξ q : ℝ → ℝ}, 0 < a₀ → IsActualRadialClock ε ℓ α a₀ Cρ v ξ q rc →
      ∀ {ψ : ℝ → ℝ}, IsBallAngularCutoff ψ → ∀ N : ℕ, 4 ≤ N → ∀ ystar : UnitSphere,
      let c := radialOuterCoefficients ε ℓ α v
      let R := radialXi α (ε ^ 2 * ℓ) (radialCut ε)
      let S := radialOuterRadius ε ℓ α
      let a := -3 * radialCut ε / ε
      ∀ (s : Finset ι) {m : ι → ℤ × ℤ} {Ω : ℝ × ℝ} {l : ι → ℕ} {Y : ι → Space → ℝ}
        {h g : ι → ℝ → ℂ}
        (f : ∀ i, PhysicalJoinedDirichletMode ε α a R (radialCut ε) S v c (m i) Ω (l i) (Y i)
          (h i) (g i)), (∀ i, IsSolidHarmonic (l i) (Y i)) →
        (∀ i, ContDiffOn ℝ ∞ (h i) (Icc (-R) R)) → (∀ i, ContinuousOn (g i) (Icc a c.xc)) →
        ∃ B U X J : ι → ℝ → ℂ, IsMatchedModalAmplitude f ξ q rc B U X J ∧
          let F := fun z : Z => outerOrbitFields S (ε • ballPhysicalTorusVelocity Ω ε)
            (modalTorusField s m Y X) (modalTorusField s m Y J)
            (modalTorusField s m Y (modalShellTime m Ω ε X)) z.1 z.2
          let G := fun z : Z => ballOrbitFields (ballPhysicalTorusVelocity Ω ε)
            (modalTorusField s m Y B) (modalTorusField s m Y U)
            (modalTorusField s m Y (modalBallTime m Ω ε B)) z.1 z.2
          let b := actualBallCoefficients α v ξ
          let p := fun z : Z => actualBallWeights ε ℓ α v ξ rc N ψ ystar z.2
          let ρ := radialOuterRho ε ℓ α N ystar
          let μ := joinedAngularArea S • outerTransverseMeasure
          (∫ z, (∫ x in a..c.xc, ρ z.2 * c.multiplier (F z) x 0 * c.operator (F z) x 0) ∂μ) -
              (∫ r in 0..rc, ∫ z, b.multiplierPairing (G z) (p z) r 0 ∂μ) ≤
            -(∫ r in 0..rc, ∫ z, b.multiplierBulk (G z) (p z) r 0 ∂μ) -
              c.eps * (∫ z, (∫ x in a..c.xc, ρ z.2 *
                (7 / 30 * (F z).U x 0 ^ 2 + (c.lam / c.K / 5) * (F z).V x 0 ^ 2 +
                  (c.lam / 8) * ‖(F z).G x 0‖ ^ 2)) ∂μ) := by
  filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num),
    eventually_smoothMatched_pairing_le hℓ, eventually_radialOuterCoefficients hℓ]
    with ε hε hε₂ hpair houter
  intro α hα hαsmall hround v hv a₀ Cρ rc ξ q ha₀ H ψ hψ N hN ystar c R S a s m Ω l Y h g f hY hh hg
  have hε : 0 < ε := hε
  have hαhalf : α < 1 / 2 := by
    have h5 : ε ^ 5 ≤ 1 := pow_le_one₀ hε.le (hε₂.2.le.trans (by norm_num))
    linarith only [hαsmall, h5]
  have hL₀ : 0 < ε ^ 2 * ℓ := mul_pos (pow_pos hε _) hℓ
  obtain ⟨-, -, -, hK, -, -, -, -, -, -, -, -, hcoeff, hphys⟩ :=
    houter α hα hαhalf hround (abs_log_rounded_radial_scale_sub_inv_le hα hαhalf hL₀ hround)
      v hv.smooth hv.equation hv.compare
  replace hK : 1 ≤ radialCut ε := hK
  have hab : a < c.xc := by
    change -3 * radialCut ε / ε < (radialCut ε - 1) / ε
    exact div_lt_div_of_pos_right (by linarith only [hK]) hε
  have hxc : c.xc ∈ Icc ((1 / 2 - 1) / ε) c.xc := by
    refine ⟨div_le_div_of_nonneg_right ?_ hε.le, le_rfl⟩
    linarith only [hK]
  have hκ : 1 + ε * c.xc = radialCut ε := by
    change 1 + ε * ((radialCut ε - 1) / ε) = radialCut ε
    field_simp
    ring
  have hPc := (hphys _ hxc).1
  rw [hκ] at hPc
  have hsmooth1 : (1 : WithTop ℕ∞) ≤ ∞ := by simp
  obtain ⟨B, U, X, J, hamp, hball, hshell, hmatch⟩ := exists_smoothMatched_modalFields hε hα hv H
    (fun x hx => ⟨(hcoeff x hx).1.of_le hsmooth1, (hcoeff x hx).2.1.of_le hsmooth1,
      (hcoeff x hx).2.2.1.of_le hsmooth1⟩)
    (fun x hx => (lt_of_lt_of_le (by positivity) (hcoeff x hx).2.2.2.1).ne') hab hPc s f hY hh hg
  refine ⟨B, U, X, J, hamp, ?_⟩
  have hΩ : ε⁻¹ • ε • ballPhysicalTorusVelocity Ω ε = ballPhysicalTorusVelocity Ω ε :=
    inv_smul_smul₀ hε.ne' _
  have h := hpair α hα hαsmall hround v hv ha₀ H hψ N hN ystar (ε • ballPhysicalTorusVelocity Ω ε)
    (Fb := modalTorusField s m Y B) (Ub := modalTorusField s m Y U)
    (Vb := modalTorusField s m Y (modalBallTime m Ω ε B)) hshell (by rw [hΩ]; exact hball)
    (fun θ y => (hmatch θ y).1) (fun θ y => (hmatch θ y).2)
  rw [hΩ] at h
  exact h

end NLW
