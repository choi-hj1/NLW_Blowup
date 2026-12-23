module

public import NLW.Radial.BasicBCloseConnectGreen
public import NLW.Radial.BasicBCloseFieldJets

import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import all NLW.Radial.JoinedPhysicalInverse
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Smooth shell profiles of finite sums of matched shoots

Section 5.4, (5.40). The basic estimate for smooth fields is stated for curves `g, q` of class `C²`
with values in the continuous functions of the torus and the sphere, with compact support in the
radial variable, where `q` is the phase derivative of `g`. The radial operator `∂ₓ (P_b ∂ₓ g)` needs
`g` of class `C³`. The shell part of a finite sum of matched Dirichlet shoots is given only on the
closed shell. Here it is extended to such curves, with the same values, radial derivatives and phase
derivatives on the closed shell.
-/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff Manifold Topology

namespace NLW

local notation "Z" => OuterTorus × UnitSphere

/-- A function of class `C²` on a compact interval has a `C²` extension to the
line with the same one-sided derivative at every point of the interval. -/
theorem exists_contDiff_two_extension {a b : ℝ} (hab : a < b) {X : ℝ → ℂ}
    (hX : ContDiffOn ℝ 2 X (Icc a b)) :
    ∃ W : ℝ → ℂ, ContDiff ℝ 2 W ∧
      ∀ x ∈ Icc a b, W x = X x ∧ deriv W x = derivWithin X (Icc a b) x := by
  have hu := uniqueDiffOn_Icc hab
  let J := derivWithin X (Icc a b)
  let K := derivWithin J (Icc a b)
  have hJ : ContDiffOn ℝ 1 J (Icc a b) := hX.derivWithin hu (by norm_num)
  have hK : ContinuousOn K (Icc a b) := hJ.continuousOn_derivWithin hu le_rfl
  let K' := fun x => K (projIcc a b hab.le x : ℝ)
  have hK' : Continuous K' := hK.comp_continuous
    (continuous_subtypeVal.comp continuous_projIcc) fun x => (projIcc a b hab.le x).2
  have hKeq (x : ℝ) (hx : x ∈ Icc a b) : K' x = K x := by
    change K (projIcc a b hab.le x : ℝ) = K x
    rw [projIcc_of_mem hab.le hx]
  let V := fun x => J a + ∫ t in a..x, K' t
  have hV (x : ℝ) : HasDerivAt V (K' x) x :=
    (hK'.integral_hasStrictDerivAt a x).hasDerivAt.const_add (J a)
  have hVc : Continuous V := continuous_iff_continuousAt.mpr fun x => (hV x).continuousAt
  let W := fun x => X a + ∫ t in a..x, V t
  have hW (x : ℝ) : HasDerivAt W (V x) x :=
    (hVc.integral_hasStrictDerivAt a x).hasDerivAt.const_add (X a)
  have hVJ : ∀ x ∈ Icc a b, V x = J x := by
    refine eq_of_has_deriv_right_eq (f' := K) (fun x hx => ?_) (fun x hx => ?_) hVc.continuousOn
      hJ.continuousOn ?_
    · rw [← hKeq x ⟨hx.1, hx.2.le⟩]
      exact (hV x).hasDerivWithinAt
    · exact ((hJ.differentiableOn (by norm_num) x ⟨hx.1, hx.2.le⟩).hasDerivWithinAt).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem hx)
    · change J a + (∫ t in a..a, K' t) = J a
      rw [intervalIntegral.integral_same, add_zero]
  have hWX : ∀ x ∈ Icc a b, W x = X x := by
    refine eq_of_has_deriv_right_eq (f' := J) (fun x hx => ?_) (fun x hx => ?_)
      (continuous_iff_continuousAt.mpr fun x => (hW x).continuousAt).continuousOn
      hX.continuousOn ?_
    · rw [← hVJ x ⟨hx.1, hx.2.le⟩]
      exact (hW x).hasDerivWithinAt
    · exact ((hX.differentiableOn (by norm_num) x ⟨hx.1, hx.2.le⟩).hasDerivWithinAt).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem hx)
    · change X a + (∫ t in a..a, V t) = X a
      rw [intervalIntegral.integral_same, add_zero]
  have hdV : deriv V = K' := funext fun x => (hV x).deriv
  have hdW : deriv W = V := funext fun x => (hW x).deriv
  have hV₁ : ContDiff ℝ 1 V :=
    contDiff_one_iff_deriv.mpr ⟨fun x => (hV x).differentiableAt, by rw [hdV]; exact hK'⟩
  have hW₂ : ContDiff ℝ (1 + 1) W :=
    contDiff_succ_iff_deriv.mpr ⟨fun x => (hW x).differentiableAt, by simp, by rw [hdW]; exact hV₁⟩
  refine ⟨W, by simpa only [one_add_one_eq_two] using hW₂, fun x hx => ⟨hWX x hx, ?_⟩⟩
  rw [hdW]
  exact hVJ x hx

/-- A function of class `C³` on a compact interval has a `C³` extension to the
line with the same one-sided derivative at every point of the interval. -/
theorem exists_contDiff_three_extension {a b : ℝ} (hab : a < b) {X : ℝ → ℂ}
    (hX : ContDiffOn ℝ 3 X (Icc a b)) :
    ∃ W : ℝ → ℂ, ContDiff ℝ 3 W ∧
      ∀ x ∈ Icc a b, W x = X x ∧ deriv W x = derivWithin X (Icc a b) x := by
  have hu := uniqueDiffOn_Icc hab
  obtain ⟨V, hV, hVJ⟩ := exists_contDiff_two_extension hab
    (hX.derivWithin hu (show (2 : WithTop ℕ∞) + 1 ≤ 3 by norm_num))
  let W := fun x => X a + ∫ t in a..x, V t
  have hW (x : ℝ) : HasDerivAt W (V x) x :=
    (hV.continuous.integral_hasStrictDerivAt a x).hasDerivAt.const_add (X a)
  have hWX : ∀ x ∈ Icc a b, W x = X x := by
    refine eq_of_has_deriv_right_eq (f' := derivWithin X (Icc a b)) (fun x hx => ?_)
      (fun x hx => ?_) (continuous_iff_continuousAt.mpr fun x => (hW x).continuousAt).continuousOn
      hX.continuousOn ?_
    · rw [← (hVJ x ⟨hx.1, hx.2.le⟩).1]
      exact (hW x).hasDerivWithinAt
    · exact ((hX.differentiableOn (by norm_num) x ⟨hx.1, hx.2.le⟩).hasDerivWithinAt).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem hx)
    · change X a + (∫ t in a..a, V t) = X a
      rw [intervalIntegral.integral_same, add_zero]
  have hdW : deriv W = V := funext fun x => (hW x).deriv
  have hW₃ : ContDiff ℝ (2 + 1) W :=
    contDiff_succ_iff_deriv.mpr ⟨fun x => (hW x).differentiableAt, by simp, by rw [hdW]; exact hV⟩
  refine ⟨W, hW₃.of_le (by norm_num), fun x hx => ⟨hWX x hx, ?_⟩⟩
  rw [hdW]
  exact (hVJ x hx).1

/-- Section 5.4: the real torus mode with a fixed spherical profile, as a bounded linear function of
its complex amplitude. -/
private noncomputable def modalAtom (m : ℤ × ℤ) (Y : Space → ℝ) (hY : Continuous Y) :
    ℂ →L[ℝ] C(Z, ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => ⟨fun z => matchedTorusPair m z.1 (Y z.2) w, by
        unfold matchedTorusPair
        exact (hY.comp (continuous_subtypeVal.comp continuous_snd)).mul
          (continuous_const.mul (Complex.continuous_re.comp
            (((ballTimeCharacter m).continuous.comp continuous_fst).mul continuous_const)))⟩
      map_add' := fun w₁ w₂ => by
        ext z
        change matchedTorusPair m z.1 (Y z.2) (w₁ + w₂) =
          matchedTorusPair m z.1 (Y z.2) w₁ + matchedTorusPair m z.1 (Y z.2) w₂
        simp only [matchedTorusPair, mul_add, Complex.add_re]
      map_smul' := fun r w => by
        ext z
        change matchedTorusPair m z.1 (Y z.2) (r • w) = r * matchedTorusPair m z.1 (Y z.2) w
        rw [Complex.real_smul, matchedTorusPair_real_mul] }

private theorem modalAtom_apply (m : ℤ × ℤ) {Y : Space → ℝ} (hY : Continuous Y) (w : ℂ) (z : Z) :
    modalAtom m Y hY w z = matchedTorusPair m z.1 (Y z.2) w := rfl

/-- Section 5.4: the radian frequency of a torus character along a phase velocity. -/
@[expose] noncomputable def torusModeFrequency (m : ℤ × ℤ) (Ω : ℝ × ℝ) : ℝ :=
  2 * Real.pi * ((m.1 : ℝ) * Ω.1 + (m.2 : ℝ) * Ω.2)

/-- Section 5.4: along the shell velocity the radian frequency is `ε ν`. -/
theorem torusModeFrequency_shell (m : ℤ × ℤ) (Ω : ℝ × ℝ) {ε : ℝ} (hε : ε ≠ 0) :
    torusModeFrequency m (ε • ballPhysicalTorusVelocity Ω ε) = ε * matchedBallFrequency m Ω ε := by
  have hπ := Real.pi_ne_zero
  simp only [torusModeFrequency, ballPhysicalTorusVelocity, matchedBallFrequency, Prod.smul_mk,
    smul_eq_mul]
  field_simp

private theorem modalAtom_comp_shift (m : ℤ × ℤ) {Y : Space → ℝ} (hY : Continuous Y) (w : ℂ)
    (Ω : ℝ × ℝ) (t : ℝ) :
    (modalAtom m Y hY w).comp (joinedPhaseShiftMap Ω t) =
      modalAtom m Y hY (Complex.exp (Complex.I * (torusModeFrequency m Ω : ℂ) * (t : ℂ)) * w) := by
  ext z
  change matchedTorusPair m (z.1 + outerPhaseShift Ω t) (Y z.2) w = matchedTorusPair m z.1 (Y z.2) _
  simp only [matchedTorusPair, ballTimeCharacter_phase_add, ballTimeCharacter_outerPhaseShift,
    torusModeFrequency, mul_assoc]

private theorem hasDerivAt_modalAtom_shift (m : ℤ × ℤ) {Y : Space → ℝ} (hY : Continuous Y) (w : ℂ)
    (Ω : ℝ × ℝ) (t : ℝ) :
    HasDerivAt (fun s => (modalAtom m Y hY w).comp (joinedPhaseShiftMap Ω s))
      ((modalAtom m Y hY (Complex.I * (torusModeFrequency m Ω : ℂ) * w)).comp
        (joinedPhaseShiftMap Ω t)) t := by
  simp only [modalAtom_comp_shift]
  have hid : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
  have he := ((hid.const_mul (Complex.I * (torusModeFrequency m Ω : ℂ))).cexp).mul_const w
  refine ((modalAtom m Y hY).hasFDerivAt.comp_hasDerivAt t he).congr_deriv ?_
  congr 1
  ring

variable {ι : Type*}

/-- Section 5.4, (5.40): the shell field of a finite sum of torus modes with amplitudes of class
`C³` on the closed shell extends to a compactly supported `C³` curve of continuous functions,
together with its phase derivative. -/
theorem exists_modal_shellProfile (s : Finset ι) {m : ι → ℤ × ℤ} {Y : ι → Space → ℝ}
    (hY : ∀ i, Continuous (Y i)) {a b : ℝ} (hab : a < b) (Ω : ℝ × ℝ) {X : ι → ℝ → ℂ}
    (hX : ∀ i, ContDiffOn ℝ 3 (X i) (Icc a b)) :
    ∃ g q : ℝ → C(Z, ℝ), ContDiff ℝ 3 g ∧ ContDiff ℝ 2 q ∧ HasCompactSupport g ∧
      HasCompactSupport q ∧
      (∀ r t, HasDerivAt (fun x => (g r).comp (joinedPhaseShiftMap Ω x))
        ((q r).comp (joinedPhaseShiftMap Ω t)) t) ∧
      ∀ r ∈ Icc a b, ∀ z : Z, g r z = modalTorusField s m Y X r z.1 z.2 ∧
        deriv g r z = modalTorusField s m Y (fun i => derivWithin (X i) (Icc a b)) r z.1 z.2 ∧
        q r z = modalTorusField s m Y
          (fun i x => Complex.I * (torusModeFrequency (m i) Ω : ℂ) * X i x) r z.1 z.2 := by
  obtain ⟨χ, h₀, h₁, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ, ℝ)
    (n := (⊤ : ℕ∞)) (isOpen_Ioo (a := a - 1) (b := b + 1)).isClosed_compl
    (isClosed_Icc (a := a) (b := b)) (disjoint_compl_left_iff_subset.mpr fun x hx =>
      ⟨by linarith only [hx.1], by linarith only [hx.2]⟩)
  have hχ : ContDiff ℝ 3 χ := χ.contMDiff.contDiff.of_le (by simp)
  have hχc : HasCompactSupport χ :=
    HasCompactSupport.intro (isCompact_Icc (a := a - 1) (b := b + 1)) fun x hx =>
      h₀.self_of_nhdsSet x fun h => hx ⟨h.1.le, h.2.le⟩
  have hχ₁ (x : ℝ) (hx : x ∈ Icc a b) : ∀ᶠ y in 𝓝 x, χ y = 1 := mem_nhdsSet_iff_forall.mp h₁ x hx
  choose W hW hWX using fun i => exists_contDiff_three_extension hab (hX i)
  let atom := fun i => modalAtom (m i) (Y i) (hY i)
  let g := fun r => χ r • ∑ i ∈ s, atom i (W i r)
  let q := fun r => χ r • ∑ i ∈ s, atom i (Complex.I * (torusModeFrequency (m i) Ω : ℂ) * W i r)
  have hsum (u : ι → ℝ → ℂ) (hu : ∀ i, ContDiff ℝ 3 (u i)) :
      ContDiff ℝ 3 fun r => ∑ i ∈ s, atom i (u i r) :=
    ContDiff.sum fun i _ => (atom i).contDiff.comp (hu i)
  have hsupp (u : ℝ → C(Z, ℝ)) : HasCompactSupport fun r => χ r • u r := by
    refine HasCompactSupport.intro hχc.isCompact fun r hr => ?_
    rw [image_eq_zero_of_notMem_tsupport hr, zero_smul]
  have happly (u : ι → ℝ → ℂ) (r : ℝ) (z : Z) :
      (∑ i ∈ s, atom i (u i r)) z = modalTorusField s m Y u r z.1 z.2 := by
    rw [sum_apply]
    rfl
  refine ⟨g, q, hχ.smul (hsum W hW),
    (hχ.smul (hsum _ fun i => contDiff_const.mul (hW i))).of_le (by norm_num),
    hsupp _, hsupp _, fun r t => ?_, fun r hr z => ⟨?_, ?_, ?_⟩⟩
  · have hd := (HasDerivAt.fun_sum (u := s) fun i _ =>
      hasDerivAt_modalAtom_shift (m i) (hY i) (W i r) Ω t).const_smul (χ r)
    have he (u : ι → ℂ) (x : ℝ) : (χ r • ∑ i ∈ s, atom i (u i)).comp (joinedPhaseShiftMap Ω x) =
        χ r • ∑ i ∈ s, (atom i (u i)).comp (joinedPhaseShiftMap Ω x) := by
      ext z
      simp only [ContinuousMap.comp_apply, smul_apply, sum_apply]
    have h₁ : (fun x => (g r).comp (joinedPhaseShiftMap Ω x)) = fun x =>
        χ r • ∑ i ∈ s, (atom i (W i r)).comp (joinedPhaseShiftMap Ω x) :=
      funext fun x => he (fun i => W i r) x
    rw [h₁, show (q r).comp (joinedPhaseShiftMap Ω t) = _ from
      he (fun i => Complex.I * (torusModeFrequency (m i) Ω : ℂ) * W i r) t]
    exact hd
  · change (χ r • ∑ i ∈ s, atom i (W i r)) z = _
    rw [(hχ₁ r hr).self_of_nhds, one_smul, happly]
    exact Finset.sum_congr rfl fun i _ => by rw [(hWX i r hr).1]
  · have hnear : g =ᶠ[𝓝 r] fun x => ∑ i ∈ s, atom i (W i x) := (hχ₁ r hr).mono fun x hx => by
      change χ x • _ = _
      rw [hx, one_smul]
    have hd : HasDerivAt (fun x => ∑ i ∈ s, atom i (W i x)) (∑ i ∈ s, atom i (deriv (W i) r)) r :=
      HasDerivAt.fun_sum fun i _ => (atom i).hasFDerivAt.comp_hasDerivAt r
        ((hW i).differentiable (by norm_num) r).hasDerivAt
    rw [hnear.deriv_eq, hd.deriv, happly (fun i => deriv (W i))]
    exact Finset.sum_congr rfl fun i _ =>
      congrArg (matchedTorusPair (m i) z.1 (Y i z.2)) (hWX i r hr).2
  · change (χ r • ∑ i ∈ s, atom i (Complex.I * (torusModeFrequency (m i) Ω : ℂ) * W i r)) z = _
    rw [(hχ₁ r hr).self_of_nhds, one_smul,
      happly (fun i x => Complex.I * (torusModeFrequency (m i) Ω : ℂ) * W i x)]
    exact Finset.sum_congr rfl fun i _ =>
      congrArg (fun w => matchedTorusPair (m i) z.1 (Y i z.2)
        (Complex.I * (torusModeFrequency (m i) Ω : ℂ) * w)) (hWX i r hr).1

/-- Section 5.4, (5.40): the shell field of a finite sum of matched Dirichlet shoots is the
restriction of a compactly supported `C³` profile that vanishes at the left end. Its radial and
phase derivatives on the closed shell are the multiplier fields of the shoots. -/
theorem IsMatchedModalAmplitude.exists_shellProfile {ε α a R K S : ℝ} {v : ℝ → ℝ}
    {c : OuterCoefficients} {m : ι → ℤ × ℤ} {Ω : ℝ × ℝ} {l : ι → ℕ} {Y : ι → Space → ℝ}
    {h g₀ : ι → ℝ → ℂ}
    {f : ∀ i, PhysicalJoinedDirichletMode ε α a R K S v c (m i) Ω (l i) (Y i) (h i) (g₀ i)}
    {ξ q₀ : ℝ → ℝ} {rc : ℝ} {B U X J : ι → ℝ → ℂ}
    (hamp : IsMatchedModalAmplitude f ξ q₀ rc B U X J) (s : Finset ι) (hε : ε ≠ 0)
    (hab : a < c.xc) (hY : ∀ i, Continuous (Y i)) :
    ∃ g q : ℝ → C(Z, ℝ), ContDiff ℝ 3 g ∧ ContDiff ℝ 2 q ∧ HasCompactSupport g ∧
      HasCompactSupport q ∧ g a = 0 ∧
      (∀ r t, HasDerivAt
        (fun x => (g r).comp (joinedPhaseShiftMap (ε • ballPhysicalTorusVelocity Ω ε) x))
        ((q r).comp (joinedPhaseShiftMap (ε • ballPhysicalTorusVelocity Ω ε) t)) t) ∧
      ∀ r ∈ Icc a c.xc, ∀ z : Z, g r z = modalTorusField s m Y X r z.1 z.2 ∧
        deriv g r z = modalTorusField s m Y J r z.1 z.2 ∧
        q r z = modalTorusField s m Y (modalShellTime m Ω ε X) r z.1 z.2 := by
  have hX (i : ι) : ContDiffOn ℝ 3 (X i) (Icc a c.xc) :=
    ((f i).smoothShell.of_le (by simp)).congr (hamp.shell i)
  obtain ⟨g, q, hg, hq, hgc, hqc, hphase, hlink⟩ := exists_modal_shellProfile s (m := m) hY hab
    (ε • ballPhysicalTorusVelocity Ω ε) hX
  refine ⟨g, q, hg, hq, hgc, hqc, ?_, hphase, fun r hr z => ⟨(hlink r hr z).1, ?_, ?_⟩⟩
  · ext z
    have ha : a ∈ Icc a c.xc := ⟨le_rfl, hab.le⟩
    rw [(hlink a ha z).1]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [hamp.shell i ha, (f i).dirichlet]
    simp only [matchedTorusPair, mul_zero, Complex.zero_re]
  · rw [(hlink r hr z).2.1]
    refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
    change derivWithin (X i) (Icc a c.xc) r = J i r
    rw [derivWithin_congr (hamp.shell i) (hamp.shell i hr), hamp.shell_slope i hr]
    exact ((f i).matched.shell.hasDerivWithinAt_position r hr).derivWithin
      (uniqueDiffOn_Icc hab r hr)
  · rw [(hlink r hr z).2.2]
    refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
    change Complex.I * (torusModeFrequency (m i) (ε • ballPhysicalTorusVelocity Ω ε) : ℂ) * X i r =
      modalShellTime m Ω ε X i r
    rw [torusModeFrequency_shell (m i) Ω hε]
    rfl

end NLW
