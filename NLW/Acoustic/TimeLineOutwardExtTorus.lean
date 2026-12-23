module

public import NLW.Acoustic.TimeLineOutwardExtOrbit
public import NLW.Acoustic.TimeLineOutwardInteriorCoefficient
public import NLW.Acoustic.TimeLineCloseProfileBounds

import all NLW.Acoustic.TimeLineClosePerturbed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

/-! # The reference linearization as a continuous family on the torus

Theorem 3(ii). The interior operator of the auxiliary Dirichlet problem has coefficients on the
torus of the two time angles times a spatial ball. This module constructs them from the actual base
family.

For small positive damping the base phase is periodic in both slow angles, so
its unshifted linearization is a function on the torus. For the undamped phase
only its values along the time line are controlled by the `C⁴⁸` limit of the
family. The coefficients of the damped phases converge uniformly along the
time line, which is dense in the torus, and their limit is a continuous torus
family equal to the undamped linearization along the time line. A spatial
cutoff keeps the construction inside the ball where the phases are
nondegenerate.
-/

public section

noncomputable section

open Filter Function Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "Q" => TubeJetIndex (Fin 4)
local notation "UnitJet" => Space × (Fin 4 → ℝ) × (Fin 4 → Fin 4 → ℝ)
local notation "Circle₂" => AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)
local notation "Ω[" R "]" => SProd.sprod (Set.univ : Set ℝ) (Metric.ball (0 : Space) R)

section Descent

private theorem exists_int_mul_eq_sub {p s t : ℝ}
    (h : (s : AddCircle p) = (t : AddCircle p)) : ∃ n : ℤ, s = t + n * p := by
  have hz : ((s - t : ℝ) : AddCircle p) = 0 := by rw [AddCircle.coe_sub, h, sub_self]
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff p).mp hz
  exact ⟨n, by rw [zsmul_eq_mul] at hn; linarith⟩

/-- A continuous function of the two slow angles and the spatial point, with
positive periods `L₁, L₂` in the angles, is a continuous function on the
torus of the two normalized angles. -/
theorem exists_continuous_torus_of_periodic_slow {h : Slow → ℝ} (hh : Continuous h)
    {L₁ L₂ : ℝ} (h₁ : Periodic h (((L₁, 0) : Angles), (0 : Space)))
    (h₂ : Periodic h (((0, L₂) : Angles), (0 : Space))) :
    ∃ g : Circle₂ × Space → ℝ, Continuous g ∧ ∀ (s t : ℝ) (y : Space),
      g (((s : AddCircle (2 * Real.pi)), (t : AddCircle (2 * Real.pi))), y) =
        h ((s * (L₁ / (2 * Real.pi)), t * (L₂ / (2 * Real.pi))), y) := by
  have hp : (2 * Real.pi) ≠ 0 := by positivity
  let P : Slow → Circle₂ × Space := fun x ↦
    (((x.1.1 : AddCircle (2 * Real.pi)), (x.1.2 : AddCircle (2 * Real.pi))), x.2)
  let H : Slow → ℝ := fun x ↦
    h ((x.1.1 * (L₁ / (2 * Real.pi)), x.1.2 * (L₂ / (2 * Real.pi))), x.2)
  have hq : IsOpenQuotientMap P :=
    ((QuotientAddGroup.isOpenQuotientMap_mk (N := AddSubgroup.zmultiples (2 * Real.pi))).prodMap
      (QuotientAddGroup.isOpenQuotientMap_mk
        (N := AddSubgroup.zmultiples (2 * Real.pi)))).prodMap IsOpenQuotientMap.id
  have hH : Continuous H := by
    refine hh.comp (((?_ : Continuous fun x : Slow ↦ x.1.1 * (L₁ / (2 * Real.pi))).prodMk
      (?_ : Continuous fun x : Slow ↦ x.1.2 * (L₂ / (2 * Real.pi)))).prodMk continuous_snd)
    · fun_prop
    · fun_prop
  have hinv : ∀ x x' : Slow, P x = P x' → H x = H x' := by
    rintro ⟨⟨s, t⟩, y⟩ ⟨⟨s', t'⟩, y'⟩ hx
    obtain ⟨n, hn⟩ := exists_int_mul_eq_sub (congrArg (fun w ↦ w.1.1) hx)
    obtain ⟨m, hm⟩ := exists_int_mul_eq_sub (congrArg (fun w ↦ w.1.2) hx)
    have hy : y = y' := congrArg Prod.snd hx
    change s = s' + n * (2 * Real.pi) at hn
    change t = t' + m * (2 * Real.pi) at hm
    have hshift := (h₁.zsmul n).add_period (h₂.zsmul m)
      ((s' * (L₁ / (2 * Real.pi)), t' * (L₂ / (2 * Real.pi))), y')
    change h ((s * (L₁ / (2 * Real.pi)), t * (L₂ / (2 * Real.pi))), y) =
      h ((s' * (L₁ / (2 * Real.pi)), t' * (L₂ / (2 * Real.pi))), y')
    rw [← hshift, hn, hm, hy]
    congr 1
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · simp
      field_simp
    · simp
      field_simp
    · simp
  refine ⟨fun w ↦ H (surjInv hq.surjective w), ?_, fun s t y ↦ ?_⟩
  · refine hq.isQuotientMap.continuous_iff.mpr (hH.congr fun x ↦ ?_)
    exact (hinv _ _ (surjInv_eq hq.surjective (P x))).symm
  · exact hinv _ ((s, t), y) (surjInv_eq hq.surjective (P ((s, t), y)))

end Descent

section SlowJet

/-- The scale-free jet, along the time direction `rate` and in space, of a
function of the two slow angles and the spatial point. -/
private def timeLineOutwardExtJet (rate : Angles) (b : Slow → ℝ) (x : Slow) : UnitJet :=
  (x.2, fun i ↦ fderiv ℝ b x (timeLineSlowOrbitCLM rate (spacetimeBasisDirection i)),
    fun i j ↦ fderiv ℝ
      (fun w ↦ fderiv ℝ b w (timeLineSlowOrbitCLM rate (spacetimeBasisDirection j))) x
      (timeLineSlowOrbitCLM rate (spacetimeBasisDirection i)))

/-- The coefficient of the unshifted linearization at a slow phase. -/
private def timeLineOutwardExtSlowCoefficient (α : ℝ) (rate : Angles) (b : Slow → ℝ) (q : Q)
    (x : Slow) : ℝ :=
  fderiv ℝ (unitAcousticJetMap α 0) (timeLineOutwardExtJet rate b x) (timeLineUnitDirection 0 q)

private theorem timeLineUnitJet_orbit_eq {rate : Angles} {b : Slow → ℝ}
    (hb : ContDiff ℝ (48 : ℕ) b) (z : ST) :
    timeLineUnitJet 0 (fun z : ST ↦ b (z.1 • rate, z.2)) z =
      timeLineOutwardExtJet rate b (z.1 • rate, z.2) := by
  have hd : Differentiable ℝ b := hb.differentiable (by norm_num)
  have hcomp {f : Slow → ℝ} (hf : Differentiable ℝ f) (w u : ST) :
      fderiv ℝ (fun z : ST ↦ f (z.1 • rate, z.2)) w u =
        fderiv ℝ f (w.1 • rate, w.2) (timeLineSlowOrbitCLM rate u) := by
    have h : HasFDerivAt (f ∘ timeLineSlowOrbitCLM rate)
        ((fderiv ℝ f (timeLineSlowOrbitCLM rate w)).comp (timeLineSlowOrbitCLM rate)) w :=
      (hf _).hasFDerivAt.comp w (timeLineSlowOrbitCLM rate).hasFDerivAt
    exact congrArg (fun L : ST →L[ℝ] ℝ ↦ L u) h.fderiv
  have hd₂ (j : Fin 4) : Differentiable ℝ
      (fun w ↦ fderiv ℝ b w (timeLineSlowOrbitCLM rate (spacetimeBasisDirection j))) :=
    ((hb.fderiv_right (m := (1 : ℕ)) (by norm_num)).differentiable (by norm_num)).clm_apply
      (differentiable_const _)
  refine Prod.ext rfl (Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ funext fun j ↦ ?_))
  · exact (trialDegreeJet_zero_fst_eq_fderiv 0 _ z i).trans (hcomp hd z _)
  · refine (trialDegreeJet_zero_snd_eq_fderiv 0 _ z i j).trans ?_
    have he : (fun x : ST ↦ fderiv ℝ (fun z : ST ↦ b (z.1 • rate, z.2)) x
        (spacetimeBasisDirection j)) = fun x : ST ↦
        (fun w ↦ fderiv ℝ b w (timeLineSlowOrbitCLM rate (spacetimeBasisDirection j)))
          (x.1 • rate, x.2) := funext fun x ↦ hcomp hd x _
    rw [he]
    exact hcomp (hd₂ j) z _

private theorem graphTrialTimeLineCoefficient_orbit_eq (α : ℝ) {rate : Angles} {b : Slow → ℝ}
    (hb : ContDiff ℝ (48 : ℕ) b) (q : Q) (z : ST)
    (hs : 1 + (timeLineOutwardExtJet rate b (z.1 • rate, z.2)).2.1 0 ≠ 0)
    (hm : unitAcousticMassSq
      (z.2, (timeLineOutwardExtJet rate b (z.1 • rate, z.2)).2.1) ≠ 0) :
    graphTrialTimeLineCoefficient α 0 0 (fun z : ST ↦ b (z.1 • rate, z.2)) q z =
      timeLineOutwardExtSlowCoefficient α rate b q (z.1 • rate, z.2) := by
  have hj := timeLineUnitJet_orbit_eq hb z (rate := rate)
  have hj₁ := congrArg (fun J : UnitJet ↦ J.2.1) hj
  simp only [timeLineUnitJet] at hj₁
  rw [← hj₁] at hs hm
  rw [graphTrialTimeLineCoefficient_eq_unit α 0 0 _ q z hs hm, hj]
  rfl

private theorem continuous_timeLineOutwardExtJet {rate : Angles} {b : Slow → ℝ}
    (hb : ContDiff ℝ (48 : ℕ) b) : Continuous (timeLineOutwardExtJet rate b) := by
  have h₁ (u : Slow) : ContDiff ℝ (1 : ℕ) (fun w ↦ fderiv ℝ b w u) :=
    (hb.fderiv_right (m := (1 : ℕ)) (by norm_num)).clm_apply contDiff_const
  refine continuous_snd.prodMk (Continuous.prodMk ?_ ?_)
  · exact continuous_pi fun i ↦ (h₁ _).continuous
  · exact continuous_pi fun i ↦ continuous_pi fun j ↦
      ((h₁ _).continuous_fderiv (by norm_num)).clm_apply continuous_const

private theorem periodic_timeLineOutwardExtJet {rate : Angles} {b : Slow → ℝ} {c : Angles}
    (hc : Periodic b (c, (0 : Space))) :
    Periodic (timeLineOutwardExtJet rate b) (c, (0 : Space)) := by
  have hD {f : Slow → ℝ} (hf : Periodic f (c, (0 : Space))) :
      Periodic (fderiv ℝ f) (c, (0 : Space)) := fun x ↦ by
    rw [← fderiv_comp_add_right]
    congr 1
    exact funext hf
  intro x
  refine Prod.ext (add_zero _) (Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ funext fun j ↦ ?_))
  · exact congrArg (fun L : Slow →L[ℝ] ℝ ↦ L _) (hD hc x)
  · exact congrArg (fun L : Slow →L[ℝ] ℝ ↦ L _)
      (hD (fun w ↦ congrArg (fun L : Slow →L[ℝ] ℝ ↦
        L (timeLineSlowOrbitCLM rate (spacetimeBasisDirection j))) (hD hc w)) x)

/-- Group (A) at a positive damping: slope and acoustic mass square of the
slow phase do not vanish at any angle. -/
private theorem timeLineOutwardExtJet_nondegenerate {rate : Angles} {b : Slow → ℝ} {ε : ℝ}
    (hb : ContDiff ℝ (48 : ℕ) b) (hε : 0 < ε) {Θ : Angles} {y : Space}
    (hgrad : ‖gradient (fun x ↦ b (Θ, x)) y‖ + ε ≤
      1 - ⟪gradient (fun x ↦ b (Θ, x)) y, y⟫_ℝ)
    (hslope : 1 / 2 ≤ phaseGraphSlope 1 (graphTrialBallSlowSlice rate Θ b) (0, y)) :
    1 + (timeLineOutwardExtJet rate b (Θ, y)).2.1 0 ≠ 0 ∧
      unitAcousticMassSq (y, (timeLineOutwardExtJet rate b (Θ, y)).2.1) ≠ 0 := by
  have hd : Differentiable ℝ b := hb.differentiable (by norm_num)
  set q : Fin 4 → ℝ := (timeLineOutwardExtJet rate b (Θ, y)).2.1 with hq
  have hs : 1 / 2 ≤ 1 + q 0 := by
    have hslice : graphTrialBallSlowSlice rate Θ b = fun w : ST ↦
        b ((Θ, (0 : Space)) + timeLineSlowOrbitCLM rate w) := by
      funext w
      simp [graphTrialBallSlowSlice, add_comm]
    have hder : HasFDerivAt (fun w : ST ↦ b ((Θ, (0 : Space)) + timeLineSlowOrbitCLM rate w))
        ((fderiv ℝ b (Θ, y)).comp (timeLineSlowOrbitCLM rate)) (0, y) := by
      have hin : HasFDerivAt (fun w : ST ↦ (Θ, (0 : Space)) + timeLineSlowOrbitCLM rate w)
          (timeLineSlowOrbitCLM rate) (0, y) :=
        (timeLineSlowOrbitCLM rate).hasFDerivAt.const_add _
      have hpt : (Θ, (0 : Space)) + timeLineSlowOrbitCLM rate (0, y) = (Θ, y) := by simp
      exact (hpt ▸ (hd (Θ, y)).hasFDerivAt :
        HasFDerivAt b (fderiv ℝ b (Θ, y)) ((Θ, (0 : Space)) +
          timeLineSlowOrbitCLM rate (0, y))).comp (0, y) hin
    rw [phaseGraphSlope, hslice, hder.fderiv] at hslope
    have hq0 : q 0 = fderiv ℝ b (Θ, y) (timeLineSlowOrbitCLM rate (1, 0)) := by
      rw [hq, ← spacetimeBasisDirection_zero]
      rfl
    rw [hq0]
    simpa using hslope
  refine ⟨by linarith, ?_⟩
  set u : Space := gradient (fun x ↦ b (Θ, x)) y with hu
  have hcomp (j : Fin 3) : q j.succ = u j := by
    have hslice : HasFDerivAt (fun x ↦ b (Θ, x))
        ((fderiv ℝ b (Θ, y)).comp (ContinuousLinearMap.inr ℝ Angles Space)) y :=
      (hd (Θ, y)).hasFDerivAt.comp y (hasFDerivAt_prodMk_right Θ y)
    have h : ⟪u, EuclideanSpace.single j (1 : ℝ)⟫_ℝ =
        fderiv ℝ b (Θ, y) (0, EuclideanSpace.single j (1 : ℝ)) := by
      rw [hu, gradient, hslice.fderiv, InnerProductSpace.toDual_symm_apply]
      rfl
    have h' : u j = ⟪u, EuclideanSpace.single j (1 : ℝ)⟫_ℝ := by
      simp [EuclideanSpace.inner_single_right]
    rw [h', h, hq]
    change fderiv ℝ b (Θ, y) (timeLineSlowOrbitCLM rate (spacetimeBasisDirection j.succ)) = _
    rw [spacetimeBasisDirection_succ]
    simp
  have hsum : ∑ j : Fin 3, y j * q j.succ = ⟪u, y⟫_ℝ := by
    simp only [hcomp, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  have hsq : ∑ j : Fin 3, q j.succ ^ 2 = ‖u‖ ^ 2 := by
    simp only [hcomp, EuclideanSpace.real_norm_sq_eq]
  rw [unitAcousticMassSq_eq, graphWaveTrace_unitVelocity_sq, hsum, hsq]
  have hnum : 0 < (1 - ⟪u, y⟫_ℝ) ^ 2 - ‖u‖ ^ 2 := by nlinarith [norm_nonneg u]
  exact (div_pos hnum (by positivity)).ne'

private theorem continuousAt_timeLineOutwardExtSlowCoefficient (α : ℝ) {rate : Angles}
    {b : Slow → ℝ} (hb : ContDiff ℝ (48 : ℕ) b) (q : Q) {x : Slow}
    (hs : 1 + (timeLineOutwardExtJet rate b x).2.1 0 ≠ 0)
    (hm : unitAcousticMassSq (x.2, (timeLineOutwardExtJet rate b x).2.1) ≠ 0) :
    ContinuousAt (timeLineOutwardExtSlowCoefficient α rate b q) x :=
  ContinuousAt.comp (f := timeLineOutwardExtJet rate b)
    (continuousAt_fderiv_unitAcousticJetMap_apply α 0
      (ypK := timeLineOutwardExtJet rate b x) hs hm (timeLineUnitDirection 0 q))
    (continuous_timeLineOutwardExtJet hb).continuousAt

end SlowJet

/-- The time direction on the torus with both periods `2 π`, for the slow
rate `rate` and the periods `L₁, L₂` of Group (A). It equals `rate` when both
periods are `2 π`. -/
@[expose] def timeLineOutwardExtDirection (rate : Angles) (L₁ L₂ : ℝ) : ℝ × ℝ :=
  (rate.1 * (2 * Real.pi / L₁), rate.2 * (2 * Real.pi / L₂))

/-- For the periods `2 π` the torus direction is the slow rate. -/
theorem timeLineOutwardExtDirection_two_pi (rate : Angles) :
    timeLineOutwardExtDirection rate (2 * Real.pi) (2 * Real.pi) = rate := by
  simp [timeLineOutwardExtDirection]

/-- Theorem 3(ii): the unshifted linearization at a damped base phase, cut off in space, is a
continuous family on the torus, with the expected values along the time line. -/
theorem exists_timeLineOutwardExt_dampedCoefficient (α : ℝ) {p : ℕ} {rate : Angles}
    {L₁ L₂ δ R ε : ℝ} {b : Slow → ℝ} (hb : ContDiff ℝ (48 : ℕ) b)
    (hin : GraphJoinBaseInputs p rate L₁ L₂ δ R ε b) (e : ℝ × ℝ) {χ : Space → ℝ}
    (hχ : Continuous χ) {ρ : ℝ} (hρ : ρ < R) (hχρ : ∀ y, ρ ≤ ‖y‖ → χ y = 0) (q : Q) :
    ∃ g : Circle₂ × Space → ℝ, Continuous g ∧ ∀ (a : ℝ) (y : Space),
      g (torusTube (timeLineOutwardExtDirection rate L₁ L₂) e (a, 0), y) =
        χ y * graphTrialTimeLineCoefficient α 0 0 (fun z : ST ↦ b (z.1 • rate, z.2)) q (a, y) := by
  obtain ⟨hL₁, hL₂, -, -, hε, -, hper, hgeom, -⟩ := hin
  have h₁ : Periodic b (((L₁, 0) : Angles), (0 : Space)) := hper _ (by simp)
  have h₂ : Periodic b (((0, L₂) : Angles), (0 : Space)) := hper _ (by simp)
  have hnd (Θ : Angles) (y : Space) (hy : ‖y‖ < R) :=
    timeLineOutwardExtJet_nondegenerate hb hε (hgeom Θ y (by simpa using hy)).1
      (hgeom Θ y (by simpa using hy)).2
  let h : Slow → ℝ := fun x ↦ χ x.2 * timeLineOutwardExtSlowCoefficient α rate b q x
  have hcont : Continuous h := by
    rw [continuous_iff_continuousAt]
    intro x
    rcases lt_or_ge ‖x.2‖ R with hx | hx
    · exact (hχ.comp continuous_snd).continuousAt.mul
        (continuousAt_timeLineOutwardExtSlowCoefficient α hb q (hnd x.1 x.2 hx).1
          (hnd x.1 x.2 hx).2)
    · have hz : h =ᶠ[𝓝 x] fun _ ↦ 0 := by
        have ho : IsOpen {w : Slow | ρ < ‖w.2‖} :=
          isOpen_lt continuous_const continuous_snd.norm
        filter_upwards [ho.mem_nhds (show ρ < ‖x.2‖ from hρ.trans_le hx)] with w hw
        simp only [h, hχρ w.2 (le_of_lt hw), zero_mul]
      exact continuousAt_const.congr hz.symm
  have hP {c : Angles} (hc : Periodic b (c, (0 : Space))) : Periodic h (c, (0 : Space)) := by
    intro x
    have hJ := periodic_timeLineOutwardExtJet (rate := rate) hc x
    simp only [h, timeLineOutwardExtSlowCoefficient, hJ, Prod.snd_add, add_zero]
  obtain ⟨g, hg, hgh⟩ := exists_continuous_torus_of_periodic_slow hcont (hP h₁) (hP h₂)
  refine ⟨g, hg, fun a y ↦ ?_⟩
  have hp : (2 * Real.pi) ≠ 0 := by positivity
  have hpt : ((a * (timeLineOutwardExtDirection rate L₁ L₂).1 * (L₁ / (2 * Real.pi)),
      a * (timeLineOutwardExtDirection rate L₁ L₂).2 * (L₂ / (2 * Real.pi))) : Angles) =
      a • rate := by
    refine Prod.ext ?_ ?_
    · simp only [timeLineOutwardExtDirection, Prod.smul_fst, smul_eq_mul]
      field_simp
    · simp only [timeLineOutwardExtDirection, Prod.smul_snd, smul_eq_mul]
      field_simp
  have htube : torusTube (timeLineOutwardExtDirection rate L₁ L₂) e (a, 0) =
      (((a * (timeLineOutwardExtDirection rate L₁ L₂).1 : ℝ) : AddCircle (2 * Real.pi)),
        ((a * (timeLineOutwardExtDirection rate L₁ L₂).2 : ℝ) : AddCircle (2 * Real.pi))) := by
    unfold torusTube
    rw [torus_tube_lift_apply]
    simp
  rw [htube, hgh, hpt]
  rcases lt_or_ge ‖y‖ R with hy | hy
  · have hn := hnd (a • rate) y hy
    rw [graphTrialTimeLineCoefficient_orbit_eq α hb q (a, y) hn.1 hn.2]
  · simp only [h, hχρ y (hρ.le.trans hy), zero_mul]

/-- Theorem 3(ii): the interior part of the extended operator. The unshifted linearization at the
undamped base phase, cut off inside the ball of radius `conditionalBlowupRadius R`, is given along
the time line by a continuous family on the torus. The hypotheses are the `C⁴⁸` limit of the base
family, Group (A) at small positive damping, and a bound for the derivatives of the undamped phase
along the time line. -/
theorem exists_timeLineOutwardExt_torusCoefficient (α : ℝ) {p : ℕ} {rate : Angles}
    {L₁ L₂ R ε M : ℝ} {base : ℝ → Slow → ℝ} (hR : 1 < R)
    (hlim : GraphJoinBaseFamilyC48Limit rate (conditionalBlowupRadius R) base)
    (hbase : ∃ δ₁ > (0 : ℝ), ∀ δ ∈ Ioc 0 δ₁, GraphJoinBaseInputs p rate L₁ L₂ δ R ε (base δ))
    (hM : ∀ j ≤ (48 : ℕ), ∀ z ∈ Ω[conditionalBlowupRadius R],
      ‖iteratedFDeriv ℝ j (fun z : ST ↦ base 0 (z.1 • rate, z.2)) z‖ ≤ M)
    (hv : (timeLineOutwardExtDirection rate L₁ L₂).1 ≠ 0)
    (hirr : Irrational ((timeLineOutwardExtDirection rate L₁ L₂).2 /
      (timeLineOutwardExtDirection rate L₁ L₂).1)) (e : ℝ × ℝ)
    {χ : Space → ℝ} (hχ : Continuous χ) (hχ1 : ∀ y, |χ y| ≤ 1) {ρ : ℝ}
    (hρ : ρ < conditionalBlowupRadius R) (hχρ : ∀ y, ρ ≤ ‖y‖ → χ y = 0) :
    ∃ B : Q → Circle₂ × Space → ℝ, (∀ q, Continuous (B q)) ∧ ∀ q (a : ℝ) (y : Space),
      B q (torusTube (timeLineOutwardExtDirection rate L₁ L₂) e (a, 0), y) =
        χ y * graphTrialTimeLineCoefficient α 0 0
          (fun z : ST ↦ base 0 (z.1 • rate, z.2)) q (a, y) := by
  classical
  obtain ⟨P₁, P₂, m₂, hm₂, hψ, hbd⟩ := exists_baseZero_timeLine_profile_bounds hR hlim hbase
  obtain ⟨δ₁, hδ₁, hin⟩ := hbase
  obtain ⟨-, hconv⟩ := hlim
  set φ : ST → ℝ := fun z ↦ base 0 (z.1 • rate, z.2) with hφ
  have hΩ : IsOpen (Ω[conditionalBlowupRadius R]) := isOpen_univ.prod Metric.isOpen_ball
  have happrox (n : ℕ) : ∃ δ ∈ Ioc (0 : ℝ) δ₁, ContDiff ℝ (48 : ℕ) (base δ) ∧
      ∀ q : Q, ∀ z ∈ Ω[conditionalBlowupRadius R],
        |graphTrialTimeLineCoefficient α 0 0 (fun z : ST ↦ base δ (z.1 • rate, z.2)) q z -
          graphTrialTimeLineCoefficient α 0 0 φ q z| ≤ 1 / ((n : ℝ) + 1) := by
    obtain ⟨τ, hτ, hclose⟩ := exists_timeLineOutwardInterior_coefficient_close α
      (by norm_num : (0 : ℝ) < 1 / 4) hm₂ hψ.contDiffOn hM (fun z hz ↦ (hbd z hz).2.2.1)
      (fun z hz ↦ by
        rw [unitAcousticMassSq_eq, graphWaveTrace_unitVelocity_sq]
        exact (hbd z hz).2.2.2.trans (le_abs_self _))
      (η := 1 / ((n : ℝ) + 1)) (by positivity)
    obtain ⟨δ₀, hδ₀, hcl⟩ := hconv τ hτ
    have hδpos : 0 < min δ₁ δ₀ := lt_min hδ₁ hδ₀
    obtain ⟨hbδ, hcδ⟩ := hcl (min δ₁ δ₀) ⟨hδpos, min_le_right _ _⟩
    refine ⟨min δ₁ δ₀, ⟨hδpos, min_le_left _ _⟩, hbδ, fun q z hz ↦ ?_⟩
    have h := (hclose 0 0 (by rw [abs_zero]; exact hτ.le) _
      (contDiff_graphJoinBaseFamily_reference hbδ).contDiffOn (fun j hj w hw ↦ by
        rw [← iteratedFDerivWithin_of_isOpen j hΩ hw]
        exact hcδ j hj w hw) q).2 0 (Nat.zero_le _) z hz
    rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
  choose δ hδ hcd hδclose using happrox
  have hρR : ρ < R := hρ.trans (conditionalBlowupRadius_lt hR)
  have hq (q : Q) : ∃ B : Circle₂ × Space → ℝ, Continuous B ∧ ∀ (a : ℝ) (y : Space),
      B (torusTube (timeLineOutwardExtDirection rate L₁ L₂) e (a, 0), y) =
        χ y * graphTrialTimeLineCoefficient α 0 0 φ q (a, y) := by
    choose g hg hgo using fun n ↦ exists_timeLineOutwardExt_dampedCoefficient α (hcd n)
      (hin (δ n) (hδ n)) e hχ hρR hχρ q
    obtain ⟨B, hB, hBo, -⟩ := exists_continuous_limit_of_dense_orbit
      (denseRange_torusTube_timeLine hv hirr e) hg
      (c := fun z : ST ↦ χ z.2 * graphTrialTimeLineCoefficient α 0 0 φ q z)
      tendsto_one_div_add_atTop_nhds_zero_nat (fun n a y ↦ by
        rw [hgo n a y, ← mul_sub, abs_mul]
        rcases lt_or_ge ‖y‖ (conditionalBlowupRadius R) with hy | hy
        · exact (mul_le_of_le_one_left (abs_nonneg _) (hχ1 y)).trans
            (hδclose n q (a, y) ⟨mem_univ _, by simpa using hy⟩)
        · rw [hχρ y (hρ.le.trans hy), abs_zero, zero_mul]
          positivity)
    exact ⟨B, hB, hBo⟩
  choose B hB hBo using hq
  exact ⟨B, hB, hBo⟩

end NLW
