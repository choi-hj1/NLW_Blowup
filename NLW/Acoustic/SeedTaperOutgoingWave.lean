module

public import NLW.Acoustic.SeedTaperWave
public import NLW.Acoustic.SeedTaperOutgoingGood
import NLW.Acoustic.SeedTaperSlowTrace
import NLW.Angular.LayerRoundCoefficientJets
import NLW.Angular.LayerActualMotionJets
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The wave equation of the outgoing primitive at `κ = 1`

Section 3.4, (3.33): at `κ = 1` the scaled spherical Laplacian of the outgoing primitive is `-4`
times the charge, up to `ε` times a function of the class. The charge is the derivative of the
outgoing velocity, the function `q_z`. This assumes `56033280 ≤ N`, `4 ≤ Λ`, common bounds of the
envelope derivatives and that the outgoing primitive belongs to the algebra.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)
local notation "Plane" => Fin 3 × Fin 3

variable {N Λ : ℕ} {aStar : ℝ}

namespace SeedTaperPacketFamily

variable {ι : Type*} (P : SeedTaperPacketFamily ι N Λ aStar)

/-- The envelope of the chart, zero away from the tapers. -/
@[expose] def chartEnvelope : P.ChartIndex → ℝ × ℝ → ℝ
  | ⟨i, .inl k⟩ => (P.packet i).envelope k
  | ⟨_, .inr _⟩ => fun _ ↦ 0

private theorem zero_mem {k : P.ChartIndex} {q : Lift} (hq : q ∈ P.atlas.dom k) :
    (((0, q.1.2), q.2) : Lift) ∈ P.atlas.dom k :=
  ⟨⟨⟨by change (-2 : ℝ) < 0; norm_num, by change (0 : ℝ) < 2; norm_num⟩, hq.1.2⟩, mem_univ _⟩

/-- The charge of the outgoing primitive of one packet is the incoming charge plus
`ε` times the slow trace. -/
theorem charge_incoming (hN : 56033280 ≤ N) (hΛ : 4 ≤ Λ)
    (ho : SeedTaperReg P.atlas.toSeedTaperWindow P.outgoing) {i : ι} {l : Fin (P.packet i).count}
    {q : Lift} (hq : q ∈ P.atlas.dom ⟨i, .inl l⟩) :
    seedTaperCharge P.atlas P.outgoing ⟨i, .inl l⟩ q =
      deriv (qIn N Λ ((P.packet i).envelope l) 1 q.1.2 q.2) 0 +
        P.eps i * qOutSlowTrace N Λ ((P.packet i).envelope l) q.1.2 q.2 := by
  have h0 := P.zero_mem hq
  let lam := (P.packet i).envelope l
  have hlam : ContDiff ℝ ∞ lam := (P.packet i).envelope_smooth l
  have hrange : ∀ y, lam y ∈ Icc (0 : ℝ) 1 := (P.packet i).envelope_range l
  -- The derivative in the scaled coordinate of the velocity.
  have h1 := hasDerivAt_layerActualOutgoingPrimitive_time_zero (N := N) (Λ := Λ) (lam := lam)
    (by omega) (by omega) hlam hrange (P.eps_pos i).ne' q.1.2 q.2
  let e : ℝ → Lift := fun x ↦ ((x, q.1.2), q.2)
  have he : HasDerivAt e ((1, 0), 0) 0 :=
    ((hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const _ _)).prodMk (hasDerivAt_const _ _)
  have hnear : ∀ᶠ x : ℝ in 𝓝 0, e x ∈ P.atlas.dom ⟨i, .inl l⟩ :=
    he.continuousAt.eventually ((P.atlas.isOpen_dom _).mem_nhds h0)
  have hΩ : (seedTaperTimeDir P.atlas.time : Lift) = (0, angularTime N) := by
    have h2 : ((P.atlas.time : ℕ) : ℝ) = 10 * (N : ℝ) := by
      change ((10 * N : ℕ) : ℝ) = _
      push_cast
      ring
    unfold seedTaperTimeDir angularTime
    rw [h2]
  have h2 : (fun x ↦ deriv (fun t : ℝ ↦ layerActualOutgoingPrimitive N Λ lam (P.eps i)
      ((x, q.1.2), q.2 + t • angularTime N)) 0) =ᶠ[𝓝 0]
      fun x ↦ seedTaperDir (seedTaperTimeDir P.atlas.time) P.outgoing ⟨i, .inl l⟩ (e x) := by
    filter_upwards [hnear] with x hx
    have h3 : HasDerivAt (fun t : ℝ ↦ (((x, q.1.2), q.2 + t • angularTime N) : Lift))
        (0, angularTime N) 0 := by
      have h4 := ((hasDerivAt_id' (0 : ℝ)).smul_const (angularTime N)).const_add q.2
      rw [one_smul] at h4
      exact (hasDerivAt_const (0 : ℝ) ((x, q.1.2) : ℝ × (ℝ × ℝ))).prodMk h4
    have h5 : HasFDerivAt (P.outgoing ⟨i, .inl l⟩) (fderiv ℝ (P.outgoing ⟨i, .inl l⟩) (e x))
        ((x, q.1.2), q.2 + (0 : ℝ) • angularTime N) := by
      rw [zero_smul, add_zero]
      exact (ho.differentiableAt hx).hasFDerivAt
    have h6 := (h5.comp_hasDerivAt (0 : ℝ) h3).deriv
    rw [hΩ]
    exact h6
  have h3 : HasDerivAt (fun x ↦ seedTaperDir (seedTaperTimeDir P.atlas.time) P.outgoing
      ⟨i, .inl l⟩ (e x)) (seedTaperCharge P.atlas P.outgoing ⟨i, .inl l⟩ q) 0 := by
    have h4 := ((ho.dir (seedTaperTimeDir P.atlas.time)).differentiableAt h0).hasFDerivAt
    exact h4.comp_hasDerivAt (0 : ℝ) he
  exact h3.unique (h1.congr_of_eventuallyEq h2.symm)

/-- The charge of the outgoing primitive in terms of the incoming charge and of
the slow trace. -/
private theorem charge_eq (hN : 56033280 ≤ N) (hΛ : 4 ≤ Λ)
    (ho : SeedTaperReg P.atlas.toSeedTaperWindow P.outgoing) {k : P.ChartIndex} {q : Lift}
    (hq : q ∈ P.atlas.dom k) :
    seedTaperCharge P.atlas P.outgoing k q =
      -(P.atlas.shear ^ 2 * (seedTaperZero (seedTaperFast (1, 0) (1, 0) P.outgoing) k q +
        seedTaperZero (seedTaperFast (0, 1) (0, 1) P.outgoing) k q)) / 4 +
          P.eps k.1 * qOutSlowTrace N Λ (P.chartEnvelope k) q.1.2 q.2 := by
  have h0 := P.zero_mem hq
  obtain ⟨i, l | c⟩ := k
  · let lam := (P.packet i).envelope l
    have hlam : ContDiff ℝ ∞ lam := (P.packet i).envelope_smooth l
    have hrange : ∀ y, lam y ∈ Icc (0 : ℝ) 1 := (P.packet i).envelope_range l
    have h4 := P.charge_incoming hN hΛ ho hq
    -- The incoming charge.
    have h5 := layer_actual_curvature_leading_eq_charge hN hΛ hlam hrange (P.eps i) q
    have hshear : P.atlas.shear = (Λ : ℝ) / (10 * (N : ℝ)) := rfl
    have hX : ((0, angularX N Λ) : Lift) = P.atlas.shear • ((0, (1, 0)) : Lift) := by
      rw [hshear]
      refine Prod.ext (smul_zero _).symm (Prod.ext ?_ ?_)
      · exact (mul_one _).symm
      · exact (mul_zero _).symm
    have hY : ((0, angularY N Λ) : Lift) = P.atlas.shear • ((0, (0, 1)) : Lift) := by
      rw [hshear]
      refine Prod.ext (smul_zero _).symm (Prod.ext ?_ ?_)
      · exact (mul_zero _).symm
      · exact (mul_one _).symm
    have hscale (u : Lift) (F : Lift → ℝ) (x : Lift) (c : ℝ) (hF : ContDiffAt ℝ 2 F x) :
        graphSecond F x (c • u) = c ^ 2 * graphSecond F x u := by
      have h6 : (fun y ↦ fderiv ℝ F y (c • u)) = fun y ↦ c * fderiv ℝ F y u :=
        funext fun y ↦ map_smul _ _ _
      have h7 : DifferentiableAt ℝ (fun y ↦ fderiv ℝ F y u) x :=
        ((hF.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt
          (by norm_num)
      unfold graphSecond
      rw [h6, map_smul, (h7.hasFDerivAt.const_mul c).fderiv]
      change c * (c * fderiv ℝ (fun y ↦ fderiv ℝ F y u) x u) = _
      ring
    have hsm : ContDiffAt ℝ 2 (fun z : Lift ↦ P.outgoing ⟨i, .inl l⟩ ((0, z.1.2), z.2)) q :=
      ((ho.contDiffAt h0).of_le (by simp)).comp q (f := fun z : Lift ↦ (((0, z.1.2), z.2) : Lift))
        (by fun_prop)
    have hz (v : Angles) := SeedTaperAtlas.graphSecond_zero (A := P.atlas) (fun _ ↦ rfl) ho hq v
    rw [hX, hY] at h5
    change -(graphSecond (fun z : Lift ↦ P.outgoing ⟨i, .inl l⟩ ((0, z.1.2), z.2)) q _ +
      graphSecond (fun z : Lift ↦ P.outgoing ⟨i, .inl l⟩ ((0, z.1.2), z.2)) q _) / 4 = _ at h5
    rw [hscale _ _ _ _ hsm, hscale _ _ _ _ hsm, hz, hz] at h5
    rw [h4, ← h5]
    change _ + P.eps i * qOutSlowTrace N Λ lam q.1.2 q.2 =
      _ + P.eps i * qOutSlowTrace N Λ lam q.1.2 q.2
    ring
  · have hzero (d : Lift) : seedTaperDir d P.outgoing ⟨i, .inr c⟩ = fun _ ↦ 0 := by
      funext z
      change fderiv ℝ (fun _ : Lift ↦ (0 : ℝ)) z d = 0
      rw [fderiv_fun_const]
      rfl
    have hzero' (d e : Lift) : seedTaperDir d (seedTaperDir e P.outgoing) ⟨i, .inr c⟩ =
        fun _ ↦ 0 := by
      funext z
      change fderiv ℝ (seedTaperDir e P.outgoing ⟨i, .inr c⟩) z d = 0
      rw [hzero, fderiv_fun_const]
      rfl
    have hA : incidentAmplitude N Λ (fun _ ↦ 0) = fun _ ↦ 0 := by
      funext y
      unfold incidentAmplitude
      rw [mul_zero, zero_div]
    have hT : qOutSlowTrace N Λ (P.chartEnvelope ⟨i, .inr c⟩) q.1.2 q.2 = 0 := by
      change qOutSlowTrace N Λ (fun _ ↦ 0) q.1.2 q.2 = 0
      unfold qOutSlowTrace
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have h1 : fderiv ℝ (incidentAmplitude N Λ fun _ ↦ 0) q.1.2 (incidentVelocity N Λ j) = 0 := by
        rw [hA, fderiv_fun_const]
        rfl
      have h2 : incidentAmplitude N Λ (fun _ ↦ 0) q.1.2 = 0 := congrFun hA _
      simp only [h1, h2]
      ring
    simp only [seedTaperCharge, seedTaperZero, seedTaperFast, hzero', hT]
    ring

/-- The error of the wave equation at `κ = 1`, divided by `ε`. -/
@[expose] def outgoingCurvature (k : P.ChartIndex) (q : Lift) : ℝ :=
  (P.eps k.1)⁻¹ * (-(1 / 4) * (1 / 2 * ∑ a : Plane,
    seedTaperZero (P.atlas.rot a (P.atlas.rot a P.outgoing)) k q) -
      seedTaperCharge P.atlas P.outgoing k q)

private def tiltCoord (j : Fin 2) (k : P.ChartIndex) (q : Lift) : ℝ :=
  (P.J k.1 * √(P.eps k.1))⁻¹ * ![q.1.2.1, q.1.2.2] j

private theorem scale_pos (i : ι) : 0 < P.J i * √(P.eps i) :=
  mul_pos (P.J_pos i) (Real.sqrt_pos.mpr (P.eps_pos i))

private theorem D_le_scale (i : ι) : P.D i ≤ P.J i * √(P.eps i) := by
  refine le_of_sq_le_sq ?_ (P.scale_pos i).le
  rw [mul_pow, Real.sq_sqrt (P.eps_pos i).le, mul_comm]
  exact P.D_sq_le i

private theorem tiltCoord_class (j : Fin 2) :
    SeedTaperClass P.atlas.toSeedTaperWindow (P.tiltCoord j) := by
  let Y := (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
    (ContinuousLinearMap.fst ℝ (ℝ × (ℝ × ℝ)) (ℝ × ℝ))
  let ℓ : Fin 2 → Lift →L[ℝ] ℝ :=
    ![(ContinuousLinearMap.fst ℝ ℝ ℝ).comp Y, (ContinuousLinearMap.snd ℝ ℝ ℝ).comp Y]
  have hℓ (q : Lift) : ℓ j q = ![q.1.2.1, q.1.2.2] j := by fin_cases j <;> rfl
  refine (seedTaperClass_linear (ℓ j) (fun w ↦ by rw [hℓ]; fin_cases j <;> rfl)
    (c := fun k : P.ChartIndex ↦ (P.J k.1 * √(P.eps k.1))⁻¹) (C := 1) (D := 5) (fun k ↦ ?_)
      fun k q hq ↦ ?_).congr fun k q _ ↦ by
        change P.tiltCoord j k q = (P.J k.1 * √(P.eps k.1))⁻¹ * ℓ j q
        rw [tiltCoord, hℓ]
  · have h1 := P.D_le_scale k.1
    rw [abs_of_pos (inv_pos.mpr (P.scale_pos k.1))]
    exact inv_le_one_of_one_le₀ (by linarith only [h1, P.D_ge k.1])
  · have h1 := P.D_le_scale k.1
    have h2 : frameChartPlanarNorm q.1.2 < P.chartRadius k := hq.1.2
    have h3 := P.chartRadius_le k
    have h4 : |ℓ j q| ≤ frameChartPlanarNorm q.1.2 := by
      rw [hℓ]
      fin_cases j
      · exact PiLp.norm_apply_le (!₂[q.1.2.1, q.1.2.2] : EuclideanSpace ℝ (Fin 2)) 0
      · exact PiLp.norm_apply_le (!₂[q.1.2.1, q.1.2.2] : EuclideanSpace ℝ (Fin 2)) 1
    rw [abs_mul, abs_of_pos (inv_pos.mpr (P.scale_pos k.1)), inv_mul_le_iff₀ (P.scale_pos k.1)]
    linarith only [h1, h2, h3, h4]

private theorem sq_div {i : ι} (x y : ℝ) : x * y / P.J i ^ 2 =
    P.eps i * (((P.J i * √(P.eps i))⁻¹ * x) * ((P.J i * √(P.eps i))⁻¹ * y)) := by
  have hJ := (P.J_pos i).ne'
  have he := (P.eps_pos i).ne'
  have hs : √(P.eps i) ≠ 0 := (Real.sqrt_pos.mpr (P.eps_pos i)).ne'
  have h1 : ((P.J i * √(P.eps i))⁻¹ * x) * ((P.J i * √(P.eps i))⁻¹ * y) =
      x * y / (P.J i ^ 2 * √(P.eps i) ^ 2) := by
    field_simp
  rw [h1, Real.sq_sqrt (P.eps_pos i).le]
  field_simp

/-- (3.33): the scaled spherical Laplacian of the outgoing primitive at `κ = 1` is `-4` times the
charge, with an error of `ε` times a function of the class. The hypotheses are the bounds of the
envelopes and that the outgoing primitive belongs to the class. -/
theorem outgoing_curvature (hN : 56033280 ≤ N) (hΛ : 4 ≤ Λ) (ho : P.atlas.Good P.outgoing)
    {B : ℕ → ℝ} (hB : ∀ j, 0 ≤ B j)
    (henv : ∀ i k j y, ‖iteratedFDeriv ℝ j ((P.packet i).envelope k) y‖ ≤ B j) :
    P.atlas.Good P.outgoingCurvature ∧ ∀ k, ∀ q ∈ P.atlas.dom k,
      -(1 / 4) * (1 / 2 * ∑ a : Plane,
        seedTaperZero (P.atlas.rot a (P.atlas.rot a P.outgoing)) k q) =
          seedTaperCharge P.atlas P.outgoing k q + P.atlas.eps (P.atlas.base k) *
            P.outgoingCurvature k q := by
  have hc := SeedTaperAtlas.Good.const P.atlas
  have hr := ho.1.reg
  have hglob : P.atlas.Global P.outgoingCurvature := by
    have h1 : P.atlas.Good fun k q ↦ -(1 / 4) * (1 / 2 * ∑ a : Plane,
        seedTaperZero (P.atlas.rot a (P.atlas.rot a P.outgoing)) k q) -
          seedTaperCharge P.atlas P.outgoing k q :=
      ((hc (-(1 / 4))).mul ((hc (1 / 2)).mul (SeedTaperAtlas.Good.sum _ fun a _ ↦
        ((ho.rot a).rot a).zero_slice))).sub (seedTaperCharge_good ho)
    exact (P.atlas.global_const fun i ↦ (P.eps i)⁻¹).mul h1.2
  have hsm (k : P.ChartIndex) : ContDiff ℝ ∞ (P.chartEnvelope k) := by
    obtain ⟨i, l | c⟩ := k
    · exact (P.packet i).envelope_smooth l
    · exact contDiff_const
  have hjet (k : P.ChartIndex) (j : ℕ) (y : ℝ × ℝ) :
      ‖iteratedFDeriv ℝ j (P.chartEnvelope k) y‖ ≤ B j := by
    obtain ⟨i, l | c⟩ := k
    · exact henv i l j y
    · change ‖iteratedFDeriv ℝ j (fun _ : ℝ × ℝ ↦ (0 : ℝ)) y‖ ≤ B j
      rw [iteratedFDeriv_fun_zero]
      exact norm_zero.trans_le (hB j)
  have hslow := seedTaperClass_slowTrace (W := P.atlas.toSeedTaperWindow) N Λ hsm hjet hB
  -- The explicit form of the error.
  let F := P.outgoing
  let E : P.ChartIndex → Lift → ℝ := fun k q ↦ P.atlas.lapRest F k q - P.atlas.shear ^ 2 *
    (P.tiltCoord 0 k q * P.tiltCoord 0 k q * seedTaperFast (1, 0) (1, 0) F k q +
      P.tiltCoord 0 k q * P.tiltCoord 1 k q * (seedTaperFast (1, 0) (0, 1) F k q +
        seedTaperFast (0, 1) (1, 0) F k q) +
      P.tiltCoord 1 k q * P.tiltCoord 1 k q * seedTaperFast (0, 1) (0, 1) F k q)
  have hC (c : ℝ) : SeedTaperClass P.atlas.toSeedTaperWindow
      fun (_ : P.ChartIndex) (_ : Lift) ↦ c := seedTaperClass_const (C := |c|) fun _ ↦ le_rfl
  have hfast (e e' : Angles) : SeedTaperClass P.atlas.toSeedTaperWindow (seedTaperFast e e' F) :=
    (ho.1.dir _).dir _
  have hfr (a : Plane) := P.atlas.frame_class a
  have hEclass : SeedTaperClass P.atlas.toSeedTaperWindow E := by
    have h1 : SeedTaperClass P.atlas.toSeedTaperWindow (P.atlas.lapRest F) :=
      (hC (1 / 2)).mul (SeedTaperClass.sum _ fun a _ ↦
        (SeedTaperAtlas.slowRot_class (SeedTaperAtlas.rot_class ho.1 a) a).add
          ((hC P.atlas.shear).mul
            (((hfr a).1.mul ((SeedTaperAtlas.slowRot_class ho.1 a).dir _)).add
              ((hfr a).2.mul ((SeedTaperAtlas.slowRot_class ho.1 a).dir _)))))
    have ht := P.tiltCoord_class
    exact h1.sub ((hC (P.atlas.shear ^ 2)).mul (((((ht 0).mul (ht 0)).mul (hfast _ _)).add
      (((ht 0).mul (ht 1)).mul ((hfast _ _).add (hfast _ _)))).add
        (((ht 1).mul (ht 1)).mul (hfast _ _))))
  have hlap {k : P.ChartIndex} {q : Lift} (hq : q ∈ P.atlas.dom k) :
      1 / 2 * ∑ a : Plane, P.atlas.rot a (P.atlas.rot a F) k q =
        P.eps k.1 * E k q + P.atlas.shear ^ 2 * (seedTaperFast (1, 0) (1, 0) F k q +
          seedTaperFast (0, 1) (0, 1) F k q) := by
    refine (SeedTaperAtlas.half_sum_rot_rot hr hq).trans ?_
    have h1 := P.sq_div (i := k.1) q.1.2.1 q.1.2.1
    have h2 := P.sq_div (i := k.1) q.1.2.1 q.1.2.2
    have h3 := P.sq_div (i := k.1) q.1.2.2 q.1.2.2
    change P.eps k.1 * P.atlas.lapRest F k q + P.atlas.shear ^ 2 *
      ((1 - q.1.2.1 ^ 2 / P.J k.1 ^ 2) * seedTaperFast (1, 0) (1, 0) F k q -
        q.1.2.1 * q.1.2.2 / P.J k.1 ^ 2 * (seedTaperFast (1, 0) (0, 1) F k q +
          seedTaperFast (0, 1) (1, 0) F k q) +
        (1 - q.1.2.2 ^ 2 / P.J k.1 ^ 2) * seedTaperFast (0, 1) (0, 1) F k q) = _
    rw [sq q.1.2.1, sq q.1.2.2, h1, h2, h3]
    simp only [E, tiltCoord, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hexp {k : P.ChartIndex} {q : Lift} (hq : q ∈ P.atlas.dom k) :
      -(1 / 4) * (1 / 2 * ∑ a : Plane,
        seedTaperZero (P.atlas.rot a (P.atlas.rot a F)) k q) =
          seedTaperCharge P.atlas F k q + P.eps k.1 * (-(1 / 4) * seedTaperZero E k q -
            qOutSlowTrace N Λ (P.chartEnvelope k) q.1.2 q.2) := by
    have h1 := hlap (P.zero_mem hq)
    have h2 := P.charge_eq hN hΛ hr hq
    change 1 / 2 * ∑ a : Plane, seedTaperZero (P.atlas.rot a (P.atlas.rot a F)) k q =
      P.eps k.1 * seedTaperZero E k q + P.atlas.shear ^ 2 *
        (seedTaperZero (seedTaperFast (1, 0) (1, 0) F) k q +
          seedTaperZero (seedTaperFast (0, 1) (0, 1) F) k q) at h1
    rw [h1, h2]
    ring
  have hE0 : SeedTaperClass P.atlas.toSeedTaperWindow (seedTaperZero E) :=
    (hEclass.sub (P.atlas.good_radius.1.mul ((hEclass.dir ((1, 0), 0)).avg 0))).congr
      fun k q hq ↦ eq_sub_of_add_eq (hEclass.reg.eq_zero_add hq).symm
  refine ⟨⟨((hE0.const_mul (c := fun _ ↦ -(1 / 4 : ℝ)) (C := 1 / 4) fun _ ↦ by
    rw [abs_neg, abs_of_pos (by norm_num)]).sub hslow).congr fun k q hq ↦ ?_, hglob⟩,
      fun k q hq ↦ ?_⟩
  · have he := (P.eps_pos k.1).ne'
    have h1 := hexp hq
    unfold outgoingCurvature
    rw [h1, add_sub_cancel_left, inv_mul_cancel_left₀ he]
  · have he := (P.eps_pos k.1).ne'
    change _ = _ + P.eps k.1 * P.outgoingCurvature k q
    unfold outgoingCurvature
    rw [mul_inv_cancel_left₀ he]
    ring

end SeedTaperPacketFamily

end NLW
