module

public import NLW.Acoustic.BaseFamilyOuterGraphBackground
public import NLW.Acoustic.OutgoingTwoLevelBootstrap
import all NLW.Acoustic.FinitePhysicalFrames
import all NLW.Acoustic.FinitePhysicalTensorSolution
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The outgoing coefficient estimates in the tube of the actual solution

Section 4.4, (4.24), (4.26). The velocity difference at `s₀ = ε² R₀` has size `ε² (1 + log R₀)`, and
afterwards at most `R₀^(1/8) ε² L_s^D`, which is a small multiple of `s` for `R₀` large. A tube of
constant radius `ε⁴` does not contain this solution. Here the coefficient estimates of (6.9) are
proved in the tube where the velocity is at most `t / 32`, the weighted clock derivative at most `ε²
/ 2` and the rotation derivatives at most `1 / 8`. The states in this tube also lie in the domain of
the coefficients.
-/

public section

noncomputable section

open Set
open scoped BigOperators Matrix ContDiff InnerProductSpace

namespace NLW

local notation "Phys" => AcousticPhysicalSectionPoint
local notation "Angles" => ℝ × ℝ
local notation "Vec" => Fin 6 → ℝ

/-- The tube about the outgoing reference at the graph parameter `t`: the
bounds for the velocity, the weighted clock derivative and the three rotation
derivatives that keep `A ≥ t / 3`. -/
structure OuterGlobalTube (ε t : ℝ) (u : Vec) : Prop where
  velocity : |u 1| ≤ t / 32
  clock : |u 2| ≤ ε ^ 2 / 2
  angle : ∀ j : Fin 3, |u j.succ.succ.succ| ≤ 1 / 8

/-- States of norm `ε⁴` lie in the tube for `t ≥ 32 ε²`. -/
theorem outerGlobalTube_of_norm_le {ε t : ℝ} (hε : 0 ≤ ε) (hε₁ : ε ≤ 1 / 2)
    (ht : 32 * ε ^ 2 ≤ t) {u : Vec} (hu : ‖u‖ ≤ ε ^ 4) : OuterGlobalTube ε t u := by
  have hui (i : Fin 6) : |u i| ≤ ε ^ 4 := (norm_le_pi_norm u i).trans hu
  have h2 : ε ^ 2 ≤ 1 / 4 := by nlinarith only [hε, hε₁]
  have h4 : ε ^ 4 ≤ ε ^ 2 / 4 := by nlinarith only [h2, sq_nonneg ε]
  exact ⟨(hui _).trans (by linarith only [h4, ht, sq_nonneg ε]),
    (hui _).trans (by linarith only [h4, sq_nonneg ε]),
    fun j => (hui _).trans (by linarith only [h4, h2])⟩

/-- The bootstrap allowance of Section 4.4 for the velocity is a small multiple of `t` on the whole
interval, for `R₀` large depending on the constant. -/
theorem exists_outgoingBootstrapCap_le_time (j : ℕ) {K : ℝ} (hK : 0 ≤ K) :
    ∃ Rmin ≥ (1 : ℝ), ∀ {ε R₀ t : ℝ}, 0 < ε → Rmin ≤ R₀ → ε ^ 2 * R₀ ≤ t →
      K * ε ^ 2 * outgoingBootstrapCap j ε R₀ t ≤ t / 32 := by
  set n := 2 * (j + 3) ^ 2
  set C := (n.factorial : ℝ) * Real.exp 1 with hC
  have hC₀ : 0 < C := by positivity
  refine ⟨1 + (32 * K * C) ^ 2, by linarith only [sq_nonneg (32 * K * C)], ?_⟩
  intro ε R₀ t hε hR ht
  have hR₁ : 1 ≤ R₀ := by linarith only [hR, sq_nonneg (32 * K * C)]
  have hR₀ : 0 < R₀ := by linarith only [hR₁]
  have hs : 0 < ε ^ 2 * R₀ := by positivity
  set x := t / (ε ^ 2 * R₀) with hx
  have hx₁ : 1 ≤ x := (one_le_div hs).mpr ht
  have hx₀ : 0 < x := by linarith only [hx₁]
  have hL : 0 ≤ 1 + Real.log x := by linarith only [Real.log_nonneg hx₁]
  have hpow : (1 + Real.log x) ^ n ≤ C * x := by
    have h := Real.pow_div_factorial_le_exp _ hL n
    rw [Real.exp_add, Real.exp_log hx₀, div_le_iff₀ (by positivity)] at h
    exact h.trans (le_of_eq (by rw [hC]; ring))
  have hroot : R₀ ^ (1 / 8 : ℝ) ≤ √R₀ := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hR₁ (by norm_num)
  have hsq : 32 * K * C ≤ √R₀ := by
    refine Real.le_sqrt_of_sq_le ?_
    linarith only [hR]
  have ht' : t = ε ^ 2 * R₀ * x := by rw [hx]; field_simp
  have hprod : R₀ ^ (1 / 8 : ℝ) * (1 + Real.log x) ^ n ≤ √R₀ * (C * x) :=
    mul_le_mul hroot hpow (by positivity) (Real.sqrt_nonneg _)
  have hmain : 32 * K * (√R₀ * (C * x)) ≤ R₀ * x := by
    have h1 := mul_le_mul_of_nonneg_right hsq (mul_nonneg (Real.sqrt_nonneg R₀) hx₀.le)
    have h2 := Real.mul_self_sqrt hR₀.le
    calc 32 * K * (√R₀ * (C * x)) = 32 * K * C * (√R₀ * x) := by ring
      _ ≤ √R₀ * (√R₀ * x) := h1
      _ = R₀ * x := by rw [← mul_assoc, h2]
  change K * ε ^ 2 * (R₀ ^ (1 / 8 : ℝ) * (1 + Real.log x) ^ n) ≤ t / 32
  have h3 := mul_le_mul_of_nonneg_left hprod (show 0 ≤ 32 * K by positivity)
  have h4 := mul_le_mul_of_nonneg_left (h3.trans hmain) (sq_nonneg ε)
  rw [ht']
  linarith only [h4]

/-- The pointwise facts behind the coefficient estimates, the domain and the
mass at a state of the tube: speed and height, the first jets of the reference
and of the state, the normalized graph gradient and the leading tilt. -/
structure OuterGlobalPointBounds (ε K t : ℝ) (p : FiniteAcousticPoint) : Prop where
  speed : p.speed ∈ Icc (1 / 2 : ℝ) 2
  height : |p.height| ≤ 2
  prev_velocity : p.prevFirst.1 ∈ Icc (1 / 2 : ℝ) (3 / 2)
  prev_clock : |p.prevFirst.2.1| ≤ 1
  prev_angle₁ : |p.prevFirst.2.2.1| ≤ 1
  prev_angle₂ : |p.prevFirst.2.2.2| ≤ 1
  jet_velocity : (finiteAcousticPointJet .outgoing ε 0 p).1 ∈ Icc (1 / 2 : ℝ) (3 / 2)
  jet_clock : |(finiteAcousticPointJet .outgoing ε 0 p).2.1| ≤ 1
  jet_angle₁ : |(finiteAcousticPointJet .outgoing ε 0 p).2.2.1| ≤ 1
  jet_angle₂ : |(finiteAcousticPointJet .outgoing ε 0 p).2.2.2| ≤ 1
  shear_clock : |ε⁻¹ * p.shear 0| ≤ K * ε
  shear_angle₁ : |ε⁻¹ * ∑ j : Fin 3, p.frame 0 j * p.shear j.succ| ≤ K * ε
  shear_angle₂ : |ε⁻¹ * ∑ j : Fin 3, p.frame 1 j * p.shear j.succ| ≤ K * ε
  tilt : t / 2 ≤ 1 / (finiteAcousticPointJet .outgoing ε 0 p).1 - p.height +
    ε⁻¹ * p.shear 0 -
    ((ε⁻¹ * ∑ j : Fin 3, p.frame 0 j * p.shear j.succ) ^ 2 +
      (ε⁻¹ * ∑ j : Fin 3, p.frame 1 j * p.shear j.succ) ^ 2) / 4

/-- Section 4.4 and Section 6.2, (4.20): on the outgoing graph with data of size `M`, every state in
the tube has the pointwise bounds, for `s ≥ 60 (M+1)² ε²`. -/
theorem outerGlobalPointBounds_of_graphData {M ε J c₀ : ℝ} {Ω : Angles} {Q : Phys → ℝ}
    {H : Angles × Space → ℝ} {profile q : Phys → ℝ}
    (h : BaseFamilyOuterGraphData M ε J c₀ Ω Q H profile q) (hM : 0 ≤ M) (hε : 0 < ε)
    (hsmall : ε * (100 * (M + 1)) < 1) (hJ : 0 < J) (pole y : UnitSphere) (θ : Angles)
    {r : ℝ} (hy : (y : Space) ∈ acousticSphericalCap pole r) {t : ℝ}
    (htR : ε ^ 2 * (60 * (M + 1) ^ 2) ≤ t) (ht₂ : t ≤ 3 / 2) {u : Vec}
    (hu : OuterGlobalTube ε t u) :
    OuterGlobalPointBounds ε (4 * M) t (acousticCapBackground pole y
      (acousticPhysicalTensorBackground .outgoing ε J Ω
        (baseFamilyOuterHeight ε c₀ Q H) profile (t, θ, (y : Space))), u) := by
  have hMε : M * ε ≤ 1 / 100 := by nlinarith only [hsmall, hε, hM]
  have hε₁ : ε ≤ 1 / 100 := by nlinarith only [hsmall, hε, hM]
  have hε₁' : ε ≤ 1 := hε₁.trans (by norm_num)
  have hε2 : ε ^ 2 ≤ ε := by nlinarith only [hε, hε₁']
  have hε4 : ε ^ 4 ≤ ε ^ 2 := pow_le_pow_of_le_one hε.le hε₁' (by norm_num)
  have hR1 : (1 : ℝ) ≤ 60 * (M + 1) ^ 2 := by nlinarith only [hM]
  have htε : ε ^ 2 ≤ t := (le_mul_of_one_le_right (sq_nonneg ε) hR1).trans htR
  have hs : t ∈ Icc (0 : ℝ) (3 / 2) := ⟨(sq_nonneg ε).trans htε, ht₂⟩
  set B := baseFamilyOuterHeight ε c₀ Q H with hBd
  set x : Phys := (t, θ, (y : Space)) with hx
  set κ := B x with hκd
  have hBs : |κ - (1 - t)| ≤ 3 * M * ε ^ 2 := h.abs_height_sub_le hε.le hε₁' hs θ y
  have hMε2 : M * ε ^ 2 ≤ 1 / 100 :=
    (mul_le_mul_of_nonneg_left hε2 hM).trans hMε
  have hκI : κ ∈ Icc (-2 : ℝ) 2 := by
    have := abs_le.mp hBs
    constructor <;> linarith only [this.1, this.2, hMε2, hs.1, hs.2]
  have h1t : (1 - t) ∈ Icc (-2 : ℝ) 2 := by
    constructor <;> linarith only [hs.1, hs.2]
  have hspeed := h.abs_height_time_add_one_le hε.le hs θ y
  set p : FiniteAcousticPoint := (acousticCapBackground pole y
    (acousticPhysicalTensorBackground .outgoing ε J Ω B profile x), u) with hp
  have hd : p.speed = -(fderiv ℝ B x (1, (0, 0), 0)) := rfl
  have hdI : p.speed ∈ Icc (1 / 2 : ℝ) 2 := by
    have := abs_le.mp hspeed
    rw [hd]
    constructor <;> linarith only [this.1, this.2, hMε]
  have hheight : p.height = κ := rfl
  have hframe : p.frame = acousticCapRotationCoordinates pole y := rfl
  have hshear0 : p.shear 0 = fderiv ℝ B x (0, Ω, 0) := rfl
  have hshear : ∀ j : Fin 3, p.shear j.succ =
      fderiv ℝ B x (0, (0, 0), J⁻¹ • acousticOuterRotationVector (y : Space) j) := fun _ => rfl
  -- the graph gradient
  have hτ₀ : ε⁻¹ * p.shear 0 = ε * q (1 - t, θ, (y : Space)) +
      ε ^ 2 * fderiv ℝ H (θ, (y : Space)) (Ω, 0) := by
    rw [hshear0, hBd, fderiv_baseFamilyOuterHeight ε c₀ h.Q_smooth h.H_smooth, hx,
      h.Q_clock t hs θ y]
    change ε⁻¹ * (-0 + ε ^ 2 * q (1 - t, θ, (y : Space)) +
      ε ^ 3 * fderiv ℝ H (θ, (y : Space)) (Ω, 0)) = _
    field_simp
    ring
  have hτ₀b : |ε⁻¹ * p.shear 0| ≤ 4 * M * ε := by
    rw [hτ₀]
    have e1 : |ε * q (1 - t, θ, (y : Space))| ≤ ε * M := by
      rw [abs_mul, abs_of_pos hε]
      exact mul_le_mul_of_nonneg_left (h.q_bound _ h1t θ y) hε.le
    have e2 : |ε ^ 2 * fderiv ℝ H (θ, (y : Space)) (Ω, 0)| ≤ ε * M := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg ε)]
      exact mul_le_mul hε2 (h.H_clock θ y) (abs_nonneg _) hε.le
    have := abs_add_le (ε * q (1 - t, θ, (y : Space)))
      (ε ^ 2 * fderiv ℝ H (θ, (y : Space)) (Ω, 0))
    have := mul_nonneg hM hε.le
    linarith
  have hτ : ∀ i : Fin 2, |ε⁻¹ * ∑ j : Fin 3, p.frame i j * p.shear j.succ| ≤ 4 * M * ε := by
    intro i
    set f := acousticCapFrame pole y i with hf
    have hfn : ‖f‖ = 1 := (acousticCapFrame_orthonormal pole y hy).1 i.succ
    have hsum : ∑ j : Fin 3, p.frame i j * p.shear j.succ =
        fderiv ℝ B x (0, (0, 0), J⁻¹ • f) := by
      rw [hf, ← acousticCapRotationCoordinates_resolve pole y hy J i]
      have he : ((0, (0, 0), ∑ j, acousticCapRotationCoordinates pole y i j •
            (J⁻¹ • acousticOuterRotationVector (y : Space) j)) : Phys) =
          ∑ j, acousticCapRotationCoordinates pole y i j •
            ((0, (0, 0), J⁻¹ • acousticOuterRotationVector (y : Space) j) : Phys) := by
        refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
          simp [Prod.fst_sum, Prod.snd_sum]
      rw [he, map_sum]
      exact Finset.sum_congr rfl fun j _ => by
        rw [map_smul, smul_eq_mul, hshear, hframe]
    have hsmul : ((0, (0, 0), J⁻¹ • f) : Phys) = J⁻¹ • ((0, (0, 0), f) : Phys) := by
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp
    have hval : ε⁻¹ * ∑ j : Fin 3, p.frame i j * p.shear j.succ =
        ε * (J⁻¹ * fderiv ℝ Q x (0, (0, 0), f)) +
          ε ^ 2 * (J⁻¹ * fderiv ℝ H (θ, (y : Space)) ((0, 0), f)) := by
      rw [hsum, hsmul, map_smul, smul_eq_mul, hBd,
        fderiv_baseFamilyOuterHeight ε c₀ h.Q_smooth h.H_smooth]
      change ε⁻¹ * (J⁻¹ * (-0 + ε ^ 2 * fderiv ℝ Q x (0, (0, 0), f) +
        ε ^ 3 * fderiv ℝ H (θ, (y : Space)) ((0, 0), f))) = _
      field_simp
      ring
    have hJ' : ∀ z : ℝ, |z| ≤ M * J → |J⁻¹ * z| ≤ M := fun z hz => by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hJ), inv_mul_le_iff₀ hJ, mul_comm J]
      exact hz
    have e1 : |ε * (J⁻¹ * fderiv ℝ Q x (0, (0, 0), f))| ≤ ε * M := by
      rw [abs_mul, abs_of_pos hε]
      exact mul_le_mul_of_nonneg_left (hJ' _ (h.Q_angle t hs θ y f hfn)) hε.le
    have e2 : |ε ^ 2 * (J⁻¹ * fderiv ℝ H (θ, (y : Space)) ((0, 0), f))| ≤ ε * M := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg ε)]
      exact mul_le_mul hε2 (hJ' _ (h.H_angle θ y f hfn)) (abs_nonneg _) hε.le
    rw [hval]
    refine (abs_add_le _ _).trans ?_
    have := mul_nonneg hM hε.le
    linarith only [e1, e2, this]
  -- the trial state
  set v := finiteGraphOrdinaryVelocity ε (FiniteGraphNormalization.outgoing.eta ε) (u 1)
    (fun i : Fin 4 => u i.succ.succ) with hv
  have hvt : |v| ≤ t / 32 + ε ^ 2 / 2 := by
    have he : v = u 1 - ε ^ 2 * u 2 := by
      rw [hv]
      unfold finiteGraphOrdinaryVelocity FiniteGraphNormalization.eta
      have hw : finiteGraphWeight ε 0 = ε ^ 2 := by simp [finiteGraphWeight]
      rw [hw]
      change u 1 - ε ^ 4 * (ε ^ 2)⁻¹ * u 2 = _
      field_simp
    rw [he]
    refine (abs_sub _ _).trans (add_le_add hu.velocity ?_)
    rw [abs_mul, abs_of_nonneg (sq_nonneg ε)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hε2.trans hε₁')).trans hu.clock
  have hvb : |v| ≤ 1 / 16 := by
    have h2 : ε ^ 2 ≤ 1 / 100 := hε2.trans hε₁
    linarith only [hvt, ht₂, h2]
  have hjet := finiteAcousticPointJet_outgoing_eq hε.ne' p
    (lt_of_lt_of_le (by norm_num) hdI.1).ne' rfl
  dsimp only at hjet
  have hp2 : p.2 = u := rfl
  rw [hp2, ← hv] at hjet
  -- the reference jet
  have hdir0 : acousticPhysicalProfileDirections ε J Ω
      (acousticCapPhysicalDirections pole y 0) = ((1, (0, 0), 0) : Phys) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
      simp [acousticPhysicalProfileDirections, acousticPhysicalAngularProjection, Prod.ext_iff]
  have hdir1 : acousticPhysicalProfileDirections ε J Ω
      (acousticCapPhysicalDirections pole y 1) = ε⁻¹ • ((0, Ω, 0) : Phys) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
      simp [acousticPhysicalProfileDirections, acousticPhysicalAngularProjection]
  have hdir2 : ∀ i : Fin 2, acousticPhysicalProfileDirections ε J Ω
      (acousticCapPhysicalDirections pole y i.succ.succ) =
      (ε * J)⁻¹ • ((0, (0, 0), acousticCapFrame pole y i) : Phys) := by
    intro i
    rw [acousticCapPhysicalDirections_angular]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
      simp [acousticPhysicalProfileDirections, acousticPhysicalAngularProjection, Prod.ext_iff]
  set z : Phys := (κ, θ, (y : Space)) with hz
  have hprev : ∀ w, acousticPhysicalProfileDifferential ε J Ω profile (B x, x.2) w =
      fderiv ℝ profile z (acousticPhysicalProfileDirections ε J Ω w) := fun _ => rfl
  have hR0 : p.prevFirst.1 = 2 * fderiv ℝ profile z (1, (0, 0), 0) := by
    change 2 * acousticPhysicalProfileDifferential ε J Ω profile (B x, x.2)
      (acousticCapPhysicalDirections pole y 0) = _
    rw [hprev, hdir0]
  have hGa0 : |p.prevFirst.2.1| ≤ M * ε := by
    change |acousticPhysicalProfileDifferential ε J Ω profile (B x, x.2)
      (acousticCapPhysicalDirections pole y 1)| ≤ _
    rw [hprev, hdir1, map_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hε),
      inv_mul_le_iff₀ hε]
    refine (h.clock_gradient κ hκI θ y).trans (le_of_eq ?_)
    ring
  have hG0 : ∀ i : Fin 2, |acousticPhysicalProfileDifferential ε J Ω profile (B x, x.2)
      (acousticCapPhysicalDirections pole y i.succ.succ)| ≤ M * ε := by
    intro i
    have hfn : ‖acousticCapFrame pole y i‖ = 1 :=
      (acousticCapFrame_orthonormal pole y hy).1 i.succ
    have hεJ : 0 < ε * J := mul_pos hε hJ
    rw [hprev, hdir2, map_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hεJ),
      inv_mul_le_iff₀ hεJ]
    refine (h.angle_gradient κ hκI θ y _ hfn).trans (le_of_eq ?_)
    ring
  have hG10 : |p.prevFirst.2.2.1| ≤ M * ε := hG0 0
  have hG20 : |p.prevFirst.2.2.2| ≤ M * ε := hG0 1
  -- the actual jet
  have hrad := h.radial_velocity κ hκI θ y
  rw [← hz, ← hR0] at hrad
  have hqκ : |ε * q z| ≤ 1 / 100 := by
    rw [abs_mul, abs_of_pos hε]
    refine (mul_le_mul_of_nonneg_left (h.q_bound κ hκI θ y) hε.le).trans ?_
    rwa [mul_comm]
  have hτv : ∀ a : ℝ, |a| ≤ 4 * M * ε → |a * v / 2| ≤ 1 / 100 := by
    intro a ha
    have h4 : |a| ≤ 1 / 25 := ha.trans (by linarith only [hMε])
    rw [abs_div, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    have h5 := mul_le_mul h4 hvb (abs_nonneg _) (by norm_num)
    linarith only [h5]
  have hXu : ∀ i : Fin 2, |∑ j : Fin 3, p.frame i j * u j.succ.succ.succ| ≤ 3 / 8 := by
    intro i
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun _ => (1 / 8 : ℝ)) fun j _ => ?_).trans (le_of_eq (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num))
    rw [abs_mul, hframe]
    exact (mul_le_of_le_one_left (abs_nonneg _)
      (abs_acousticCapRotationCoordinates_le pole y hy i j)).trans (hu.angle j)
  have hjet1 : (finiteAcousticPointJet .outgoing ε 0 p).1 = p.prevFirst.1 + v := by rw [hjet]
  have hprevI : |p.prevFirst.1 - 1| ≤ 1 / 50 := by
    have h1 := abs_le.mp hrad
    have h2 := abs_le.mp hqκ
    rw [abs_le]
    constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, hMε2]
  have hRI : (finiteAcousticPointJet .outgoing ε 0 p).1 ∈ Icc (1 / 2 : ℝ) (3 / 2) := by
    have h1 := abs_le.mp hprevI
    have h3 := abs_le.mp hvb
    rw [hjet1]
    constructor <;> linarith only [h1.1, h1.2, h3.1, h3.2]
  have hGa : |(finiteAcousticPointJet .outgoing ε 0 p).2.1| ≤ 1 := by
    rw [hjet]
    change |p.prevFirst.2.1 - (ε⁻¹ * p.shear 0) * v / 2 - (ε ^ 2)⁻¹ * u 2| ≤ 1
    have h2 : |(ε ^ 2)⁻¹ * u 2| ≤ 1 / 2 := by
      have hε20 : 0 < ε ^ 2 := pow_pos hε 2
      rw [abs_mul, abs_of_pos (inv_pos.mpr hε20), inv_mul_le_iff₀ hε20]
      linarith only [hu.clock]
    refine (abs_sub _ _).trans ?_
    have := (abs_sub p.prevFirst.2.1 ((ε⁻¹ * p.shear 0) * v / 2))
    linarith only [this, hGa0, hτv _ hτ₀b, h2, hMε]
  have hGi : ∀ (i : Fin 2) (g : ℝ), |g| ≤ M * ε →
      |g - (ε⁻¹ * ∑ j : Fin 3, p.frame i j * p.shear j.succ) * v / 2 -
        ∑ j : Fin 3, p.frame i j * u j.succ.succ.succ| ≤ 1 := by
    intro i g hg
    refine (abs_sub _ _).trans ?_
    have h1 := abs_sub g ((ε⁻¹ * ∑ j : Fin 3, p.frame i j * p.shear j.succ) * v / 2)
    linarith only [h1, hg, hτv _ (hτ i), hXu i, hMε]
  have hG₁ : |(finiteAcousticPointJet .outgoing ε 0 p).2.2.1| ≤ 1 := by
    rw [hjet]; exact hGi 0 _ hG10
  have hG₂ : |(finiteAcousticPointJet .outgoing ε 0 p).2.2.2| ≤ 1 := by
    rw [hjet]; exact hGi 1 _ hG20
  -- the leading tilt
  have hlead : t / 2 ≤ 1 / (finiteAcousticPointJet .outgoing ε 0 p).1 - p.height +
      ε⁻¹ * p.shear 0 -
      ((ε⁻¹ * ∑ j : Fin 3, p.frame 0 j * p.shear j.succ) ^ 2 +
        (ε⁻¹ * ∑ j : Fin 3, p.frame 1 j * p.shear j.succ) ^ 2) / 4 := by
    set R := (finiteAcousticPointJet .outgoing ε 0 p).1 with hRd
    have hRpos : 0 < R := lt_of_lt_of_le (by norm_num) hRI.1
    have hinv : 2 - R ≤ 1 / R := by
      rw [le_div_iff₀ hRpos]
      nlinarith only [sq_nonneg (R - 1)]
    have hsq : ∀ i : Fin 2,
        (ε⁻¹ * ∑ j : Fin 3, p.frame i j * p.shear j.succ) ^ 2 ≤ 16 * M ^ 2 * ε ^ 2 := by
      intro i
      have := pow_le_pow_left₀ (abs_nonneg _) (hτ i) 2
      rw [sq_abs] at this
      refine this.trans (le_of_eq ?_)
      ring
    have hqd : ε * |q (1 - t, θ, (y : Space)) - q z| ≤ 3 * M ^ 2 * ε ^ 2 := by
      refine (h.q_radial _ h1t κ hκI θ y).trans ?_
      rw [abs_sub_comm]
      exact (mul_le_mul_of_nonneg_left hBs hM).trans (le_of_eq (by ring))
    have hqd' : |ε * q (1 - t, θ, (y : Space)) - ε * q z| ≤ 3 * M ^ 2 * ε ^ 2 := by
      rwa [← mul_sub, abs_mul, abs_of_pos hε]
    have hHc : |ε ^ 2 * fderiv ℝ H (θ, (y : Space)) (Ω, 0)| ≤ M * ε ^ 2 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg ε), mul_comm]
      exact mul_le_mul_of_nonneg_right (h.H_clock θ y) (sq_nonneg ε)
    have e1 := (abs_le.mp hBs).2
    have e2 := (abs_le.mp hrad).2
    have e3 := (abs_le.mp hqd').1
    have e4 := (abs_le.mp hHc).1
    have e5 := (abs_le.mp hvt).2
    have hR1' : R = p.prevFirst.1 + v := hjet1
    have htR' : (44 * M ^ 2 + 20 * M + 8) * ε ^ 2 ≤ t := by
      refine le_trans ?_ htR
      rw [mul_comm (ε ^ 2)]
      exact mul_le_mul_of_nonneg_right (by nlinarith only [hM]) (sq_nonneg ε)
    rw [hheight, hτ₀]
    have h0 := hsq 0
    have h1 := hsq 1
    have hε20 := sq_nonneg ε
    have hMe := mul_nonneg hM hε20
    have hM2e := mul_nonneg (sq_nonneg M) hε20
    have hHalf : (24 * M ^ 2 + 11 * M + 4) * ε ^ 2 ≤ 15 / 32 * t := by
      have h7 : (24 * M ^ 2 + 11 * M + 4) ≤ 15 / 32 * (60 * (M + 1) ^ 2) := by
        nlinarith only [hM, sq_nonneg M]
      have h8 := mul_le_mul_of_nonneg_right h7 hε20
      linarith only [h8, htR]
    linarith only [hinv, e1, e2, e3, e4, e5, hR1', hHalf, h0, h1, hε20, hMe, hM2e]
  refine ⟨hdI, abs_le.mpr hκI, ?_, hGa0.trans (by linarith only [hMε]),
    hG10.trans (by linarith only [hMε]), hG20.trans (by linarith only [hMε]),
    hRI, hGa, hG₁, hG₂, hτ₀b, hτ 0, hτ 1, hlead⟩
  have h1 := abs_le.mp hprevI
  constructor <;> linarith only [h1.1, h1.2]

/-- A state with the pointwise bounds lies in the domain of the coefficients:
the denominators stay positive on the segment from the reference jet. -/
theorem OuterGlobalPointBounds.mem_domain {ε K t α L : ℝ} {p : FiniteAcousticPoint}
    (h : OuterGlobalPointBounds ε K t p) (hα : 0 ≤ α) (hα₁ : α ≤ 1 / 1000) (hL : |L| ≤ 1) :
    p ∈ finiteAcousticPointDomain .outgoing ε α L 0 := by
  have hκ := abs_le.mp h.height
  have hαL : |α * L| ≤ 1 / 1000 := by
    rw [abs_mul, abs_of_nonneg hα]
    exact (mul_le_of_le_one_right hα hL).trans hα₁
  have hαLκ : |α * L * p.height| ≤ 1 / 500 := by
    rw [abs_mul]
    have := mul_le_mul hαL h.height (abs_nonneg _) (by norm_num)
    linarith only [this]
  refine finiteAcousticPointDomain_of_scalarMargins .outgoing ε α L 0 p
    (lt_of_lt_of_le (by norm_num) h.speed.1).ne' (by linarith only [(abs_le.mp hαLκ).2]) ?_
  intro s hs
  dsimp only
  set P := finiteAcousticPointJet .outgoing ε 0 p with hP
  -- both ends of the segment lie in a convex set
  have hmix {a b c e : ℝ} (ha : a ∈ Icc c e) (hb : b ∈ Icc c e) :
      AffineMap.lineMap a b s ∈ Icc c e :=
    (convex_Icc c e).lineMap_mem ha hb hs
  have hR : (AffineMap.lineMap p.prevFirst P s).1 ∈ Icc (1 / 2 : ℝ) (3 / 2) := by
    have := hmix h.prev_velocity h.jet_velocity
    simpa [AffineMap.lineMap_apply] using this
  have hGa : (AffineMap.lineMap p.prevFirst P s).2.1 ∈ Icc (-1 : ℝ) 1 := by
    have := hmix (abs_le.mp h.prev_clock) (abs_le.mp h.jet_clock)
    simpa [AffineMap.lineMap_apply] using this
  have hG₁ : (AffineMap.lineMap p.prevFirst P s).2.2.1 ∈ Icc (-1 : ℝ) 1 := by
    have := hmix (abs_le.mp h.prev_angle₁) (abs_le.mp h.jet_angle₁)
    simpa [AffineMap.lineMap_apply] using this
  have hG₂ : (AffineMap.lineMap p.prevFirst P s).2.2.2 ∈ Icc (-1 : ℝ) 1 := by
    have := hmix (abs_le.mp h.prev_angle₂) (abs_le.mp h.jet_angle₂)
    simpa [AffineMap.lineMap_apply] using this
  set R := (AffineMap.lineMap p.prevFirst P s).1
  set Ga := (AffineMap.lineMap p.prevFirst P s).2.1
  set G₁ := (AffineMap.lineMap p.prevFirst P s).2.2.1
  set G₂ := (AffineMap.lineMap p.prevFirst P s).2.2.2
  have hb : ScaledAcousticJet.angularCoeff α L p.height ∈ Icc (0 : ℝ) 2 := by
    change ((1 - α * L) / (1 - α * L * p.height)) ^ 2 ∈ _
    have h1 := abs_le.mp hαL
    have h2 := abs_le.mp hαLκ
    have hden : 0 < 1 - α * L * p.height := by linarith only [h2.2]
    have hr₀ : 0 ≤ (1 - α * L) / (1 - α * L * p.height) :=
      div_nonneg (by linarith only [h1.2]) hden.le
    have hr₁ : (1 - α * L) / (1 - α * L * p.height) ≤ 11 / 10 := by
      rw [div_le_iff₀ hden]
      linarith only [h1.1, h2.2]
    refine ⟨sq_nonneg _, ?_⟩
    have := pow_le_pow_left₀ hr₀ hr₁ 2
    linarith only [this]
  set b := ScaledAcousticJet.angularCoeff α L p.height
  have hsq {g : ℝ} (hg : g ∈ Icc (-1 : ℝ) 1) : g ^ 2 ≤ 1 := by
    nlinarith only [hg.1, hg.2]
  have hR2 : R ^ 2 ≤ 9 / 4 := by nlinarith only [hR.1, hR.2]
  constructor
  · have h1 : p.height * R ^ 2 ≤ 9 / 2 := by
      nlinarith only [hκ.2, hR2, sq_nonneg R]
    have h2 : b * (G₁ ^ 2 + G₂ ^ 2) ≤ 4 := by
      have h3 : G₁ ^ 2 + G₂ ^ 2 ≤ 2 := by linarith only [hsq hG₁, hsq hG₂]
      have := mul_le_mul hb.2 h3 (by positivity) zero_le_two
      linarith only [this]
    have h4 : α * (p.height * R ^ 2 + b * (G₁ ^ 2 + G₂ ^ 2)) ≤ α * 9 :=
      mul_le_mul_of_nonneg_left (by linarith only [h1, h2]) hα
    linarith only [h4, hα₁, hR.1]
  · have : -(α * Ga) ≤ α := by nlinarith only [hGa.1, hα]
    linarith only [this, hα₁]

/-- Section 6.2, (6.9) on the outgoing graph, at all states of the tube and on caps of any radius,
together with membership in the domain. The tube contains the initial data of (4.24) and the
bootstrap region of (4.26). -/
theorem exists_outerGlobalTube_coefficientEstimates (M : ℝ) (hM : 0 ≤ M) :
    ∃ Rmin ≥ (1 : ℝ), ∃ εmax > (0 : ℝ), ∃ Ctr ≥ (0 : ℝ),
    ∀ {ε α L J c₀ R₀ : ℝ} (Ω : Angles) (Q : Phys → ℝ) (H : Angles × Space → ℝ)
      (profile q : Phys → ℝ), 0 < ε → ε < εmax → 0 ≤ α → α ≤ ε ^ 5 → |L| ≤ 1 → 0 < J →
      Rmin ≤ R₀ → BaseFamilyOuterGraphData M ε J c₀ Ω Q H profile q →
    ∀ (pole y : UnitSphere) (θ : Angles) {r : ℝ}, (y : Space) ∈ acousticSphericalCap pole r →
    ∀ t ∈ Icc (ε ^ 2 * R₀) (3 / 2), ∀ u : Vec, OuterGlobalTube ε t u →
      let p : FiniteAcousticPoint := (acousticCapBackground pole y
        (acousticPhysicalTensorBackground .outgoing ε J Ω
          (baseFamilyOuterHeight ε c₀ Q H) profile (t, θ, (y : Space))), u)
      p ∈ finiteAcousticPointDomain .outgoing ε α L 0 ∧
        FiniteAcousticOutgoingCoefficientEstimates ε α L 0 Ctr t p := by
  have hM₁ : 0 < M + 1 := by linarith only [hM]
  refine ⟨60 * (M + 1) ^ 2, by nlinarith only [hM], 1 / (100 * (M + 1)), by positivity,
    4 * (4 * M + 30), by positivity, ?_⟩
  intro ε α L J c₀ R₀ Ω Q H profile q hε hεm hα hαε hL hJ hR₀ h pole y θ r hy t ht u hu p
  have hsmall : ε * (100 * (M + 1)) < 1 := by
    rwa [lt_div_iff₀ (by positivity)] at hεm
  have hMε : M * ε ≤ 1 / 100 := by nlinarith only [hsmall, hε, hM]
  have hε₁ : ε ≤ 1 / 100 := by nlinarith only [hsmall, hε, hM]
  have htR : ε ^ 2 * (60 * (M + 1) ^ 2) ≤ t :=
    (mul_le_mul_of_nonneg_left hR₀ (sq_nonneg ε)).trans ht.1
  have htε : ε ^ 2 ≤ t :=
    (le_mul_of_one_le_right (sq_nonneg ε) (by nlinarith only [hM])).trans htR
  have hb := outerGlobalPointBounds_of_graphData h hM hε hsmall hJ pole y θ hy htR ht.2 hu
  have hα₁ : α ≤ 1 / 1000 := by
    have h2 : ε ^ 5 ≤ (1 / 100) ^ 5 := pow_le_pow_left₀ hε.le hε₁ 5
    exact hαε.trans (h2.trans (by norm_num))
  refine ⟨hb.mem_domain hα hα₁ hL, ?_⟩
  refine finiteAcousticOutgoingCoefficientEstimates_of_jet hε hε₁ hα hαε hL
    (by linarith only [hM]) (by linarith only [hMε]) p hb.speed hb.height (fun w => ?_)
      hb.jet_velocity hb.jet_clock hb.jet_angle₁ hb.jet_angle₂ hb.shear_clock hb.shear_angle₁
        hb.shear_angle₂ htε hb.tilt
  exact acousticCapRotationCoordinates_contraction pole y hy w

end NLW
