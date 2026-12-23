module

public import NLW.Acoustic.SeedTaperMargin
public import NLW.Acoustic.SeedTaperShiftModel
import NLW.Acoustic.SeedTaperPhysical
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The sign of the mean tilt

Lemma 3.10 and (3.35). The angular mean of the normalized tilt of the inward potential at `κ = 1`
has a positive lower bound at all points of the sphere, uniformly in all small `ε` and all odd
exponents of the rounding window. This assumes that the outgoing primitive belongs to the class,
`aStar > 0`, `56033280 ≤ N`, `d > 0` and a large enough stage of the history.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Cover" => Angles × ℝ × Space
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)
local notation "Plane" => Fin 3 × Fin 3

namespace SeedTaperHistory

variable {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d : ℝ} {r : ℕ}
  (H : SeedTaperHistory hN hΛ aStar d r)

section Graph

variable {κ₀ : ℝ} {T : SeedTaperTraces H.family.atlas} {hi ε₀ M : ℝ} {hM : 0 < M} {hhi : 0 < hi}
  {hε₀ : ε₀ < 1} (h : T.Small M hi ε₀ hM hhi hε₀)

local notation "𝔸" => SeedTaperAtlas.layer H.family.atlas M hi ε₀ hM hhi hε₀
local notation "𝕂" => {k // H.family.atlas.eps (H.family.atlas.base k) ≤ ε₀}

/-- The first slow coefficient at `κ = 1` as a function in the charts. -/
@[expose] def slowTrace (k : 𝕂) (q : Lift) : ℝ := H.slowPart 0 k.1 ((0, q.1.2), q.2)

private theorem slowTrace_reg : SeedTaperReg (𝔸).toSeedTaperWindow (H.slowTrace (ε₀ := ε₀)) := by
  have hcst (c : 𝕂 → ℝ) : SeedTaperReg (𝔸).toSeedTaperWindow fun k _ ↦ c k :=
    ⟨fun _ ↦ contDiffOn_const, fun _ _ _ _ _ ↦ rfl, fun _ _ _ _ _ ↦ rfl⟩
  have h1 : (𝔸).Good (H.family.atlas.traceAt ε₀ fun k q ↦
      k.1.eps ^ (1 / 64 : ℝ) * H.slowPart 0 k q) :=
    H.slowPart_zero_good.traceAt fun _ ↦ rfl
  refine ((hcst fun k ↦ (k.1.1.eps ^ (1 / 64 : ℝ))⁻¹).mul h1.reg).congr fun k q _ ↦ ?_
  exact (inv_mul_cancel_left₀ (Real.rpow_pos_of_pos k.1.1.eps_pos _).ne' _).symm

/-- The scaled Laplacian of `Ḡ₀` at `κ = 1` in a chart is close to the function `F` of Lemma 3.7, as
in (3.26). -/
private theorem exists_slowTrace_lap_le : ∃ C ≥ (0 : ℝ), ∀ k, ∀ q ∈ (𝔸).dom k,
    |1 / 2 * ∑ a, (𝔸).slowRot a ((𝔸).slowRot a (H.slowTrace (ε₀ := ε₀))) k q -
      (H.packet k.1.1).correction (H.family.atlas.point k.1 q.1.2)| ≤
        C * k.1.1.eps ^ (1 / 256 : ℝ) := by
  obtain ⟨C, hC, hw⟩ := H.heat_trace 0
  refine ⟨C, hC, fun k q hq ↦ ?_⟩
  let v := H.family.atlas.point k.1 q.1.2
  have he := k.1.1.eps_pos.ne'
  have hJ : k.1.1.radius ≠ 0 := (H.scales k.1.1).radius_pos.ne'
  let G : {i // H.family.atlas.eps i ≤ ε₀} → Cover → ℝ := fun i z ↦ (H.heat i.1).value (1, z.2.2)
  have hsm (i : {i // H.family.atlas.eps i ≤ ε₀}) :
      ContDiff ℝ ∞ fun x : Space ↦ (H.heat i.1).value (1, x) :=
    (H.heat i.1).smooth.comp_contDiff (contDiff_const.prodMk contDiff_id)
      fun x ↦ ⟨(H.start_mem i.1).2.le, mem_univ x⟩
  have hG (i : {i // H.family.atlas.eps i ≤ ε₀}) : ContDiff ℝ ∞ (G i) :=
    (hsm i).comp contDiff_snd.snd
  have hpull : (𝔸).coverPull G = H.slowTrace (ε₀ := ε₀) := by
    funext k q
    change (H.heat k.1.1).value (1, (H.family.atlas.point k.1 q.1.2 : Space)) =
      ((H.stage k.1.1 r).slow () 0).value (1 + k.1.1.eps * 0, _)
    rw [H.slow_zero k.1.1 r le_rfl, mul_zero, add_zero]
  have h1 := SeedTaperAtlas.half_sum_rot_rot_coverPull (A := (𝔸)) (G := G) (k := k) (p := q) hq.1.2
    (Eventually.of_forall fun _ ↦ (hG _).contDiffAt)
  rw [hpull] at h1
  have hs : SeedTaperSlow (𝔸).toSeedTaperWindow (H.slowTrace (ε₀ := ε₀)) := fun _ _ _ _ _ ↦ rfl
  have hr := H.slowTrace_reg (hM := hM) (hhi := hhi) (hε₀ := hε₀)
  have hrr (a : Plane) : SeedTaperReg (𝔸).toSeedTaperWindow
      ((𝔸).slowRot a (H.slowTrace (ε₀ := ε₀))) :=
    (((𝔸).frame_class a).1.reg.mul (hr.dir _)).add (((𝔸).frame_class a).2.reg.mul (hr.dir _))
  have h2 (a : Plane) : (𝔸).rot a ((𝔸).rot a (H.slowTrace (ε₀ := ε₀))) k q =
      k.1.1.eps ^ 2 * (𝔸).slowRot a ((𝔸).slowRot a (H.slowTrace (ε₀ := ε₀))) k q := by
    have h3 := SeedTaperAtlas.rot_congr (A := (𝔸))
      (fun k q hq ↦ SeedTaperAtlas.rot_eq_of_slow hs hr a hq) a k hq
    rw [h3, SeedTaperAtlas.rot_const_mul (hrr a) (fun k ↦ (𝔸).eps ((𝔸).base k)) a hq,
      SeedTaperAtlas.rot_eq_of_slow (SeedTaperAtlas.slowRot_slow hs a) (hrr a) a hq]
    change k.1.1.eps * (k.1.1.eps * _) = _
    ring
  rw [Finset.sum_congr rfl fun a _ ↦ h2 a, ← Finset.mul_sum] at h1
  have h3 : sphericalLaplaceAt (fun x ↦ (H.heat k.1.1).value (1, x)) (v : Space) =
      sphereLaplacian (fun x : UnitSphere ↦ (H.heat k.1.1).value (1, x)) v :=
    (seedTaper_sphereLaplacian_restrict (Eventually.of_forall fun x ↦
      (hsm ⟨k.1.1, k.2⟩).contDiffAt)).symm
  change 1 / 2 * (k.1.1.eps ^ 2 * _) = (k.1.1.eps / k.1.1.radius) ^ 2 *
    sphericalLaplaceAt (fun x ↦ (H.heat k.1.1).value (1, x)) (v : Space) at h1
  rw [h3, div_pow] at h1
  have h4 : 1 / 2 * ∑ a, (𝔸).slowRot a ((𝔸).slowRot a (H.slowTrace (ε₀ := ε₀))) k q =
      (k.1.1.radius ^ 2)⁻¹ * sphereLaplacian
        (fun x : UnitSphere ↦ (H.heat k.1.1).value (1, x)) v := by
    refine mul_left_cancel₀ (pow_ne_zero 2 he) ?_
    rw [div_eq_mul_inv] at h1
    linear_combination h1
  have h5 := hw k.1.1 [] le_rfl v
  rw [h4, abs_sub_comm]
  exact h5

/-- The scaled Laplacian of the mean of the inward potential on the graphs. -/
private theorem exists_trace_lap_le (hℓ : 0 < seedTaperEll N Λ aStar)
    (hin : T.inward = H.shiftedPotential κ₀) (hout : T.outgoing = H.family.outgoing) :
    ∃ C ≥ (0 : ℝ), ∀ k, ∀ y ∈ H.family.atlas.disk k.1, ∀ α : Angles,
      |1 / 2 * ∑ a, (𝔸).slowRot a ((𝔸).slowRot a (seedTaperMean h.graph.inwardTrace)) k ((0, y), α) -
        k.1.1.eps ^ 2 * (H.packet k.1.1).correction (H.family.atlas.point k.1 y)| ≤
          C * (k.1.1.eps ^ 2 * k.1.1.eps ^ (1 / 256 : ℝ)) := by
  obtain ⟨-, E, hE, hEs, htr⟩ := H.exists_mean_inwardTrace h hℓ hin hout
  obtain ⟨C₁, hC₁, h₁⟩ := H.exists_slowTrace_lap_le (hM := hM) (hhi := hhi) (hε₀ := hε₀)
  have hE₂ (a : Plane) : SeedTaperClass (𝔸).toSeedTaperWindow ((𝔸).slowRot a ((𝔸).slowRot a E)) :=
    SeedTaperAtlas.slowRot_class (SeedTaperAtlas.slowRot_class hE.1 a) a
  obtain ⟨C₂, hC₂, h₂⟩ := ((seedTaperClass_const (c := fun _ ↦ 1 / 2)
    (C := 1) fun _ ↦ by norm_num).mul (SeedTaperClass.sum Finset.univ fun a _ ↦
      hE₂ a)).exists_abs_zero_le
  refine ⟨C₁ + C₂, by positivity, fun k y hy α ↦ ?_⟩
  let q : Lift := ((0, y), α)
  have hq : q ∈ (𝔸).dom k := ⟨⟨⟨((𝔸).lo_lt k).trans (by norm_num), hhi⟩, hy⟩, mem_univ _⟩
  have hcst (c : 𝕂 → ℝ) : SeedTaperReg (𝔸).toSeedTaperWindow fun k _ ↦ c k :=
    ⟨fun _ ↦ contDiffOn_const, fun _ _ _ _ _ ↦ rfl, fun _ _ _ _ _ ↦ rfl⟩
  have key {F : 𝕂 → Lift → ℝ} (hF : SeedTaperReg (𝔸).toSeedTaperWindow F) (a : Plane) :
      SeedTaperReg (𝔸).toSeedTaperWindow ((𝔸).slowRot a F) :=
    (((𝔸).frame_class a).1.reg.mul (hF.dir _)).add (((𝔸).frame_class a).2.reg.mul (hF.dir _))
  let U : 𝕂 → Lift → ℝ := fun _ q ↦ 1 / 2 * (-q.1.1 + T.shift)
  have hU : SeedTaperReg (𝔸).toSeedTaperWindow U :=
    ((SeedTaperAtlas.Good.const (𝔸) (1 / 2)).mul ((𝔸).good_radius.neg.add
      (SeedTaperAtlas.Good.const (𝔸) T.shift))).reg
  have hU₀ (a : Plane) (k : 𝕂) (q : Lift) : (𝔸).slowRot a U k q = 0 := by
    rw [SeedTaperAtlas.slowRot_eq]
    let ℓ₁ := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp
      (ContinuousLinearMap.fst ℝ (ℝ × (ℝ × ℝ)) (ℝ × ℝ))
    have h8 := DFunLike.congr_fun ((((ℓ₁.hasFDerivAt (x := q)).neg).add_const T.shift).const_mul
      (1 / 2)).fderiv ((0, (𝔸).frame a k q), 0)
    refine h8.trans ?_
    change 1 / 2 * -(0 : ℝ) = 0
    ring
  have hs := H.slowTrace_reg (hM := hM) (hhi := hhi) (hε₀ := hε₀)
  have hroot := hcst fun k ↦ k.1.1.eps ^ (1 / 2 : ℝ)
  have hsq := hcst fun k ↦ k.1.1.eps ^ 2
  -- The rotations of the mean, twice.
  have h3 (a : Plane) : ∀ k, EqOn ((𝔸).slowRot a (seedTaperMean h.graph.inwardTrace) k)
      (fun q ↦ k.1.1.eps ^ 2 * ((𝔸).slowRot a (H.slowTrace (ε₀ := ε₀)) k q +
        k.1.1.eps ^ (1 / 2 : ℝ) * (𝔸).slowRot a E k q)) ((𝔸).dom k) := by
    intro k q hq
    have h4 := SeedTaperAtlas.slowRot_congr (A := (𝔸)) (G := fun k q ↦ k.1.1.eps ^ 2 *
      ((U k q + H.slowTrace (ε₀ := ε₀) k q) + k.1.1.eps ^ (1 / 2 : ℝ) * E k q))
        (fun k q hq ↦ htr k q hq) a hq
    refine h4.trans ?_
    rw [SeedTaperAtlas.slowRot_const_mul (fun k ↦ k.1.1.eps ^ 2)
      ((hU.add hs).add (hroot.mul hE.reg)) a hq,
      SeedTaperAtlas.slowRot_add (hU.add hs) (hroot.mul hE.reg) a hq,
      SeedTaperAtlas.slowRot_add hU hs a hq, hU₀, zero_add,
      SeedTaperAtlas.slowRot_const_mul (fun k ↦ k.1.1.eps ^ (1 / 2 : ℝ)) hE.reg a hq]
  have h4 (a : Plane) : (𝔸).slowRot a ((𝔸).slowRot a (seedTaperMean h.graph.inwardTrace)) k q =
      k.1.1.eps ^ 2 * ((𝔸).slowRot a ((𝔸).slowRot a (H.slowTrace (ε₀ := ε₀))) k q +
        k.1.1.eps ^ (1 / 2 : ℝ) * (𝔸).slowRot a ((𝔸).slowRot a E) k q) := by
    rw [SeedTaperAtlas.slowRot_congr (h3 a) a hq,
      SeedTaperAtlas.slowRot_const_mul (fun k ↦ k.1.1.eps ^ 2)
        ((key hs a).add (hroot.mul (key hE.reg a))) a hq,
      SeedTaperAtlas.slowRot_add (key hs a) (hroot.mul (key hE.reg a)) a hq,
      SeedTaperAtlas.slowRot_const_mul (fun k ↦ k.1.1.eps ^ (1 / 2 : ℝ)) (key hE.reg a) a hq]
  have h5 : 1 / 2 * ∑ a, (𝔸).slowRot a ((𝔸).slowRot a (seedTaperMean h.graph.inwardTrace)) k q =
      k.1.1.eps ^ 2 * (1 / 2 * ∑ a, (𝔸).slowRot a ((𝔸).slowRot a (H.slowTrace (ε₀ := ε₀))) k q +
        k.1.1.eps ^ (1 / 2 : ℝ) * (1 / 2 * ∑ a, (𝔸).slowRot a ((𝔸).slowRot a E) k q)) := by
    rw [Finset.sum_congr rfl fun a _ ↦ h4 a, ← Finset.mul_sum, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    ring
  have hε := k.1.1.eps_pos
  have h6 : k.1.1.eps ^ (1 / 2 : ℝ) ≤ k.1.1.eps ^ (1 / 256 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hε (H.scales k.1.1).eps_le_one (by norm_num)
  have h7 := h₁ k q hq
  have h8 : |k.1.1.eps ^ (1 / 2 : ℝ) * (1 / 2 * ∑ a, (𝔸).slowRot a ((𝔸).slowRot a E) k q)| ≤
      k.1.1.eps ^ (1 / 256 : ℝ) * C₂ := by
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hε _)]
    exact mul_le_mul h6 (h₂ k y hy α) (abs_nonneg _) (Real.rpow_nonneg hε.le _)
  rw [h5, ← mul_sub, abs_mul, abs_of_pos (pow_pos hε 2)]
  have h9 : ∀ X Y Z : ℝ, |X + Y - Z| ≤ |X - Z| + |Y| := fun X Y Z ↦ by
    have := abs_add_le (X - Z) Y
    rwa [sub_add_eq_add_sub] at this
  have h10 := (h9 _ _ _).trans (add_le_add h7 h8)
  calc _ ≤ k.1.1.eps ^ 2 * (C₁ * k.1.1.eps ^ (1 / 256 : ℝ) + k.1.1.eps ^ (1 / 256 : ℝ) * C₂) :=
        mul_le_mul_of_nonneg_left h10 (sq_nonneg _)
    _ = _ := by ring

end Graph

/-- The final arithmetic of Lemma `sign`. -/
private theorem lower_of_identity {e s A G F c ℓ L E M κ corr div fn μ Cg CF Cc CL CM CE C : ℝ}
    (he : 0 < e) (hes : e ≤ s) (hid : M = 1 / 2 * L + 2 * (e ^ 2 * ℓ) +
      e ^ 2 * (G - 1 / 4 * F + c) + e ^ 3 * E) (hM : |M - e ^ 2 * κ| ≤ CM * e ^ 3)
    (hL : |L - e ^ 2 * corr| ≤ CL * (e ^ 2 * s)) (hG : |G - (A + κ)| ≤ Cg * e)
    (hF : |F - div| ≤ CF * e) (hc : |c - fn| ≤ Cc * e) (hE : |E| ≤ CE) (hCg : 0 ≤ Cg)
    (hCF : 0 ≤ CF) (hCc : 0 ≤ Cc) (hCM : 0 ≤ CM) (hCE : 0 ≤ CE)
    (hmargin : 2 * ℓ + fn + corr / 2 - div / 4 ≤ -μ)
    (hC : C = CM + CL + Cg + CF + Cc + CE) (hsmall : C * s ≤ μ / 2) (hCL : 0 ≤ CL) : μ / 2 ≤ A := by
  have hs : 0 < s := he.trans_le hes
  have he₂ : 0 < e ^ 2 := pow_pos he 2
  have h1 := abs_le.1 hM
  have h2 := abs_le.1 hL
  have h3 := abs_le.1 hG
  have h4 := abs_le.1 hF
  have h5 := abs_le.1 hc
  have h6 := abs_le.1 hE
  -- The identity divided by the square.
  have h7 : e ^ 2 * (κ + CM * e) ≥ e ^ 2 * (1 / 2 * (corr - CL * s) + 2 * ℓ +
      (A + κ - Cg * e) - 1 / 4 * (div + CF * e) + (fn - Cc * e) - e * CE) ∧
      e ^ 2 * (κ - CM * e) ≤ e ^ 2 * (1 / 2 * (corr + CL * s) + 2 * ℓ +
        (A + κ + Cg * e) - 1 / 4 * (div - CF * e) + (fn + Cc * e) + e * CE) := by
    have a₁ := mul_le_mul_of_nonneg_left h3.1 he₂.le
    have a₂ := mul_le_mul_of_nonneg_left h3.2 he₂.le
    have a₃ := mul_le_mul_of_nonneg_left h4.1 he₂.le
    have a₄ := mul_le_mul_of_nonneg_left h4.2 he₂.le
    have a₅ := mul_le_mul_of_nonneg_left h5.1 he₂.le
    have a₆ := mul_le_mul_of_nonneg_left h5.2 he₂.le
    have a₇ := mul_le_mul_of_nonneg_left h6.1 (pow_pos he 3).le
    have a₈ := mul_le_mul_of_nonneg_left h6.2 (pow_pos he 3).le
    constructor
    · linarith only [hid, h1.2, h2.1, a₁, a₄, a₅, a₇]
    · linarith only [hid, h1.1, h2.2, a₂, a₃, a₆, a₈]
  have h8 := le_of_mul_le_mul_left h7.2 he₂
  have b₁ := mul_le_mul_of_nonneg_left hes hCM
  have b₂ := mul_le_mul_of_nonneg_left hes hCg
  have b₃ := mul_le_mul_of_nonneg_left hes hCF
  have b₄ := mul_le_mul_of_nonneg_left hes hCc
  have b₅ := mul_le_mul_of_nonneg_left hes hCE
  have b₆ := mul_nonneg hCL hs.le
  have b₇ := mul_nonneg hCF hs.le
  rw [hC] at hsmall
  linarith only [h8, hmargin, hsmall, b₁, b₂, b₃, b₄, b₅, b₆, b₇]

/-- Lemma 3.10, (3.35): the mean of the normalized tilt at `κ = 1` is bounded below by a positive
constant for all small `ε`, for every odd exponent of the rounding window and at every point of the
sphere. The stage `r = 2 m - 2` of the history is large enough for the residual estimate of order
`ε³`. -/
theorem exists_mean_tiltBase_lower (hd : 0 < d) (hNl : 56033280 ≤ N) (ha : 0 < aStar) {m : ℕ}
    (hm : 4 ≤ m) (hr : r = 2 * m - 2) (hcore : inwardCoreResidualStage 0 3 ≤ r)
    (ho : H.family.atlas.Good H.family.outgoing) :
    ∃ η > (0 : ℝ), ∀ k, k.1.eps < η → ∀ q ∈ H.family.atlas.dom k,
      aStar / ((Λ : ℝ) ^ 2 * N) / 4 ≤ seedTaperMean H.tiltBase k q := by
  have hΛ₀ : (0 : ℝ) < Λ := Nat.cast_pos.2 (zero_lt_four.trans_le hΛ)
  have hN₀ : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hℓ : 0 < seedTaperEll N Λ aStar := by
    unfold seedTaperEll
    positivity
  obtain ⟨κ₀, hκ₀, T, hin, hout, -, hcharge, -, Cg, hCg, hgap⟩ :=
    H.exists_shifted_traces hNl hℓ ho
  obtain ⟨ε₀, hε₀, hε₀', h⟩ := T.exists_small 1 1 one_pos one_pos
  obtain ⟨CM, hCM, η₁, hη₁, hM⟩ := H.exists_mean_graphModel_le h hd hℓ hm hr hcore hκ₀ hin hout
  obtain ⟨CL, hCL, hL⟩ := H.exists_trace_lap_le h hℓ hin hout
  obtain ⟨CF, hCF, hF⟩ := H.exists_fluxMean_le ho
  obtain ⟨Cc, hCc, hc⟩ := H.exists_cubicMean_le hNl ho
  have ht := (H.exists_mean_inwardTrace h hℓ hin hout).1
  obtain ⟨E, hE, hid⟩ := h.exists_mean_model ht fun k q _ ↦ by
    rw [hout]
    exact H.mean_outgoing_zero k q
  obtain ⟨CE, hCE, hEb⟩ := hE.exists_abs_zero_le
  let C := CM + CL + Cg + CF + Cc + CE
  let μ := aStar / ((Λ : ℝ) ^ 2 * N) / 2
  have hμ : 0 < μ := by positivity
  have hsmall : ∀ᶠ e : ℝ in 𝓝[>] 0, C * e ^ (1 / 256 : ℝ) < μ / 2 := by
    have h1 : ContinuousAt (fun e : ℝ ↦ C * e ^ (1 / 256 : ℝ)) 0 :=
      (continuous_const.mul (Real.continuous_rpow_const (by norm_num))).continuousAt
    have h2 : (fun e : ℝ ↦ C * e ^ (1 / 256 : ℝ)) 0 < μ / 2 := by
      beta_reduce
      rw [Real.zero_rpow (by norm_num), mul_zero]
      positivity
    exact nhdsWithin_le_nhds (h1.eventually_lt continuousAt_const h2)
  obtain ⟨η₂, hη₂, hsm⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hsmall
  refine ⟨min ε₀ (min η₁ η₂), lt_min hε₀' (lt_min hη₁ hη₂), fun k hk q hq ↦ ?_⟩
  have hε := k.1.eps_pos
  have hε₁ := (H.scales k.1).eps_le_one
  let k' : {k // H.family.atlas.eps (H.family.atlas.base k) ≤ ε₀} :=
    ⟨k, (hk.trans_le (min_le_left _ _)).le⟩
  let q₀ : Lift := ((0, q.1.2), q.2)
  have hq₀ : q₀ ∈ H.family.atlas.dom k := H.zero_mem_dom hq
  have hq' : q₀ ∈ (SeedTaperAtlas.layer H.family.atlas 1 1 ε₀ one_pos one_pos hε₀).dom k' :=
    ⟨⟨⟨((SeedTaperAtlas.layer H.family.atlas 1 1 ε₀ one_pos one_pos hε₀).lo_lt k').trans
      (by norm_num), one_pos⟩, hq.1.2⟩, mem_univ _⟩
  have i₁ := hid (fun i ↦ i.1.eps ^ 2 * seedTaperEll N Λ aStar) k' q₀ hq'
  have i₂ := hM k' (hk.trans_le ((min_le_right _ _).trans (min_le_left _ _))) q.1.2 hq.1.2 q.2
  have i₃ := hL k' q.1.2 hq.1.2 q.2
  have i₄ := hgap k q₀ hq₀
  have i₅ := hF k q₀ hq₀
  have i₆ := hc k q₀ hq₀
  have i₇ := hEb k' q.1.2 hq.1.2 q.2
  have e₁ : 1 / 2 * ∑ a, (SeedTaperAtlas.layer H.family.atlas 1 1 ε₀ one_pos one_pos hε₀).slowRot a
      (seedTaperMean fun k q ↦ H.family.atlas.traceAt ε₀ (seedTaperDir
        (seedTaperTimeDir H.family.atlas.time) T.outgoing) k q *
          H.family.atlas.traceAt ε₀ (H.family.atlas.rot a T.outgoing) k q) k' q₀ =
      1 / 2 * ∑ a, H.family.atlas.slowRot a (seedTaperMean (H.fluxDensity a)) k q₀ := by
    rw [hout]
    rfl
  have e₂ : seedTaperMean (T.cubic ε₀) k' q₀ = seedTaperMean H.cubicDensity k q₀ := by
    refine congrArg angularMean (funext fun θ ↦ ?_)
    unfold SeedTaperTraces.cubic
    rw [hout, hcharge]
    rfl
  rw [e₁, e₂] at i₁
  have hes : k.1.eps ≤ k.1.eps ^ (1 / 256 : ℝ) := by
    have h1 := Real.rpow_le_rpow_of_exponent_ge hε hε₁ (by norm_num : (1 / 256 : ℝ) ≤ 1)
    rwa [Real.rpow_one] at h1
  have h1 := lower_of_identity (μ := μ) (C := C) hε hes i₁ i₂ i₃ i₄ i₅ i₆ i₇ hCg hCF hCc hCM hCE
    ((H.chart_margin hd ha.le k hq.1.2).trans_eq (by ring)) rfl
    (hsm ⟨hε, hk.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩).le hCL
  refine (le_of_eq ?_).trans h1
  change _ = aStar / ((Λ : ℝ) ^ 2 * N) / 2 / 2
  ring

end SeedTaperHistory

end NLW
