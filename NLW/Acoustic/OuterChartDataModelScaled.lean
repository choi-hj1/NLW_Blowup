module

public import NLW.Acoustic.SeedTaperResidual
public import NLW.Acoustic.SeedTaperChain
public import NLW.Acoustic.SeedTaperCompose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The model residual near `κ = 1`

Section 3.3, (3.16). For `κ = 1 + ε x` the residual of the model equation is written with the scaled
velocity `(R - 1)/ε` and with the correction of the potential divided by `ε²`. If these times `ε`
belong to the class, the velocity is at least `1/2` and the constant term is bounded, then `ε²`
times the residual belongs to the class.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)

/-- The point `κ = 1 + ε x` of the layer coordinates. -/
@[expose] def outerChartNearPoint (e : ℝ) (q : Lift) : Lift := ((1 + e * q.1.1, q.1.2), q.2)

private def nearDir (e : ℝ) : Lift →L[ℝ] Lift :=
  ((e • ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp
    (ContinuousLinearMap.fst ℝ (ℝ × (ℝ × ℝ)) (ℝ × ℝ)))).prod
      ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
        (ContinuousLinearMap.fst ℝ (ℝ × (ℝ × ℝ)) (ℝ × ℝ)))).prod
          (ContinuousLinearMap.snd ℝ (ℝ × (ℝ × ℝ)) (ℝ × ℝ))

private theorem near_hasFDerivAt (e : ℝ) (q : Lift) :
    HasFDerivAt (outerChartNearPoint e) (nearDir e) q := by
  have h₁ : outerChartNearPoint e = fun q ↦ nearDir e q + ((1, 0), 0) :=
    funext fun q ↦ Prod.ext (Prod.ext (add_comm _ _) (add_zero _).symm) (add_zero _).symm
  rw [h₁]
  exact (nearDir e).hasFDerivAt.add_const _

/-- The chain rule at `κ = 1 + ε x`. -/
private theorem fderiv_near {e : ℝ} {F S : Lift → ℝ} {q : Lift}
    (hF : DifferentiableAt ℝ F (outerChartNearPoint e q)) (hS : S =ᶠ[𝓝 q] F ∘ outerChartNearPoint e)
    (v : Lift) : fderiv ℝ S q v = fderiv ℝ F (outerChartNearPoint e q) (nearDir e v) := by
  rw [hS.fderiv_eq, (hF.hasFDerivAt.comp q (near_hasFDerivAt e q)).fderiv]
  rfl

variable {ι K : Type*} {A : SeedTaperAtlas ι K} {G corr wave : K → Lift → ℝ} {ρ : K → ℝ → ℝ}

/-- Scaled rotations at `κ = 1 + ε x`. -/
private theorem rot_near {F S : K → Lift → ℝ} {k : K} {q : Lift}
    (hF : DifferentiableAt ℝ (F k) (outerChartNearPoint (A.eps (A.base k)) q))
    (hS : S k =ᶠ[𝓝 q] F k ∘ outerChartNearPoint (A.eps (A.base k))) (a : Fin 3 × Fin 3) :
    A.rot a F k (outerChartNearPoint (A.eps (A.base k)) q) = A.rot a S k q := by
  have h₁ := fderiv_near hF hS (A.rotDir a k q)
  have h₂ : nearDir (A.eps (A.base k)) (A.rotDir a k q) = A.rotDir a k q :=
    Prod.ext (Prod.ext (mul_zero _) rfl) rfl
  rw [h₂] at h₁
  exact h₁.symm

/-- The rotations of a function of the radius plus a small multiple of the correction. -/
private theorem rot_radial {S : K → Lift → ℝ}
    (hρ : ∀ k, ∀ q ∈ A.dom k, DifferentiableAt ℝ (ρ k) q.1.1)
    (hcorr : SeedTaperReg A.toSeedTaperWindow corr)
    (hS : ∀ k, ∀ q ∈ A.dom k, S k q = ρ k q.1.1 + A.eps (A.base k) ^ 2 * corr k q)
    (a : Fin 3 × Fin 3) {k : K} {q : Lift} (hq : q ∈ A.dom k) :
    A.rot a S k q = A.eps (A.base k) ^ 2 * A.rot a corr k q := by
  let X : Lift →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp
    (ContinuousLinearMap.fst ℝ (ℝ × (ℝ × ℝ)) (ℝ × ℝ))
  have h₁ : HasFDerivAt (fun q : Lift ↦ ρ k q.1.1) ((fderiv ℝ (ρ k) q.1.1).comp X) q :=
    HasFDerivAt.comp (g := ρ k) q (hρ k q hq).hasFDerivAt X.hasFDerivAt
  have h₂ := h₁.add ((hcorr.differentiableAt hq).hasFDerivAt.const_mul (A.eps (A.base k) ^ 2))
  have h₃ : S k =ᶠ[𝓝 q] fun q ↦ ρ k q.1.1 + A.eps (A.base k) ^ 2 * corr k q := by
    filter_upwards [(A.isOpen_dom k).mem_nhds hq] with p hp using hS k p hp
  change fderiv ℝ (S k) q (A.rotDir a k q) = _
  rw [h₃.fderiv_eq]
  refine (DFunLike.congr_fun h₂.fderiv _).trans ?_
  change fderiv ℝ (ρ k) q.1.1 0 + A.eps (A.base k) ^ 2 * fderiv ℝ (corr k) q (A.rotDir a k q) = _
  rw [map_zero, zero_add]
  rfl

/-- The velocity at `κ = 1 + ε x` of a function of the radius plus `ε²` times a correction. -/
theorem outerChart_velocity_near {g : K → ℝ → ℝ} (hcorr : SeedTaperReg A.toSeedTaperWindow corr)
    (h₁ : ∀ k, ∀ q ∈ A.dom k, G k (outerChartNearPoint (A.eps (A.base k)) q) =
      g k (1 + A.eps (A.base k) * q.1.1) + A.eps (A.base k) ^ 2 * corr k q) {k : K} {q : Lift}
    (hq : q ∈ A.dom k) (hG : ContDiffAt ℝ ∞ (G k) (outerChartNearPoint (A.eps (A.base k)) q)) {v : ℝ}
    (hg : HasDerivAt (g k) v (1 + A.eps (A.base k) * q.1.1)) :
    2 * fderiv ℝ (G k) (outerChartNearPoint (A.eps (A.base k)) q) seedTaperNull =
      2 * v + 2 * A.eps (A.base k) * seedTaperDir seedTaperNull corr k q := by
  let e := A.eps (A.base k)
  have he : e ≠ 0 := (A.eps_pos _).ne'
  let X : Lift →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp
    (ContinuousLinearMap.fst ℝ (ℝ × (ℝ × ℝ)) (ℝ × ℝ))
  have h₂ : HasFDerivAt (fun q : Lift ↦ 1 + e * q.1.1) (e • X) q :=
    (X.hasFDerivAt.const_mul e).const_add 1
  have h₃ := (hg.comp_hasFDerivAt q h₂).add
    ((hcorr.differentiableAt hq).hasFDerivAt.const_mul (e ^ 2))
  have h₄ : (fun q : Lift ↦ g k (1 + e * q.1.1) + e ^ 2 * corr k q) =ᶠ[𝓝 q]
      G k ∘ outerChartNearPoint e := by
    filter_upwards [(A.isOpen_dom k).mem_nhds hq] with p hp using (h₁ k p hp).symm
  have h₅ := fderiv_near (hG.differentiableAt (by simp)) h₄ seedTaperNull
  have h₆ : nearDir e seedTaperNull = e • seedTaperNull :=
    Prod.ext (Prod.ext rfl (smul_zero e).symm) (smul_zero e).symm
  rw [h₆, map_smul, smul_eq_mul] at h₅
  have h₇ := (DFunLike.congr_fun h₃.fderiv seedTaperNull).symm.trans h₅
  change v * (e * 1) + e ^ 2 * seedTaperDir seedTaperNull corr k q =
    e * fderiv ℝ (G k) (outerChartNearPoint e q) seedTaperNull at h₇
  apply mul_left_cancel₀ he
  change e * (2 * fderiv ℝ (G k) (outerChartNearPoint e q) seedTaperNull) =
    e * (2 * v + 2 * e * seedTaperDir seedTaperNull corr k q)
  linear_combination -2 * h₇

/-- The model residual at `κ = 1 + ε x` in terms of the scaled velocity `wave` and the correction
`corr` of the potential. -/
theorem outerChart_model_near (L : ι → ℝ)
    (hG : ∀ k, ∀ q ∈ A.dom k, ContDiffAt ℝ ∞ (G k) (outerChartNearPoint (A.eps (A.base k)) q))
    (hρ : ∀ k, ∀ q ∈ A.dom k, DifferentiableAt ℝ (ρ k) q.1.1)
    (hcorr : SeedTaperReg A.toSeedTaperWindow corr) (hwave : SeedTaperReg A.toSeedTaperWindow wave)
    (h₁ : ∀ k, ∀ q ∈ A.dom k, G k (outerChartNearPoint (A.eps (A.base k)) q) =
      ρ k q.1.1 + A.eps (A.base k) ^ 2 * corr k q)
    (h₂ : ∀ k, ∀ q ∈ A.dom k, 2 * fderiv ℝ (G k) (outerChartNearPoint (A.eps (A.base k)) q)
      seedTaperNull = 1 + A.eps (A.base k) * wave k q) {k : K} {q : Lift} (hq : q ∈ A.dom k) :
    A.model L G k (outerChartNearPoint (A.eps (A.base k)) q) =
      seedTaperDir (seedTaperTimeDir A.time) wave k q +
        (1 + A.eps (A.base k) * q.1.1 - 1 / (1 + A.eps (A.base k) * wave k q)) *
          seedTaperDir seedTaperNull wave k q +
            1 / 2 * (1 / 2 * ∑ a, A.rot a (A.rot a corr) k q) + 2 * L (A.base k) := by
  let e := A.eps (A.base k)
  have he : e ≠ 0 := (A.eps_pos _).ne'
  let R : Lift → ℝ := fun p ↦ 2 * fderiv ℝ (G k) p seedTaperNull
  have hR : DifferentiableAt ℝ R (outerChartNearPoint e q) :=
    (contDiffAt_const.mul (((hG k q hq).fderiv_right (m := ∞) (by simp)).clm_apply
      contDiffAt_const)).differentiableAt (by simp)
  have hRe : (fun q ↦ 1 + e * wave k q) =ᶠ[𝓝 q] R ∘ outerChartNearPoint e := by
    filter_upwards [(A.isOpen_dom k).mem_nhds hq] with p hp using (h₂ k p hp).symm
  have hw (v : Lift) : e * seedTaperDir v wave k q =
      fderiv ℝ R (outerChartNearPoint e q) (nearDir e v) := by
    rw [← fderiv_near hR hRe v]
    exact (DFunLike.congr_fun (((hwave.differentiableAt hq).hasFDerivAt.const_mul e).const_add
      1).fderiv v).symm
  have ht : fderiv ℝ R (outerChartNearPoint e q) (seedTaperTimeDir A.time) / e =
      seedTaperDir (seedTaperTimeDir A.time) wave k q := by
    have h₃ := hw (seedTaperTimeDir A.time)
    have h₄ : nearDir e (seedTaperTimeDir A.time) = seedTaperTimeDir A.time :=
      Prod.ext (Prod.ext (mul_zero _) rfl) rfl
    rw [h₄] at h₃
    rw [← h₃, mul_div_cancel_left₀ _ he]
  have hn : fderiv ℝ R (outerChartNearPoint e q) seedTaperNull = seedTaperDir seedTaperNull wave k q := by
    have h₃ := hw seedTaperNull
    have h₄ : nearDir e seedTaperNull = e • seedTaperNull :=
      Prod.ext (Prod.ext rfl (smul_zero e).symm) (smul_zero e).symm
    rw [h₄, map_smul, smul_eq_mul] at h₃
    exact (mul_left_cancel₀ he h₃).symm
  -- The rotations.
  let S : K → Lift → ℝ := fun k q ↦ G k (outerChartNearPoint (A.eps (A.base k)) q)
  have hr (a : Fin 3 × Fin 3) : A.rot a (A.rot a G) k (outerChartNearPoint e q) =
      e ^ 2 * A.rot a (A.rot a corr) k q := by
    have h₃ : A.rot a S k =ᶠ[𝓝 q] A.rot a G k ∘ outerChartNearPoint e := by
      filter_upwards [(A.isOpen_dom k).mem_nhds hq] with p hp
      exact (rot_near (S := S) ((hG k p hp).differentiableAt (by simp)) (.refl _ _) a).symm
    have h₄ : DifferentiableAt ℝ (A.rot a G k) (outerChartNearPoint e q) :=
      (SeedTaperAtlas.contDiffAt_rot (hG k q hq) hq.1.2 a).differentiableAt (by simp)
    refine (rot_near (F := A.rot a G) (S := A.rot a S) h₄ h₃ a).trans ?_
    have h₅ : A.rot a S k =ᶠ[𝓝 q] fun q ↦ e ^ 2 * A.rot a corr k q := by
      filter_upwards [(A.isOpen_dom k).mem_nhds hq] with p hp
      exact rot_radial hρ hcorr h₁ a hp
    have h₆ : DifferentiableAt ℝ (A.rot a corr k) q :=
      (SeedTaperAtlas.contDiffAt_rot (hcorr.contDiffAt hq) hq.1.2 a).differentiableAt (by simp)
    change fderiv ℝ (A.rot a S k) q (A.rotDir a k q) = _
    rw [h₅.fderiv_eq, fderiv_const_mul h₆]
    rfl
  have h₆ : R (outerChartNearPoint e q) = 1 + e * wave k q := h₂ k q hq
  change fderiv ℝ R (outerChartNearPoint e q) (seedTaperTimeDir A.time) / e +
    (1 + e * q.1.1 - 1 / R (outerChartNearPoint e q)) * fderiv ℝ R (outerChartNearPoint e q) seedTaperNull +
      1 / (2 * e ^ 2) * (1 / 2 * ∑ a, A.rot a (A.rot a G) k (outerChartNearPoint e q)) +
        2 * L (A.base k) = _
  rw [ht, hn, h₆, Finset.sum_congr rfl fun a _ ↦ hr a, ← Finset.mul_sum]
  have h₇ : 1 / (2 * e ^ 2) * (1 / 2 * (e ^ 2 * ∑ a, A.rot a (A.rot a corr) k q)) =
      1 / 2 * (1 / 2 * ∑ a, A.rot a (A.rot a corr) k q) := by
    field_simp
  rw [h₇]

/-- `ε²` times the model residual at `κ = 1 + ε x` is a function of the class if the scaled velocity
and the correction times `ε` are, the velocity is at least `1/2` and the constant term is bounded.
The potential is a function of the radius plus `ε²` times the correction. -/
theorem outerChart_model_near_good {L : ι → ℝ} {B : ℝ} (hL : ∀ i, |L i| ≤ B)
    (hG : ∀ k, ∀ q ∈ A.dom k, ContDiffAt ℝ ∞ (G k) (outerChartNearPoint (A.eps (A.base k)) q))
    (hρ : ∀ k, ∀ q ∈ A.dom k, DifferentiableAt ℝ (ρ k) q.1.1)
    (hcorr : SeedTaperReg A.toSeedTaperWindow corr) (hwave : SeedTaperReg A.toSeedTaperWindow wave)
    (h₁ : ∀ k, ∀ q ∈ A.dom k, G k (outerChartNearPoint (A.eps (A.base k)) q) =
      ρ k q.1.1 + A.eps (A.base k) ^ 2 * corr k q)
    (h₂ : ∀ k, ∀ q ∈ A.dom k, 2 * fderiv ℝ (G k) (outerChartNearPoint (A.eps (A.base k)) q)
      seedTaperNull = 1 + A.eps (A.base k) * wave k q)
    (hc : A.Good fun k q ↦ A.eps (A.base k) * corr k q)
    (hw : A.Good fun k q ↦ A.eps (A.base k) * wave k q)
    (hlow : ∀ k, ∀ q ∈ A.dom k, 1 / 2 ≤ 1 + A.eps (A.base k) * wave k q) :
    A.Good fun k q ↦ A.eps (A.base k) ^ 2 *
      A.model L G k (outerChartNearPoint (A.eps (A.base k)) q) := by
  have hone (c : ℝ) := SeedTaperAtlas.Good.const A c
  have he := SeedTaperAtlas.Good.eps A
  have hLc : A.Good fun (k : K) (_ : Lift) ↦ L (A.base k) :=
    ⟨seedTaperClass_const (C := B) fun k ↦ hL (A.base k), A.global_const L⟩
  have hinv := ((hone 1).add hw).inv (by norm_num : (0 : ℝ) < 1 / 2) hlow
  have hnull : A.Good (seedTaperDir seedTaperNull fun k q ↦ A.eps (A.base k) * wave k q) := hw.dirR
  have hrot : A.Good fun k q ↦ ∑ a, A.rot a (A.rot a fun k q ↦
      A.eps (A.base k) * corr k q) k q :=
    SeedTaperAtlas.Good.sum _ fun a _ ↦ (hc.rot a).rot a
  refine ((((he.mul hw.dirT).add ((((hone 1).add (he.mul A.good_radius)).sub hinv).mul
    (he.mul hnull))).add ((he.mul (hone (1 / 4))).mul hrot)).add
      ((he.mul he).mul ((hone 2).mul hLc))).congr fun k q hq ↦ ?_
  dsimp only
  rw [outerChart_model_near L hG hρ hcorr hwave h₁ h₂ hq,
    seedTaperDir_const_mul hwave (fun k ↦ A.eps (A.base k)) _ hq,
    seedTaperDir_const_mul hwave (fun k ↦ A.eps (A.base k)) _ hq]
  have h₃ (a : Fin 3 × Fin 3) : A.rot a (A.rot a fun k q ↦ A.eps (A.base k) * corr k q) k q =
      A.eps (A.base k) * A.rot a (A.rot a corr) k q := by
    have h₄ (F : K → Lift → ℝ) (k : K) (p : Lift) (hF : DifferentiableAt ℝ (F k) p) :
        A.rot a (fun k q ↦ A.eps (A.base k) * F k q) k p = A.eps (A.base k) * A.rot a F k p :=
      DFunLike.congr_fun (fderiv_const_mul hF _) _
    have h₅ := SeedTaperAtlas.rot_congr (A := A) (fun k p hp ↦
      h₄ corr k p (hcorr.differentiableAt hp)) a k hq
    exact h₅.trans (h₄ (A.rot a corr) k q ((SeedTaperAtlas.contDiffAt_rot
      (hcorr.contDiffAt hq) hq.1.2 a).differentiableAt (by simp)))
  rw [Finset.sum_congr rfl fun a _ ↦ h₃ a, ← Finset.mul_sum, one_div]
  ring

end NLW
