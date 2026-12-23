module

public import NLW.Acoustic.SeedTaperTraces
import NLW.Angular.MeanDerivative
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The traces at `κ = 1` from fewer data

Section 4.1. The charge is the derivative of the outgoing velocity at `κ = 1`, so its angular mean
vanishes. The gap is the angular mean of the normalized tilt of the graph at `κ = 1`, so only its
positive lower bound is needed (Lemma 3.10). Besides class bounds, smoothness and this lower bound,
three identities at `κ = 1` are assumed to leading order: the values, the slopes and the wave
equation (`SeedTaperProfiles`). The function `B₁` is that of Lemma 3.10.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)
local notation "Plane" => Fin 3 × Fin 3

variable {ι K : Type*} {S : SeedTaperAtlas ι K}

/-- The charge: the derivative of the outgoing velocity `∂_Ω Q^out` in the scaled coordinate at `κ =
1`. -/
@[expose] def seedTaperCharge (S : SeedTaperAtlas ι K) (o : K → Lift → ℝ) : K → Lift → ℝ :=
  seedTaperZero (seedTaperDir ((1, 0), 0) (seedTaperDir (seedTaperTimeDir S.time) o))

/-- The normalized tilt at `κ = 1` before the correction `B₁`, in terms of the inward velocity `1 +
ε v`, the outgoing primitive `o`, the difference `a` of the two velocities divided by `ε`, and the
constant `c₀`. -/
@[expose] def seedTaperTiltBase (S : SeedTaperAtlas ι K) (v o a : K → Lift → ℝ) (c₀ : ℝ) (k : K)
    (q : Lift) : ℝ :=
  -a k q - (seedTaperZero o k q + c₀) * seedTaperCharge S o k q + seedTaperZero v k q ^ 2 -
    1 / 4 * (1 / 2 * ∑ a, seedTaperZero (S.rot a o) k q ^ 2)

private theorem zero_mem (hlo : ∀ k, S.lo k = -2) {k : K} {q : Lift} (hq : q ∈ S.dom k) :
    (((0, q.1.2), q.2) : Lift) ∈ S.dom k :=
  ⟨⟨by rw [hlo]; exact ⟨by norm_num, S.hi_pos⟩, hq.1.2⟩, mem_univ _⟩

theorem seedTaperCharge_good {o : K → Lift → ℝ} (ho : S.Good o) :
    S.Good (seedTaperCharge S o) := ho.dirT.dirR.zero_slice

/-- The charge has angular mean zero, since it is a time derivative. -/
theorem seedTaperMean_charge (hlo : ∀ k, S.lo k = -2) {o : K → Lift → ℝ} (ho : S.Good o) {k : K}
    {q : Lift} (hq : q ∈ S.dom k) : seedTaperMean (seedTaperCharge S o) k q = 0 := by
  let h : Angles → ℝ := fun α ↦ seedTaperDir ((1, 0), 0) o k ((0, q.1.2), α)
  let Ω : Angles := (1 / (S.time : ℝ), Real.sqrt 2 / (S.time : ℝ))
  have hm (α : Angles) : (((0, q.1.2), α) : Lift) ∈ S.dom k :=
    ⟨(zero_mem hlo hq).1, mem_univ _⟩
  have hr := ho.dirR.reg
  have hs : ContDiff ℝ 1 h := by
    rw [contDiff_iff_contDiffAt]
    intro α
    exact ((hr.contDiffAt (hm α)).of_le (by simp)).comp α
      (contDiffAt_const.prodMk contDiffAt_id)
  have h1 := angularMean_fderiv_eq_zero hs
    (fun s t ↦ hr.per₁ k _ (zero_mem hlo hq).1 t s)
    (fun s t ↦ hr.per₂ k _ (zero_mem hlo hq).1 s t) Ω
  refine (congrArg angularMean (funext fun α ↦ ?_)).trans h1
  -- The two derivatives commute.
  have hd := ho.reg.contDiffAt (hm α)
  have hD : DifferentiableAt ℝ (fderiv ℝ (o k)) ((0, q.1.2), α) :=
    (hd.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have h2 (d e : Lift) : fderiv ℝ (fun p ↦ fderiv ℝ (o k) p d) ((0, q.1.2), α) e =
      fderiv ℝ (fderiv ℝ (o k)) ((0, q.1.2), α) e d :=
    DFunLike.congr_fun ((ContinuousLinearMap.apply ℝ ℝ d).hasFDerivAt.comp _
      hD.hasFDerivAt).fderiv e
  have h3 : fderiv ℝ h α Ω = fderiv ℝ (fun p ↦ fderiv ℝ (o k) p ((1, 0), 0)) ((0, q.1.2), α)
      (0, Ω) := by
    have h4 : HasFDerivAt (fun α : Angles ↦ (((0, q.1.2), α) : Lift))
        (ContinuousLinearMap.inr ℝ (ℝ × (ℝ × ℝ)) (ℝ × ℝ)) α := hasFDerivAt_prodMk_right _ _
    exact DFunLike.congr_fun
      (((hr.differentiableAt (hm α)).hasFDerivAt.comp α h4).fderiv) Ω
  rw [h3]
  change fderiv ℝ (fun p ↦ fderiv ℝ (o k) p (seedTaperTimeDir S.time)) ((0, q.1.2), α)
    ((1, 0), 0) = _
  rw [h2, h2]
  exact (hd.isSymmSndFDerivAt (by simp)).eq _ _

/-- The data at `κ = 1` which are needed of the inward velocity and of the outgoing
primitive. -/
structure SeedTaperProfiles (S : SeedTaperAtlas ι K) where
  wave : K → Lift → ℝ
  outgoing : K → Lift → ℝ
  inward : K → Lift → ℝ
  value : K → Lift → ℝ
  slope : K → Lift → ℝ
  curvature : K → Lift → ℝ
  /-- The constant `c₀` of the graphs. -/
  shift : ℝ
  lo_eq : ∀ k, S.lo k = -2
  hi_eq : S.hi = 2
  wave_good : S.Good wave
  outgoing_good : S.Good outgoing
  value_good : S.Good value
  slope_good : S.Good slope
  curvature_good : S.Good curvature
  inward_smooth : ∀ k, ∀ q ∈ S.dom k, ContDiffAt ℝ ∞ (inward k)
    ((1 + S.eps (S.base k) * q.1.1, q.1.2), q.2)
  /-- The inward velocity is `R = 1 + ε wave`. -/
  inward_eq : ∀ k, ∀ q ∈ S.dom k, 2 * fderiv ℝ (inward k)
    ((1 + S.eps (S.base k) * q.1.1, q.1.2), q.2) seedTaperNull = 1 + S.eps (S.base k) * wave k q
  value_zero : ∀ k, ∀ q ∈ S.dom k, value k q = seedTaperZero value k q
  /-- The two velocities agree at `κ = 1` to leading order. -/
  value_eq : ∀ k, ∀ q ∈ S.dom k, seedTaperZero wave k q -
    seedTaperZero (seedTaperDir (seedTaperTimeDir S.time) outgoing) k q =
      S.eps (S.base k) * value k q
  /-- The slopes of the two velocities at `κ = 1` differ by one to leading
  order. -/
  slope_eq : ∀ k, ∀ q ∈ S.dom k, seedTaperZero (seedTaperDir ((1, 0), 0) wave) k q =
    -1 + seedTaperCharge S outgoing k q + S.eps (S.base k) * slope k q
  /-- The equation of the waves at `κ = 1`: the angular Laplacian of the
  outgoing primitive is `-4` times the charge to leading order. -/
  curvature_eq : ∀ k, ∀ q ∈ S.dom k,
    -(1 / 4) * (1 / 2 * ∑ a, seedTaperZero (S.rot a (S.rot a outgoing)) k q) =
      seedTaperCharge S outgoing k q + S.eps (S.base k) * curvature k q
  /-- Lemma `sign`: the mean of the normalized tilt at `κ = 1` is bounded below
  by a positive constant. -/
  exists_mean_lower : ∃ c > 0, ∀ k, ∀ q ∈ S.dom k,
    c ≤ seedTaperMean (seedTaperTiltBase S wave outgoing value shift) k q

namespace SeedTaperProfiles

variable (T : SeedTaperProfiles S)

theorem base_good :
    S.Good (seedTaperTiltBase S T.wave T.outgoing T.value T.shift) := by
  have hc := SeedTaperAtlas.Good.const S
  have h1 : S.Good fun k q ↦ seedTaperZero T.wave k q ^ 2 :=
    (T.wave_good.zero_slice.mul T.wave_good.zero_slice).congr fun _ _ _ ↦ sq _
  have h2 (a : Plane) : S.Good fun k q ↦ seedTaperZero (S.rot a T.outgoing) k q ^ 2 :=
    ((T.outgoing_good.rot a).zero_slice.mul (T.outgoing_good.rot a).zero_slice).congr
      fun _ _ _ ↦ sq _
  exact ((T.value_good.neg.sub ((T.outgoing_good.zero_slice.add (hc T.shift)).mul
    (seedTaperCharge_good T.outgoing_good))).add h1).sub ((hc (1 / 4)).mul ((hc (1 / 2)).mul
      (SeedTaperAtlas.Good.sum _ fun a _ ↦ h2 a)))

/-- The normalized tilt at `κ = 1` does not depend on the scaled coordinate. -/
private theorem mean_indep {k : K} {q q' : Lift} (hq : q ∈ S.dom k) (hq' : q' ∈ S.dom k)
    (h : q.1.2 = q'.1.2) :
    seedTaperMean (seedTaperTiltBase S T.wave T.outgoing T.value T.shift) k q =
      seedTaperMean (seedTaperTiltBase S T.wave T.outgoing T.value T.shift) k q' := by
  refine congrArg angularMean (funext fun α ↦ ?_)
  have h1 := T.value_zero k (q.1, α) ⟨hq.1, mem_univ _⟩
  have h2 := T.value_zero k (q'.1, α) ⟨hq'.1, mem_univ _⟩
  simp only [seedTaperTiltBase, seedTaperCharge, seedTaperZero, h1, h2, h]

/-- The gap: the mean of the normalized tilt at `κ = 1`. -/
theorem gap_prop : SeedTaperGap S.toSeedTaperWindow
    (seedTaperMean (seedTaperTiltBase S T.wave T.outgoing T.value T.shift)) := by
  have hg := T.base_good.mean
  refine ⟨hg.1, fun k q hq q' hq' h ↦ T.mean_indep hq hq' h, T.exists_mean_lower, ?_⟩
  obtain ⟨C, hC, b, hb⟩ := (hg.1 0).exists_abs_le
  refine ⟨C * 5 ^ b + 1, by positivity, fun k q hq ↦ ?_⟩
  have h1 : S.wt q ^ b ≤ 5 ^ b := by
    refine pow_le_pow_left₀ (zero_le_one.trans (S.one_le_wt hq)) ?_ _
    have h2 : S.lo k < q.1.1 := hq.1.1.1
    rw [T.lo_eq] at h2
    change 1 + S.hi - q.1.1 ≤ 5
    rw [T.hi_eq]
    linarith only [h2]
  have h2 := (le_abs_self _).trans ((hb k q hq).trans (mul_le_mul_of_nonneg_left h1 hC))
  linarith only [h2]

/-- The traces of Section 4.1 from the reduced data. -/
@[expose] def traces : SeedTaperTraces S where
  wave := T.wave
  outgoing := T.outgoing
  charge := seedTaperCharge S T.outgoing
  gap := seedTaperMean (seedTaperTiltBase S T.wave T.outgoing T.value T.shift)
  inward := T.inward
  value := T.value
  slope := T.slope
  outgoingSlope := fun _ _ ↦ 0
  curvature := T.curvature
  mean := fun _ _ ↦ 0
  shift := T.shift
  lo_eq := T.lo_eq
  hi_eq := T.hi_eq
  wave_good := T.wave_good
  outgoing_good := T.outgoing_good
  charge_good := seedTaperCharge_good T.outgoing_good
  value_good := T.value_good
  slope_good := T.slope_good
  outgoingSlope_good := SeedTaperAtlas.Good.const S 0
  curvature_good := T.curvature_good
  mean_good := SeedTaperAtlas.Good.const S 0
  gap_prop := T.gap_prop
  gap_global := T.base_good.mean.2
  charge_mean k q hq := seedTaperMean_charge T.lo_eq T.outgoing_good hq
  inward_smooth := T.inward_smooth
  inward_eq := T.inward_eq
  value_eq := T.value_eq
  slope_eq := T.slope_eq
  outgoingSlope_eq k q hq := by rw [mul_zero, add_zero]; rfl
  curvature_eq := T.curvature_eq
  mean_eq k q hq := by rw [mul_zero, add_zero]; rfl
  charge_zero _ _ _ := rfl
  gap_zero k q hq := T.gap_prop.indep k _ hq _ (by
    exact ⟨⟨by rw [T.lo_eq]; exact ⟨by norm_num, S.hi_pos⟩, hq.1.2⟩, mem_univ _⟩) rfl
  value_zero := T.value_zero

end SeedTaperProfiles

end NLW
