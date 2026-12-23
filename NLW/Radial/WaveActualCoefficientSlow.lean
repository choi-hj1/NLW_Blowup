module

public import NLW.Radial.WaveActualCoefficientFast
public import NLW.Angular.InwardGraphJetBudget

import all NLW.Angular.InwardGraphJetBudget
import all NLW.Angular.InwardSpherePatch
import NLW.Angular.InverseWords
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The slow part and the cutoffs of the charts in the scaled variables

Section 3.4, (3.30) and Section 6.1. The slow part `∑ ε^(j+2) Ḡ_j` of the correction has, given
bounds of the `Ḡ_j`, derivatives of order `ε² D₁²` in the variables `(x, R y, θ)` at the points of
the sphere, and its derivative in `x` gains another `ε`. The cutoff of a chart has bounded
derivatives and does not depend on `x`.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

variable {a aStar J D d : ℝ} {N Λ : ℕ}

/-- The linear part of the change from the scaled to the physical variables. -/
private noncomputable def physical (ε : ℝ) : InwardSpherePoint →L[ℝ] InwardSpherePoint :=
  (ε • ContinuousLinearMap.fst ℝ ℝ (Space × (ℝ × ℝ))).prod
    ((ε • (ContinuousLinearMap.fst ℝ Space (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ _)).prod
      ((ContinuousLinearMap.snd ℝ Space (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ _)))

private theorem physical_apply (ε : ℝ) (w : InwardSpherePoint) :
    physical ε w + (1, 0, 0) = waveActualPhysical ε w := by
  change ((ε * w.1 + 1, ε • w.2.1 + 0, w.2.2 + 0) : InwardSpherePoint) = _
  rw [add_zero, add_zero, add_comm]
  rfl

private theorem norm_physical_le {ε : ℝ} (hε : |ε| ≤ 1) : ‖physical ε‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => ?_
  rw [one_mul]
  have h₁ {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {g : G} (hg : ‖g‖ ≤ ‖w‖) :
      ‖ε • g‖ ≤ ‖w‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) hε).trans hg
  exact max_le (h₁ (norm_fst_le w)) (max_le (h₁ ((norm_fst_le w.2).trans (norm_snd_le w)))
    ((norm_snd_le w.2).trans (norm_snd_le w)))

/-- A function of the physical variables in the scaled variables. -/
theorem WaveActualJet.comp_physical {n : ℕ} {f : InwardSpherePoint → ℝ} {B ε : ℝ} (hε : |ε| ≤ 1)
    {w : InwardSpherePoint} (hf : WaveActualJet n f (waveActualPhysical ε w) B) :
    WaveActualJet n (fun w => f (waveActualPhysical ε w)) w B := by
  have h := WaveActualJet.comp_affine (T := physical ε) (c := (1, 0, 0)) (B := 1) (n := n) (w := w)
    (f := f) (A := B) (g := fun w => f (waveActualPhysical ε w)) le_rfl (norm_physical_le hε)
    (by rwa [physical_apply]) (Eventually.of_forall fun w => (congrArg f (physical_apply ε w)).symm)
  rwa [one_pow, one_mul] at h

theorem continuous_waveActualPhysical (ε : ℝ) : Continuous (waveActualPhysical ε) := by
  have h : waveActualPhysical ε = fun w => physical ε w + (1, 0, 0) :=
    funext fun w => (physical_apply ε w).symm
  rw [h]
  exact (physical ε).continuous.add continuous_const

/-- The derivative in `x` gains a factor `ε` over the derivative in `κ`. -/
theorem waveActualRadial_comp_physical {f : InwardSpherePoint → ℝ} {ε : ℝ} {w : InwardSpherePoint}
    (hf : DifferentiableAt ℝ f (waveActualPhysical ε w)) :
    waveActualRadial (fun w => f (waveActualPhysical ε w)) w =
      ε * waveActualRadial f (waveActualPhysical ε w) := by
  have h₁ : HasFDerivAt (waveActualPhysical ε) (physical ε) w := by
    have h := (physical ε).hasFDerivAt (x := w) |>.add_const (1, 0, 0)
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun w => (physical_apply ε w).symm)
  have h₂ := (hf.hasFDerivAt.comp w h₁).fderiv
  change fderiv ℝ (f ∘ waveActualPhysical ε) w (1, 0, 0) = _
  rw [h₂]
  have h₃ : physical ε (1, 0, 0) = ε • ((1, 0, 0) : InwardSpherePoint) := by
    change ((ε * 1, ε • (0 : Space), (0 : ℝ × ℝ)) : InwardSpherePoint) = (ε * 1, ε • 0, ε • 0)
    rw [smul_zero, smul_zero]
  change fderiv ℝ f (waveActualPhysical ε w) (physical ε (1, 0, 0)) = _
  rw [h₃, map_smul, smul_eq_mul]
  rfl

theorem WaveActualJet.radial_comp_physical {n : ℕ} {f : InwardSpherePoint → ℝ} {B ε : ℝ}
    (hε : |ε| ≤ 1) {w : InwardSpherePoint}
    (hf : WaveActualJet (n + 1) f (waveActualPhysical ε w) B) :
    WaveActualJet n (waveActualRadial fun w => f (waveActualPhysical ε w)) w
      (|ε| * (2 ^ n * B)) := by
  refine ((hf.radial.comp_physical hε).const_mul ε).congr ?_
  filter_upwards [(continuous_waveActualPhysical ε).continuousAt.eventually hf.1] with w hw
  exact waveActualRadial_comp_physical (hw.differentiableAt (by simp))

/-- A stage whose slow functions are multiplied by constants. -/
private noncomputable def scaledStage {n : ℕ} (S : InwardSequenceStage a (fun _ : Unit ↦ n))
    (c : ℕ → ℝ) : InwardSequenceStage a (fun _ : Unit ↦ n) where
  fast := S.fast
  slow := fun u j => ⟨fun z => c j * (S.slow u j).value z, contDiffOn_const.mul (S.slow u j).smooth⟩

private theorem physicalSlow_scaledStage (P : InwardPacketData N Λ aStar J D d)
    (S : InwardSequenceStage a (fun _ : Unit ↦ P.count)) (r : ℕ) (ε : ℝ) :
    (scaledStage S fun j => ε ^ (j + 2)).physicalSlow P r 1 = S.physicalSlow P r ε := by
  funext z
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [one_pow, one_mul]
  change (1 - _) * (ε ^ (j + 2) * _) = ε ^ (j + 2) * ((1 - _) * _)
  exact mul_left_comm _ _ _

/-- Section 3.4, (3.30), the slow part in the scaled variables. Given the bounds `B D₁^(8j+2)` of
the slow functions `Ḡ_j`, on the sphere the derivatives of order at most `m + 1` of `∑ ε^(j+2) Ḡ_j`
are at most `C B ε² D₁²`, and those of order at most `m` of its derivative in `x` are at most `C B
ε³ D₁²`. The constant `C` depends on `m` and `M` only. -/
theorem exists_waveActual_slow (m M : ℕ) : ∃ C ≥ (0 : ℝ), ∀ {a aStar J D d : ℝ} {N Λ : ℕ}
    (P : InwardPacketData N Λ aStar J D d) (S : InwardSequenceStage a (fun _ : Unit ↦ P.count))
    {B : ℝ}, 0 ≤ B → ∀ {r : ℕ}, r ≤ M → ∀ {ε D₁ : ℝ}, 0 < ε → ε ≤ 1 → 1 ≤ D₁ → ε * D₁ ^ 8 ≤ 1 →
    (∀ j ≤ r, ∀ l (w : List (Fin 3 × Fin 3)), l + w.length ≤ m + 1 → ∀ t ≥ a, ∀ y : UnitSphere,
      |scaledSphereWord J w (fun x ↦ iteratedDerivWithin l (fun s ↦ (S.slow () j).value (s, x))
        (Ici a) t) y| ≤ B * D₁ ^ (8 * j + 2)) →
    ∀ {w : InwardSpherePoint} (y : UnitSphere), a < waveActualKappa ε w →
      ε • w.2.1 = J • (y : Space) →
      WaveActualJet (m + 1) (fun w => S.physicalSlow P r ε (waveActualPhysical ε w)) w
        (C * B * (ε ^ 2 * D₁ ^ 2)) ∧
      WaveActualJet m (waveActualRadial fun w => S.physicalSlow P r ε (waveActualPhysical ε w)) w
        (C * B * (ε ^ 3 * D₁ ^ 2)) := by
  obtain ⟨T, hT, h⟩ := InwardSequenceStage.exists_physicalSlow_jet_bound (m + 1)
  refine ⟨2 ^ m * ((M + 1 : ℝ) * T), by positivity, ?_⟩
  intro a aStar J D d N Λ P S B hB r hr ε D₁ hε hε₁ hD hsmall hb w y hw hy
  have hD₀ : 0 ≤ D₁ := zero_le_one.trans hD
  have hwords : ∀ j ≤ r, ∀ l (v : List (Fin 3 × Fin 3)), l + v.length ≤ m + 1 → ∀ t ≥ a,
      ∀ y : UnitSphere, |scaledSphereWord J v (fun x ↦ iteratedDerivWithin l
        (fun s ↦ ((scaledStage S fun j => ε ^ (j + 2)).slow () j).value (s, x)) (Ici a) t) y| ≤
          B * (ε ^ 2 * D₁ ^ 2) := by
    intro j hj l v hlv t ht y
    have h₁ : (fun x : UnitSphere ↦ iteratedDerivWithin l
        (fun s ↦ ((scaledStage S fun j => ε ^ (j + 2)).slow () j).value (s, x)) (Ici a) t) =
        fun x : UnitSphere => ε ^ (j + 2) * iteratedDerivWithin l
          (fun s ↦ (S.slow () j).value (s, x)) (Ici a) t :=
      funext fun x => iteratedDerivWithin_const_mul_field _ _
    rw [h₁, scaledSphereWord_const_mul, abs_mul, abs_of_pos (pow_pos hε _)]
    calc
      _ ≤ ε ^ (j + 2) * (B * D₁ ^ (8 * j + 2)) :=
        mul_le_mul_of_nonneg_left (hb j hj l v hlv t ht y) (pow_nonneg hε.le _)
      _ = (ε * D₁ ^ 8) ^ j * (B * (ε ^ 2 * D₁ ^ 2)) := by
        rw [mul_pow, ← pow_mul, pow_add, pow_add]
        ring
      _ ≤ _ := mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by positivity) hsmall)
  have hz : waveActualPhysical ε w = (waveActualKappa ε w, J • (y : Space), w.2.2) := by
    rw [waveActualPhysical, hy]
  have hs := P.radius_ge_one
  have hnb (z : InwardSpherePoint) (hz : a < z.1) : inwardSphereDomain a ∈ 𝓝 z :=
    prod_mem_nhds (Ici_mem_nhds hz) univ_mem
  have hsm := InwardSequenceStage.contDiffOn_physicalSlow P S r ε
  have hjet : WaveActualJet (m + 1) (S.physicalSlow P r ε) (waveActualPhysical ε w)
      ((M + 1 : ℝ) * T * (B * (ε ^ 2 * D₁ ^ 2))) := by
    refine ⟨?_, fun k hk => ?_⟩
    · have hc : ∀ᶠ z : InwardSpherePoint in 𝓝 (waveActualPhysical ε w), a < z.1 :=
        continuous_fst.continuousAt.eventually (Ioi_mem_nhds hw)
      exact hc.mono fun z hz => hsm.contDiffAt (hnb z hz)
    · have h₁ := h P (scaledStage S fun j => ε ^ (j + 2)) (B := B * (ε ^ 2 * D₁ ^ 2))
        (by positivity) r 1 (by simp) hwords k hk (waveActualKappa ε w) hw.le y w.2.2
      rw [physicalSlow_scaledStage, ← hz, iteratedFDerivWithin_eq_iteratedFDeriv
        (uniqueDiffOn_inwardSphereDomain a) ((hsm.contDiffAt (hnb _ hw)).of_le (by simp))
          (show waveActualPhysical ε w ∈ inwardSphereDomain a from ⟨hw.le, mem_univ _⟩)] at h₁
      refine h₁.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hT)
        (by positivity))
      exact add_le_add_left (Nat.cast_le.2 hr) 1
  have hε' : |ε| ≤ 1 := by rwa [abs_of_pos hε]
  have h2 : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ one_le_two
  constructor
  · refine (hjet.comp_physical hε').mono ?_
    calc
      _ = 1 * ((M + 1 : ℝ) * T * (B * (ε ^ 2 * D₁ ^ 2))) := (one_mul _).symm
      _ ≤ 2 ^ m * ((M + 1 : ℝ) * T * (B * (ε ^ 2 * D₁ ^ 2))) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = _ := by ring
  · refine (hjet.radial_comp_physical hε').mono (le_of_eq ?_)
    rw [abs_of_pos hε]
    ring

/-- A function which does not depend on the first variable. -/
theorem waveActualRadial_eq_zero {f : InwardSpherePoint → ℝ} {w : InwardSpherePoint}
    (hf : DifferentiableAt ℝ f w) (h : ∀ x : ℝ, f (x, w.2) = f w) : waveActualRadial f w = 0 := by
  have h₁ : HasDerivAt (fun x : ℝ => ((x, w.2) : InwardSpherePoint)) (1, 0, 0) w.1 :=
    (hasDerivAt_id' w.1).prodMk (hasDerivAt_const w.1 w.2)
  have h₂ : HasDerivAt (fun x : ℝ => f (x, w.2)) (waveActualRadial f w) w.1 :=
    HasFDerivAt.comp_hasDerivAt w.1 (l := f) (l' := fderiv ℝ f w)
      (f := fun x : ℝ => ((x, w.2) : InwardSpherePoint)) hf.hasFDerivAt h₁
  rw [funext h] at h₂
  exact h₂.unique (hasDerivAt_const w.1 (f w))

/-- The cutoff of a chart in the scaled variables: `|y - c| ≤ 3 D` is the plateau and
`|y - c| < 4 D` the support, in the physical variable `y`. -/
@[expose] noncomputable def waveActualCutoff (D : ℝ) (hD : 0 < D) (c : Space) (ε : ℝ)
    (w : InwardSpherePoint) : ℝ :=
  radialCutoff (show 0 < 3 * D by positivity) (show 3 * D < 4 * D by linarith) (ε • w.2.1 - c)

/-- The derivatives of the cutoff of a chart in the scaled variables. -/
theorem exists_waveActualCutoff_jets (n : ℕ) : ∃ C ≥ (0 : ℝ), ∀ {D : ℝ} (hD : 1 ≤ D) (c : Space)
    {ε : ℝ}, |ε| ≤ 1 → ∀ w : InwardSpherePoint,
      WaveActualJet n (waveActualCutoff D (zero_lt_one.trans_le hD) c ε) w C ∧
      ∀ᶠ w in 𝓝 w, waveActualRadial (waveActualCutoff D (zero_lt_one.trans_le hD) c ε) w = 0 := by
  obtain ⟨C, hC, h⟩ := exists_physicalCutoff_jet_bound n
  refine ⟨C, hC, fun {D} hD c {ε} hε w => ?_⟩
  let z := waveActualPhysical ε w
  have hs := contDiff_physicalCutoff (zero_lt_one.trans_le hD) c
  have h₁ : WaveActualJet n (physicalCutoff (zero_lt_one.trans_le hD) c) z C := by
    refine ⟨Eventually.of_forall fun v => hs.contDiffAt, fun j hj => ?_⟩
    have hz : z ∈ inwardSphereDomain (z.1 - 1) := ⟨by
      rw [mem_Ici]
      linarith only, mem_univ _⟩
    have h₂ := h (a := z.1 - 1) hD c j hj z hz
    rwa [iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_inwardSphereDomain _)
      (hs.contDiffAt.of_le (by simp)) hz] at h₂
  have h₂ : WaveActualJet n (waveActualCutoff D (zero_lt_one.trans_le hD) c ε) w C :=
    h₁.comp_physical hε
  exact ⟨h₂, h₂.eventually_differentiableAt.mono fun v hv =>
    waveActualRadial_eq_zero hv fun x => rfl⟩

end NLW
