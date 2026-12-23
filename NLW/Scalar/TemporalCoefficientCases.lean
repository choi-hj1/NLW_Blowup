module

public import NLW.Scalar.TemporalPDE

import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-! # Spatial coefficient cases in Section 9.3

The expansions place every real coefficient to the left of the spatial derivative.
All identities are in the spatial tempered-distribution space.
-/

public section

noncomputable section

open MeasureTheory FourierTransform LineDeriv
open scoped ENNReal FourierTransform LineDeriv SchwartzMap

namespace NLW

local notation "S" => 𝓢(Space, ℂ)
local notation "S'" => 𝓢'(Space, ℂ)
local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "e[" i "]" => EuclideanSpace.basisFun (Fin 3) ℝ i
/-- The directional derivative of a coefficient in the given spatial coordinate. -/
@[expose] def temporalSlicePartial {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin 3) (f : Space → F) (x : Space) : F := fderiv ℝ f x e[i]

local notation "δ[" i "]" => temporalSlicePartial i
local notation "M" => TemperedDistribution.smulLeftCLM ℂ
local notation "C[" f "]" => (fun x : Space ↦ ((f : Space → ℝ) x : ℂ))

/-- Multiplication of a spatial tempered distribution by a real coefficient. -/
@[expose] def temporalSliceMul (f : Space → ℝ) : S' →L[ℂ] S' := M C[f]

local notation "R" => temporalSliceMul

private theorem temperate_partial {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Space → F} (hf : f.HasTemperateGrowth) (i : Fin 3) :
    (δ[i] f).HasTemperateGrowth := by
  have hd : (fderiv ℝ f).HasTemperateGrowth := by
    refine ⟨hf.1.fderiv_right (by simp), fun n ↦ ?_⟩
    simpa only [norm_iteratedFDeriv_fderiv] using hf.2 (n + 1)
  exact (ContinuousLinearMap.apply ℝ F e[i]).hasTemperateGrowth.comp hd

private theorem temperate_cast {f : Space → ℝ} (hf : f.HasTemperateGrowth) :
    C[f].HasTemperateGrowth :=
  Complex.ofRealCLM.hasTemperateGrowth.comp hf

private theorem temperate_of_cast {f : Space → ℝ} (hf : C[f].HasTemperateGrowth) :
    f.HasTemperateGrowth := by
  have h := Complex.reCLM.hasTemperateGrowth.comp hf
  convert h using 1
  funext x
  exact (Complex.ofReal_re (f x)).symm

private theorem partial_cast {f : Space → ℝ} (hf : f.HasTemperateGrowth) (i : Fin 3) :
    δ[i] C[f] = C[δ[i] f] := by
  funext x
  exact congrArg (fun A : Space →L[ℝ] ℂ ↦ A e[i])
    (Complex.ofRealCLM.hasFDerivAt.comp x
      (hf.1.differentiable (by simp) x).hasFDerivAt).fderiv

private theorem schwartz_partial_mul {g : Space → ℂ} (hg : g.HasTemperateGrowth)
    (i : Fin 3) (φ : S) :
    ∂_{e[i]} (SchwartzMap.smulLeftCLM ℂ g φ) =
      SchwartzMap.smulLeftCLM ℂ (δ[i] g) φ + SchwartzMap.smulLeftCLM ℂ g (∂_{e[i]} φ) := by
  ext x
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, add_apply,
    SchwartzMap.smulLeftCLM_apply_apply (temperate_partial hg i),
    SchwartzMap.smulLeftCLM_apply_apply hg, SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have he : (SchwartzMap.smulLeftCLM ℂ g φ : Space → ℂ) = fun y ↦ g y * φ y :=
    funext (SchwartzMap.smulLeftCLM_apply_apply hg φ)
  rw [he]
  change fderiv ℝ (g * ⇑φ) x e[i] = _
  rw [((hg.1.differentiable (by simp) x).hasFDerivAt.mul (φ.hasFDerivAt x)).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  unfold temporalSlicePartial
  ring

/-- The distributional Leibniz rule for multiplication by a real spatial coefficient. -/
theorem temporalSlice_partial_mul {f : Space → ℝ} (hf : f.HasTemperateGrowth)
    (i : Fin 3) (u : S') :
    ∂_{e[i]} (R f u) = R (δ[i] f) u + R f (∂_{e[i]} u) := by
  ext1 φ
  simp only [temporalSliceMul, TemperedDistribution.lineDerivOp_apply_apply,
    TemperedDistribution.smulLeftCLM_apply_apply, add_apply, map_neg,
    schwartz_partial_mul (temperate_cast hf), partial_cast hf, map_add]
  abel

private theorem mul_add_coeff {f g : Space → ℝ} (hf : f.HasTemperateGrowth)
    (hg : g.HasTemperateGrowth) (u : S') :
    R (f + g) u = R f u + R g u := by
  have h : C[f + g] = C[f] + C[g] := by funext x; exact Complex.ofReal_add _ _
  rw [temporalSliceMul, h, TemperedDistribution.smulLeftCLM_add
    (temperate_cast hf) (temperate_cast hg), add_apply]
  rfl

private theorem mul_mul_coeff {f g : Space → ℝ} (hf : f.HasTemperateGrowth)
    (hg : g.HasTemperateGrowth) (u : S') :
    R f (R g u) = R (f * g) u := by
  have h : C[f * g] = C[g] * C[f] := by
    funext x
    rw [Pi.mul_apply, Pi.mul_apply, mul_comm, Complex.ofReal_mul]
  simp only [temporalSliceMul, h,
    TemperedDistribution.smulLeftCLM_smulLeftCLM_apply (temperate_cast hg) (temperate_cast hf)]

private theorem mul_const_coeff (r : ℝ) (u : S') :
    R (fun _ ↦ r) u = (r : ℂ) • u :=
  TemperedDistribution.smulLeftCLM_const r u

private theorem mul_scale_coeff (r : ℝ) {f : Space → ℝ} (hf : f.HasTemperateGrowth)
    (u : S') : R (r • f) u = (r : ℂ) • R f u := by
  have h : C[r • f] = (r : ℂ) • C[f] := by
    funext x
    exact Complex.ofReal_mul _ _
  rw [temporalSliceMul, h, TemperedDistribution.smulLeftCLM_smul (temperate_cast hf),
    smul_apply]
  rfl

private theorem mul_sum_coeff {ι : Type*} (I : Finset ι) {f : ι → Space → ℝ}
    (hf : ∀ i, (f i).HasTemperateGrowth) (u : S') :
    R (∑ i ∈ I, f i) u = ∑ i ∈ I, R (f i) u := by
  have h : C[∑ i ∈ I, f i] = fun x ↦ ∑ i ∈ I, C[f i] x := by
    funext x
    simp only [Finset.sum_apply, Complex.ofReal_sum]
  simp only [temporalSliceMul, h,
    TemperedDistribution.smulLeftCLM_sum (fun i _ ↦ temperate_cast (hf i)), sum_apply]

private theorem physical_growth (c : ℂ) (p : S) :
    (backwardBesselPhysicalCoefficient c p).HasTemperateGrowth :=
  (Function.HasTemperateGrowth.const c).add (𝓕⁻ p : S).hasTemperateGrowth

private theorem sum_growth {ι : Type*} (I : Finset ι) {f : ι → Space → ℝ}
    (hf : ∀ i, (f i).HasTemperateGrowth) : (∑ i ∈ I, f i).HasTemperateGrowth := by
  convert (Function.HasTemperateGrowth.sum (s := I) fun i _ ↦ hf i) using 1
  exact funext (fun x ↦ Finset.sum_apply x I f)

private def reconstruct (s : ℝ) : L² →L[ℂ] S' :=
  (TemperedDistribution.besselPotential Space ℂ (-s)).comp
    ((fourierInvCLM ℂ S').comp (Lp.toTemperedDistributionCLM ℂ (volume : Measure Space) 2))

private theorem reconstruct_apply (s : ℝ) (u : L²) :
    reconstruct s u = backwardBesselReconstruct s u := by
  change TemperedDistribution.besselPotential Space ℂ (-s) (𝓕⁻ (u : S')) = _
  apply (TemperedDistribution.besselPotential_neg_apply_eq_iff s _ _).2
  rw [besselPotential_backwardBesselReconstruct, Lp.fourierInv_toTemperedDistribution_eq]

private theorem reconstruct_drift (s : ℤ) (c : Fin 3 → ℂ) (p : Fin 3 → S)
    {B : Fin 3 → Space → ℝ} (hB : ∀ i, backwardBesselPhysicalCoefficient (c i) (p i) = C[B i]) (u : L²) :
    backwardBesselReconstruct ((s - 1 : ℤ) : ℝ) (backwardBesselDrift s c p u) =
      (∑ i : Fin 3, R (B i) (∂_{e[i]} (backwardBesselReconstruct (s : ℝ) u))) +
        R ((1 / 2 : ℝ) • ∑ i : Fin 3, δ[i] (B i)) (backwardBesselReconstruct (s : ℝ) u) := by
  have hg (i : Fin 3) : (B i).HasTemperateGrowth :=
    temperate_of_cast (hB i ▸ physical_growth (c i) (p i))
  rw [backwardBesselReconstruct_drift]
  simp_rw [hB]
  change (1 / 2 : ℂ) •
    (∑ i : Fin 3, (R (B i) (∂_{e[i]} (backwardBesselReconstruct (s : ℝ) u)) +
      ∂_{e[i]} (R (B i) (backwardBesselReconstruct (s : ℝ) u)))) = _
  simp only [temporalSlice_partial_mul (hg _), mul_scale_coeff _
    (sum_growth Finset.univ fun i ↦ temperate_partial (hg i) i),
    mul_sum_coeff _ (fun i ↦ temperate_partial (hg i) i), Finset.sum_add_distrib, smul_add]
  push_cast
  module

private def shift (b : ℝ) (B : Fin 3 → Space → ℝ) : Space → ℝ :=
  (1 / 2 : ℝ) • (∑ i : Fin 3, δ[i] (B i)) + fun _ ↦ b

private theorem shift_growth (b : ℝ) {B : Fin 3 → Space → ℝ}
    (hB : ∀ i, (B i).HasTemperateGrowth) : (shift b B).HasTemperateGrowth :=
  ((Function.HasTemperateGrowth.const _).smul
    (sum_growth Finset.univ fun i ↦ temperate_partial (hB i) i)).add
      (Function.HasTemperateGrowth.const b)

private def transport (B : Fin 3 → Space → ℝ) (c : Space → ℝ) (u : S') : S' :=
  (∑ i : Fin 3, R (B i) (∂_{e[i]} u)) + R c u

private theorem reconstruct_shift (s : ℤ) (b t : ℝ)
    (v : Fin 3 → BackwardBesselCoefficientFamily) {B : Fin 3 → Space → ℝ}
    (hB : ∀ i, backwardBesselPhysicalCoefficient ((v i).constant t) ((v i).profile t) =
      C[B i]) (u : L²) :
    backwardBesselReconstruct ((s - 1 : ℤ) : ℝ) (backwardBesselDriftShift s b v t u) =
      transport B (shift b B) (backwardBesselReconstruct (s : ℝ) u) := by
  have hg (i : Fin 3) := temperate_of_cast
    (hB i ▸ physical_growth ((v i).constant t) ((v i).profile t))
  have hh : ((1 / 2 : ℝ) • ∑ i : Fin 3, δ[i] (B i)).HasTemperateGrowth :=
    (Function.HasTemperateGrowth.const (1 / 2 : ℝ)).smul
      (sum_growth Finset.univ fun i ↦ temperate_partial (hg i) i)
  have hl : backwardBesselReconstruct ((s - 1 : ℤ) : ℝ) (backwardBesselLower 1 u) =
      backwardBesselReconstruct (s : ℝ) u := by
    simpa only [Int.cast_sub, Int.cast_one, Nat.cast_one] using
      backwardBesselReconstruct_lower (s : ℝ) 1 u
  rw [backwardBesselDriftShift, add_apply, smul_apply, ← reconstruct_apply, map_add, map_smul]
  simp only [reconstruct_apply, reconstruct_drift s _ _ hB, hl, transport, shift,
    mul_add_coeff hh (Function.HasTemperateGrowth.const b), mul_const_coeff, add_assoc]

/-- In the order-minus-two chart used by the weak time equation, the negative
of its first spatial coefficient is the order-zero and order-one expansion of
\(T_1=2(T+b)\), with \(b=-b_\delta\). -/
theorem temporal_t1_coefficient_cases (b t : ℝ) (v : Fin 3 → BackwardBesselCoefficientFamily)
    (B : ℝ × Space → Space)
    (hB : ∀ i x, backwardBesselPhysicalCoefficient ((v i).constant t) ((v i).profile t) x =
      (B (t, x) i : ℂ)) (u : L²) :
    let β := fun (i : Fin 3) x ↦ B (t, x) i
    let w := backwardBesselReconstruct 0 u
    (-backwardBesselReconstruct (-2) (backwardBesselWeakAdjointB 0 b v t u)) =
      (∑ i : Fin 3, R ((2 : ℝ) • β i) (∂_{e[i]} w)) +
        R (fun x ↦ (∑ i : Fin 3, δ[i] (β i) x) + 2 * b) w := by
  intro β w
  have hm (i : Fin 3) : backwardBesselPhysicalCoefficient ((v i).constant t) ((v i).profile t) =
      C[β i] := funext (hB i)
  have hg (i : Fin 3) := temperate_of_cast
    (hm i ▸ physical_growth ((v i).constant t) ((v i).profile t))
  have hs := reconstruct_shift 0 b t v hm u
  have hl (z : L²) : backwardBesselReconstruct (-2) (backwardBesselLower 1 z) =
      backwardBesselReconstruct (-1) z := by
    simpa only [Nat.cast_one, show (-1 : ℝ) - 1 = -2 by ring] using
      backwardBesselReconstruct_lower (-1) 1 z
  have hc : (2 : ℝ) • shift b β = fun x ↦ (∑ i : Fin 3, δ[i] (β i) x) + 2 * b := by
    funext x
    simp only [shift, Pi.smul_apply, Pi.add_apply, Finset.sum_apply, smul_eq_mul]
    ring
  rw [← hc]
  rw [backwardBesselWeakAdjointB, backwardBesselAdjointB, ContinuousLinearMap.comp_apply,
    smul_apply, hl, ← reconstruct_apply, map_smul, reconstruct_apply]
  have hs₀ : backwardBesselReconstruct (-1) (backwardBesselDriftShift 0 b v t u) =
      transport β (shift b β) w := by
    simpa only [Int.reduceSub, Int.cast_neg, Int.cast_one, Int.cast_zero] using hs
  rw [hs₀]
  simp only [transport, mul_scale_coeff _ (hg _), mul_scale_coeff _ (shift_growth b hg),
    ← Finset.smul_sum, ← smul_add, Complex.ofReal_ofNat]
  module

/-- The actual operator-norm time derivative of the first coefficient consists
of the time derivative of the drift and its half-divergence contribution.
The displayed formula applies to any distribution reconstructed from the slice chart. -/
theorem temporal_dt1_coefficient_cases (b t : ℝ) (v : Fin 3 → BackwardBesselCoefficientFamily)
    (B : ℝ × Space → Space)
    (hB : ∀ i x,
      backwardBesselPhysicalCoefficient ((v i).constantDeriv t) ((v i).profileDeriv t) x =
        ((fderiv ℝ B (t, x) (1, 0)) i : ℂ)) (u : L²) :
    let βt := fun (i : Fin 3) x ↦ (fderiv ℝ B (t, x) (1, 0)) i
    let w := backwardBesselReconstruct 0 u
    backwardBesselReconstruct (-2)
        (backwardBesselLower 1
          (deriv (fun a ↦ (2 : ℂ) • backwardBesselDriftShift 0 b v a) t u)) =
      (∑ i : Fin 3, R ((2 : ℝ) • βt i) (∂_{e[i]} w)) +
        R (∑ i : Fin 3, δ[i] (βt i)) w := by
  intro βt w
  have hm (i : Fin 3) : backwardBesselPhysicalCoefficient ((v i).constantDeriv t)
      ((v i).profileDeriv t) = C[βt i] := funext (hB i)
  have hg (i : Fin 3) := temperate_of_cast
    (hm i ▸ physical_growth ((v i).constantDeriv t) ((v i).profileDeriv t))
  have hl (z : L²) : backwardBesselReconstruct (-2) (backwardBesselLower 1 z) =
      backwardBesselReconstruct (-1) z := by
    simpa only [Nat.cast_one, show (-1 : ℝ) - 1 = -2 by ring] using
      backwardBesselReconstruct_lower (-1) 1 z
  have hd : HasDerivAt (fun a ↦ (2 : ℂ) • backwardBesselDriftShift 0 b v a)
      ((2 : ℂ) • backwardBesselDrift 0 (fun i ↦ (v i).constantDeriv t)
        (fun i ↦ (v i).profileDeriv t)) t :=
    (hasDerivAt_backwardBesselDriftShift 0 b v t).const_smul (2 : ℂ)
  have hh : backwardBesselReconstruct (-1)
      (backwardBesselDrift 0 (fun i ↦ (v i).constantDeriv t)
        (fun i ↦ (v i).profileDeriv t) u) =
      (∑ i : Fin 3, R (βt i) (∂_{e[i]} w)) +
        R ((1 / 2 : ℝ) • ∑ i : Fin 3, δ[i] (βt i)) w := by
    simpa only [Int.reduceSub, Int.cast_neg, Int.cast_one, Int.cast_zero] using
      reconstruct_drift 0 _ _ hm u
  rw [hd.deriv, hl, smul_apply, ← reconstruct_apply, map_smul, reconstruct_apply, hh]
  simp only [smul_add, mul_scale_coeff _ (hg _),
    mul_scale_coeff _ (sum_growth Finset.univ fun i ↦ temperate_partial (hg i) i),
    ← Finset.smul_sum, smul_smul, Complex.ofReal_ofNat]
  rw [show (2 : ℂ) * ((1 / 2 : ℝ) : ℂ) = 1 by norm_num, one_smul]

private theorem transport_square {B : Fin 3 → Space → ℝ} {c : Space → ℝ}
    (hB : ∀ i, (B i).HasTemperateGrowth) (hc : c.HasTemperateGrowth) (w : S') :
    transport B c (transport B c w) =
      (∑ i : Fin 3, ((∑ j : Fin 3, (R (B i * δ[i] (B j)) (∂_{e[j]} w) +
          R (B i * B j) (∂_{e[i]} (∂_{e[j]} w)))) +
        (R (B i * δ[i] c) w + R (B i * c) (∂_{e[i]} w)))) +
      ((∑ j : Fin 3, R (c * B j) (∂_{e[j]} w)) + R (c * c) w) := by
  simp only [transport, lineDerivOp_add, lineDerivOp_sum, temporalSlice_partial_mul (hB _),
    temporalSlice_partial_mul hc, map_add, map_sum, mul_mul_coeff (hB _)
      (temperate_partial (hB _) _), mul_mul_coeff (hB _) (hB _),
    mul_mul_coeff (hB _) (temperate_partial hc _), mul_mul_coeff (hB _) hc,
    mul_mul_coeff hc (hB _), mul_mul_coeff hc hc]

private theorem reconstruct_metric (m : Fin 3 → Fin 3 → BackwardBesselCoefficientFamily)
    (t : ℝ) {d : Fin 3 → Fin 3 → Space → ℝ}
    (hm : ∀ i j, backwardBesselPhysicalCoefficient ((m i j).constant t) ((m i j).profile t) =
      C[d i j]) (u : L²) :
    let w := backwardBesselReconstruct 0 u
    backwardBesselReconstruct (-2) (backwardBesselDivergence 0
      (fun i j ↦ (m i j).constant t) (fun i j ↦ (m i j).profile t) u) =
      -(∑ i : Fin 3, ∑ j : Fin 3, (R (δ[i] (d i j)) (∂_{e[j]} w) +
        R (d i j) (∂_{e[i]} (∂_{e[j]} w)))) := by
  intro w
  have hg (i j : Fin 3) := temperate_of_cast
    (hm i j ▸ physical_growth ((m i j).constant t) ((m i j).profile t))
  have h := backwardBesselReconstruct_divergence 0
    (fun i j ↦ (m i j).constant t) (fun i j ↦ (m i j).profile t) u
  simp only [Int.reduceSub, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, hm] at h
  rw [h]
  change -(∑ i : Fin 3, ∑ j : Fin 3, ∂_{e[i]} (R (d i j) (∂_{e[j]} w))) = _
  simp only [temporalSlice_partial_mul (hg _ _)]

/-- The spatial distribution for the actual zeroth-time coefficient of Section 9.3 is a finite sum
of real multipliers on derivatives of orders zero through two. The physical matrix here is the
transpose of the metric in the weak test operator. The zeroth-order potential is W₀ (`𝒱₁` in the
paper), with the spatially constant term `h⁻² 𝒱` carried separately in the weak time equation. -/
theorem temporal_t2_coefficient_cases (b t : ℝ) (v : Fin 3 → BackwardBesselCoefficientFamily)
    (m : Fin 3 → Fin 3 → BackwardBesselCoefficientFamily)
    (B : ℝ × Space → Space) (d : Fin 3 → Fin 3 → ℝ × Space → ℝ)
    (W₀ : Space → ℝ) (Vconst : ℂ) (Vprofile : S)
    (hB : ∀ i x, backwardBesselPhysicalCoefficient ((v i).constant t) ((v i).profile t) x =
      (B (t, x) i : ℂ))
    (hBt : ∀ i x,
      backwardBesselPhysicalCoefficient ((v i).constantDeriv t) ((v i).profileDeriv t) x =
        ((fderiv ℝ B (t, x) (1, 0)) i : ℂ))
    (hm : ∀ i j x,
      backwardBesselPhysicalCoefficient ((m j i).constant t) ((m j i).profile t) x =
        (d i j (t, x) : ℂ))
    (hW : ∀ x, backwardBesselPhysicalCoefficient Vconst Vprofile x = (W₀ x : ℂ)) (u : L²) :
    let β := fun (i : Fin 3) x ↦ B (t, x) i
    let βt := fun (i : Fin 3) x ↦ (fderiv ℝ B (t, x) (1, 0)) i
    let g := fun (i j : Fin 3) x ↦ d j i (t, x)
    let c := (1 / 2 : ℝ) • (∑ i : Fin 3, δ[i] (β i)) + fun _ ↦ b
    let w := backwardBesselReconstruct 0 u
    backwardBesselReconstruct (-2)
      (backwardBesselLower 1
          (deriv (fun a ↦ (2 : ℂ) • backwardBesselDriftShift 0 b v a) t u) -
        backwardBesselAdjointC 0 b v m t u +
        backwardBesselCoefficient (-2) Vconst Vprofile (backwardBesselLower 2 u)) =
      ((∑ i : Fin 3, R (βt i) (∂_{e[i]} w)) +
        R ((1 / 2 : ℝ) • ∑ i : Fin 3, δ[i] (βt i)) w) +
      ((∑ i : Fin 3, ((∑ j : Fin 3, (R (β i * δ[i] (β j)) (∂_{e[j]} w) +
          R (β i * β j) (∂_{e[i]} (∂_{e[j]} w)))) +
        (R (β i * δ[i] c) w + R (β i * c) (∂_{e[i]} w)))) +
      ((∑ j : Fin 3, R (c * β j) (∂_{e[j]} w)) + R (c * c) w)) -
      (∑ i : Fin 3, ∑ j : Fin 3, (R (δ[i] (g i j)) (∂_{e[j]} w) +
        R (g i j) (∂_{e[i]} (∂_{e[j]} w)))) + R W₀ w := by
  intro β βt g c w
  have hβ (i : Fin 3) : backwardBesselPhysicalCoefficient ((v i).constant t) ((v i).profile t) =
      C[β i] := funext (hB i)
  have hβt (i : Fin 3) : backwardBesselPhysicalCoefficient ((v i).constantDeriv t)
      ((v i).profileDeriv t) = C[βt i] := funext (hBt i)
  have hg (i j : Fin 3) :
      backwardBesselPhysicalCoefficient ((m i j).constant t) ((m i j).profile t) =
      C[g i j] := funext (hm j i)
  have hβg (i : Fin 3) := temperate_of_cast
    (hβ i ▸ physical_growth ((v i).constant t) ((v i).profile t))
  have hW' : backwardBesselPhysicalCoefficient Vconst Vprofile = C[W₀] := funext hW
  have hc : c.HasTemperateGrowth := shift_growth b hβg
  have hl₁ (z : L²) : backwardBesselReconstruct (-2) (backwardBesselLower 1 z) =
      backwardBesselReconstruct (-1) z := by
    simpa only [Nat.cast_one, show (-1 : ℝ) - 1 = -2 by ring] using
      backwardBesselReconstruct_lower (-1) 1 z
  have hl₂ : backwardBesselReconstruct (-2) (backwardBesselLower 2 u) = w := by
    simpa only [Nat.cast_ofNat, zero_sub] using backwardBesselReconstruct_lower 0 2 u
  have hs₀ : backwardBesselReconstruct (-1) (backwardBesselDriftShift 0 b v t u) =
      transport β c w := by
    rw [show c = shift b β by rfl]
    simpa only [Int.reduceSub, Int.cast_neg, Int.cast_one, Int.cast_zero, w] using
      reconstruct_shift 0 b t v hβ u
  have hs₁ (z : L²) : backwardBesselReconstruct (-2) (backwardBesselDriftShift (-1) b v t z) =
      transport β c (backwardBesselReconstruct (-1) z) := by
    rw [show c = shift b β by rfl]
    simpa only [Int.reduceNeg, Int.reduceSub, Int.cast_neg, Int.cast_ofNat, Int.cast_one] using
      reconstruct_shift (-1) b t v hβ z
  have ht : backwardBesselReconstruct (-1)
      (backwardBesselDrift 0 (fun i ↦ (v i).constantDeriv t)
        (fun i ↦ (v i).profileDeriv t) u) =
      (∑ i : Fin 3, R (βt i) (∂_{e[i]} w)) +
        R ((1 / 2 : ℝ) • ∑ i : Fin 3, δ[i] (βt i)) w := by
    simpa only [Int.reduceSub, Int.cast_neg, Int.cast_one, Int.cast_zero] using
      reconstruct_drift 0 _ _ hβt u
  rw [backwardBesselAdjointC_eq_time_derivative_sub, sub_sub_cancel,
    ← reconstruct_apply, map_add, map_add, map_add]
  have hpot : backwardBesselReconstruct (-2)
      (backwardBesselCoefficient (-2) Vconst Vprofile (backwardBesselLower 2 u)) =
      R W₀ w := by
    have he := backwardBesselReconstruct_coefficient (-2) Vconst Vprofile (backwardBesselLower 2 u)
    simp only [Int.cast_neg, Int.cast_ofNat, hW', hl₂] at he
    exact he
  simp only [reconstruct_apply, hl₁, ht, hs₁, hs₀, transport_square hβg hc,
    reconstruct_metric m t hg, hpot, ← sub_eq_add_neg, w]

/-- Differentiating a constant-plus-Schwartz coefficient removes its constant
part and differentiates the physical Schwartz remainder. -/
theorem temporalSlicePartial_profile (i : Fin 3) {f : Space → ℝ} (c₀ : ℂ) (p : S)
    (hf : backwardBesselPhysicalCoefficient c₀ p = C[f]) :
    backwardBesselPhysicalCoefficient 0 (𝓕 (∂_{e[i]} (𝓕⁻ p : S))) = C[δ[i] f] := by
  have hg := temperate_of_cast (hf ▸ physical_growth c₀ p)
  rw [← partial_cast hg, ← hf]
  funext x
  simp only [backwardBesselPhysicalCoefficient, fourierInv_fourier_eq, zero_add,
    SchwartzMap.lineDerivOp_apply_eq_fderiv, temporalSlicePartial]
  change fderiv ℝ (⇑(𝓕⁻ p : S)) x e[i] =
    fderiv ℝ (fun y ↦ c₀ + (𝓕⁻ p : S) y) x e[i]
  rw [fderiv_const_add]

/-- Products of real coefficients represented by constant and Schwartz parts
have constant given by the product of the constants and an explicit Schwartz
remainder. -/
theorem temporalSliceMul_profile {f g : Space → ℝ} (c₀ d₀ : ℂ) (p q : S)
    (hf : backwardBesselPhysicalCoefficient c₀ p = C[f])
    (hg : backwardBesselPhysicalCoefficient d₀ q = C[g]) :
    let p₀ := (𝓕⁻ p : S)
    let q₀ := (𝓕⁻ q : S)
    backwardBesselPhysicalCoefficient (c₀ * d₀)
      (𝓕 (c₀ • q₀ + d₀ • p₀ + SchwartzMap.smulLeftCLM ℂ (p₀ : Space → ℂ) q₀)) = C[f * g] := by
  intro p₀ q₀
  funext x
  have hf' : c₀ + p₀ x = (f x : ℂ) := congrFun hf x
  have hg' : d₀ + q₀ x = (g x : ℂ) := congrFun hg x
  simp only [backwardBesselPhysicalCoefficient, fourierInv_fourier_eq, add_apply, smul_apply,
    SchwartzMap.smulLeftCLM_apply_apply p₀.hasTemperateGrowth, smul_eq_mul, Pi.mul_apply,
    Complex.ofReal_mul, ← hf', ← hg']
  ring

/-- A single real multiplier on a reconstructed slice is represented in the same
Bessel chart by the diagonal constant and the convolution of the coefficient
profile with the input Fourier field. The input can already include a spatial
derivative symbol, in the corresponding lowered chart. -/
theorem temporalSliceMul_fourier_case (s : ℤ) (f : Space → ℝ) (c₀ : ℂ) (p : S)
    (hf : ∀ x, backwardBesselPhysicalCoefficient c₀ p x = (f x : ℂ))
    (v : Space → ℂ)
    (hv : MemLp (fun ξ ↦ ((japaneseBracket ξ ^ s : ℝ) : ℂ) * v ξ) 2 volume) :
    let u := hv.toLp _
    let y := backwardBesselCoefficient s c₀ p u
    backwardBesselReconstruct (s : ℝ) y = R f (backwardBesselReconstruct (s : ℝ) u) ∧
      (y : Space → ℂ) =ᵐ[volume] fun ξ ↦ ((japaneseBracket ξ ^ s : ℝ) : ℂ) *
        (c₀ * v ξ + ∫ z, p z * v (ξ - z)) := by
  intro u y
  constructor
  · rw [show y = backwardBesselCoefficient s c₀ p u from rfl,
      backwardBesselReconstruct_coefficient, funext hf]
    rfl
  · let A := backwardBesselProduct s p p.continuous.aestronglyMeasurable
      (integrable_backwardBesselMoment_schwartz s p)
    have hA : (A u : Space → ℂ) =ᵐ[volume] fun ξ ↦
        ((japaneseBracket ξ ^ s : ℝ) : ℂ) * backwardCoefficientFourier volume p v ξ :=
      coeFn_backwardBesselProduct_weighted s p v _ _ hv
    have hy : y = c₀ • u + A u := by
      rw [show y = backwardBesselCoefficient s c₀ p u from rfl, backwardBesselCoefficient,
        add_apply, smul_apply, ContinuousLinearMap.id_apply]
    rw [hy]
    filter_upwards [Lp.coeFn_add (c₀ • u) (A u), Lp.coeFn_smul c₀ u, hA,
      MemLp.coeFn_toLp hv] with ξ hadd hsmul ha hu
    change u ξ = _ at hu
    simp only [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, ha, hu,
      backwardCoefficientFourier]
    ring

end NLW
