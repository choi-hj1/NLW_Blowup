module

public import NLW.Scalar.BackwardWaveOrthogonal
public import NLW.Scalar.BackwardWaveRange

import all NLW.Scalar.BackwardWaveRange

/-! # Density of the concrete encoded backward wave range -/

public section

noncomputable section

open Filter Set MeasureTheory
open scoped ContDiff ENNReal InnerProductSpace

namespace NLW

local notation "ST" => ℝ × Space

/-- The four backward time weights are positive almost everywhere on the source tail. -/
theorem ae_backwardWaveWeight_pos_backwardSourceMeasure {h δ γ a : ℝ} {A t : ℕ → ℝ}
    (hh : 0 < h) (hδ : 0 < δ) (ha : Real.log h / δ < a) :
    ∀ᵐ q ∂backwardSourceMeasure a, ∀ p ∈ backwardWavePairs,
      0 < backwardWaveWeight h δ γ A t p.2 q.1 :=
  ae_backwardWaveWeight_pos hh hδ
    ((ae_restrict_mem (measurableSet_Ioi.prod MeasurableSet.univ)).mono
      fun _ hq ↦ ha.trans hq.1)

section Wave

variable {h δ γ a : ℝ} {A t : ℕ → ℝ}
local notation "L²" => Lp ℂ 2 (backwardSourceMeasure a)
local notation "W" => backwardWaveWeight h δ γ A t

variable {B : ST → Space} {d : Fin 3 → Fin 3 → ST → ℝ} (b : ℝ)
variable (hB : ContDiff ℝ ∞ B) (hd : ∀ i j, ContDiff ℝ ∞ (d i j))
variable (hh : 0 < h) (hδ : 0 < δ) (ht : ∀ i, 0 < t i) (hA : Tendsto A atTop atTop)
variable (ha : Real.log h / δ < a)

local notation "hc" => contDiff_backwardHalfDivergenceShift hB b
local notation "Lc" => backwardWaveEncodedLinear (γ := γ) hB hc hd hh hδ ht hA ha

/-- The encoded wave map on smooth compact spacetime tests, regarded as real-linear. -/
@[expose] def backwardWaveEncodedRealLinear : backwardWaveTestSpace →ₗ[ℝ] L² :=
  (Lc).restrictScalars ℝ

local notation "Lr" => backwardWaveEncodedRealLinear (γ := γ) b hB hd hh hδ ht hA ha

variable (Bbase : ℝ → Space) (dbase : Fin 3 → Fin 3 → ℝ → ℝ) {K : Set Space}
variable (hBbase : ContDiff ℝ ∞ Bbase) (hdbase : ∀ i j, ContDiff ℝ ∞ (dbase i j))
variable (hK : IsCompact K)
variable (hB_out : ∀ s x, x ∉ K → B (s, x) = Bbase s)
variable (hd_out : ∀ i j s x, x ∉ K → d i j (s, x) = dbase i j s)
variable (hsymm : ∀ s x i j, d i j (s, x) = d j i (s, x))
variable (hell : ∀ r ≥ a, ∃ ell > 0, ∀ s ∈ Icc a r, ∀ x (η : Fin 3 → ℝ),
  ell * (∑ i, η i ^ 2) ≤ ∑ i, ∑ j, d i j (s, x) * (η i * η j))

include Bbase dbase hBbase hdbase hK hB_out hd_out hsymm hell

/-- Annihilating the real part of the pairing with every encoded compact wave
test forces a tail vector to vanish. Testing with the imaginary unit times a test gives the
imaginary part. -/
theorem eq_zero_of_re_inner_backwardWaveEncodedRealLinear (u : L²)
    (hu : ∀ z : backwardWaveTestSpace, (⟪Lr z, u⟫_ℂ).re = 0) : u = 0 := by
  have hreal (z : backwardWaveTestSpace) : (⟪u, Lc z⟫_ℂ).re = 0 := by
    exact (inner_re_symm (𝕜 := ℂ) u (Lc z)).trans (hu z)
  have horth : u ∈ (Submodule.span ℂ
      (backwardWaveEncodedRange (γ := γ) hB hc hd hh hδ ht hA ha))ᗮ := by
    rw [backwardWaveEncodedRange_eq_linearRange, Submodule.span_eq]
    apply (Submodule.mem_orthogonal' _ u).2
    intro y hy
    obtain ⟨z, rfl⟩ := hy
    have hi := hreal (Complex.I • z)
    rw [map_smul, inner_smul_right, Complex.mul_re, Complex.I_re, Complex.I_im,
      zero_mul, one_mul, zero_sub, neg_eq_zero] at hi
    exact Complex.ext ((hreal z).trans Complex.zero_re.symm) (hi.trans Complex.zero_im.symm)
  exact eq_zero_of_mem_orthogonal_backward_wave B d b Bbase dbase hB hd hBbase hdbase hK
    hB_out hd_out hsymm hell hh hδ ht hA ha u (backwardWaveTestOperator hB hc hd)
    (fun _ hz hzc ↦ backwardWaveTestOperator_apply hB hc hd hz hzc)
    (memLp_encoded_backwardWaveTestOperator hB hc hd hh hδ ht hA ha) horth

/-- The concrete real-linear encoded wave map has dense range in the tail source space. -/
theorem denseRange_backwardWaveEncodedRealLinear : DenseRange Lr := by
  let _ : InnerProductSpace ℝ L² := InnerProductSpace.rclikeToReal ℂ L²
  apply denseRange_of_real_inner_eq_zero Lr
  intro u hu
  exact eq_zero_of_re_inner_backwardWaveEncodedRealLinear b hB hd hh hδ ht hA ha Bbase dbase
    hBbase hdbase hK hB_out hd_out hsymm hell u hu

/-- The encoded range of physical smooth compact wave tests is dense in the ordinary
tail source Hilbert space. -/
theorem dense_backwardWaveEncodedRange :
    Dense (backwardWaveEncodedRange (γ := γ) hB hc hd hh hδ ht hA ha) := by
  rw [backwardWaveEncodedRange_eq_linearRange]
  exact denseRange_backwardWaveEncodedRealLinear b hB hd hh hδ ht hA ha Bbase dbase
    hBbase hdbase hK hB_out hd_out hsymm hell

/-- The real Hilbert-space orthogonal complement of the encoded range is trivial. -/
theorem orthogonal_backwardWaveEncodedRealLinear_range_eq_bot :
    let _ : InnerProductSpace ℝ L² := InnerProductSpace.rclikeToReal ℂ L²
    (Lr).rangeᗮ = ⊥ := by
  let _ : InnerProductSpace ℝ L² := InnerProductSpace.rclikeToReal ℂ L²
  apply le_antisymm _ bot_le
  intro u hu
  change u = 0
  apply eq_zero_of_re_inner_backwardWaveEncodedRealLinear b hB hd hh hδ ht hA ha Bbase dbase
    hBbase hdbase hK hB_out hd_out hsymm hell u
  intro z
  exact (Lr).range.inner_right_of_mem_orthogonal ((Lr).mem_range_self z) hu

local notation "hU" => (fun p (_ : p ∈ backwardWavePairs) ↦
  measurable_backwardWaveWeight (h := h) (δ := δ) (γ := γ) ht hA (Prod.snd p))
local notation "hpos" => ae_backwardWaveWeight_pos_backwardSourceMeasure (γ := γ) (A := A) (t := t) hh hδ ha

/-- The four test estimates and density of the concrete encoded wave range give a
unique bounded joint inverse agreeing with the two supplied encoded output maps.
The inverse satisfies the four estimates and preserves closed relations on the test graph. -/
theorem existsUnique_backwardWaveJointInverse
    (z dz : backwardWaveTestSpace →ₗ[ℝ] L²) (C : ↥backwardWavePairs → ℝ)
    (hC : ∀ p, 0 ≤ C p)
    (hbound : ∀ (p : ↥backwardWavePairs) (x : backwardWaveTestSpace),
      ‖backwardCoordinate hU hpos (loss := 0) p (z x)‖ +
        ‖backwardCoordinate hU hpos (loss := 1) p (dz x)‖ ≤
      C p * ‖backwardCoordinate hU hpos (loss := 1) p (Lr x)‖) :
    ∃! G : L² →L[ℝ] (L² × L²),
      (∀ x : backwardWaveTestSpace, G (Lr x) = (z x, dz x)) ∧
      (∀ (p : ↥backwardWavePairs) (y : L²),
        ‖backwardCoordinate hU hpos (loss := 0) p (G y).1‖ +
          ‖backwardCoordinate hU hpos (loss := 1) p (G y).2‖ ≤
        C p * ‖backwardCoordinate hU hpos (loss := 1) p y‖) ∧
      (∀ R : Set (L² × (L² × L²)), IsClosed R →
        (∀ x : backwardWaveTestSpace, (Lr x, (z x, dz x)) ∈ R) → ∀ y, (y, G y) ∈ R) ∧
      closure (range (fun x : backwardWaveTestSpace ↦ (Lr x, (z x, dz x)))) = (fun y ↦ G y).graph ∧
      ‖G‖ ≤ ∑ p, C p :=
  existsUnique_backward_joint_of_weak_adjoint hU hpos Lr z dz C hC hbound
    (eq_zero_of_re_inner_backwardWaveEncodedRealLinear b hB hd hh hδ ht hA ha Bbase dbase
      hBbase hdbase hK hB_out hd_out hsymm hell)

end Wave

end NLW
