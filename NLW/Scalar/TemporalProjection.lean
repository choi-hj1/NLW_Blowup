module

public import NLW.Scalar.TemporalCell
public import NLW.Scalar.BackwardBesselMap
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.NormNum

/-! # Projection of a common weak time velocity

A weak second equation in a common spatial Hilbert space gives a single time velocity.
Bounded shell maps transport the weak identities, and uniqueness identifies the projected
velocity with the velocity supplied by the shell's cell estimate.
-/

public section

namespace NLW

open Filter MeasureTheory Set
open scoped ContDiff Topology ENNReal

variable {H E : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [NormedSpace ℝ H] [CompleteSpace H] in
private theorem locallyIntegrableOn_Ioi_of_memLp_initial {f : ℝ → H} {a : ℝ}
    (hf : ∀ b, a < b → MemLp f 2 (volume.restrict (Ioo a b))) :
    LocallyIntegrableOn f (Ioi a) := by
  refine (locallyIntegrableOn_iff isOpen_Ioi.isLocallyClosed).2 fun K hK hc ↦ ?_
  obtain ⟨M, hM⟩ := hc.bddAbove
  have hb : a < max a M + 1 := (le_max_left _ _).trans_lt (lt_add_one _)
  have hi : IntegrableOn f (Ioo a (max a M + 1)) :=
    (hf _ hb).integrable (by norm_num)
  exact hi.mono_set fun x hx ↦
    ⟨hK hx, (hM hx).trans_lt ((le_max_right _ _).trans_lt (lt_add_one _))⟩

omit [CompleteSpace H] in
private theorem integrable_time_test_smul {f : ℝ → H} {a : ℝ} {φ : ℝ → ℝ}
    (hf : LocallyIntegrableOn f (Ioi a)) (hφ : Continuous φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ Ioi a) : Integrable (fun t ↦ φ t • f t) := by
  have hi : Integrable ((tsupport φ).indicator f) :=
    (integrable_indicator_iff isClosed_closure.measurableSet).2
      (hf.integrableOn_compact_subset hs hc)
  refine (hi.locallyIntegrable.integrable_smul_left_of_hasCompactSupport hφ hc).congr ?_
  exact Eventually.of_forall fun t ↦ by
    change φ t • (tsupport φ).indicator f t = φ t • f t
    by_cases ht : t ∈ tsupport φ
    · rw [indicator_of_mem ht]
    · rw [image_eq_zero_of_notMem_tsupport ht, zero_smul, zero_smul]

private theorem integral_time_test_smul_project (P : H →L[ℝ] E)
    {f : ℝ → H} {a : ℝ} {φ : ℝ → ℝ} (hf : LocallyIntegrableOn f (Ioi a))
    (hφ : Continuous φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ioi a) :
    (∫ t, φ t • P (f t)) = P (∫ t, φ t • f t) := by
  simpa only [P.map_smul] using P.integral_comp_comm (integrable_time_test_smul hf hφ hc hs)

/-- Two locally Bochner-integrable weak time derivatives of the same function agree almost
everywhere on the open half-line. -/
theorem ae_eq_of_weak_time_deriv_Ioi {a : ℝ} {g v w : ℝ → H}
    (hv : LocallyIntegrableOn v (Ioi a)) (hw : LocallyIntegrableOn w (Ioi a))
    (hweakv : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioi a →
      (∫ t, deriv φ t • g t) = -(∫ t, φ t • v t))
    (hweakw : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioi a →
      (∫ t, deriv φ t • g t) = -(∫ t, φ t • w t)) :
    v =ᵐ[volume.restrict (Ioi a)] w := by
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioi]
  have hz := (isOpen_Ioi (a := a)).ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (hv.sub hw) (fun φ hφ hc hs ↦ by
      simp only [Pi.sub_apply, smul_sub]
      rw [integral_sub (integrable_time_test_smul hv hφ.continuous hc hs)
        (integrable_time_test_smul hw hφ.continuous hc hs)]
      exact sub_eq_zero.mpr (neg_injective ((hweakv φ hφ hc hs).symm.trans (hweakw φ hφ hc hs))))
  filter_upwards [hz] with t ht hin
  exact sub_eq_zero.mp (ht hin)

/-- A weak second time equation in a common Banach space gives a single weak velocity.
For every bounded projection into a Hilbert space, the independently recovered shell
velocity agrees almost everywhere with the projected common velocity. The projected
velocity is the derivative of the shell representative and satisfies the cell estimate. -/
theorem exists_weak_velocity_with_projected_cell_estimate_Ici {a : ℝ} {g h₁ h₂ : ℝ → H}
    (hg : ∀ b, a < b → MemLp g 2 (volume.restrict (Ioo a b)))
    (hh₁ : ∀ b, a < b → MemLp h₁ 2 (volume.restrict (Ioo a b)))
    (hh₂ : ∀ b, a < b → MemLp h₂ 2 (volume.restrict (Ioo a b)))
    (hsecond : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioi a →
      (∫ t, deriv (deriv φ) t • g t) + (∫ t, deriv φ t • h₁ t) = ∫ t, φ t • h₂ t) :
    ∃ C : H,
      let v : ℝ → H := fun t ↦ h₁ t + (∫ x in a..t, h₂ x) + C
      (∀ b, a < b → MemLp v 2 (volume.restrict (Ioo a b))) ∧
      (∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioi a →
        (∫ t, deriv φ t • g t) = -(∫ t, φ t • v t)) ∧
      ∀ P : H →L[ℝ] E, ∃ D : E, ∃ G : ℝ → E,
        let w : ℝ → E := fun t ↦ P (h₁ t) + (∫ x in a..t, P (h₂ x)) + D
        (P ∘ v) =ᵐ[volume.restrict (Ioi a)] w ∧
        G =ᵐ[volume.restrict (Ioi a)] (P ∘ g) ∧
        (∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioi a →
          (∫ t, deriv φ t • P (g t)) = -(∫ t, φ t • P (v t))) ∧
        (∀ l r, a ≤ l → a ≤ r → AbsolutelyContinuousOnInterval G l r) ∧
        (∀ᵐ t ∂volume.restrict (Ioi a), HasDerivAt G (P (v t)) t) ∧
        ∀ l r, a ≤ l → l ≤ r →
          let μ := volume.restrict (Ioc l r)
          MemLp (P ∘ v) 2 μ ∧ (r - l) * lpNorm (P ∘ v) 2 μ ≤
            6 * (lpNorm (P ∘ g) 2 μ + (r - l) * lpNorm (P ∘ h₁) 2 μ +
              (r - l) ^ 2 * lpNorm (P ∘ h₂) 2 μ) := by
  obtain ⟨C, _, hv, hweak, _, _, _, _⟩ := exists_time_primitive_of_weak_second_Ici hg hh₁ hh₂ hsecond
  let v : ℝ → H := fun t ↦ h₁ t + (∫ x in a..t, h₂ x) + C
  refine ⟨C, hv, hweak, ?_⟩
  intro P
  have hlocal {f : ℝ → H} (hf : ∀ b, a < b → MemLp f 2 (volume.restrict (Ioo a b)))
      (b : ℝ) (hb : a < b) : MemLp (P ∘ f) 2 (volume.restrict (Ioo a b)) :=
    (hf b hb).continuousLinearMap_comp P
  have hderiv {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (deriv φ) :=
    hφ.deriv' (n := ∞)
  have hsecondP : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioi a →
      (∫ t, deriv (deriv φ) t • (P ∘ g) t) + (∫ t, deriv φ t • (P ∘ h₁) t) =
        ∫ t, φ t • (P ∘ h₂) t := by
    intro φ hφ hc hs
    have hs' := tsupport_deriv_subset.trans hs
    change (∫ t, deriv (deriv φ) t • P (g t)) + (∫ t, deriv φ t • P (h₁ t)) =
      ∫ t, φ t • P (h₂ t)
    rw [integral_time_test_smul_project P (locallyIntegrableOn_Ioi_of_memLp_initial hg)
        (hderiv (hderiv hφ)).continuous hc.deriv.deriv
        (tsupport_deriv_subset.trans hs'),
      integral_time_test_smul_project P (locallyIntegrableOn_Ioi_of_memLp_initial hh₁)
        (hderiv hφ).continuous hc.deriv hs',
      integral_time_test_smul_project P (locallyIntegrableOn_Ioi_of_memLp_initial hh₂)
        hφ.continuous hc hs, ← P.map_add, hsecond φ hφ hc hs]
  obtain ⟨D, G, hG, hweakP, hac, hd, hcell⟩ :=
    exists_time_primitive_with_cell_estimate_of_weak_second_Ici
      (hlocal hg) (hlocal hh₁) (hlocal hh₂) hsecondP
  let w : ℝ → E := fun t ↦ P (h₁ t) + (∫ x in a..t, P (h₂ x)) + D
  have hwlocal : ∀ b, a < b → MemLp w 2 (volume.restrict (Ioo a b)) := by
    intro b hb
    refine (hcell a b le_rfl hb.le).1.mono_measure ?_
    exact Measure.restrict_mono Ioo_subset_Ioc_self le_rfl
  have hproject : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioi a →
      (∫ t, deriv φ t • P (g t)) = -(∫ t, φ t • P (v t)) := by
    intro φ hφ hc hs
    rw [integral_time_test_smul_project P (locallyIntegrableOn_Ioi_of_memLp_initial hg)
        (hderiv hφ).continuous hc.deriv
        (tsupport_deriv_subset.trans hs),
      integral_time_test_smul_project P (locallyIntegrableOn_Ioi_of_memLp_initial hv)
        hφ.continuous hc hs, hweak φ hφ hc hs, P.map_neg]
  have heq : (P ∘ v) =ᵐ[volume.restrict (Ioi a)] w :=
    ae_eq_of_weak_time_deriv_Ioi (locallyIntegrableOn_Ioi_of_memLp_initial (hlocal hv))
      (locallyIntegrableOn_Ioi_of_memLp_initial hwlocal) hproject hweakP
  refine ⟨D, G, heq, hG, hproject, hac, ?_, ?_⟩
  · filter_upwards [heq, hd] with t ht hdt
    change HasDerivAt G ((P ∘ v) t) t
    rw [ht]
    exact hdt
  · intro l r hal hlr
    have hsub : volume.restrict (Ioc l r) ≤ volume.restrict (Ioi a) :=
      Measure.restrict_mono (show Ioc l r ⊆ Ioi a from fun _ ht ↦ hal.trans_lt ht.1) le_rfl
    have heqc : (P ∘ v) =ᵐ[volume.restrict (Ioc l r)] w := ae_mono hsub heq
    have hbound := hcell l r hal hlr
    refine ⟨hbound.1.ae_eq heqc.symm, ?_⟩
    change (r - l) * lpNorm (P ∘ v) 2 _ ≤ _
    rw [← toReal_eLpNorm (f := P ∘ v), eLpNorm_congr_ae heqc, toReal_eLpNorm]
    exact hbound.2

local notation "SpatialL2" => Lp ℂ 2 (volume : Measure Space)

/-- Time square integrability of the order-zero, order-minus-one and order-minus-two
Fourier coordinates of the three inputs gives all three bounds in the common
order-minus-two chart. This applies in particular to each bounded initial interval. -/
theorem memLp_weak_second_bessel_coordinates {μ : Measure ℝ} {g h₁ h₂ : ℝ → SpatialL2}
    (hg : MemLp g 2 μ) (hh₁ : MemLp h₁ 2 μ) (hh₂ : MemLp h₂ 2 μ) :
    MemLp (fun t ↦ backwardBesselLower 2 (g t)) 2 μ ∧
    MemLp (fun t ↦ backwardBesselLower 1 (h₁ t)) 2 μ ∧ MemLp h₂ 2 μ :=
  ⟨hg.continuousLinearMap_comp (backwardBesselLower 2),
    hh₁.continuousLinearMap_comp (backwardBesselLower 1), hh₂⟩

end NLW
