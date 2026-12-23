module

public import NLW.Scalar.BoxSemilinear
public import NLW.Scalar.BoxTimeFamily

/-! # Smooth representatives for weak semilinear box systems

The first family gains continuity from its weak time derivative. Differentiating
the source in space then yields the weak time derivatives needed to obtain
continuous representatives of the second family.
-/

public section

namespace NLW

open MeasureTheory Set
open scoped ContDiff

local notation "Coordinates" => Fin 4 → ℝ
local notation "JetFamily" => List (Fin 3) → Coordinates → ℝ

variable {Ω : Set Coordinates} {U V U' V' : JetFamily}

/-- Polynomial evaluation respects almost-everywhere equality of both jet families. -/
theorem BoxJetPolynomial.eval_ae_eq (p : BoxJetPolynomial Ω)
    (hU : ∀ s, U s =ᵐ[volume.restrict Ω] U' s)
    (hV : ∀ s, V s =ᵐ[volume.restrict Ω] V' s) :
    p.eval U V =ᵐ[volume.restrict Ω] p.eval U' V' := by
  induction p with
  | coeff a ha => exact Filter.EventuallyEq.rfl
  | u s => exact hU s
  | v s => exact hV s
  | add p q hp hq => exact hp.add hq
  | mul p q hp hq => exact hp.mul hq

namespace BoxSemilinearPolynomial

/-- Changing either weak jet family on null sets preserves the evaluated source
almost everywhere on the domain. -/
theorem eval_ae_eq (p : BoxSemilinearPolynomial Ω)
    (hU : ∀ s, U s =ᵐ[volume.restrict Ω] U' s)
    (hV : ∀ s, V s =ᵐ[volume.restrict Ω] V' s) :
    p.eval U V =ᵐ[volume.restrict Ω] p.eval U' V' :=
  p.toJetPolynomial.eval_ae_eq hU hV

private theorem spatial_partial_eq_of_weak_partials
    {u v : Coordinates → ℝ} {w : Fin 3 → Coordinates → ℝ}
    (hΩ : IsOpen Ω) (hu : ContinuousOn u Ω) (hv : ContinuousOn v Ω)
    (hw : ∀ i, ContinuousOn (w i) Ω) (ht : HasWeakPartialOn Ω 0 u v)
    (hs : ∀ i, HasWeakPartialOn Ω i.succ u (w i)) (i : Fin 3) :
    EqOn (boxPartial i.succ u) (w i) Ω := by
  let partials : Fin 4 → Coordinates → ℝ := Fin.cases v w
  have hc (j : Fin 4) : ContinuousOn (partials j) Ω := by
    cases j using Fin.cases with
    | zero => simpa only [partials, Fin.cases_zero] using hv
    | succ j => simpa only [partials, Fin.cases_succ] using hw j
  have hp (j : Fin 4) : HasWeakPartialOn Ω j u (partials j) := by
    cases j using Fin.cases with
    | zero => simpa only [partials, Fin.cases_zero] using ht
    | succ j => simpa only [partials, Fin.cases_succ] using hs j
  simpa only [partials, Fin.cases_succ] using
    boxPartial_eq_of_continuous_weak_partials hΩ hu hc hp i.succ

/-- Weak spatial jet families with the two base time equations have smooth
representatives on the open domain, given the continuous-factor weak product
rule. Their spatial and time identities hold pointwise. At the empty word the
second time derivative is the original semilinear source evaluated on the
smooth representatives. -/
theorem exists_smooth_representatives (p : BoxSemilinearPolynomial Ω)
    (hΩ : IsOpen Ω)
    (hUs : ∀ (i : Fin 3) s, HasWeakPartialOn Ω i.succ (U s) (U (i :: s)))
    (hVs : ∀ (i : Fin 3) s, HasWeakPartialOn Ω i.succ (V s) (V (i :: s)))
    (hMul : ∀ (i : Fin 3) {f g df dg : Coordinates → ℝ},
      ContinuousOn f Ω → ContinuousOn g Ω → ContinuousOn df Ω → ContinuousOn dg Ω →
      HasWeakPartialOn Ω i.succ f df → HasWeakPartialOn Ω i.succ g dg →
      HasWeakPartialOn Ω i.succ (f * g) (df * g + f * dg))
    (hTimeU : HasWeakPartialOn Ω 0 (U []) (V []))
    (hTimeV : HasWeakPartialOn Ω 0 (V []) (p.eval U V)) :
    ∃ Uc Vc : JetFamily,
      (∀ s, U s =ᵐ[volume.restrict Ω] Uc s) ∧
      (∀ s, V s =ᵐ[volume.restrict Ω] Vc s) ∧
      (∀ i : Fin 3, ∀ s,
        EqOn (boxPartial i.succ (Uc s)) (Uc (i :: s)) Ω ∧
        EqOn (boxPartial i.succ (Vc s)) (Vc (i :: s)) Ω) ∧
      (∀ s, ContDiffOn ℝ ∞ (Uc s) Ω ∧ ContDiffOn ℝ ∞ (Vc s) Ω ∧
        EqOn (boxPartial 0 (Uc s)) (Vc s) Ω ∧
        EqOn (boxPartial 0 (boxPartial 0 (Uc s))) ((p.spatialWord s).eval Uc Vc) Ω) := by
  obtain ⟨Uc, hUc, haeU, hUcs, hUct⟩ :=
    exists_continuousOn_spatial_family_of_weak_time hΩ hUs hVs hTimeU
  have hTimeV_with_Uc := hTimeV.congr Filter.EventuallyEq.rfl
    (p.eval_ae_eq haeU fun _ ↦ Filter.EventuallyEq.rfl)
  let F : JetFamily := fun s ↦ (p.spatialWord s).eval Uc V
  have hFt (s : List (Fin 3)) : HasWeakPartialOn Ω 0 (V s) (F s) :=
    p.hasWeakPartialOn_time_spatial_word hUc hUcs hVs hMul hTimeV_with_Uc s
  have hFs (i : Fin 3) (s : List (Fin 3)) :
      HasWeakPartialOn Ω i.succ (F s) (F (i :: s)) :=
    (p.spatialWord s).hasWeakPartialOn_eval i hUc hUcs hVs (hMul i)
  obtain ⟨Vc, hVc, haeV, hVcs, hVct⟩ :=
    exists_continuousOn_spatial_family_of_weak_time hΩ hVs hFs (hFt [])
  have hUcTime (s : List (Fin 3)) : HasWeakPartialOn Ω 0 (Uc s) (Vc s) :=
    (hUct s).congr Filter.EventuallyEq.rfl (haeV s)
  have hVcTime (s : List (Fin 3)) :
      HasWeakPartialOn Ω 0 (Vc s) ((p.spatialWord s).eval Uc Vc) :=
    (hVct s).congr Filter.EventuallyEq.rfl
      ((p.spatialWord s).eval_ae_eq (fun _ ↦ Filter.EventuallyEq.rfl) haeV)
  refine ⟨Uc, Vc, haeU, haeV, ?_,
    p.contDiffOn_infty_and_time_partials hΩ hUc hVc hUcs hVcs hMul (hUcTime []) (hVcTime [])⟩
  intro i s
  have hFc : ContinuousOn ((p.spatialWord s).eval Uc Vc) Ω :=
    ((p.spatialWord s).toJetPolynomial.contDiffOn_eval 0
      (fun t ↦ contDiffOn_zero.mpr (hUc t)) (fun t ↦ contDiffOn_zero.mpr (hVc t))).continuousOn
  exact ⟨spatial_partial_eq_of_weak_partials hΩ (hUc s) (hVc s)
      (fun j ↦ hUc (j :: s)) (hUcTime s) (fun j ↦ hUcs j s) i,
    spatial_partial_eq_of_weak_partials hΩ (hVc s) hFc
      (fun j ↦ hVc (j :: s)) (hVcTime s) (fun j ↦ hVcs j s) i⟩

end BoxSemilinearPolynomial

end NLW
