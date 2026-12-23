module

public import NLW.Acoustic.FiniteTrialCoefficientJets
public import NLW.Acoustic.FiniteTrialMultiplierDeriv

import all NLW.Acoustic.FiniteTrialCoefficientJets
import all NLW.Acoustic.FiniteNonlinearGalerkin
import all NLW.Acoustic.ShiftedTorusContinuation
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # Flow derivatives of finite trial coefficient words -/

public section

namespace NLW

open Set
open scoped ContDiff

local notation "X" => OuterTorus × UnitSphere
local notation "L" => ShiftedAcousticTangentialLetter

/-- Smooth substitution preserves continuity through order `m` and differentiation
along each flow through order `m - 1`. Prepending the flow letter gives the derivative. -/
theorem finiteTrialWord_comp_continuous_and_hasDerivAt
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E} (hU : IsOpen U) {f : E → F} (hf : ContDiffOn ℝ ∞ f U)
    {J : ℝ} {m : ℕ} {u : X → E} (hu : ∀ x, u x ∈ U)
    (hc : ∀ v : List L, v.length ≤ m → Continuous (finiteTrialWord J v u))
    (hd : ∀ (v : List L) (j : L) (x : X), v.length < m →
      DifferentiableAt ℝ (fun s => finiteTrialWord J v u (finiteTrialFlow J j s x)) 0) :
    (∀ w : List L, w.length ≤ m → Continuous (finiteTrialWord J w (f ∘ u))) ∧
    (∀ (w : List L) (j : L) (x : X), w.length < m →
      HasDerivAt (fun s => finiteTrialWord J w (f ∘ u) (finiteTrialFlow J j s x))
        (finiteTrialWord J (j :: w) (f ∘ u) x) 0) := by
  have hf' (x : X) : ContDiffAt ℝ ∞ f (u x) := hf.contDiffAt (hU.mem_nhds (hu x))
  have hex (w : List L) (hw : w.length ≤ m) :
      finiteTrialWord J w (f ∘ u) = fun x => ((chainTerms w).map fun t => t.eval J f u x).sum :=
    funext (chain_expansion J f u w hf' (fun v j x hv => hd v j x (hv.trans_le hw)))
  have hlength (w : List L) {t : ChainTerm} (ht : t ∈ chainTerms w) (i : Fin t.arity) :
      (t.word i).length ≤ w.length :=
    (t.word_length_le i).trans_eq (chainTerm_order w ht).1
  constructor
  · intro w hw
    rw [hex w hw]
    exact continuous_list_sum _ fun t ht =>
      t.eval_continuous J f u hf' (hc [] (Nat.zero_le m))
        (fun i => hc _ ((hlength w ht i).trans hw))
  · intro w j x hw
    have hterm (t : ChainTerm) (ht : t ∈ chainTerms w) :=
      hasDerivAt_chainTerm J j f u t x (hf' x)
        (hd [] j x ((Nat.zero_le w.length).trans_lt hw)).hasDerivAt
        (fun i => (hd _ j x ((hlength w ht i).trans_lt hw)).hasDerivAt)
    have hsum := hasDerivAt_listSum (chainTerms w)
      (fun t s => t.eval J f u (finiteTrialFlow J j s x))
      (fun t => (t.extend j).eval J f u x + ∑ i, (t.update j i).eval J f u x) hterm
    have hflow :
        DifferentiableAt ℝ (fun s => finiteTrialWord J w (f ∘ u) (finiteTrialFlow J j s x)) 0 := by
      rw [hex w hw.le]
      exact hsum.differentiableAt
    rw [finiteTrialWord]
    exact hflow.hasDerivAt

local instance : CompactSpace UnitSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)

/-- For a smooth matrix projection of the actual finite trial coefficients, the
continuous words through order `m` give operator-norm shifted coefficient
derivatives whenever the prepended word is still within that order. -/
theorem exists_hasShiftedCoefficientDeriv_finiteAcousticTrial
    (N : ℕ) (mode : FiniteGraphNormalization) {ε : ℝ} (hε : ε ≠ 0) (α ℓ δ γ : ℝ)
    {G : FiniteAcousticCoefficientTuple → (Fin 6 → Fin 6 → ℝ)} (hG : ContDiff ℝ ∞ G)
    (J : ℝ) (m : ℕ) (background : ℝ → C(X, FiniteAcousticBackground))
    (q : ℝ × shiftedAcousticTrial N)
    (hq : ∀ x, finiteAcousticTrialPoint N background q x ∈ finiteAcousticPointDomain mode ε α ℓ γ)
    (hc : ∀ v : List L, v.length ≤ m → Continuous (finiteTrialWord J v (background q.1)))
    (hd : ∀ (v : List L) (j : L) (x : X), v.length < m →
      DifferentiableAt ℝ (fun s => finiteTrialWord J v (background q.1)
        (finiteTrialFlow J j s x)) 0) :
    let a := G ∘ finiteAcousticPointCoefficients mode ε α ℓ δ γ ∘
      finiteAcousticTrialPoint N background q
    ∃ A : (w : List L) → w.length ≤ m → C(X, Fin 6 → Fin 6 → ℝ),
      (∀ w hw, ⇑(A w hw) = finiteTrialWord J w a) ∧
      ∀ (w : List L) (hw : w.length < m) (j : L),
        HasShiftedCoefficientDeriv J j
          (continuousMatrixMultiplier (ν := outerTransverseMeasure) (A w hw.le))
          (continuousMatrixMultiplier (ν := outerTransverseMeasure) (A (j :: w) hw)) := by
  let u := finiteAcousticTrialPoint N background q
  let z (v : List L) := graphTangentialWord (shiftedAcousticTrialTangentialDeriv N J) v q.2
  let g (v : List L) := shiftedAcousticTrialArrayLift N (z v)
  have hsplit (v : List L) (hv : v.length ≤ m) :
      finiteTrialWord J v u = fun x => (finiteTrialWord J v (background q.1) x, g v x) :=
    funext (finiteTrialWord_trialPoint N J v background q (fun r j x hr => hd r j x (hr.trans_le hv)))
  have huc (v : List L) (hv : v.length ≤ m) : Continuous (finiteTrialWord J v u) := by
    rw [hsplit v hv]
    exact (hc v hv).prodMk (g v).continuous
  have hud (v : List L) (j : L) (x : X) (hv : v.length < m) :
      DifferentiableAt ℝ (fun s => finiteTrialWord J v u (finiteTrialFlow J j s x)) 0 := by
    rw [hsplit v hv.le]
    apply (hd v j x hv).prodMk
    have ha : HasDerivAt (fun s => g v (finiteTrialFlow J j s x)) (g (j :: v) x) 0 := by
      apply hasDerivAt_pi.mpr
      intro i
      exact (ContinuousMap.evalCLM ℝ x).hasFDerivAt.comp_hasDerivAt 0
        (hasDerivAt_shiftedAcousticTrialLift N J j (z v) i)
    exact ha.differentiableAt
  obtain ⟨hword, hflow⟩ := finiteTrialWord_comp_continuous_and_hasDerivAt
    (isOpen_finiteAcousticPointDomain mode hε α ℓ γ)
    (hG.comp_contDiffOn (contDiffOn_finiteAcousticPointCoefficients mode hε α ℓ δ γ))
    hq huc hud
  refine ⟨fun w hw => ⟨_, hword w hw⟩, fun w hw => rfl, ?_⟩
  intro w hw j
  exact hasShiftedCoefficientDeriv_continuous_matrix_multiplier J j _ _
    (fun x => hflow w j x hw)

end NLW
