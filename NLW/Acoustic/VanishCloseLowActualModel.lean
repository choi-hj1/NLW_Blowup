module

public import NLW.Acoustic.VanishCloseLowActualGapJets

import all NLW.Acoustic.VanishCloseLowPreMetric
import all NLW.Acoustic.VanishCloseLowPreMetricSymbol
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Jets of a function of the scaled frequency in two metrics

(8.8). A test of a slow parameter, the position, the direction and the scaled length `l √(σ + ⟨o, M
o⟩)` has bounded spatial jets, and close jets when the parameters, the directions, the numbers `σ`
and the metrics `M` are close. Here `l` is the scaled bracket, and `σ` is the part of the squared
length which vanishes at large frequencies.

* `vanishCloseLowModel`: the function.
* `isBigO_vanishCloseLowModel`, `isLittleO_vanishCloseLowModel`: its jets.
-/

public section

noncomputable section

open Asymptotics Filter Function Set Metric
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "J" => japaneseBracket
local notation "Mat" => (Space →L[ℝ] Space)

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V]
  [NormedSpace ℝ V]

/-- The test `F` at the parameter `w x`, the position `x`, the direction `d` and the scaled length
`l √(σ + ⟨o, M x o⟩)`. -/
@[expose] def vanishCloseLowModel (F : E × Space × Space × ℝ → V) (w : Space → E) (d : Space)
    (l σ : ℝ) (o : Space) (M : Space → Mat) (x : Space) : V :=
  F (w x, x, d, l * √(σ + ⟪o, M x o⟫_ℝ))

section Model

private abbrev ModelAmbient (E : Type*) := E × Space × Space × ℝ × ℝ × ℝ

private def modelMap (x : ModelAmbient E) : E × Space × Space × ℝ :=
  (x.1, x.2.1, x.2.2.1, x.2.2.2.1 * √(x.2.2.2.2.1 + x.2.2.2.2.2))

private def modelRegion (E : Type*) : Set (ModelAmbient E) := {x | 0 < x.2.2.2.2.1 + x.2.2.2.2.2}

omit [NormedSpace ℝ E] in
private theorem isOpen_modelRegion : IsOpen (modelRegion E) :=
  isOpen_lt continuous_const (by fun_prop)

private theorem contDiffAt_modelMap {x : ModelAmbient E} (hx : x ∈ modelRegion E) :
    ContDiffAt ℝ ∞ modelMap x := by
  have hs : ContDiffAt ℝ ∞ (fun x : ModelAmbient E ↦ x.2.2.2.2.1 + x.2.2.2.2.2) x := by fun_prop
  have hr := hs.sqrt (ne_of_gt hx)
  have hl : ContDiffAt ℝ ∞ (fun x : ModelAmbient E ↦ x.2.2.2.1) x := by fun_prop
  have h₁ : ContDiffAt ℝ ∞ (fun x : ModelAmbient E ↦ x.1) x := by fun_prop
  have h₂ : ContDiffAt ℝ ∞ (fun x : ModelAmbient E ↦ x.2.1) x := by fun_prop
  have h₃ : ContDiffAt ℝ ∞ (fun x : ModelAmbient E ↦ x.2.2.1) x := by fun_prop
  exact h₁.prodMk (h₂.prodMk (h₃.prodMk (hl.mul hr)))

private def modelCompact (T : Set E) (r Λ S lo D : ℝ) : Set (ModelAmbient E) :=
  T ×ˢ (closedBall (0 : Space) r ×ˢ (closedBall (0 : Space) 1 ×ˢ (Icc (0 : ℝ) Λ ×ˢ
    ((Icc (0 : ℝ) S ×ˢ Icc (-D) D) ∩ {z | lo ≤ z.1 + z.2}))))

omit [NormedSpace ℝ E] in
private theorem isCompact_modelCompact {T : Set E} (hT : IsCompact T) (r Λ S lo D : ℝ) :
    IsCompact (modelCompact T r Λ S lo D) :=
  hT.prod ((isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod
    (isCompact_Icc.prod ((isCompact_Icc.prod isCompact_Icc).inter_right
      (isClosed_le continuous_const (by fun_prop))))))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem modelCompact_subset {T : Set E} {r Λ S lo D : ℝ} (hlo : 0 < lo) :
    modelCompact T r Λ S lo D ⊆ modelRegion E := fun _ hx ↦ hlo.trans_le hx.2.2.2.2.2

end Model

/-- One family of arguments of the model: the parameter `w` stays in the compact set `T`, the
metric is bounded at the base point, and the squared length is bounded from below. -/
structure VanishCloseLowModelArgs {A : Type*} (T : Set E) (r Λ S lo D : ℝ) (y : A → Space)
    (w : A → Space → E) (d : A → Space) (l σ : A → ℝ) (o : A → Space) (M : A → Space → Mat) :
    Prop where
  param : ∀ a, w a (y a) ∈ T
  base : ∀ a, y a ∈ closedBall (0 : Space) r
  direction : ∀ a, ‖d a‖ ≤ 1
  scale : ∀ a, l a ∈ Icc (0 : ℝ) Λ
  offset : ∀ a, σ a ∈ Icc (0 : ℝ) S
  covector : ∀ a, ‖o a‖ ≤ 1
  metric : ∀ a, ‖M a (y a)‖ ≤ D
  lower : ∀ a, lo ≤ σ a + ⟪o a, M a (y a) (o a)⟫_ℝ

variable {A : Type*} {L : Filter A} {m : ℕ} {T : Set E} {r Λ S lo D : ℝ} {y o d d₁ d₂ : A → Space}
  {l σ σ₁ σ₂ : A → ℝ} {w w₁ w₂ : A → Space → E} {M M₁ M₂ : A → Space → Mat}
  {F : E × Space × Space × ℝ → V}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem model_mem (h : VanishCloseLowModelArgs T r Λ S lo D y w d l σ o M) (a : A) :
    (w a (y a), y a, d a, l a, σ a, lowPreEval (o a) (M a (y a))) ∈ modelCompact T r Λ S lo D := by
  have h₁ : |lowPreEval (o a) (M a (y a))| ≤ D :=
    ((lowPreEval (o a)).le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _)
      (norm_lowPreEval_le (h.covector a))).trans (h.metric a))
  exact ⟨h.param a, h.base a, mem_closedBall_zero_iff.2 (h.direction a), h.scale a,
    ⟨h.offset a, abs_le.1 h₁⟩, h.lower a⟩

/-- The jets of the model along one family are bounded. -/
theorem isBigO_vanishCloseLowModel [FiniteDimensional ℝ E] (hF : ContDiff ℝ m F) (hT : IsCompact T)
    (hlo : 0 < lo) (h : VanishCloseLowModelArgs T r Λ S lo D y w d l σ o M)
    (hw : LowPreJetClose L m y w w) (hM : LowPreJetClose L m y M M) {j : ℕ} (hj : j ≤ m) :
    (fun a ↦ iteratedFDeriv ℝ j
      (vanishCloseLowModel F (w a) (d a) (l a) (σ a) (o a) (M a)) (y a)) =O[L] fun _ ↦ (1 : ℝ) := by
  have hcy : LowPreJetClose L m y (fun _ x ↦ x) fun _ (x : Space) ↦ x :=
    lowPreJetClose_fixed contDiff_id (isCompact_closedBall _ _) h.base
  have hcd := lowPreJetClose_const_self (L := L) (m := m) (e := y)
    (isCompact_closedBall (0 : Space) 1) fun a ↦ mem_closedBall_zero_iff.2 (h.direction a)
  have hcl := lowPreJetClose_const_self (L := L) (m := m) (e := y) isCompact_Icc h.scale
  have hcσ := lowPreJetClose_const_self (L := L) (m := m) (e := y) isCompact_Icc h.offset
  have hall := hw.prodMk (hcy.prodMk (hcd.prodMk (hcl.prodMk (hcσ.prodMk
    (hM.clm_comp fun a ↦ norm_lowPreEval_le (h.covector a))))))
  have h' := isBigO_lowPre_family_comp (L := L) (Ω := Unit)
    (q := fun z : Unit × (E × Space × Space × ℝ) ↦ F z.2) (s := fun _ ↦ ()) (e := y) hj
    (fun _ ↦ hF) (fun k hk ↦ (hF.continuous_iteratedFDeriv (by exact_mod_cast hk)).comp
      continuous_snd) isOpen_modelRegion (isCompact_modelCompact hT r Λ S lo D)
    (modelCompact_subset hlo) (fun x hx ↦ contDiffAt_modelMap hx) hall.left (model_mem h)
    hall.bounded
  exact h'

/-- The jets of the model along two close families are close. -/
theorem isLittleO_vanishCloseLowModel [FiniteDimensional ℝ E] (hF : ContDiff ℝ m F)
    (hT : IsCompact T) (hlo : 0 < lo)
    (h₁ : VanishCloseLowModelArgs T r Λ S lo D y w₁ d₁ l σ₁ o M₁)
    (h₂ : VanishCloseLowModelArgs T r Λ S lo D y w₂ d₂ l σ₂ o M₂)
    (hw : LowPreJetClose L m y w₁ w₂) (hM : LowPreJetClose L m y M₁ M₂)
    (hd : Tendsto (fun a ↦ d₁ a - d₂ a) L (𝓝 0)) (hσ : Tendsto (fun a ↦ σ₁ a - σ₂ a) L (𝓝 0))
    {j : ℕ} (hj : j ≤ m) :
    (fun a ↦ iteratedFDeriv ℝ j
        (vanishCloseLowModel F (w₁ a) (d₁ a) (l a) (σ₁ a) (o a) (M₁ a)) (y a) -
      iteratedFDeriv ℝ j
        (vanishCloseLowModel F (w₂ a) (d₂ a) (l a) (σ₂ a) (o a) (M₂ a)) (y a))
      =o[L] fun _ ↦ (1 : ℝ) := by
  have hcy : LowPreJetClose L m y (fun _ x ↦ x) fun _ (x : Space) ↦ x :=
    lowPreJetClose_fixed contDiff_id (isCompact_closedBall _ _) h₁.base
  have hcd : LowPreJetClose L m y (fun a _ ↦ d₁ a) fun a (_ : Space) ↦ d₂ a :=
    lowPreJetClose_const (IsBigO.of_bound 1 (.of_forall fun a ↦ by
      simpa only [norm_one, mul_one] using h₂.direction a)) ((isLittleO_one_iff ℝ).2 hd)
  have hcl := lowPreJetClose_const_self (L := L) (m := m) (e := y) isCompact_Icc h₁.scale
  have hcσ : LowPreJetClose L m y (fun a _ ↦ σ₁ a) fun a (_ : Space) ↦ σ₂ a :=
    lowPreJetClose_const (isBigO_lowPre_of_isCompact continuous_id isCompact_Icc h₂.offset)
      ((isLittleO_one_iff ℝ).2 hσ)
  have hall := hw.prodMk (hcy.prodMk (hcd.prodMk (hcl.prodMk (hcσ.prodMk
    (hM.clm_comp fun a ↦ norm_lowPreEval_le (h₁.covector a))))))
  exact isLittleO_lowPre_family_comp (L := L) (Ω := Unit)
    (q := fun z : Unit × (E × Space × Space × ℝ) ↦ F z.2) (s := fun _ ↦ ()) (e := y) hj
    (fun _ ↦ hF) (fun k hk ↦ (hF.continuous_iteratedFDeriv (by exact_mod_cast hk)).comp
      continuous_snd) isOpen_modelRegion (isCompact_modelCompact hT r Λ S lo D)
    (modelCompact_subset hlo) (fun x hx ↦ contDiffAt_modelMap hx) hall.left hall.right
    (model_mem h₁) (model_mem h₂) hall.bounded hall.close

end NLW
