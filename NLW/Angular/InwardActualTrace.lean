module

public import NLW.Angular.InwardCommonHistory
public import NLW.Angular.InwardPhysicalTrace
public import NLW.Angular.ChartDilation

import NLW.Angular.InwardRadialReplacement
import all NLW.Angular.InwardSpherePatch
import NLW.Radial.ScaleLimit
import NLW.Angular.UniformPullback
import all NLW.Angular.HigherPatching
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Actual inward velocity traces

The common physical extension gives matching-radius velocity traces and
closed-window radial jet bounds. The packet position and translated angles
are independent in the chart estimates.
-/

public section

open Set Filter
open scoped ContDiff Topology Pointwise

namespace NLW
namespace InwardSequenceStage

open SlowProfile

/-- The closed radial domain before axial substitution. -/
abbrev inwardAxialDomain (a : ℝ) : Set InwardTracePoint :=
  (Ici a ×ˢ (univ : Set ℝ)) ×ˢ univ

private theorem rapid_of_uniform_budget {a : ℝ} (f : SlowProfile a)
    (B : Set (ℝ × ℝ))
    (hb : ∀ n j b s : ℕ, ∃ C : ℝ, ∀ z : profileDomain a,
      profileSlowWeight B b s z * f.jetSeminorm n j z ≤ C) :
    RapidProfile a B f.representative := by
  refine ⟨f.locallyRapid_representative.contDiffOn, fun n j b s ↦ ?_⟩
  obtain ⟨C, hC⟩ := hb n j b s
  refine ⟨C, fun z hz q ↦ ?_⟩
  let x : profileDomain a := ⟨z, hz⟩
  have hm := (f.summable_jetSeminorm n j x).le_tsum q
    (fun l _ ↦ mul_nonneg (pow_nonneg (zero_le_one.trans (one_le_lattice_weight l)) _)
      (norm_nonneg _))
  calc
    _ = profileSlowWeight B b s x * (latticeWeight q ^ j *
        ‖iteratedFDerivWithin ℝ n (fun y ↦ f.representative y q) (profileDomain a) x‖) := by ring
    _ ≤ profileSlowWeight B b s x * f.jetSeminorm n j x :=
      mul_le_mul_of_nonneg_left hm (zero_le_one.trans (one_le_profile_slow_weight B b s x))
    _ ≤ C := hC x

private theorem iteratedFDeriv_radial_slice {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a t : ℝ} {g : ℝ × E → F}
    (hg : ContDiffOn ℝ ∞ g (Ici a ×ˢ univ)) (ht : a ≤ t)
    (x : E) (n : ℕ) (v : Fin n → E) :
    iteratedFDeriv ℝ n (fun y ↦ g (t, y)) x v =
      iteratedFDerivWithin ℝ n g (Ici a ×ˢ univ) (t, x) (fun i ↦ (0, v i)) := by
  let b : ℝ × E := (t, 0)
  let L := ContinuousLinearMap.inr ℝ ℝ E
  let s : Set (ℝ × E) := Ici (a - t) ×ˢ univ
  have hs : UniqueDiffOn ℝ s :=
    UniqueDiffOn.prod (uniqueDiffOn_Ici (a - t)) uniqueDiffOn_univ
  have hshift : b +ᵥ s = Ici a ×ˢ (univ : Set E) := by
    ext w
    rw [mem_vadd_set_iff_neg_vadd_mem]
    change (a - t ≤ -t + w.1 ∧ (0 + w.2) ∈ univ) ↔ (a ≤ w.1 ∧ w.2 ∈ univ)
    simp only [mem_univ, and_true]
    constructor <;> intro h <;> linarith only [h]
  let g' := fun w : ℝ × E ↦ g (b + w)
  have hg' : ContDiffOn ℝ ∞ g' s := hg.comp
    (contDiff_const.add contDiff_id).contDiffOn (fun w hw ↦ by
      rw [← hshift]
      exact ⟨w, hw, rfl⟩)
  have hpre : L ⁻¹' s = univ := by
    ext w
    change (a - t ≤ 0 ∧ w ∈ univ) ↔ w ∈ univ
    simp only [sub_nonpos.mpr ht, true_and]
  have hx : L x ∈ s := by
    change x ∈ L ⁻¹' s
    rw [hpre]
    exact mem_univ _
  have heq : g' ∘ L = fun y ↦ g (t, y) := by
    funext y
    change g (t + 0, 0 + y) = _
    rw [add_zero, zero_add]
  have h := L.iteratedFDerivWithin_comp_right hg' hs (hpre ▸ uniqueDiffOn_univ)
    hx (show (n : ℕ∞ω) ≤ ∞ by simp)
  rw [hpre, iteratedFDerivWithin_univ, heq, show g' = (fun w ↦ g (b + w)) from rfl,
    iteratedFDerivWithin_comp_add_left, hshift] at h
  simpa only [ContinuousMultilinearMap.compContinuousLinearMap_apply, b, L,
    ContinuousLinearMap.inr_apply, Prod.mk_add_mk, add_zero, zero_add] using
    congrArg (fun L : ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ E) F ↦ L v) h

private theorem iteratedFDerivWithin_directional_snoc {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : Set E} {f : E → F} (hs : UniqueDiffOn ℝ s)
    (hf : ContDiffOn ℝ ∞ f s) {x : E} (hx : x ∈ s) (n : ℕ)
    (v : Fin n → E) (e : E) :
    iteratedFDerivWithin ℝ (n + 1) f s x (Fin.snoc v e) =
      iteratedFDerivWithin ℝ n (fun y ↦ fderivWithin ℝ f s y e) s x v := by
  rw [iteratedFDerivWithin_succ_apply_right hs hx, Fin.init_snoc, Fin.snoc_last]
  exact (iteratedFDerivWithin_clm_apply_const_apply hs (hf.fderivWithin hs (m := ∞) (by simp))
    (by simp) hx).symm

private theorem iteratedFDerivWithin_mixed_radial {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a t : ℝ} {g : ℝ × E → F}
    (hg : ContDiffOn ℝ ∞ g (Ici a ×ˢ univ)) (ht : a ≤ t)
    (x : E) (n j : ℕ) (v : Fin n → E) :
    iteratedFDerivWithin ℝ (n + j) g (Ici a ×ˢ univ) (t, x)
        (Fin.append (fun i ↦ (0, v i)) (fun _ : Fin j ↦ (1, 0))) =
      iteratedFDeriv ℝ n (fun y ↦ iteratedDerivWithin j (fun s ↦ g (s, y)) (Ici a) t) x v := by
  induction j generalizing g with
  | zero =>
    rw [show Fin.append (fun i ↦ ((0 : ℝ), v i)) (fun _ : Fin 0 ↦ (1, 0)) =
      (fun i ↦ (0, v i)) from Fin.append_right_nil _ _ rfl]
    simp only [iteratedDerivWithin_zero]
    exact (iteratedFDeriv_radial_slice hg ht x n v).symm
  | succ j ih =>
    let s : Set (ℝ × E) := Ici a ×ˢ univ
    have hs : UniqueDiffOn ℝ s := UniqueDiffOn.prod (uniqueDiffOn_Ici a) uniqueDiffOn_univ
    have hx : (t, x) ∈ s := ⟨ht, mem_univ _⟩
    let f := fun y ↦ fderivWithin ℝ g s y ((1, 0) : ℝ × E)
    have hf : ContDiffOn ℝ ∞ f s :=
      (hg.fderivWithin hs (m := ∞) (by simp)).clm_apply contDiffOn_const
    have hconst : (fun _ : Fin (j + 1) ↦ ((1, 0) : ℝ × E)) =
        Fin.snoc (fun _ : Fin j ↦ (1, 0)) (1, 0) := by
      funext i
      simp [Fin.snoc]
    rw [hconst, Fin.append_snoc]
    have he := iteratedFDerivWithin_directional_snoc hs hg hx (n + j)
      (Fin.append (fun i ↦ ((0 : ℝ), v i)) (fun _ : Fin j ↦ (1, 0))) (1, 0)
    change _ = iteratedFDeriv ℝ n _ x v
    refine he.trans ?_
    change iteratedFDerivWithin ℝ (n + j) f s (t, x) _ = _
    rw [ih hf]
    simp_rw [iteratedDerivWithin_succ']
    congr 2
    funext y
    apply iteratedDerivWithin_congr _ ht
    intro r hr
    let e : ℝ × E := (1, 0)
    have hline : HasDerivAt (fun s : ℝ ↦ (s, y)) e r :=
      (hasDerivAt_id' r).prodMk (hasDerivAt_const r y)
    have hm : MapsTo (fun s : ℝ ↦ (s, y)) (Ici a) s := fun _ h ↦ ⟨h, mem_univ _⟩
    exact (((hg.differentiableOn (by simp) (r, y) (hm hr)).hasFDerivWithinAt.comp_hasDerivWithinAt r hline.hasDerivWithinAt hm).derivWithin
      (uniqueDiffOn_Ici a r hr)).symm

variable {ι : Type*} {N Λ M : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ}
  {a J D ε : ι → ℝ} {aStar d : ℝ}
  {P : ∀ u, InwardPacketData N Λ aStar (J u) (D u) d}
  {S : ∀ u, ℕ → InwardSequenceStage (a u) (fun _ : Unit ↦ (P u).count)}

/-- The sharp first-profile bound and the general history budgets control the
independent axial reconstruction on the closed radial half-space. -/
theorem exists_uniform_fastTrace_sharp_jet_bound
    (hweighted : ∀ n j b s : ℕ, ∃ C ≥ (0 : ℝ),
      ∀ r ≤ M, ∀ u k m, m ≤ r + 2 → ∀ l ≤ n, ∀ w ≤ j, ∀ z : profileDomain (a u),
        profileSlowWeight (tsupport ((P u).envelope k)) b s z *
          ((S u r).fast () k m).jetSeminorm l w z ≤
            C * (ε u ^ (-1 / 128 : ℝ)) ^ (8 * m))
    (hsharp : ∀ n j : ℕ, ∃ C ≥ (0 : ℝ), ∀ u r, r ≤ M → ∀ k (z : profileDomain (a u)),
      z.val.1 ≤ 2 → ((S u r).fast () k 1).jetSeminorm n j z ≤ C)
    (hε : ∀ u, 0 < ε u) (hA : IncidentLabels N Λ) :
    (∀ r ≤ M, ∀ u k m, m ≤ r + 2 → ContDiffOn ℝ ∞
      (fastTrace P hA.d (S u r) k m) (inwardAxialDomain (a u))) ∧
    ∀ n : ℕ, ∃ C ≥ (0 : ℝ), ∀ r ≤ M, ∀ u k m, m ≤ r + 2 →
      ∀ z : InwardTracePoint, z ∈ inwardAxialDomain (a u) → z.1.1 ≤ 2 →
        ‖iteratedFDerivWithin ℝ n (fastTrace P hA.d (S u r) k m) (inwardAxialDomain (a u)) z‖ ≤
          C * (if m ≤ 1 then 1 else (ε u ^ (-1 / 128 : ℝ)) ^ (8 * m)) := by
  have hrec (r : ℕ) (hr : r ≤ M) (u : ι) (k : Fin (P u).count) (m : ℕ)
      (hm : m ≤ r + 2) :=
    (rapid_of_uniform_budget ((S u r).fast () k m) (tsupport ((P u).envelope k))
      (fun n j b s ↦ by
        obtain ⟨C, _, hC⟩ := hweighted n j b s
        exact ⟨_, fun z ↦ hC r hr u k m hm n le_rfl j le_rfl z⟩)
      ).contDiffOn_and_norm_iteratedFDerivWithin_inward_reconstruct hA.d
  refine ⟨fun r hr u k m hm ↦ (hrec r hr u k m hm).1, fun n ↦ ?_⟩
  obtain ⟨C, hC, hgeneral⟩ := hweighted n n 0 0
  choose A hA₀ hfirst using fun i : ℕ ↦ hsharp i (n - i)
  let W := ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * 3 ^ (n - i)
  let B := ∑ i ∈ Finset.range (n + 1), A i
  have hW : 0 ≤ W := Finset.sum_nonneg fun i _ ↦ by positivity
  have hB : 0 ≤ B := Finset.sum_nonneg fun i _ ↦ hA₀ i
  refine ⟨W * (C + B), mul_nonneg hW (add_nonneg hC hB), ?_⟩
  intro r hr u k m hm z hz hz₂
  let x : profileDomain (a u) := ⟨(z.1.1, z.2.1), hz.1.1, mem_univ _⟩
  let b := (C + B) * (if m ≤ 1 then 1 else (ε u ^ (-1 / 128 : ℝ)) ^ (8 * m))
  have hbound (i : ℕ) (hi : i ∈ Finset.range (n + 1)) :
      ((S u r).fast () k m).jetSeminorm i (n - i) x ≤ b := by
    have hig := Finset.mem_range_succ_iff.mp hi
    have hg := hgeneral r hr u k m hm i hig (n - i) (Nat.sub_le n i) x
    simp only [profileSlowWeight, pow_zero, mul_one, one_mul] at hg
    dsimp only [b]
    split_ifs with hsmall
    · rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
      · simpa only [Nat.mul_zero, pow_zero, mul_one] using hg.trans
          (show C * (ε u ^ (-1 / 128 : ℝ)) ^ (8 * 0) ≤ C + B by
            simpa only [Nat.mul_zero, pow_zero, mul_one] using le_add_of_nonneg_right (a := C) hB)
      · rw [mul_one]
        exact (hfirst i u r hr k x hz₂).trans
          ((Finset.single_le_sum (fun l _ ↦ hA₀ l) hi).trans (le_add_of_nonneg_left hC))
    · exact hg.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB)
        (pow_nonneg (Real.rpow_nonneg (hε u).le _) _))
  refine ((hrec r hr u k m hm).2 n z hz).trans ?_
  rw [mul_assoc, ← show b = (C + B) *
    (if m ≤ 1 then 1 else (ε u ^ (-1 / 128 : ℝ)) ^ (8 * m)) from rfl]
  dsimp only [W]
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (hbound i hi) (by positivity)

/-- The leading axial jet of the packet approximation, before the radial
chain-rule factor is applied. -/
@[expose] noncomputable def fastTraceAxialJet {a : ℝ} (F : InwardTracePoint → ℝ)
    (j : ℕ) {n : ℕ} (v : Fin n → InwardTraceParameters) (z : InwardTracePoint) : ℝ :=
  2 * iteratedFDerivWithin ℝ (n + (j + 1)) F (inwardAxialDomain a) z
    (Fin.append (fun i ↦ ((0, 0), v i)) (fun _ : Fin (j + 1) ↦ ((0, 1), 0)))

/-- Differentiating the fast potential costs one inverse power of epsilon
per additional radial slot. The remainder and the leading axial jet have
uniform constants up to the starting slice. -/
theorem abs_fastTrace_velocity_sub_axial_le {a ε C : ℝ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hC : 0 ≤ C)
    (F : ℕ → InwardTracePoint → ℝ) (r : ℕ)
    (hF : ∀ m ≤ r + 2, ContDiffOn ℝ ∞ (F m) (inwardAxialDomain a))
    {z : ℝ × InwardTraceParameters} (hz : a ≤ z.1) (j : ℕ)
    {n : ℕ} {v : Fin n → InwardTraceParameters} (hv : ∀ i, ‖v i‖ ≤ 1)
    (hjet : ∀ m ≤ r + 2,
      ‖iteratedFDerivWithin ℝ (n + (j + 1)) (F m) (inwardAxialDomain a)
        ((z.1, ε⁻¹ * (z.1 - 1)), z.2)‖ ≤
          C * (if m ≤ 1 then 1 else (ε ^ (-1 / 128 : ℝ)) ^ (8 * m))) :
    let w := ((z.1, ε⁻¹ * (z.1 - 1)), z.2)
    let G := fun p ↦ ∑ m ∈ Finset.range (r + 3), ε ^ (m + 2) * inwardPhysicalAxial ε (F m) p
    |iteratedFDerivWithin ℝ (n + j) (inwardGraphRadial a G) (Ici a ×ˢ univ) z
        (Fin.append (fun i ↦ (0, v i)) (fun _ : Fin j ↦ (1, 0))) -
      ε * fastTraceAxialJet (a := a) (F 0) j v w / ε ^ j| ≤
        (2 * (C * (n + (j + 1) : ℕ) + ((r + 2 : ℕ) : ℝ) * C)) * ε ^ 2 / ε ^ j ∧
      |fastTraceAxialJet (a := a) (F 0) j v w| ≤ 2 * C := by
  intro w G
  constructor
  · have h := abs_inwardPhysicalJet_fast_velocity_sub_le hε hε₁ hC F (r + 2) hF hz j hv hjet
    dsimp only at h
    have he : r + 2 + 1 = r + 3 := by omega
    rw [he] at h
    simpa only [G, w, fastTraceAxialJet, ← mul_assoc, mul_comm ε 2] using h
  · rw [fastTraceAxialJet, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    have hm := hjet 0 (Nat.zero_le _)
    rw [ite_eq_left (Nat.zero_le 1), mul_one] at hm
    let directions : Fin (n + (j + 1)) → InwardTracePoint :=
      Fin.append (fun i ↦ ((0, 0), v i)) (fun _ : Fin (j + 1) ↦ ((0, 1), 0))
    change ‖(iteratedFDerivWithin ℝ (n + (j + 1)) (F 0) (inwardAxialDomain a) w)
      directions‖ ≤ C
    have hdir : ∀ i, ‖directions i‖ ≤ 1 := by
      intro i
      refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) i
      · rw [show directions (Fin.castAdd (j + 1) i) = ((0, 0), v i) from Fin.append_left _ _ _]
        change max ‖(0 : ℝ × ℝ)‖ ‖v i‖ ≤ 1
        rw [norm_zero]
        exact max_le (by norm_num) (hv i)
      · simp [directions, Prod.norm_def]
    exact (ContinuousMultilinearMap.le_mul_prod_of_opNorm_le_of_le
      (b := fun _ ↦ (1 : ℝ)) hm hdir).trans_eq (by simp)

/-- The uniform history bounds control the dephased fast velocity at each
fixed tangential order and at all three radial orders used for the trace. -/
theorem exists_uniform_fastTrace_velocity_jet_bounds
    (A : IncidentLabels N Λ) (hε : ∀ u, 0 < ε u) (hε₁ : ∀ u, ε u ≤ 1)
    (hF : ∀ r ≤ M, ∀ u k m, m ≤ r + 2 → ContDiffOn ℝ ∞
      (fastTrace P A.d (S u r) k m) (inwardAxialDomain (a u)))
    (hjet : ∀ n : ℕ, ∃ C ≥ (0 : ℝ), ∀ r ≤ M, ∀ u k m, m ≤ r + 2 →
      ∀ z : InwardTracePoint, z ∈ inwardAxialDomain (a u) → z.1.1 ≤ 2 →
        ‖iteratedFDerivWithin ℝ n (fastTrace P A.d (S u r) k m) (inwardAxialDomain (a u)) z‖ ≤
          C * (if m ≤ 1 then 1 else (ε u ^ (-1 / 128 : ℝ)) ^ (8 * m)))
    (n j : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ r ≤ M, ∀ u k (z : ℝ × InwardTraceParameters),
      a u ≤ z.1 → z.1 ≤ 2 → ∀ v : Fin n → InwardTraceParameters, (∀ i, ‖v i‖ ≤ 1) →
      let F := fastTrace P A.d (S u r) k
      let w := ((z.1, (ε u)⁻¹ * (z.1 - 1)), z.2)
      let G := fun p ↦ ∑ m ∈ Finset.range (r + 3), ε u ^ (m + 2) *
        inwardPhysicalAxial (ε u) (F m) p
      |iteratedFDerivWithin ℝ (n + j) (inwardGraphRadial (a u) G) (Ici (a u) ×ˢ univ) z
          (Fin.append (fun i ↦ (0, v i)) (fun _ : Fin j ↦ (1, 0))) -
        ε u * fastTraceAxialJet (a := a u) (F 0) j v w / ε u ^ j| ≤
          C * ε u ^ 2 / ε u ^ j ∧
        |fastTraceAxialJet (a := a u) (F 0) j v w| ≤ C := by
  obtain ⟨B, hB, hb⟩ := hjet (n + (j + 1))
  let C := max (2 * (B * (n + (j + 1) : ℕ) + ((M + 2 : ℕ) : ℝ) * B)) (2 * B)
  refine ⟨C, (by positivity : 0 ≤ 2 * B).trans (le_max_right _ _), ?_⟩
  intro r hr u k z hz hz₂ v hv F w G
  have hw : w ∈ inwardAxialDomain (a u) := ⟨⟨hz, mem_univ _⟩, mem_univ _⟩
  obtain ⟨hest, hlead⟩ := abs_fastTrace_velocity_sub_axial_le (hε u) (hε₁ u) hB
    F r (hF r hr u k) hz j hv (fun m hm ↦ hb r hr u k m hm w hw hz₂)
  refine ⟨hest.trans ?_, hlead.trans (le_max_right _ _)⟩
  apply div_le_div_of_nonneg_right _ (pow_nonneg (hε u).le _)
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have hr' : ((r + 2 : ℕ) : ℝ) ≤ ((M + 2 : ℕ) : ℝ) := by
    exact_mod_cast Nat.add_le_add_right hr 2
  have h := mul_le_mul_of_nonneg_right hr' hB
  exact (mul_le_mul_of_nonneg_left
    (add_le_add (le_refl (B * (n + (j + 1) : ℕ))) h)
    (by norm_num : (0 : ℝ) ≤ 2)).trans (le_max_left _ _)

/-- The actual extended velocity in a packet chart, with the translated
angles used as independent coordinates. -/
@[expose] noncomputable def inwardActualChartVelocity {aStar J D d : ℝ}
    {N Λ : ℕ} (P : InwardPacketData N Λ aStar J D d) (A : IncidentLabels N Λ)
    (ε : ℝ) (k : Fin P.count) (V : (ℝ × ℝ) × ℝ × Space → ℝ)
    (z : ℝ × InwardTraceParameters) : ℝ :=
  2 * fderiv ℝ V
    (z.2.2 - ((Λ : ℝ) / (A.P : ℝ) / ε) • z.2.1,
      z.1, J⁻¹ • frameChart (P.centers k) J z.2.1) (0, 1, 0)

/-- On the untapered core the actual globally extended velocity is the
within derivative of the exact radial potential, the slow patch, and the
fast packet in independent parameters. The identity holds on the starting
slice. -/
theorem inwardActualChartVelocity_eq_core
    {a aStar J D d ε K : ℝ} {N Λ : ℕ} (P : InwardPacketData N Λ aStar J D d)
    (A : IncidentLabels N Λ) (S : InwardSequenceStage a (fun _ : Unit ↦ P.count))
    (r : ℕ) {Gb : ℝ → ℝ} (hGb : ContDiffOn ℝ ∞ Gb (Ici a))
    (hF : ∀ k j, j ≤ r + 2 → RapidProfile a univ (S.fast () k j).representative)
    {V : (ℝ × ℝ) × ℝ × Space → ℝ}
    (hV : ∀ m : ℕ, EqOn (iteratedFDeriv ℝ m V)
      (iteratedFDerivWithin ℝ m
        (fun p ↦ S.physicalPotential P A r ε K Gb (p.2.1, J • p.2.2, p.1))
        (univ ×ˢ (Ici a ×ˢ univ))) (univ ×ˢ (Ici a ×ˢ univ)))
    (k : Fin P.count) (x : UnitSphere) (hx : dist x (P.centers k) < 3 * D / J)
    {t : ℝ} (ht : a ≤ t) (hK : 0 < K) (htK : t < K / 4) (θ : ℝ × ℝ) :
    let y := frameProjection (P.centers k) (J • (x : Space))
    inwardActualChartVelocity P A ε k V (t, y, θ) =
      2 * derivWithin (fun s ↦ Gb s + (S.sphereSlow P r ε (s, (x : Space), 0) +
        ∑ j ∈ Finset.range (r + 3), ε ^ (j + 2) * inwardPhysicalAxial ε
          (fastTrace (a := fun _ : Unit ↦ a) (fun _ : Unit ↦ P) A.d (u := ()) S k j) (s, y, θ))) (Ici a) t := by
  intro y
  have hJ : 0 < J := zero_lt_one.trans_le P.radius_ge_one
  have hD : 0 < D := by
    have h := (div_pos_iff_of_pos_right hJ).mp P.taper_pos
    linarith only [h]
  have hy := frameChart_frameProjection_of_mem_inward_taper P k x
    (hx.le.trans (div_le_div_of_nonneg_right (by linarith only [hD]) hJ.le))
  let φ := θ - ((Λ : ℝ) / (A.P : ℝ) / ε) • y
  let s : Set ((ℝ × ℝ) × ℝ × Space) := univ ×ˢ (Ici a ×ˢ univ)
  let p := (φ, t, (x : Space))
  have hp : p ∈ s := ⟨mem_univ _, ht, mem_univ _⟩
  have hs : UniqueDiffOn ℝ s := UniqueDiffOn.prod uniqueDiffOn_univ
    (UniqueDiffOn.prod (uniqueDiffOn_Ici a) uniqueDiffOn_univ)
  let f := fun p : (ℝ × ℝ) × ℝ × Space ↦
    S.physicalPotential P A r ε K Gb (p.2.1, J • p.2.2, p.1)
  let e : (ℝ × ℝ) × ℝ × Space := (0, 1, 0)
  have h := congrArg (fun L : ContinuousMultilinearMap ℝ
      (fun _ : Fin 1 ↦ (ℝ × ℝ) × ℝ × Space) ℝ ↦ L (fun _ ↦ e)) (hV 1 hp)
  rw [iteratedFDeriv_one_apply, iteratedFDerivWithin_one_apply (hs p hp)] at h
  have hf : ContDiffOn ℝ ∞ f s :=
    (S.contDiffOn_physicalPotential P A r ε K hGb hF).comp
      (by fun_prop) (fun w hz ↦ show (w.2.1, J • w.2.2, w.1) ∈ Ici a ×ˢ univ
        from ⟨hz.2.1, mem_univ _⟩)
  have hline : HasDerivAt (fun q : ℝ ↦ (φ, q, (x : Space))) e t :=
    (hasDerivAt_const t φ).prodMk ((hasDerivAt_id' t).prodMk (hasDerivAt_const t (x : Space)))
  have hmaps : MapsTo (fun q : ℝ ↦ (φ, q, (x : Space))) (Ici a) s :=
    fun _ hz ↦ ⟨mem_univ _, hz, mem_univ _⟩
  have hfline := ((hf.differentiableOn (by simp) p hp).hasFDerivWithinAt.comp_hasDerivWithinAt
    t hline.hasDerivWithinAt hmaps).derivWithin (uniqueDiffOn_Ici a t ht)
  change derivWithin (fun q ↦ f (φ, q, (x : Space))) (Ici a) t =
    fderivWithin ℝ f s p e at hfline
  change fderiv ℝ V p e = fderivWithin ℝ f s p e at h
  have hpatch : ContDiffOn ℝ ∞ (S.sphereCorrection P A r ε) (inwardSphereDomain a) := by
    unfold sphereCorrection
    exact (S.contDiffOn_sphereSlow P r ε).add (ContDiffOn.sum fun i _ ↦
      S.contDiffOn_sphereTaperedFast P A r ε i (hF i))
  have hslow := S.contDiffOn_sphereSlow P r ε
  have hfast := S.contDiffOn_sphereChartFast P A r ε k (hF k)
  let z : InwardSpherePoint := (t, (x : Space), φ)
  have hz : z ∈ inwardSphereDomain a := ⟨ht, mem_univ _⟩
  have hs₁ : ContDiffOn ℝ ∞ (fun w : InwardSpherePoint ↦ Gb w.1)
      (inwardSphereDomain a) := hGb.comp contDiff_fst.contDiffOn (fun _ hw ↦ hw.1)
  have hlocal : (fun q : ℝ ↦ f (φ, q, (x : Space))) =ᶠ[𝓝 t]
      (fun q ↦ Gb q + S.sphereCorrection P A r ε (q, (x : Space), φ)) := by
    filter_upwards [Iio_mem_nhds htK] with q hq
    change S.physicalPotential P A r ε K Gb (q, J • (x : Space), φ) = _
    rw [S.physicalPotential_smul P A r ε K Gb q x φ, inwardTaperedGraph]
    have hc : q / K ≤ 1 / 4 := (div_le_iff₀ hK).2 (by linarith only [mem_Iio.mp hq])
    rw [show (q, (x : Space), φ).1 = q from rfl, inwardRadialCutoff_eq_one hc, one_mul]
  have hcore := congrArg (fun L : ContinuousMultilinearMap ℝ
      (fun _ : Fin 0 ↦ InwardSpherePoint) ℝ ↦ L (fun i ↦ Fin.elim0 i))
    (S.iteratedFDerivWithin_sphereCorrection_velocity_core P A r ε k Gb
      (z := z) hx 0)
  simp only [iteratedFDerivWithin_zero_apply] at hcore
  rw [inwardSphereVelocity_eq_derivWithin ((hs₁.add hpatch).differentiableOn (by simp)) hz,
    inwardSphereVelocity_eq_derivWithin ((hs₁.add (hslow.add hfast)).differentiableOn (by simp))
      hz] at hcore
  unfold inwardActualChartVelocity
  rw [show frameChart (P.centers k) J y = J • (x : Space) from hy,
    inv_smul_smul₀ hJ.ne']
  change 2 * fderiv ℝ V p e = _
  change 2 * derivWithin (fun q ↦ Gb q + S.sphereCorrection P A r ε (q, (x : Space), φ))
    (Ici a) t = 2 * derivWithin (fun q ↦ Gb q + (S.sphereSlow P r ε (q, (x : Space), φ) +
      S.sphereChartFast P A r ε k (q, (x : Space), φ))) (Ici a) t at hcore
  rw [h, ← hfline, hlocal.derivWithin_eq_of_nhds, hcore]
  apply congrArg (fun f : ℝ → ℝ ↦ 2 * derivWithin f (Ici a) t)
  funext q
  simp only [sphereSlow, sphereChartFast, inwardPhysicalAxial, fastTrace]
  rw [show φ + ((Λ : ℝ) / (A.P : ℝ) / ε) • y = θ from sub_add_cancel _ _,
    div_eq_mul_inv (q - 1) ε, mul_comm (q - 1) ε⁻¹]

/-- The dephased chart jet of the common extension is the within jet of
the exact radial background and the local slow and fast potential sums. -/
theorem iteratedFDerivWithin_inwardActualChartVelocity_eq
    {a aStar J D d ε K : ℝ} {N Λ : ℕ} (P : InwardPacketData N Λ aStar J D d)
    (A : IncidentLabels N Λ) (S : InwardSequenceStage a (fun _ : Unit ↦ P.count))
    (r : ℕ) {Gb : ℝ → ℝ} (hGb : ContDiffOn ℝ ∞ Gb (Ici a))
    (hF : ∀ k j, j ≤ r + 2 → RapidProfile a univ (S.fast () k j).representative)
    {V : (ℝ × ℝ) × ℝ × Space → ℝ}
    (hV : ∀ m : ℕ, EqOn (iteratedFDeriv ℝ m V)
      (iteratedFDerivWithin ℝ m
        (fun p ↦ S.physicalPotential P A r ε K Gb (p.2.1, J • p.2.2, p.1))
        (univ ×ˢ (Ici a ×ˢ univ))) (univ ×ˢ (Ici a ×ˢ univ)))
    (k : Fin P.count) (z : ℝ × InwardTraceParameters) (ht : a ≤ z.1)
    (hK : 0 < K) (htK : z.1 < K / 4)
    (hy : z.2.1 ∈ frameChartDisk J)
    (hx : dist (frameChartDirection (P.centers k) J z.2.1) (P.centers k) < 3 * D / J)
    (n : ℕ) :
    let G := fun w : ℝ × InwardTraceParameters ↦ Gb w.1 +
      ((∑ m ∈ Finset.range (r + 1), ε ^ (m + 2) *
        (inwardChartSlowPotential (P.centers k) J P.chart_pos P.chart_lt
          (fun q ↦ ((S.slow () m).value q : ℂ)) (w.1, w.2.1)).re) +
        ∑ m ∈ Finset.range (r + 3), ε ^ (m + 2) * inwardPhysicalAxial ε
          (fastTrace (a := fun _ : Unit ↦ a) (fun _ : Unit ↦ P) A.d (u := ()) S k m) w)
    iteratedFDerivWithin ℝ n (inwardActualChartVelocity P A ε k V) (Ici a ×ˢ univ) z =
      iteratedFDerivWithin ℝ n (inwardGraphRadial a G) (Ici a ×ˢ univ) z := by
  intro G
  have hJ : 0 < J := zero_lt_one.trans_le P.radius_ge_one
  have hG : ContDiffOn ℝ ∞ G (Ici a ×ˢ univ) := by
    have hm : MapsTo (Prod.fst : ℝ × InwardTraceParameters → ℝ) (Ici a ×ˢ univ) (Ici a) :=
      fun _ hw ↦ hw.1
    apply (hGb.comp contDiff_fst.contDiffOn hm).add
    apply ContDiffOn.add
    · apply ContDiffOn.sum
      intro m _
      refine contDiffOn_const.mul (Complex.reCLM.contDiff.comp_contDiffOn ?_)
      refine (contDiffOn_inwardChartSlowPotential (P.centers k) P.chart_pos P.chart_lt
        P.chart_inside (Complex.ofRealCLM.contDiff.comp_contDiffOn (S.slow () m).smooth)).comp
        (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).contDiffOn
        (fun _ hw ↦ ⟨hw.1, mem_univ _⟩)
    · apply ContDiffOn.sum
      intro m hm
      exact contDiffOn_const.mul (contDiffOn_inwardPhysicalAxial
        ((hF k m (by have := Finset.mem_range.mp hm; omega)
          ).contDiffOn_and_norm_iteratedFDerivWithin_inward_reconstruct A.d).1)
  have hpoint (w : ℝ × InwardTraceParameters) (hw : a ≤ w.1) (hwK : w.1 < K / 4)
      (hwy : w.2.1 ∈ frameChartDisk J)
      (hwx : dist (frameChartDirection (P.centers k) J w.2.1) (P.centers k) < 3 * D / J) :
      inwardActualChartVelocity P A ε k V w = inwardGraphRadial a G w := by
    let x := frameChartDirection (P.centers k) J w.2.1
    have hproj : frameProjection (P.centers k) (J • (x : Space)) = w.2.1 := by
      rw [show J • (x : Space) = frameChart (P.centers k) J w.2.1 from
        smul_frameChartDirection hJ _ hwy, frameProjection_frameChart]
    have he := inwardActualChartVelocity_eq_core P A S r hGb hF hV k x hwx hw hK hwK w.2.2
    dsimp only at he
    rw [hproj] at he
    have hchord : J * dist x (P.centers k) ≤ 5 * D := by
      have ht := (lt_div_iff₀ hJ).mp hwx
      have hD : 0 < D := by linarith only [P.chart_pos]
      linarith only [ht, hD]
    rw [inwardGraphRadial_eq_derivWithin hG hw, he]
    congr 1
    apply congrArg (fun f : ℝ → ℝ ↦ derivWithin f (Ici a) w.1)
    funext t
    dsimp only [G, sphereSlow]
    congr 2
    apply Finset.sum_congr rfl
    intro m _
    rw [← hproj, inward_chart_slow_potential_eq (P.centers k) x hJ P.chart_pos
      P.chart_lt P.chart_inside _ t hchord, Complex.ofReal_re]
  let Y := fun w : ℝ × InwardTraceParameters ↦ J⁻¹ • frameChart (P.centers k) J w.2.1
  have hY (w : ℝ × InwardTraceParameters) (hw : w.2.1 ∈ frameChartDisk J) :
      Y w = (frameChartDirection (P.centers k) J w.2.1 : Space) := by
    dsimp only [Y]
    rw [← smul_frameChartDirection hJ _ hw, inv_smul_smul₀ hJ.ne']
  have hparam : ContinuousAt (fun w : ℝ × InwardTraceParameters ↦ w.2.1) z :=
    (continuous_fst.comp continuous_snd).continuousAt
  have hYc : ContinuousAt Y z :=
    (((contDiffAt_frameChart (n := ∞) (P.centers k) hy).continuousAt.comp (x := z) hparam).const_smul J⁻¹)
  have hcont : ContinuousAt (fun w ↦ dist (Y w) (P.centers k : Space)) z :=
    hYc.dist continuousAt_const
  have hx' : dist (Y z) (P.centers k : Space) < 3 * D / J := by
    rw [hY z hy]
    exact hx
  have hdisk : IsOpen (frameChartDisk J) :=
    isOpen_lt (contDiff_planarCoordinates.continuous.norm) continuous_const
  have hloc : inwardActualChartVelocity P A ε k V =ᶠ[𝓝[Ici a ×ˢ univ] z]
      inwardGraphRadial a G := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (continuous_fst.continuousAt.eventually_lt
        continuousAt_const htK),
      mem_nhdsWithin_of_mem_nhds ((continuous_fst.comp continuous_snd).continuousAt.preimage_mem_nhds
        (hdisk.mem_nhds hy)),
      mem_nhdsWithin_of_mem_nhds (hcont.eventually_lt continuousAt_const hx')] with w hw hwt hwy hwx
    exact hpoint w hw.1 hwt hwy (by rwa [hY w hwy] at hwx)
  exact hloc.iteratedFDerivWithin_eq (hpoint z ht htK hy hx) n

/-- The axial velocity and its axial derivative at radius one are the
incident time derivative and the negative angular second derivative divided
by four. The identities are equalities of functions of the independent
tangential parameters. -/
theorem History.fastTrace_matching_functions
    {hN : 0 < N} {hΛ : 4 ≤ Λ} {c : ℕ → ℝ} {ℓ : ℝ} {D₁ : ι → ℝ}
    {p : ∀ u k, InitialProfile (a u) (incidentLabels hN hΛ) ((P u).envelope k)}
    (hist : ∀ u, History (fun _ : Unit ↦ P u) (fun _ ↦ D₁ u) hN hΛ
      (fun _ ↦ p u) c ℓ M (S u))
    (hNlarge : 56033280 ≤ N) (u : ι) (ha₀ : 0 ≤ a u) (ha : a u < 1)
    (r : ℕ) (hr : r ≤ M) (k : Fin (P u).count) :
    let F := fastTrace P (incidentLabels hN hΛ).d (S u r) k 0
    let Q := fun b : InwardTraceParameters ↦
      angularPotential N (incidentAmplitude N Λ ((P u).envelope k) b.1)
    (fun b : InwardTraceParameters ↦ inwardTraceMixedFast F ((1, 0), b)) =
      (fun b ↦ fderiv ℝ (Q b) b.2 (angularTime N)) ∧
    (fun b : InwardTraceParameters ↦ inwardTraceMixedPhase F ((1, 0), b)) =
      (fun b ↦ -(angularSecond (Q b) (angularX N Λ) b.2 +
        angularSecond (Q b) (angularY N Λ) b.2) / 4) := by
  intro F Q
  have hF : ContDiffOn ℝ ∞ F (inwardAxialDomain (a u)) :=
    ((((hist u).bounds r hr).rapid_sphere_fast (P u) (S u r) ha₀ k (Nat.zero_le _)
      ).contDiffOn_and_norm_iteratedFDerivWithin_inward_reconstruct
        (incidentLabels hN hΛ).d).1
  let s : Set InwardTracePoint := (Ioi (a u) ×ˢ (univ : Set ℝ)) ×ˢ univ
  have hs : IsOpen s := (isOpen_Ioi.prod isOpen_univ).prod isOpen_univ
  have hFs : ContDiffOn ℝ ∞ F s := hF.mono
    (fun _ hw ↦ ⟨⟨hw.1.1.le, mem_univ _⟩, mem_univ _⟩)
  have hdiff (w : InwardTracePoint) (hw : w ∈ s) : ContDiffAt ℝ ∞ F w :=
    hFs.contDiffAt (hs.mem_nhds hw)
  have hfast (w : InwardTracePoint) (hw : w ∈ s) :
      ContDiffAt ℝ ∞ (inwardTraceMixedFast F) w :=
    contDiffAt_const.mul (((hdiff w hw).fderiv_right (m := ∞) (by simp)).clm_apply
      contDiffAt_const)
  have hslice {g : InwardTracePoint → ℝ} (b : InwardTraceParameters) (z : ℝ × ℝ)
      (hg : DifferentiableAt ℝ g (z, b)) :
      fderiv ℝ (fun z : ℝ × ℝ ↦ g (z, b)) z (0, 1) =
        fderiv ℝ g (z, b) ((0, 1), 0) := by
    have hline := (hasFDerivAt_id (𝕜 := ℝ) z).prodMk (hasFDerivAt_const b z)
    exact congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ ↦ L (0, 1))
      (hg.hasFDerivAt.comp z hline).fderiv
  have heq (b : InwardTraceParameters) :
      (fun z : ℝ × ℝ ↦ inwardTraceMixedFast F (z, b)) =ᶠ[𝓝 ((1 : ℝ), (0 : ℝ))]
        inwardTraceFast (fun z ↦ F (z, b)) := by
    filter_upwards [(isOpen_Ioi.prod isOpen_univ).mem_nhds
      (show ((1 : ℝ), (0 : ℝ)) ∈ Ioi (a u) ×ˢ univ from ⟨ha, mem_univ _⟩)] with z hz
    unfold inwardTraceMixedFast inwardTraceFast inwardTraceDirectional
    rw [hslice b z ((hdiff (z, b) ⟨hz, mem_univ _⟩).differentiableAt (by simp))]
  have hv (b : InwardTraceParameters) :=
    History.fastTrace_incident_value_and_phase_of_varying_starts P hist hNlarge u ha₀ ha r hr k
      b.1 b.2
  constructor
  · funext b
    exact (heq b).eq_of_nhds.trans (hv b).2.1
  · funext b
    unfold inwardTraceMixedPhase inwardTraceDirectional
    rw [← hslice b (1, 0) ((hfast ((1, 0), b)
      ⟨⟨ha, mem_univ _⟩, mem_univ _⟩).differentiableAt (by simp)),
      (heq b).fderiv_eq]
    exact (hv b).2.2

private theorem iteratedFDeriv_axial_slice {a : ℝ} (ha : a ≤ 1)
    {F : InwardTracePoint → ℝ} (hF : ContDiffOn ℝ ∞ F (inwardAxialDomain a))
    (x : InwardTraceParameters) (n : ℕ) (v : Fin n → InwardTraceParameters) :
    iteratedFDeriv ℝ n (fun y ↦ F ((1, 0), y)) x v =
      iteratedFDerivWithin ℝ n F (inwardAxialDomain a) ((1, 0), x)
        (fun i ↦ ((0, 0), v i)) := by
  let b : InwardTracePoint := ((1, 0), 0)
  let L := ContinuousLinearMap.inr ℝ (ℝ × ℝ) InwardTraceParameters
  let s := inwardAxialDomain (a - 1)
  have hs : UniqueDiffOn ℝ s := UniqueDiffOn.prod
    (UniqueDiffOn.prod (uniqueDiffOn_Ici (a - 1)) uniqueDiffOn_univ) uniqueDiffOn_univ
  have hshift : b +ᵥ s = inwardAxialDomain a := by
    ext w
    rw [mem_vadd_set_iff_neg_vadd_mem]
    change ((a - 1 ≤ -1 + w.1.1 ∧ (-0 + w.1.2) ∈ univ) ∧ (-0 + w.2) ∈ univ) ↔
      ((a ≤ w.1.1 ∧ w.1.2 ∈ univ) ∧ w.2 ∈ univ)
    simp only [mem_univ, and_true]
    constructor <;> intro h <;> linarith only [h]
  let g := fun w : InwardTracePoint ↦ F (b + w)
  have hg : ContDiffOn ℝ ∞ g s := hF.comp
    (contDiff_const.add contDiff_id).contDiffOn (fun w hw ↦ by
      rw [← hshift]
      exact ⟨w, hw, rfl⟩)
  have hpre : L ⁻¹' s = univ := by
    ext w
    change ((a - 1 ≤ 0 ∧ (0 : ℝ) ∈ univ) ∧ w ∈ univ) ↔ w ∈ univ
    simp only [sub_nonpos.mpr ha, mem_univ, and_true]
  have hx : L x ∈ s := by
    change x ∈ L ⁻¹' s
    rw [hpre]
    exact mem_univ _
  have heq : g ∘ L = fun y ↦ F ((1, 0), y) := by
    funext y
    change F ((1 + 0, 0 + 0), 0 + y) = _
    simp only [add_zero, zero_add]
  have h := L.iteratedFDerivWithin_comp_right hg hs (hpre ▸ uniqueDiffOn_univ)
    hx (show (n : ℕ∞ω) ≤ ∞ by simp)
  rw [hpre, iteratedFDerivWithin_univ, heq, show g = (fun w ↦ F (b + w)) from rfl,
    iteratedFDerivWithin_comp_add_left, hshift] at h
  have he := congrArg (fun L : ContinuousMultilinearMap ℝ
    (fun _ : Fin n ↦ InwardTraceParameters) ℝ ↦ L v) h
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, b, L,
    ContinuousLinearMap.inr_apply, Prod.mk_add_mk, add_zero, zero_add] at he
  exact he

/-- At radius one the pure axial leading jets in the velocity estimate are
the mixed tangential derivatives of the incident value and phase. -/
theorem History.fastTraceAxialJet_one_eq_incident
    {hN : 0 < N} {hΛ : 4 ≤ Λ} {c : ℕ → ℝ} {ℓ : ℝ} {D₁ : ι → ℝ}
    {p : ∀ u k, InitialProfile (a u) (incidentLabels hN hΛ) ((P u).envelope k)}
    (hist : ∀ u, History (fun _ : Unit ↦ P u) (fun _ ↦ D₁ u) hN hΛ
      (fun _ ↦ p u) c ℓ M (S u))
    (hNlarge : 56033280 ≤ N) (u : ι) (ha₀ : 0 ≤ a u) (ha : a u < 1)
    (r : ℕ) (hr : r ≤ M) (k : Fin (P u).count)
    (b : InwardTraceParameters) (n : ℕ) (v : Fin n → InwardTraceParameters) :
    let F := fastTrace P (incidentLabels hN hΛ).d (S u r) k 0
    let Q := fun b : InwardTraceParameters ↦
      angularPotential N (incidentAmplitude N Λ ((P u).envelope k) b.1)
    fastTraceAxialJet (a := a u) F 0 v ((1, 0), b) =
      iteratedFDeriv ℝ n (fun x ↦ fderiv ℝ (Q x) x.2 (angularTime N)) b v ∧
    fastTraceAxialJet (a := a u) F 1 v ((1, 0), b) =
      iteratedFDeriv ℝ n (fun x ↦ -(angularSecond (Q x) (angularX N Λ) x.2 +
        angularSecond (Q x) (angularY N Λ) x.2) / 4) b v := by
  intro F Q
  let s := inwardAxialDomain (a u)
  let z : InwardTracePoint := ((1, 0), b)
  let e : InwardTracePoint := ((0, 1), 0)
  let D := fun f : InwardTracePoint → ℝ ↦ fun z ↦ fderivWithin ℝ f s z e
  have hs : UniqueDiffOn ℝ s := UniqueDiffOn.prod
    (UniqueDiffOn.prod (uniqueDiffOn_Ici (a u)) uniqueDiffOn_univ) uniqueDiffOn_univ
  have hz : z ∈ s := ⟨⟨ha.le, mem_univ _⟩, mem_univ _⟩
  have hF : ContDiffOn ℝ ∞ F s :=
    ((((hist u).bounds r hr).rapid_sphere_fast (P u) (S u r) ha₀ k (Nat.zero_le _)
      ).contDiffOn_and_norm_iteratedFDerivWithin_inward_reconstruct
        (incidentLabels hN hΛ).d).1
  have hD (f : InwardTracePoint → ℝ) (hf : ContDiffOn ℝ ∞ f s) :
      ContDiffOn ℝ ∞ (D f) s :=
    (hf.fderivWithin hs (m := ∞) (by simp)).clm_apply contDiffOn_const
  have hconst (j : ℕ) : (fun _ : Fin (j + 1) ↦ e) = Fin.snoc (fun _ : Fin j ↦ e) e := by
    funext i
    simp [Fin.snoc]
  have hop (j : ℕ) (f : InwardTracePoint → ℝ) (hf : ContDiffOn ℝ ∞ f s) :
      iteratedFDerivWithin ℝ (n + (j + 1)) f s z
          (Fin.append (fun i ↦ ((0, 0), v i)) (fun _ : Fin (j + 1) ↦ e)) =
        iteratedFDerivWithin ℝ (n + j) (D f) s z
          (Fin.append (fun i ↦ ((0, 0), v i)) (fun _ : Fin j ↦ e)) := by
    rw [hconst, Fin.append_snoc]
    exact iteratedFDerivWithin_directional_snoc hs hf hz (n + j)
      (Fin.append (fun i ↦ (((0 : ℝ), 0), v i)) (fun _ : Fin j ↦ e)) e
  have hfun (f : InwardTracePoint → ℝ) (hf : ContDiffOn ℝ ∞ f s) :
      iteratedFDerivWithin ℝ n f s z
          (Fin.append (fun i ↦ ((0, 0), v i)) (fun _ : Fin 0 ↦ e)) =
        iteratedFDeriv ℝ n (fun y ↦ f ((1, 0), y)) b v := by
    rw [Fin.append_right_nil _ _ rfl]
    exact (iteratedFDeriv_axial_slice ha.le hf b n v).symm
  have hnb (w : InwardTracePoint) (hw : a u < w.1.1) : s ∈ 𝓝 w :=
    mem_of_superset (((isOpen_Ioi.prod isOpen_univ).prod isOpen_univ).mem_nhds
      (show w ∈ (Ioi (a u) ×ˢ (univ : Set ℝ)) ×ˢ univ from ⟨⟨hw, mem_univ _⟩, mem_univ _⟩))
      (fun _ hx ↦ ⟨⟨hx.1.1.le, mem_univ _⟩, mem_univ _⟩)
  have hD₀ (f : InwardTracePoint → ℝ) (w : InwardTracePoint) (hw : a u < w.1.1) :
      D f w = inwardTraceDirectional e f w := by
    rw [inwardTraceDirectional, show D f w = fderivWithin ℝ f s w e from rfl,
      fderivWithin_of_mem_nhds (hnb w hw)]
  have hD₁ (w : InwardTracePoint) (hw : a u < w.1.1) :
      2 * D (D F) w = inwardTraceMixedPhase F w := by
    have he : D F =ᶠ[𝓝 w] inwardTraceDirectional e F := by
      filter_upwards [(show ContinuousAt (fun _ : InwardTracePoint ↦ a u) w from continuousAt_const).eventually_lt
        (show ContinuousAt (fun w : InwardTracePoint ↦ w.1.1) w from
          (continuous_fst.comp continuous_fst).continuousAt) hw] with w' hw'
      exact hD₀ F w' hw'
    have hdiff : DifferentiableAt ℝ (inwardTraceDirectional e F) w := by
      have hFw := hF.contDiffAt (hnb w hw)
      exact ((hFw.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
        |>.differentiableAt (by simp))
    rw [hD₀ (D F) w hw, inwardTraceMixedPhase, inwardTraceDirectional, he.fderiv_eq]
    change 2 * fderiv ℝ (inwardTraceDirectional e F) w e =
      fderiv ℝ ((2 : ℝ) • inwardTraceDirectional e F) w e
    rw [fderiv_const_smul hdiff]
    rfl
  obtain ⟨hq, hZ⟩ := History.fastTrace_matching_functions hist hNlarge u ha₀ ha r hr k
  constructor
  · unfold fastTraceAxialJet
    rw [hop 0 F hF]
    refine (congrArg (2 * ·) (hfun (D F) (hD F hF))).trans ?_
    have hf : ContDiffAt ℝ ∞ (fun y ↦ D F ((1, 0), y)) b := ((hD F hF).comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun _ _ ↦ hz)).contDiffAt (univ_mem : (univ : Set InwardTraceParameters) ∈ 𝓝 b)
    rw [← show (iteratedFDeriv ℝ n ((2 : ℝ) • fun y ↦ D F ((1, 0), y)) b) v =
      2 * (iteratedFDeriv ℝ n (fun y ↦ D F ((1, 0), y)) b) v from by
        rw [iteratedFDeriv_const_smul_apply (hf.of_le (by simp))]
        rfl]
    congr 2
    exact (funext fun y ↦ by
      change 2 * D F ((1, 0), y) = _
      rw [hD₀ F ((1, 0), y) ha]
      exact congrFun hq y)
  · unfold fastTraceAxialJet
    rw [hop 1 F hF, hop 0 (D F) (hD F hF)]
    refine (congrArg (2 * ·) (hfun (D (D F)) (hD _ (hD F hF)))).trans ?_
    have hf : ContDiffAt ℝ ∞ (fun y ↦ D (D F) ((1, 0), y)) b := ((hD _ (hD F hF)).comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun _ _ ↦ hz)).contDiffAt (univ_mem : (univ : Set InwardTraceParameters) ∈ 𝓝 b)
    rw [← show (iteratedFDeriv ℝ n ((2 : ℝ) • fun y ↦ D (D F) ((1, 0), y)) b) v =
      2 * (iteratedFDeriv ℝ n (fun y ↦ D (D F) ((1, 0), y)) b) v from by
        rw [iteratedFDeriv_const_smul_apply (hf.of_le (by simp))]
        rfl]
    congr 2
    exact funext fun y ↦ (hD₁ ((1, 0), y) ha).trans (congrFun hZ y)

private theorem chartSlow_zeroth_norm_mixed_le
    {a aStar J D d : ℝ} {N Λ : ℕ} (P : InwardPacketData N Λ aStar J D d)
    (H : InwardSmoothBackground a) (k : Fin P.count)
    (t : ℝ) (ht : a ≤ t) (y : ℝ × ℝ) (n j : ℕ) :
    let G := inwardChartSlowPotential (P.centers k) J P.chart_pos P.chart_lt
      (fun q ↦ (H.value q : ℂ))
    ‖iteratedFDeriv ℝ n (fun x ↦ iteratedDerivWithin (j + 1)
        (fun s ↦ G (s, x)) (Ici a) t) y‖ ≤
      (kappaDerivation a (H.chart (P.centers k) P.chart_pos P.chart_lt P.chart_inside)
        ).jetSeminorm (n + j) 0 ⟨(t, y), ht, mem_univ _⟩ := by
  intro G
  let U := H.chart (P.centers k) P.chart_pos P.chart_lt P.chart_inside
  let B := kappaDerivation a U
  let s := profileDomain a
  let z : profileDomain a := ⟨(t, y), ht, mem_univ _⟩
  have hs : UniqueDiffOn ℝ s := uniqueDiffOn_profile_domain a
  have hG := contDiffOn_inwardChartSlowPotential (P.centers k) P.chart_pos P.chart_lt
    P.chart_inside (Complex.ofRealCLM.contDiff.comp_contDiffOn H.smooth)
  let F := fun q ↦ fderivWithin ℝ G s q (1, 0)
  have hF : ContDiffOn ℝ ∞ F s :=
    (hG.fderivWithin hs (m := ∞) (by simp)).clm_apply contDiffOn_const
  have hrep : ∀ q : profileDomain a, F q = B q 0 := by
    intro q
    simp only [B, U, InwardSmoothBackground.chart, kappaDerivation, inwardBackgroundProfile,
      directionalDerivation_zeroMode_apply, latticeDelta, ite_true, mul_one]
    rfl
  have hjet : ‖iteratedFDerivWithin ℝ (n + j) F s z‖ ≤ B.jetSeminorm (n + j) 0 z := by
    have h := (B.summable_jetSeminorm (n + j) 0 z).le_tsum 0
      (fun q _ ↦ mul_nonneg (pow_nonneg (zero_le_one.trans (one_le_lattice_weight q)) _) (norm_nonneg _))
    simp only [pow_zero, one_mul] at h
    have he : (fun w ↦ B.representative w 0) =ᶠ[𝓝[s] (z : ProfilePoint)] F := by
      filter_upwards [self_mem_nhdsWithin] with w hw
      exact (B.representative_apply ⟨w, hw⟩ 0).trans (hrep ⟨w, hw⟩).symm
    rw [he.iteratedFDerivWithin_eq
      ((B.representative_apply z 0).trans (hrep z).symm) (n + j)] at h
    simpa only [jetSeminorm, profileJetSeminorm, pow_zero, one_mul] using h
  refine ContinuousMultilinearMap.opNorm_le_bound (B.jetSeminorm_nonneg _ _ _) (fun v ↦ ?_)
  rw [show (fun x ↦ iteratedDerivWithin (j + 1) (fun s ↦ G (s, x)) (Ici a) t) =
      (fun x ↦ iteratedDerivWithin j (fun s ↦ F (s, x)) (Ici a) t) from by
    funext x
    rw [iteratedDerivWithin_succ']
    apply iteratedDerivWithin_congr _ ht
    intro q hq
    have hline : HasDerivAt (fun t : ℝ ↦ (t, x)) (1, 0) q :=
      (hasDerivAt_id' q).prodMk (hasDerivAt_const q x)
    have hm : MapsTo (fun t : ℝ ↦ (t, x)) (Ici a) s :=
      fun _ h ↦ ⟨h, mem_univ _⟩
    exact (((hG.differentiableOn (by simp) (q, x) (hm hq)).hasFDerivWithinAt.comp_hasDerivWithinAt q hline.hasDerivWithinAt hm).derivWithin
      (uniqueDiffOn_Ici a q hq))]
  rw [← iteratedFDerivWithin_mixed_radial hF ht y n j v]
  refine (ContinuousMultilinearMap.le_of_opNorm_le hjet _).trans_eq ?_
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  have he (i : Fin n) : ‖((0 : ℝ), v i)‖ = ‖v i‖ := by
    change max ‖(0 : ℝ)‖ ‖v i‖ = _
    rw [norm_zero, max_eq_right (norm_nonneg _)]
  have hr : ‖((1 : ℝ), (0 : ℝ × ℝ))‖ = 1 := by
    change max ‖(1 : ℝ)‖ ‖(0 : ℝ × ℝ)‖ = _
    simp
  simp only [he, hr, Finset.prod_const_one, mul_one, B, U, z]

/-- The common history's slow chart terms have order-two velocity size in
every fixed mixed radial and spatial order. The degree-zero term uses its
sharp radial-derivative budget. -/
theorem exists_uniform_chartSlow_velocity_coefficient_bounds
    (hD : ∀ u, 1 ≤ D u) (hJ : ∀ u, 12 * D u ≤ J u)
    (hε : ∀ u, 0 < ε u) (hε₁ : ∀ u, ε u ≤ 1)
    (hsharp : ∀ n : ℕ, ∃ C ≥ (0 : ℝ), ∀ u r, r ≤ M →
      ∀ k (z : profileDomain (a u)),
        (kappaDerivation (a u) (((S u r).slow () 0).chart ((P u).centers k)
          (P u).chart_pos (P u).chart_lt (P u).chart_inside)).jetSeminorm n 0 z ≤ C)
    (hslow : ∀ n : ℕ, ∃ C ≥ (0 : ℝ), ∀ r ≤ M, ∀ u m, m ≤ r →
      ∀ l (w : List (Fin 3 × Fin 3)), l + w.length ≤ n →
        ∀ t ≥ a u, ∀ y : UnitSphere, |scaledSphereWord (J u) w
          (fun x ↦ iteratedDerivWithin l (fun s ↦ ((S u r).slow () m).value (s, x))
            (Ici (a u)) t) y| ≤ C * (ε u ^ (-1 / 128 : ℝ)) ^ (8 * m + 2))
    (n j : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ r ≤ M, ∀ u k m, m ≤ r →
      ∀ t ≥ a u, ∀ y : ℝ × ℝ,
        let G := inwardChartSlowPotential ((P u).centers k) (J u) (P u).chart_pos
          (P u).chart_lt (fun q ↦ (((S u r).slow () m).value q : ℂ))
        ε u ^ (m + 2) * ‖iteratedFDeriv ℝ n (fun x ↦ iteratedDerivWithin (j + 1)
          (fun s ↦ G (s, x)) (Ici (a u)) t) y‖ ≤ C * ε u ^ 2 := by
  obtain ⟨C₀, hC₀, h₀⟩ := hsharp (n + j)
  obtain ⟨B, hB, hb⟩ := hslow (j + 1 + n)
  obtain ⟨A, hA, hA'⟩ := exists_norm_iteratedFDeriv_iteratedDerivWithin_inwardChartSlowPotential_le n
  refine ⟨C₀ + A * B, by positivity, ?_⟩
  intro r hr u k m hm t ht y G
  by_cases hm₀ : m = 0
  · subst m
    refine (mul_le_mul_of_nonneg_left
      ((chartSlow_zeroth_norm_mixed_le (P u) ((S u r).slow () 0) k t ht y n j).trans
        (h₀ u r hr k ⟨(t, y), ht, mem_univ _⟩)) (sq_nonneg _)).trans ?_
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg hA hB))
      (sq_nonneg (ε u))).trans_eq (mul_comm _ _)
  · have h := hA' ((P u).centers k) (hD u) (hJ u)
      ((S u r).slow () m).smooth (fun _ _ _ ↦ rfl) (j + 1) t ht y
    have hsup : scaledSphereWordSup (J u) n
        (fun x ↦ iteratedDerivWithin (j + 1) (fun s ↦ ((S u r).slow () m).value (s, x))
          (Ici (a u)) t) (sphereNormalize (frameChart ((P u).centers k) (J u) y)) ≤
        B * (ε u ^ (-1 / 128 : ℝ)) ^ (8 * m + 2) := by
      unfold scaledSphereWordSup
      apply csSup_le
      · exact Set.Nonempty.image _ ⟨[], Nat.zero_le n⟩
      rintro _ ⟨w, hw, rfl⟩
      exact hb r hr u m hm (j + 1) w (Nat.add_le_add_left hw _) t ht _
    have hpow : ε u ^ (m + 2) * (ε u ^ (-1 / 128 : ℝ)) ^ (8 * m + 2) ≤ ε u ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast (ε u ^ (-1 / 128 : ℝ)),
        ← Real.rpow_mul (hε u).le, ← Real.rpow_add (hε u), ← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_ge (hε u) (hε₁ u)
      push_cast
      have hm₁ : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm₀
      linarith only [hm₁]
    calc
      _ ≤ ε u ^ (m + 2) * (A * (B * (ε u ^ (-1 / 128 : ℝ)) ^ (8 * m + 2))) :=
        mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left hsup hA))
          (pow_nonneg (hε u).le _)
      _ = A * B * (ε u ^ (m + 2) * (ε u ^ (-1 / 128 : ℝ)) ^ (8 * m + 2)) := by ring
      _ ≤ A * B * ε u ^ 2 := mul_le_mul_of_nonneg_left hpow (mul_nonneg hA hB)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC₀) (sq_nonneg _)

private theorem abs_chartSlow_velocity_jet_le
    {a aStar J D d ε C : ℝ} {N Λ : ℕ} (P : InwardPacketData N Λ aStar J D d)
    (S : InwardSequenceStage a (fun _ : Unit ↦ P.count)) (r : ℕ) (k : Fin P.count)
    (n j : ℕ) {z : ℝ × InwardTraceParameters} (hz : a ≤ z.1)
    (v : Fin n → InwardTraceParameters) (hv : ∀ i, ‖v i‖ ≤ 1)
    (hbound : ∀ m ≤ r,
      let G := inwardChartSlowPotential (P.centers k) J P.chart_pos P.chart_lt
        (fun q ↦ ((S.slow () m).value q : ℂ))
      ε ^ (m + 2) * ‖iteratedFDeriv ℝ n (fun x ↦ iteratedDerivWithin (j + 1)
        (fun s ↦ G (s, x)) (Ici a) z.1) z.2.1‖ ≤ C * ε ^ 2)
    (hε : 0 ≤ ε) :
    let H := fun w : ℝ × InwardTraceParameters ↦
      ∑ m ∈ Finset.range (r + 1), ε ^ (m + 2) *
        (inwardChartSlowPotential (P.centers k) J P.chart_pos P.chart_lt
          (fun q ↦ ((S.slow () m).value q : ℂ)) (w.1, w.2.1)).re
    |iteratedFDerivWithin ℝ (n + j) (inwardGraphRadial a H) (Ici a ×ˢ univ) z
      (Fin.append (fun i ↦ (0, v i)) (fun _ : Fin j ↦ (1, 0)))| ≤
        2 * ((r + 1 : ℕ) : ℝ) * C * ε ^ 2 := by
  intro H
  let e : ℝ × InwardTraceParameters := (1, 0)
  let s : Set (ℝ × InwardTraceParameters) := Ici a ×ˢ univ
  let sp := profileDomain a
  let L : (ℝ × InwardTraceParameters) →L[ℝ] ProfilePoint :=
    (ContinuousLinearMap.fst ℝ ℝ InwardTraceParameters).prod
      ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ ℝ _))
  let G := fun m ↦ inwardChartSlowPotential (P.centers k) J P.chart_pos P.chart_lt
    (fun q ↦ ((S.slow () m).value q : ℂ))
  let g := fun m ↦ Complex.reCLM ∘ G m ∘ L
  have hs : UniqueDiffOn ℝ s := UniqueDiffOn.prod (uniqueDiffOn_Ici a) uniqueDiffOn_univ
  have hsp : UniqueDiffOn ℝ sp := uniqueDiffOn_profile_domain a
  have hpre : L ⁻¹' sp = s := by
    ext w
    change (a ≤ w.1 ∧ w.2.1 ∈ univ) ↔ (a ≤ w.1 ∧ w.2 ∈ univ)
    simp only [mem_univ, and_true]
  have hz' : z ∈ s := ⟨hz, mem_univ _⟩
  have hLz : L z ∈ sp := ⟨hz, mem_univ _⟩
  have hG (m : ℕ) : ContDiffOn ℝ ∞ (G m) sp :=
    contDiffOn_inwardChartSlowPotential (P.centers k) P.chart_pos P.chart_lt P.chart_inside
      (Complex.ofRealCLM.contDiff.comp_contDiffOn (S.slow () m).smooth)
  have hGL (m : ℕ) : ContDiffOn ℝ ∞ (G m ∘ L) s := by
    rw [← hpre]
    exact (hG m).comp_continuousLinearMap L
  have hg (m : ℕ) : ContDiffOn ℝ ∞ (g m) s :=
    Complex.reCLM.contDiff.comp_contDiffOn (hGL m)
  have hHs : ContDiffOn ℝ ∞ H s :=
    ContDiffOn.sum fun m _ ↦ contDiffOn_const.mul (hg m)
  let v' : Fin (n + j + 1) → ℝ × InwardTraceParameters :=
    Fin.snoc (Fin.append (fun i ↦ (0, v i)) (fun _ : Fin j ↦ e)) e
  have hveq : (fun i ↦ L (v' i)) =
      Fin.append (fun i ↦ (0, (v i).1)) (fun _ : Fin (j + 1) ↦ (1, 0)) := by
    have heq : (fun _ : Fin (j + 1) ↦ e) = Fin.snoc (fun _ : Fin j ↦ e) e := by
      funext i
      simp [Fin.snoc]
    have hv' : (fun i ↦ v' i) =
        Fin.append (fun i ↦ (0, v i)) (fun _ : Fin (j + 1) ↦ e) := by
      rw [heq, Fin.append_snoc]
      rfl
    rw [show (fun i ↦ L (v' i)) = L ∘ (fun i ↦ v' i) from rfl, hv']
    funext i
    exact Fin.addCases (m := n) (n := j + 1)
      (fun i ↦ by simp [L, Function.comp_apply])
      (fun i ↦ by simp [L, e, Function.comp_apply]) i
  have hjet (m : ℕ) : |iteratedFDerivWithin ℝ (n + j + 1) (g m) s z v'| ≤
      ‖iteratedFDeriv ℝ n (fun x ↦ iteratedDerivWithin (j + 1)
        (fun s ↦ G m (s, x)) (Ici a) z.1) z.2.1‖ := by
    have hn : ((n + j + 1 : ℕ) : ℕ∞ω) ≤ ∞ := by simp
    have hc := L.iteratedFDerivWithin_comp_right (hG m) hsp (hpre.symm ▸ hs) hLz hn
    rw [hpre] at hc
    have hx := Complex.reCLM.iteratedFDerivWithin_comp_left
      ((hGL m) z hz') hs hz' hn
    change iteratedFDerivWithin ℝ (n + j + 1) (g m) s z = _ at hx
    rw [hx, hc, ContinuousLinearMap.compContinuousMultilinearMap_coe,
      Function.comp_apply, ContinuousMultilinearMap.compContinuousLinearMap_apply, hveq]
    change |(iteratedFDerivWithin ℝ (n + (j + 1)) (G m) (Ici a ×ˢ univ) (z.1, z.2.1)
      (Fin.append (fun i ↦ (0, (v i).1)) (fun _ : Fin (j + 1) ↦ (1, 0)))).re| ≤ _
    rw [iteratedFDerivWithin_mixed_radial (hG m) hz]
    refine (Complex.abs_re_le_norm _).trans ?_
    exact (ContinuousMultilinearMap.le_opNorm_mul_prod_of_le _ (b := fun _ ↦ (1 : ℝ))
      (fun i ↦ (norm_fst_le (v i)).trans (hv i))).trans_eq (by simp)
  rw [iteratedFDerivWithin_inwardGraphRadial_apply hHs hz]
  change |2 * iteratedFDerivWithin ℝ (n + j + 1) H s z v'| ≤ _
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  rw [mul_assoc (2 : ℝ), mul_assoc (2 : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  let I := Finset.range (r + 1)
  have hsum : (iteratedFDerivWithin ℝ (n + j + 1) H s z) v' =
      ∑ m ∈ I, ε ^ (m + 2) * (iteratedFDerivWithin ℝ (n + j + 1) (g m) s z) v' := by
    change (iteratedFDerivWithin ℝ (n + j + 1)
      (fun p ↦ ∑ m ∈ I, ε ^ (m + 2) * g m p) s z) v' = _
    rw [iteratedFDerivWithin_fun_sum_apply hs hz' (fun m _ ↦
      ((contDiffOn_const.mul (hg m)) z hz').of_le (by simp)),
      sum_apply]
    apply Finset.sum_congr rfl
    intro m _
    change (iteratedFDerivWithin ℝ (n + j + 1) (ε ^ (m + 2) • g m) s z) v' = _
    rw [iteratedFDerivWithin_const_smul_apply ((hg m z hz').of_le (by simp)) hs hz']
    rfl
  rw [hsum]
  calc
    _ ≤ ∑ m ∈ I, |ε ^ (m + 2) * (iteratedFDerivWithin ℝ (n + j + 1) (g m) s z) v'| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _m ∈ I, C * ε ^ 2 := by
      apply Finset.sum_le_sum
      intro m hm
      rw [abs_mul, abs_of_nonneg (pow_nonneg hε _)]
      exact (mul_le_mul_of_nonneg_left (hjet m) (pow_nonneg hε _)).trans
        (hbound m (Finset.mem_range_succ_iff.mp hm))
    _ = _ := by simp [I]; ring

private theorem chart_velocity_mixed_add {a : ℝ}
    {f g : (ℝ × InwardTraceParameters) → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Ici a ×ˢ univ)) (hg : ContDiffOn ℝ ∞ g (Ici a ×ˢ univ))
    {z : ℝ × InwardTraceParameters} (hz : a ≤ z.1) (m : ℕ)
    (v : Fin m → ℝ × InwardTraceParameters) :
    iteratedFDerivWithin ℝ m (inwardGraphRadial a (fun w ↦ f w + g w)) (Ici a ×ˢ univ) z v =
      iteratedFDerivWithin ℝ m (inwardGraphRadial a f) (Ici a ×ˢ univ) z v +
      iteratedFDerivWithin ℝ m (inwardGraphRadial a g) (Ici a ×ˢ univ) z v := by
  rw [iteratedFDerivWithin_inwardGraphRadial_apply (hf.add hg) hz,
    iteratedFDerivWithin_inwardGraphRadial_apply hf hz,
    iteratedFDerivWithin_inwardGraphRadial_apply hg hz]
  rw [fun_iteratedFDerivWithin_add_apply ((hf z ⟨hz, mem_univ _⟩).of_le (by simp))
    ((hg z ⟨hz, mem_univ _⟩).of_le (by simp))
    (UniqueDiffOn.prod (uniqueDiffOn_Ici a) uniqueDiffOn_univ) ⟨hz, mem_univ _⟩]
  exact mul_add (2 : ℝ) _ _

private theorem radial_mixed_jet_eq {a : ℝ} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Ici a)) {z : ℝ × InwardTraceParameters} (hz : a ≤ z.1)
    (n j : ℕ) (v : Fin n → InwardTraceParameters) :
    iteratedFDerivWithin ℝ (n + j) (fun w ↦ f w.1) (Ici a ×ˢ univ) z
      (Fin.append (fun i ↦ (0, v i)) (fun _ : Fin j ↦ (1, 0))) =
      if n = 0 then iteratedDerivWithin j f (Ici a) z.1 else 0 := by
  have h : ContDiffOn ℝ ∞ (fun w : ℝ × InwardTraceParameters ↦ f w.1) (Ici a ×ˢ univ) :=
    hf.comp contDiff_fst.contDiffOn (fun _ hw ↦ hw.1)
  rw [iteratedFDerivWithin_mixed_radial h hz]
  cases n with
  | zero => simp only [iteratedFDeriv_zero_apply, ite_true]
  | succ n => simp [iteratedFDeriv_succ_const]

/-- The common extension's mixed velocity jet decomposes into the exact radial
jet and the independently dephased slow and fast jets on each packet core. -/
theorem iteratedFDerivWithin_inwardActualChartVelocity_split
    {a aStar J D d ε K α L : ℝ} {N Λ : ℕ} (P : InwardPacketData N Λ aStar J D d)
    (A : IncidentLabels N Λ) (S : InwardSequenceStage a (fun _ : Unit ↦ P.count)) (r : ℕ)
    (ha : 0 < a) (hα : 0 < α) (hL : 0 < L) {v : ℝ → ℝ} (hv : ContDiff ℝ ∞ v)
    (hF : ∀ k j, j ≤ r + 2 → RapidProfile a univ (S.fast () k j).representative)
    {V : (ℝ × ℝ) × ℝ × Space → ℝ}
    (hV : ∀ m : ℕ, EqOn (iteratedFDeriv ℝ m V)
      (iteratedFDerivWithin ℝ m
        (fun p ↦ S.physicalPotential P A r ε K (inwardRadialPotential α L v)
          (p.2.1, J • p.2.2, p.1)) (univ ×ˢ (Ici a ×ˢ univ))) (univ ×ˢ (Ici a ×ˢ univ)))
    (k : Fin P.count) (z : ℝ × InwardTraceParameters) (ht : a ≤ z.1)
    (hK : 0 < K) (htK : z.1 < K / 4)
    (hy : z.2.1 ∈ frameChartDisk J)
    (hx : dist (frameChartDirection (P.centers k) J z.2.1) (P.centers k) < 3 * D / J)
    (n j : ℕ) (w : Fin n → InwardTraceParameters) :
    let F := fastTrace (a := fun _ : Unit ↦ a) (fun _ : Unit ↦ P) A.d (u := ()) S k
    let G := fun p ↦ ∑ m ∈ Finset.range (r + 3), ε ^ (m + 2) * inwardPhysicalAxial ε (F m) p
    let H := fun w : ℝ × InwardTraceParameters ↦
      ∑ m ∈ Finset.range (r + 1), ε ^ (m + 2) *
        (inwardChartSlowPotential (P.centers k) J P.chart_pos P.chart_lt
          (fun q ↦ ((S.slow () m).value q : ℂ)) (w.1, w.2.1)).re
    let W := Fin.append (fun i ↦ (0, w i)) (fun _ : Fin j ↦ (1, 0))
    let Rb := fun t ↦ radialRatio α L v (radialXi α L t)
    iteratedFDerivWithin ℝ (n + j) (inwardActualChartVelocity P A ε k V)
        (Ici a ×ˢ univ) z W =
      (if n = 0 then iteratedDeriv j Rb z.1 else 0) +
        iteratedFDerivWithin ℝ (n + j) (inwardGraphRadial a H) (Ici a ×ˢ univ) z W +
        iteratedFDerivWithin ℝ (n + j) (inwardGraphRadial a G) (Ici a ×ˢ univ) z W := by
  intro F G H W Rb
  let Gb := inwardRadialPotential α L v
  let B := fun z : ℝ × InwardTraceParameters ↦ Gb z.1
  let s : Set (ℝ × InwardTraceParameters) := Ici a ×ˢ univ
  have hGb := (contDiffOn_inwardRadialPotential hα hL hv).mono
    (show Ici a ⊆ Ioi (0 : ℝ) from fun _ ht ↦ ha.trans_le ht)
  have hB : ContDiffOn ℝ ∞ B s := hGb.comp contDiff_fst.contDiffOn (fun _ hw ↦ hw.1)
  have hG : ContDiffOn ℝ ∞ G s := ContDiffOn.sum fun m hm ↦
    contDiffOn_const.mul (contDiffOn_inwardPhysicalAxial
      ((hF k m (by have := Finset.mem_range.mp hm; omega)
        ).contDiffOn_and_norm_iteratedFDerivWithin_inward_reconstruct A.d).1)
  have hH : ContDiffOn ℝ ∞ H s := by
    apply ContDiffOn.sum
    intro m _
    refine contDiffOn_const.mul (Complex.reCLM.contDiff.comp_contDiffOn ?_)
    exact (contDiffOn_inwardChartSlowPotential (P.centers k) P.chart_pos P.chart_lt
      P.chart_inside (Complex.ofRealCLM.contDiff.comp_contDiffOn (S.slow () m).smooth)).comp
      (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).contDiffOn
      (fun _ hw ↦ ⟨hw.1, mem_univ _⟩)
  rw [iteratedFDerivWithin_inwardActualChartVelocity_eq P A S r hGb hF hV k z ht hK htK hy hx]
  change iteratedFDerivWithin ℝ (n + j) (inwardGraphRadial a (fun w ↦ B w + (H w + G w)))
    s z W = _
  rw [chart_velocity_mixed_add hB (hH.add hG) ht, chart_velocity_mixed_add hH hG ht,
    ← add_assoc]
  congr 2
  have hRb (t : ℝ) (ht : 0 < t) : ContDiffAt ℝ ∞ Rb t := by
    refine ((contDiffAt_radial_scaled_ratio hα hL hv ht).div contDiffAt_id ht.ne').congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht] with t ht
    exact (mul_div_cancel_left₀ _ (mem_Ioi.mp ht).ne').symm
  have he : EqOn (inwardGraphRadial a B) (fun p ↦ Rb p.1) s := by
    rintro ⟨t, b⟩ ht
    rw [inwardGraphRadial_eq_derivWithin hB ht.1]
    change 2 * derivWithin Gb (Ici a) t = Rb t
    rw [(hasDerivAt_inwardRadialPotential hα hL hv (ha.trans_le ht.1)).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Ici a t ht.1)]
    ring
  rw [iteratedFDerivWithin_congr he (show z ∈ s from ⟨ht, mem_univ _⟩)]
  rw [radial_mixed_jet_eq (fun t ht ↦ (hRb t (ha.trans_le ht)).contDiffWithinAt) ht,
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici a) ((hRb z.1
      (ha.trans_le ht)).of_le (by simp)) ht]

end InwardSequenceStage
/-- The exact radial contribution on the matching sphere differs from one
by at most `9 * ℓ * ε ^ 2`, uniformly in the rounded scale. -/
theorem eventually_abs_inward_radial_ratio_one_sub_one_le {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      let L := ε ^ 2 * ℓ
      ∀ α : ℝ, 0 < α → α < 1 / 2 →
        |1 / α - L * Real.exp (1 / ε)| ≤ 1 / 2 →
        ∀ v : ℝ → ℝ,
          (∀ t : ℝ, 0 < t →
            DifferentiableAt ℝ v t ∧ 0 < v t ∧ v t < 1 - α ∧ 0 < deriv v t ∧
              ((1 - (1 + 2 * α) * (v t) ^ 2) / (1 - (v t) ^ 2)) * deriv v t =
                2 * (1 - α) - 2 * v t * (Real.cosh t / Real.sinh t)) →
          (∀ t : ℝ, 0 < t → (1 - α) * radialReference t ≤ v t ∧ v t ≤ radialReference t) →
          |radialRatio α L v (radialXi α L 1) - 1| ≤ (9 * ℓ) * ε ^ 2 := by
  filter_upwards [eventually_radial_expansion 0 hℓ (D := 8 / ℓ) le_rfl
    (show (0 : ℝ) < 1 by norm_num), self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0),
    nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with ε he hε hε₁
  intro L α hα hαhalf hround v hv hcompare
  have hL : 0 < L := mul_pos (pow_pos hε _) hℓ
  have hlog := abs_log_rounded_radial_scale_sub_inv_le hα hαhalf hL hround
  have hK : 1 ≤ radialCut ε := by
    rw [radialCut, ← Real.rpow_zero ε]
    exact Real.rpow_le_rpow_of_exponent_ge hε hε₁.le (by norm_num)
  obtain ⟨_, hlo, _, hR, hest⟩ :=
    he α hα hαhalf hround hlog v hv hcompare 1 ⟨le_rfl, by linarith only [hK]⟩
  let R := radialRatio α L v (radialXi α L 1)
  have hR₁ : 1 < R := by simpa only [one_mul] using hlo
  have hR₀ : 0 < R := hR
  have hb : |1 - 1 / R| ≤ 9 * L / R ^ 2 := by
    norm_num [radialExpansion] at hest
    simpa only [one_div] using hest
  have hs := mul_le_mul_of_nonneg_right hb hR₀.le
  calc
    |R - 1| = |(1 - 1 / R) * R| := by congr 1; field_simp [hR₀.ne']
    _ = |1 - 1 / R| * R := by rw [abs_mul, abs_of_pos hR₀]
    _ ≤ (9 * L / R ^ 2) * R := hs
    _ = 9 * L / R := by field_simp [hR₀.ne']
    _ ≤ 9 * L := div_le_self (by positivity) hR₁.le
    _ = _ := by dsimp only [L]; ring

/-- The exact radial velocity has its leading slope at one and a bounded
second radial derivative on the near-one slab. -/
theorem eventually_inward_radial_ratio_deriv_bounds
    {c : ℕ → ℝ} (hc : c 0 = 1) (hc₁ : c 1 = 2)
    (hrec : ∀ j : ℕ, 0 < j →
      (j : ℝ) * radialStationaryLogCoeff c j = c j - (if j = 1 then 2 else 0))
    {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ ε : ℝ in 𝓝[>] 0,
      let L := ε ^ 2 * ℓ
      ∀ α : ℝ, 0 < α → α < 1 / 2 →
        |1 / α - L * Real.exp (1 / ε)| ≤ 1 / 2 →
        ∀ v : ℝ → ℝ, ContDiff ℝ ∞ v →
          (∀ t : ℝ, 0 < t →
            DifferentiableAt ℝ v t ∧ 0 < v t ∧ v t < 1 - α ∧ 0 < deriv v t ∧
              ((1 - (1 + 2 * α) * (v t) ^ 2) / (1 - (v t) ^ 2)) * deriv v t =
                2 * (1 - α) - 2 * v t * (Real.cosh t / Real.sinh t)) →
          (∀ t : ℝ, 0 < t → (1 - α) * radialReference t ≤ v t ∧ v t ≤ radialReference t) →
          let R := fun k ↦ radialRatio α L v (radialXi α L k)
          |deriv R 1 + 1| ≤ C * ε ^ 2 ∧
          ∀ k ∈ Icc (1 / 2 : ℝ) 2, |iteratedDeriv 2 R k| ≤ C := by
  obtain ⟨B, hB, hb⟩ := eventually_inwardRadialReplacement_le hc hrec hℓ
    (b := 1 / 2) (by norm_num) 3 2 (A := 2) le_rfl
  refine ⟨2 * B + |c 2| * ℓ ^ 2 + 16, by positivity, ?_⟩
  filter_upwards [hb, self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0),
    nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with ε hb hε hε₁
  intro L α hα hαhalf hround v hv hode hcompare R
  have hL : 0 < L := mul_pos (pow_pos hε _) hℓ
  have hK : 1 ≤ radialCut ε := by
    rw [radialCut, ← Real.rpow_zero ε]
    exact Real.rpow_le_rpow_of_exponent_ge hε hε₁.le (by norm_num)
  have hlog := abs_log_rounded_radial_scale_sub_inv_le hα hαhalf hL hround
  let T := fun k : ℝ ↦ k⁻¹ + (2 * L + c 2 * L ^ 2 * k)
  have hTd {k : ℝ} (hk : 0 < k) :
      HasDerivAt T (-(k ^ 2)⁻¹ + c 2 * L ^ 2) k := by
    convert (((hasDerivAt_id' k).inv hk.ne').add
      ((hasDerivAt_const k (2 * L)).add ((hasDerivAt_id' k).const_mul (c 2 * L ^ 2)))) using 1
    simp only [zero_add, mul_one, neg_div, one_div]
  have hT₂ {k : ℝ} (hk : 0 < k) : iteratedDeriv 2 T k = 2 / k ^ 3 := by
    rw [iteratedDeriv_succ', iteratedDeriv_one]
    have he : deriv T =ᶠ[𝓝 k] fun t ↦ -(t ^ 2)⁻¹ + c 2 * L ^ 2 := by
      filter_upwards [Ioi_mem_nhds hk] with t ht
      exact (hTd ht).deriv
    rw [he.deriv_eq]
    have h := (((hasDerivAt_id' k).pow 2).inv (pow_ne_zero 2 hk.ne')).neg.add
      (hasDerivAt_const k (c 2 * L ^ 2))
    have hh : HasDerivAt (fun t ↦ -(t ^ 2)⁻¹ + c 2 * L ^ 2) (2 / k ^ 3) k := by
      convert h using 1
      dsimp
      field_simp [hk.ne']
      ring
    exact hh.deriv
  have hRT (k : ℝ) (hk : k ∈ Icc (1 / 2 : ℝ) 2) (n : ℕ) (hn : n ≤ 2) :
      |iteratedDeriv n R k - iteratedDeriv n T k| ≤ 2 * B * ε ^ 2 := by
    have hk₀ : 0 < k := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hk.1
    have hk' : k ∈ Icc (1 / 2 : ℝ) (2 * radialCut ε) := ⟨hk.1, by
      linarith only [hk.2, hK]⟩
    have ht := (hb α hα hαhalf hround hlog v hv hode hcompare k hk' (n + 1)
      (by omega)).1
    rw [iteratedDeriv_inwardRadialPotential_sub_taylor_succ hα hL hv hk₀] at ht
    have he : (fun k ↦ R k - radialTaylorValue c 2 (L * k) / k) =ᶠ[𝓝 k] R - T := by
      filter_upwards [Ioi_mem_nhds hk₀] with t ht
      change R t - radialTaylorValue c 2 (L * t) / t = R t - T t
      congr 1
      norm_num [radialTaylorValue, Finset.sum_range_succ, hc, hc₁, T]
      field_simp [(mem_Ioi.mp ht).ne']
      ring
    have hn' : (n : ℕ∞ω) ≤ ∞ := by simp
    have hRs : ContDiffAt ℝ ∞ R k := by
      have hs := (contDiffAt_radial_scaled_ratio hα hL hv hk₀).div contDiffAt_id hk₀.ne'
      refine hs.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hk₀] with t ht
      exact (mul_div_cancel_left₀ _ (mem_Ioi.mp ht).ne').symm
    have hTs : ContDiffAt ℝ ∞ T k :=
      (contDiffAt_id.inv hk₀.ne').add (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id))
    rw [he.iteratedDeriv_eq n] at ht
    change |iteratedDeriv n (fun t ↦ R t - T t) k / 2| ≤ B * ε ^ (2 : ℝ) at ht
    rw [iteratedDeriv_fun_sub (hRs.of_le hn') (hTs.of_le hn'),
      abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at ht
    rw [Real.rpow_two] at ht
    exact ((div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mp ht).trans_eq (by ring)
  constructor
  · have h := hRT 1 (by norm_num) 1 (by decide)
    rw [iteratedDeriv_one, iteratedDeriv_one, (hTd zero_lt_one).deriv] at h
    have hpow : ε ^ 4 ≤ ε ^ 2 := pow_le_pow_of_le_one hε.le hε₁.le (by decide)
    calc
      |deriv R 1 + 1| ≤ |deriv R 1 - (-(1 ^ 2)⁻¹ + c 2 * L ^ 2)| + |c 2 * L ^ 2| := by
        convert abs_add_le (deriv R 1 - (-(1 ^ 2)⁻¹ + c 2 * L ^ 2)) (c 2 * L ^ 2) using 1
        norm_num
        ring
      _ ≤ 2 * B * ε ^ 2 + |c 2| * ℓ ^ 2 * ε ^ 2 := by
        refine add_le_add h ?_
        rw [abs_mul, abs_of_nonneg (sq_nonneg L)]
        dsimp only [L]
        calc
          _ = |c 2| * ℓ ^ 2 * ε ^ 4 := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)
      _ ≤ _ := by
        rw [add_mul, add_mul]
        exact le_add_of_nonneg_right (by positivity)
  · intro k hk
    have hk₀ : 0 < k := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hk.1
    have h := hRT k hk 2 le_rfl
    have hb₂ : 2 / k ^ 3 ≤ 16 := by
      have hk₃ := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hk.1 3
      apply (div_le_iff₀ (pow_pos hk₀ _)).2
      linarith only [hk₃]
    calc
      |iteratedDeriv 2 R k| ≤ |iteratedDeriv 2 R k - iteratedDeriv 2 T k| +
          |iteratedDeriv 2 T k| := by
        simpa only [sub_add_cancel] using abs_add_le
          (iteratedDeriv 2 R k - iteratedDeriv 2 T k) (iteratedDeriv 2 T k)
      _ ≤ 2 * B * ε ^ 2 + 16 := add_le_add h (by
        rw [hT₂ hk₀, abs_of_nonneg (by positivity)]
        exact hb₂)
      _ ≤ _ := by
        have hp : ε ^ 2 ≤ 1 := pow_le_one₀ hε.le hε₁.le
        have hh := mul_le_mul_of_nonneg_left hp (show 0 ≤ 2 * B by positivity)
        have hh' : 0 ≤ |c 2| * ℓ ^ 2 := by positivity
        linarith only [hh, hh']

/-- The mixed jet with tangential directions in the independent chart
parameters and radial directions at fixed position and angle. -/
@[expose] noncomputable def inwardActualTraceJet (a : ℝ)
    (R : ℝ × InwardTraceParameters → ℝ) (j : ℕ) {n : ℕ}
    (w : Fin n → InwardTraceParameters) (t : ℝ) (b : InwardTraceParameters) : ℝ :=
  iteratedFDerivWithin ℝ (n + j) R (Ici a ×ˢ univ) (t, b)
    (Fin.append (fun i ↦ (0, w i)) (fun _ : Fin j ↦ (1, 0)))

/-- The mixed trace jet computed on the closed slab is the ambient mixed
jet of the extension, also at the starting radius. -/
theorem inwardActualTraceJet_eq_iteratedFDeriv
    {aStar J D d a ε : ℝ} {N Λ : ℕ} (P : InwardPacketData N Λ aStar J D d)
    (A : IncidentLabels N Λ) (k : Fin P.count) {V : (ℝ × ℝ) × ℝ × Space → ℝ}
    (hV : ContDiff ℝ ∞ V) {t : ℝ} (ht : a ≤ t)
    {b : InwardTraceParameters} (hb : b.1 ∈ frameChartDisk J)
    (j : ℕ) {n : ℕ} (w : Fin n → InwardTraceParameters) :
    let R := InwardSequenceStage.inwardActualChartVelocity P A ε k V
    inwardActualTraceJet a R j w t b =
      iteratedFDeriv ℝ (n + j) R (t, b)
        (Fin.append (fun i ↦ (0, w i)) (fun _ : Fin j ↦ (1, 0))) := by
  intro R
  let T := fun z : ℝ × InwardTraceParameters ↦
    (z.2.2 - ((Λ : ℝ) / (A.P : ℝ) / ε) • z.2.1, z.1,
      J⁻¹ • frameChart (P.centers k) J z.2.1)
  have hparam : ContDiffAt ℝ ∞ (fun z : ℝ × InwardTraceParameters ↦ z.2.1) (t, b) :=
    (contDiff_fst.comp contDiff_snd).contDiffAt
  have hchart : ContDiffAt ℝ ∞ (fun z : ℝ × InwardTraceParameters ↦
      J⁻¹ • frameChart (P.centers k) J z.2.1) (t, b) :=
    ((contDiffAt_frameChart (P.centers k) hb).comp (t, b) hparam).const_smul _
  have hT : ContDiffAt ℝ ∞ T (t, b) := by
    dsimp only [T]
    exact (((contDiff_snd.comp contDiff_snd).contDiffAt).sub
      (hparam.const_smul _)).prodMk (contDiff_fst.contDiffAt.prodMk hchart)
  have hR : ContDiffAt ℝ ∞ R (t, b) :=
    contDiffAt_const.mul (((hV.fderiv_right (m := ∞) (by simp)).contDiffAt.comp
      (t, b) hT).clm_apply contDiffAt_const)
  have hz : (t, b) ∈ Ici a ×ˢ (univ : Set InwardTraceParameters) := ⟨ht, mem_univ _⟩
  unfold inwardActualTraceJet
  rw [iteratedFDerivWithin_eq_iteratedFDeriv
    (UniqueDiffOn.prod (uniqueDiffOn_Ici a) uniqueDiffOn_univ)
    (hR.of_le (by simp)) hz]

private theorem abs_trace_split_le {r s f l B C : ℝ}
    (hs : |s| ≤ B) (hf : |f - l| ≤ C) : |r + s + f - (r + l)| ≤ B + C := by
  rw [show r + s + f - (r + l) = s + (f - l) by ring]
  exact (abs_add_le _ _).trans (add_le_add hs hf)

private theorem abs_trace_sub_le {x r l r' B C : ℝ}
    (h : |x - (r + l)| ≤ B) (hr : |r - r'| ≤ C) :
    |x - (r' + l)| ≤ B + C := by
  rw [show x - (r' + l) = (x - (r + l)) + (r - r') by ring]
  exact (abs_add_le _ _).trans (add_le_add h hr)

private theorem abs_trace_le {x r l B C D : ℝ}
    (h : |x - (r + l)| ≤ B) (hr : |r| ≤ C) (hl : |l| ≤ D) :
    |x| ≤ B + (C + D) := by
  have hsum := add_le_add h ((abs_add_le _ _).trans (add_le_add hr hl))
  simpa only [sub_add_cancel] using (abs_add_le (x - (r + l)) (r + l)).trans hsum

/-- The common physical histories furnish radius-one value and slope traces
of the actual extended velocity, with uniform mixed radial and tangential
jets through the closed near-one window. -/
theorem exists_uniform_inward_singleton_histories_actual_trace
    {N Λ : ℕ} (hN : 56033280 ≤ N) (hΛ : 4 ≤ Λ) {m : ℕ} (hm : 0 < m)
    {d : ℝ} (hd : 1 ≤ d) : (by
  exact
    let hN₀ : 0 < N := (by decide : 0 < (56033280 : ℕ)).trans_le hN
    let A := incidentLabels hN₀ hΛ
    let M := 2 * m - 2
    ∃ (aStar : ℝ) (c : ℕ → ℝ) (ε₀ : ℝ), 0 < ε₀ ∧
      let ℓ := (aStar / 16) / ((Λ : ℝ) ^ 2 * N)
      0 < aStar ∧ aStar ≤ 1 ∧ 0 < ℓ ∧ c 0 = 1 ∧ c 1 = 2 ∧
      let I := Ioo (0 : ℝ) ε₀
      let ε : I → ℝ := Subtype.val
      let a := fun u => 1 - ε u ^ (1 / 8 : ℝ)
      let D := fun u => ε u ^ (-1 / 256 : ℝ)
      ∃ exponent : I → ℕ,
        let α := fun u => 2 / ((exponent u : ℝ) - 1)
        let L := fun u => ε u ^ 2 * ℓ
        let J := fun u => nullSphereRadius (α u * L u)
        ∃ (P : ∀ u, InwardPacketData N Λ aStar (J u) (D u) d)
          (p : ∀ u k, InitialProfile (a u) A ((P u).envelope k))
          (S : ∀ u, ℕ → InwardSequenceStage (a u) (fun _ : Unit => (P u).count))
          (v : I → ℝ → ℝ),
          (∀ u, InwardSequenceStage.History (fun _ : Unit => P u)
            (fun _ => ε u ^ (-1 / 128 : ℝ)) hN₀ hΛ (fun _ => p u) c ℓ M (S u)) ∧
          ∀ n : ℕ, ∃ C ≥ (0 : ℝ), ∃ δ > (0 : ℝ), δ ≤ ε₀ ∧
            ∀ u, ε u < δ → ∀ r ≤ M,
            ∃ V : (ℝ × ℝ) × ℝ × Space → ℝ, ContDiff ℝ ∞ V ∧
              (∀ j : ℕ, EqOn (iteratedFDeriv ℝ j V)
                (iteratedFDerivWithin ℝ j (fun z ↦ (S u r).physicalPotential (P u) A r
                  (ε u) (radialCut (ε u)) (inwardRadialPotential (α u) (L u) (v u))
                  (z.2.1, J u • z.2.2, z.1)) (univ ×ˢ (Ici (a u) ×ˢ univ)))
                (univ ×ˢ (Ici (a u) ×ˢ univ))) ∧
              ∀ k (b : InwardTraceParameters), b.1 ∈ frameChartDisk (J u) →
                dist (frameChartDirection ((P u).centers k) (J u) b.1) ((P u).centers k) <
                  3 * D u / J u →
                ∀ w : Fin n → InwardTraceParameters, (∀ i, ‖w i‖ ≤ 1) →
                let R := InwardSequenceStage.inwardActualChartVelocity (P u) A (ε u) k V
                let Q := fun x : InwardTraceParameters ↦
                  angularPotential N (incidentAmplitude N Λ ((P u).envelope k) x.1)
                let q := fun x ↦ fderiv ℝ (Q x) x.2 (angularTime N)
                let Z := fun x ↦ -(angularSecond (Q x) (angularX N Λ) x.2 +
                  angularSecond (Q x) (angularY N Λ) x.2) / 4
                |inwardActualTraceJet (a u) R 0 w 1 b -
                  ((if n = 0 then 1 else 0) + ε u * iteratedFDeriv ℝ n q b w)| ≤ C * ε u ^ 2 ∧
                |inwardActualTraceJet (a u) R 1 w 1 b -
                  ((if n = 0 then -1 else 0) + iteratedFDeriv ℝ n Z b w)| ≤ C * ε u ∧
                ∀ t ∈ Icc (a u) (1 + ε u ^ (1 / 8 : ℝ)),
                  |inwardActualTraceJet (a u) R 2 w t b| ≤ C * (ε u)⁻¹) := by
  intro hN₀ A M
  obtain ⟨aStar, c, ε₀, hε₀, hStar, hStar₁, hℓ, hc, hc₁, hrec,
    exponent, _, hscales, P, p, S, v, hist, hv, hweighted, hsharp, _, _, hext⟩ :=
    exists_uniform_inward_singleton_histories_common hN hΛ hm hd
  refine ⟨aStar, c, ε₀, hε₀, hStar, hStar₁, hℓ, hc, hc₁, exponent, P, p, S, v, hist, ?_⟩
  let I := Ioo (0 : ℝ) ε₀
  let ε : I → ℝ := Subtype.val
  let ℓ := (aStar / 16) / ((Λ : ℝ) ^ 2 * N)
  let a := fun u : I ↦ 1 - ε u ^ (1 / 8 : ℝ)
  let D := fun u : I ↦ ε u ^ (-1 / 256 : ℝ)
  let K := fun u : I ↦ radialCut (ε u)
  let α := fun u : I ↦ 2 / ((exponent u : ℝ) - 1)
  let L := fun u : I ↦ ε u ^ 2 * ℓ
  let J := fun u : I ↦ nullSphereRadius (α u * L u)
  have hε (u : I) : 0 < ε u := u.property.1
  have hε₁ (u : I) : ε u ≤ 1 := (hscales u).2.2.2.2.2.1
  have ha (u : I) : a u ∈ Ico (1 / 2 : ℝ) 1 := (hscales u).2.2.2.2.2.2.2.2.2.1
  have ha₀ (u : I) : 0 < a u := (by norm_num : (0 : ℝ) < 1 / 2).trans_le (ha u).1
  have hα (u : I) : 0 < α u := (hscales u).2.2.2.1
  have hαhalf (u : I) : α u < 1 / 2 := by
    have hfive : (5 : ℝ) < (exponent u : ℝ) := Nat.cast_lt.mpr (hscales u).2.1
    exact (div_lt_iff₀ (by linarith only [hfive])).2 (by linarith only [hfive])
  have hround (u : I) : |1 / α u - L u * Real.exp (1 / ε u)| ≤ 1 / 2 :=
    (hscales u).2.2.2.2.1
  have hD (u : I) : 1 ≤ D u := hd.trans (hscales u).2.2.2.2.2.2.1
  have hJ (u : I) : 12 * D u ≤ J u := by
    have hscale := (hscales u).2.2.2.2.2.2.2
    exact (mul_le_mul_of_nonneg_right (by norm_num : (12 : ℝ) ≤ 120)
      (zero_le_one.trans (hD u))).trans (hscale.1.trans hscale.2.1)
  have hfastWeights (n j b s : ℕ) : ∃ C ≥ (0 : ℝ),
      ∀ r ≤ M, ∀ u k m, m ≤ r + 2 → ∀ l ≤ n, ∀ w ≤ j, ∀ z : profileDomain (a u),
        profileSlowWeight (tsupport ((P u).envelope k)) b s z *
          ((S u r).fast () k m).jetSeminorm l w z ≤
            C * (ε u ^ (-1 / 128 : ℝ)) ^ (8 * m) :=
    (hweighted n j b s).imp (fun _ h ↦ ⟨h.1, h.2.1⟩)
  have hslowWeights (n : ℕ) : ∃ C ≥ (0 : ℝ), ∀ r ≤ M, ∀ u m, m ≤ r →
      ∀ l (w : List (Fin 3 × Fin 3)), l + w.length ≤ n →
        ∀ t ≥ a u, ∀ y : UnitSphere, |scaledSphereWord (J u) w
          (fun x ↦ iteratedDerivWithin l (fun s ↦ ((S u r).slow () m).value (s, x))
            (Ici (a u)) t) y| ≤ C * (ε u ^ (-1 / 128 : ℝ)) ^ (8 * m + 2) := by
    obtain ⟨C, hC, _, h⟩ := hweighted n 0 0 0
    refine ⟨C, hC, fun r hr u m hm l w hl t ht y ↦ ?_⟩
    simpa only [pow_zero, div_one] using h r hr u m hm l w hl t ht y
  have hsharpFast (n j : ℕ) : ∃ C ≥ (0 : ℝ), ∀ u r, r ≤ M →
      ∀ k (z : profileDomain (a u)), z.val.1 ≤ 2 →
        ((S u r).fast () k 1).jetSeminorm n j z ≤ C := by
    obtain ⟨C, _, hC, _, hb⟩ := hsharp n j
    exact ⟨C, hC, fun u r hr k z ↦ (hb u r hr k z).2⟩
  have hsharpSlow' (n : ℕ) : ∃ C ≥ (0 : ℝ), ∀ u r, r ≤ M →
      ∀ k (z : profileDomain (a u)),
        (SlowProfile.kappaDerivation (a u) (((S u r).slow () 0).chart ((P u).centers k)
          (P u).chart_pos (P u).chart_lt (P u).chart_inside)).jetSeminorm n 0 z ≤ C := by
    obtain ⟨_, C, _, hC, hb⟩ := hsharp n 0
    exact ⟨C, hC, fun u r hr k z ↦ (hb u r hr k z).1⟩
  obtain ⟨hF, hf⟩ := InwardSequenceStage.exists_uniform_fastTrace_sharp_jet_bound
    (P := P) (S := S) (ε := ε) (M := M) hfastWeights hsharpFast hε A
  obtain ⟨Cr, hCr, hrad⟩ := eventually_inward_radial_ratio_deriv_bounds hc hc₁ hrec hℓ
  have hcut : ∀ᶠ e : ℝ in 𝓝[>] 0, 8 < radialCut e :=
    tendsto_radialCut_atTop.eventually (eventually_gt_atTop 8)
  obtain ⟨δ₀, hδ₀, htail⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((eventually_abs_inward_radial_ratio_one_sub_one_le hℓ).and (hrad.and hcut))
  obtain ⟨_, _, _, _, η, hη, hη₀, hV⟩ := hext 0
  intro n
  choose Cf hCf hf' using fun j : ℕ ↦
    InwardSequenceStage.exists_uniform_fastTrace_velocity_jet_bounds A hε hε₁ hF hf n j
  choose Cs hCs hs' using fun j : ℕ ↦
    InwardSequenceStage.exists_uniform_chartSlow_velocity_coefficient_bounds
      (P := P) (S := S) hD hJ hε hε₁ hsharpSlow' hslowWeights n j
  let B := 9 * ℓ + Cr + (Cf 0 + Cf 1 + Cf 2) + 2 * ((M + 1 : ℕ) : ℝ) * (Cs 0 + Cs 1 + Cs 2)
  have hCf₀ := hCf 0
  have hCf₁ := hCf 1
  have hCf₂ := hCf 2
  have hCs₀ := hCs 0
  have hCs₁ := hCs 1
  have hCs₂ := hCs 2
  have hB : 0 ≤ B := by positivity
  have hℓB : 9 * ℓ ≤ B := by
    dsimp only [B]
    linarith only [hCr, hCf 0, hCf 1, hCf 2,
      show 0 ≤ 2 * ((M + 1 : ℕ) : ℝ) * (Cs 0 + Cs 1 + Cs 2) by positivity]
  have hCrB : Cr ≤ B := by
    dsimp only [B]
    linarith only [hℓ, hCf 0, hCf 1, hCf 2,
      show 0 ≤ 2 * ((M + 1 : ℕ) : ℝ) * (Cs 0 + Cs 1 + Cs 2) by positivity]
  have hfB (j : ℕ) (hj : j ≤ 2) : Cf j ≤ B := by
    dsimp only [B]
    have hnonneg : 0 ≤ 2 * ((M + 1 : ℕ) : ℝ) * (Cs 0 + Cs 1 + Cs 2) := by positivity
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl <;>
      linarith only [hℓ, hCr, hCf₀, hCf₁, hCf₂, hnonneg]
  have hsB (j : ℕ) (hj : j ≤ 2) : 2 * ((M + 1 : ℕ) : ℝ) * Cs j ≤ B := by
    have h : Cs j ≤ Cs 0 + Cs 1 + Cs 2 := by
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl <;>
        linarith only [hCs₀, hCs₁, hCs₂]
    exact (mul_le_mul_of_nonneg_left h (by positivity)).trans
      (le_add_of_nonneg_left (show 0 ≤ 9 * ℓ + Cr + (Cf 0 + Cf 1 + Cf 2) by positivity))
  refine ⟨4 * B, by positivity, min δ₀ η, lt_min hδ₀ hη, (min_le_right _ _).trans hη₀, ?_⟩
  intro u hu r hr
  obtain ⟨V, hVs, _, hVj, _, _, _, _, _⟩ :=
    (hV u (hu.trans_le (min_le_right _ _))).2 r hr
  refine ⟨V, hVs, hVj, ?_⟩
  intro k b hy hx w hw R Q q Z
  obtain ⟨hvalue, hderivs, hKu⟩ := htail
    (show ε u ∈ Ioo 0 δ₀ from ⟨hε u, hu.trans_le (min_le_left _ _)⟩)
  have hvEq (t : ℝ) (ht : 0 < t) :
      DifferentiableAt ℝ (v u) t ∧ 0 < v u t ∧ v u t < 1 - α u ∧
        0 < deriv (v u) t ∧
        ((1 - (1 + 2 * α u) * (v u t) ^ 2) / (1 - (v u t) ^ 2)) * deriv (v u) t =
          2 * (1 - α u) - 2 * v u t * (Real.cosh t / Real.sinh t) := by
    obtain ⟨h, hp, hlt, hd, he, _⟩ := (hv u).2.2.2.2 t ht
    exact ⟨h.differentiableAt, hp, hlt, hd, he⟩
  have hcmp (t : ℝ) (ht : 0 < t) := ((hv u).2.2.2.2 t ht).2.2.2.2.2
  let Rb := fun t ↦ radialRatio (α u) (L u) (v u) (radialXi (α u) (L u) t)
  have hr₀ : |Rb 1 - 1| ≤ B * ε u ^ 2 :=
    (hvalue (α u) (hα u) (hαhalf u) (hround u) (v u) hvEq hcmp).trans
      (mul_le_mul_of_nonneg_right hℓB (sq_nonneg _))
  obtain ⟨hr₁, hr₂⟩ := hderivs (α u) (hα u) (hαhalf u) (hround u)
    (v u) (hv u).1 hvEq hcmp
  have hrapid : ∀ k j, j ≤ r + 2 → RapidProfile (a u) univ ((S u r).fast () k j).representative :=
    fun k j hj ↦ ((hist u).bounds r hr).rapid_sphere_fast (P u) (S u r) (ha₀ u).le k hj
  let F := InwardSequenceStage.fastTrace (a := a) P A.d (S u r) k
  have hestimate (j : ℕ) (hj : j ≤ 2) (t : ℝ) (ht : a u ≤ t) (ht₂ : t ≤ 2) :
      |inwardActualTraceJet (a u) R j w t b -
        ((if n = 0 then iteratedDeriv j Rb t else 0) +
          ε u * InwardSequenceStage.fastTraceAxialJet (a := a u) (F 0) j w
            ((t, (ε u)⁻¹ * (t - 1)), b) / ε u ^ j)| ≤
          B * ε u ^ 2 + B * ε u ^ 2 / ε u ^ j ∧
        |InwardSequenceStage.fastTraceAxialJet (a := a u) (F 0) j w
          ((t, (ε u)⁻¹ * (t - 1)), b)| ≤ B := by
    have htK : t < K u / 4 := by linarith only [ht₂, hKu]
    have hsplit := InwardSequenceStage.iteratedFDerivWithin_inwardActualChartVelocity_split
      (P u) A (S u r) r (ha₀ u) (hα u) (mul_pos (pow_pos (hε u) _) hℓ) (hv u).1
      hrapid hVj k (t, b) ht (radialCut_pos (hε u)) htK hy hx n j w
    have hs := InwardSequenceStage.abs_chartSlow_velocity_jet_le (P u) (S u r) r k n j
      (z := (t, b)) ht w hw (fun m hm ↦ hs' j r hr u k m hm t ht b.1) (hε u).le
    obtain ⟨hfast, hlead⟩ := hf' j r hr u k (t, b) ht ht₂ w hw
    refine ⟨?_, hlead.trans (hfB j hj)⟩
    unfold inwardActualTraceJet
    rw [hsplit]
    dsimp only at hfast hs ⊢
    have hrM : ((r + 1 : ℕ) : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hr
    have hslow := hs.trans (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrM
        (by norm_num : (0 : ℝ) ≤ 2)) (hCs j)).trans (hsB j hj)) (sq_nonneg _))
    have hfast' := hfast.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hfB j hj) (sq_nonneg _)) (pow_nonneg (hε u).le _))
    exact abs_trace_split_le hslow hfast'
  obtain ⟨hq, hZ⟩ := InwardSequenceStage.History.fastTraceAxialJet_one_eq_incident
    hist hN u (ha₀ u).le (ha u).2 r hr k b n w
  change InwardSequenceStage.fastTraceAxialJet (a := a u) (F 0) 0 w ((1, 0), b) =
    iteratedFDeriv ℝ n q b w at hq
  change InwardSequenceStage.fastTraceAxialJet (a := a u) (F 0) 1 w ((1, 0), b) =
    iteratedFDeriv ℝ n Z b w at hZ
  have εsq : ε u ^ 2 ≤ ε u := by nlinarith only [mul_nonneg (hε u).le (sub_nonneg.mpr (hε₁ u))]
  have εinv : 1 ≤ (ε u)⁻¹ := (one_le_inv₀ (hε u)).2 (hε₁ u)
  have ht₁ : a u ≤ 1 := (ha u).2.le
  refine ⟨?_, ?_, ?_⟩
  · have h := (hestimate 0 (by decide) 1 ht₁ (by norm_num)).1
    simp only [sub_self, mul_zero, pow_zero, div_one, iteratedDeriv_zero] at h
    rw [hq] at h
    have hb : |(if n = 0 then Rb 1 else 0) - (if n = 0 then 1 else 0)| ≤ B * ε u ^ 2 := by
      by_cases hn : n = 0
      · simpa only [ite_eq_left hn] using hr₀
      · rw [ite_eq_right hn, ite_eq_right hn, sub_self, abs_zero]
        positivity
    calc
      _ ≤ (B * ε u ^ 2 + B * ε u ^ 2) + B * ε u ^ 2 := abs_trace_sub_le h hb
      _ ≤ _ := by nlinarith only [mul_nonneg hB (sq_nonneg (ε u))]
  · have h := (hestimate 1 (by decide) 1 ht₁ (by norm_num)).1
    simp only [sub_self, mul_zero, pow_one, iteratedDeriv_one,
      mul_div_cancel_left₀ _ (hε u).ne'] at h
    rw [hZ] at h
    rw [show B * ε u ^ 2 / ε u = B * ε u by field_simp [(hε u).ne']] at h
    have hb : |(if n = 0 then deriv Rb 1 else 0) - (if n = 0 then -1 else 0)| ≤ B * ε u ^ 2 := by
      split
      · rw [sub_neg_eq_add]
        exact hr₁.trans (mul_le_mul_of_nonneg_right hCrB (sq_nonneg _))
      · simp only [sub_self, abs_zero]
        positivity
    calc
      _ ≤ (B * ε u ^ 2 + B * ε u) + B * ε u ^ 2 := abs_trace_sub_le h hb
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_left εsq hB
        nlinarith only [h, mul_nonneg hB (hε u).le]
  · intro t ht
    have ht₂ : t ≤ 2 := ht.2.trans (by
      have h := Real.rpow_le_one (hε u).le (hε₁ u) (by norm_num : (0 : ℝ) ≤ 1 / 8)
      linarith only [h])
    obtain ⟨h, hlead⟩ := hestimate 2 le_rfl t ht.1 ht₂
    let lead := InwardSequenceStage.fastTraceAxialJet (a := a u) (F 0) 2 w
      ((t, (ε u)⁻¹ * (t - 1)), b)
    have hb : |(if n = 0 then iteratedDeriv 2 Rb t else 0)| ≤ B := by
      split
      · exact (hr₂ t ⟨(ha u).1.trans ht.1, ht₂⟩).trans hCrB
      · simpa only [abs_zero] using hB
    have hlead' : |ε u * lead / ε u ^ 2| ≤ B * (ε u)⁻¹ := by
      rw [show ε u * lead / ε u ^ 2 = lead * (ε u)⁻¹ by field_simp [(hε u).ne'],
        abs_mul, abs_of_pos (inv_pos.mpr (hε u))]
      exact mul_le_mul_of_nonneg_right hlead (inv_nonneg.mpr (hε u).le)
    rw [show B * ε u ^ 2 / ε u ^ 2 = B by
      exact mul_div_cancel_right₀ _ (pow_ne_zero 2 (hε u).ne')] at h
    have hp := pow_le_one₀ (hε u).le (hε₁ u) (n := 2)
    calc
      _ ≤ (B * ε u ^ 2 + B) + (B + B * (ε u)⁻¹) := abs_trace_le h hb hlead'
      _ ≤ _ := by
        have h₁ := mul_le_mul_of_nonneg_left hp hB
        have h₂ := le_mul_of_one_le_right hB εinv
        nlinarith only [h₁, h₂]

end NLW
