module

public import NLW.Acoustic.SeedSegment
public import NLW.Acoustic.ScaledModelEstimate
public import NLW.Acoustic.ShiftedAcoustic
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Ring

/-! # Endpoint variations of acoustic graph residuals

The residual factors are differentiated at the current graph jet. The Hessian
in the lower-order contraction is therefore the Hessian of that same graph.
-/

public section

open Set Filter
open scoped BigOperators ContDiff Topology

namespace NLW

variable {n : ℕ}

private theorem seedContract_swap (H K : SeedHessianJet n) :
    seedContract H K = seedContract K H := by
  simp only [seedContract_apply]
  congr 1
  · congr 1
    · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
    · exact Finset.sum_congr rfl fun i _ => by ring
  · exact mul_comm _ _

private theorem hasDerivAt_seedSlope {p : ℝ → SeedFirstJet n}
    {v : SeedFirstJet n} {t : ℝ} (hp : HasDerivAt p v t) :
    HasDerivAt (fun s => seedSlope (p s)) v.1 t :=
  ((ContinuousLinearMap.fst ℝ ℝ (Fin n → ℝ)).hasFDerivAt.comp_hasDerivAt t hp).const_add 1

private theorem hasDerivAt_seedSpacelike {p : ℝ → SeedFirstJet n}
    {v : SeedFirstJet n} {t : ℝ} (hp : HasDerivAt p v t) :
    HasDerivAt (fun s => seedSpacelike (p s)) (seedSpacelikeVariation (p t) v) t := by
  have h (i : Fin n) : HasDerivAt (fun s => (p s).2 i) (v.2 i) t :=
    ((ContinuousLinearMap.proj i).comp
      (ContinuousLinearMap.snd ℝ ℝ (Fin n → ℝ))).hasFDerivAt.comp_hasDerivAt t hp
  have hs : HasDerivAt (fun s => ∑ i, (p s).2 i ^ 2) (∑ i, 2 * (p t).2 i * v.2 i) t := by
    apply HasDerivAt.fun_sum
    intro i _
    simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using (h i).fun_pow 2
  exact hs.const_sub 1

private theorem hasDerivAt_seedContract {H M : ℝ → SeedHessianJet n}
    {K N : SeedHessianJet n} {t : ℝ} (hH : HasDerivAt H K t) (hM : HasDerivAt M N t) :
    HasDerivAt (fun s => seedContract (H s) (M s))
      (seedContract K (M t) + seedContract (H t) N) t := by
  have hS (i j : Fin n) : ∀ {f : ℝ → SeedHessianJet n} {u : SeedHessianJet n},
      HasDerivAt f u t → HasDerivAt (fun s => (f s).1 i j) (u.1 i j) t := by
    intro f u h
    let A : (Fin n → Fin n → ℝ) →L[ℝ] (Fin n → ℝ) := ContinuousLinearMap.proj i
    let B : (Fin n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
    exact (B.comp (A.comp (ContinuousLinearMap.fst ℝ _ _))).hasFDerivAt.comp_hasDerivAt t h
  have hT (i : Fin n) : ∀ {f : ℝ → SeedHessianJet n} {u : SeedHessianJet n},
      HasDerivAt f u t → HasDerivAt (fun s => (f s).2.1 i) (u.2.1 i) t := by
    intro f u h
    let B : (Fin n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
    exact (B.comp ((ContinuousLinearMap.fst ℝ _ _).comp
      (ContinuousLinearMap.snd ℝ _ _))).hasFDerivAt.comp_hasDerivAt t h
  have hU : ∀ {f : ℝ → SeedHessianJet n} {u : SeedHessianJet n},
      HasDerivAt f u t → HasDerivAt (fun s => (f s).2.2) u.2.2 t := by
    intro f u h
    exact ((ContinuousLinearMap.snd ℝ _ _).comp
      (ContinuousLinearMap.snd ℝ _ _)).hasFDerivAt.comp_hasDerivAt t h
  simp only [seedContract_apply]
  have hSS := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin n))) fun i _ =>
    HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin n))) fun j _ =>
      (hS i j hH).mul (hS i j hM)
  have hAS := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin n))) fun i _ =>
    ((hT i hH).const_mul 2).mul (hT i hM)
  convert (hSS.add hAS).add ((hU hH).mul (hU hM)) using 1
  simp only [Finset.sum_add_distrib]
  ring

/-- The damped physical residual in the orthonormal hyperbolic frame. -/
@[expose] noncomputable def acousticInteriorResidual (α δ : ℝ) (p : SeedFirstJet n)
    (H : SeedHessianJet n) : ℝ :=
  seedResidual α p H + ((1 + 2 * α) * δ) * (seedSpacelike p / seedSlope p)

/-- The endpoint variation of the interior expression. The first term is
the endpoint principal tensor, and the second contracts its variation
against the corrected graph Hessian. -/
@[expose] noncomputable def acousticInteriorVariation (α δ : ℝ) (p v : SeedFirstJet n)
    (H K : SeedHessianJet n) : ℝ :=
  seedContract K (seedTensor α p) + seedContract H (seedTensorVariation α p v) +
    ((1 + 2 * α) * δ) *
      ((seedSpacelikeVariation p v * seedSlope p - seedSpacelike p * v.1) / seedSlope p ^ 2)

/-- Differentiate the damped interior residual along a differentiable curve of graph jets. -/
theorem hasDerivAt_acousticInteriorResidual {α δ t : ℝ}
    {p : ℝ → SeedFirstJet n} {H : ℝ → SeedHessianJet n}
    {v : SeedFirstJet n} {K : SeedHessianJet n}
    (hp : HasDerivAt p v t) (hH : HasDerivAt H K t)
    (hW : seedSpacelike (p t) ≠ 0) (hw : seedSlope (p t) ≠ 0) :
    HasDerivAt (fun s => acousticInteriorResidual α δ (p s) (H s))
      (acousticInteriorVariation α δ (p t) v (H t) K) t :=
  ((hasDerivAt_seedContract hH (hasDerivAt_seedTensor hp hW hw)).sub_const
    (2 * (1 - α))).add
      (((hasDerivAt_seedSpacelike hp).fun_div (hasDerivAt_seedSlope hp) hw).const_mul
        ((1 + 2 * α) * δ))

/-- The differentiated physical phase operator, including the prefactor variation
at graphs with nonzero residual. -/
theorem hasDerivAt_acousticInteriorPhaseOperator {α δ t : ℝ}
    {p : ℝ → SeedFirstJet n} {H : ℝ → SeedHessianJet n}
    {v : SeedFirstJet n} {K : SeedHessianJet n}
    (hp : HasDerivAt p v t) (hH : HasDerivAt H K t)
    (hW : seedSpacelike (p t) ≠ 0) (hw : seedSlope (p t) ≠ 0) :
    HasDerivAt (fun s => (seedSlope (p s) / seedSpacelike (p s)) *
      acousticInteriorResidual α δ (p s) (H s))
      ((seedSlope (p t) / seedSpacelike (p t)) *
        acousticInteriorVariation α δ (p t) v (H t) K +
        ((v.1 * seedSpacelike (p t) - seedSlope (p t) * seedSpacelikeVariation (p t) v) /
          seedSpacelike (p t) ^ 2) * acousticInteriorResidual α δ (p t) (H t)) t := by
  have hd := ((hasDerivAt_seedSlope hp).fun_div (hasDerivAt_seedSpacelike hp) hW).mul
    (hasDerivAt_acousticInteriorResidual (α := α) (δ := δ) hp hH hW hw)
  convert hd using 1
  ring

/-- The first jet of the corrected graph is the endpoint of the trial segment.
The Hessian contribution to the endpoint variation is linear in its correction. -/
theorem acoustic_interior_endpoint_hessian_sub (α δ c : ℝ) (p d v : SeedFirstJet n)
    (H J K : SeedHessianJet n) :
    acousticInteriorVariation α δ (seedJetSegment p d c 1) v (H + c • J) K -
      acousticInteriorVariation α δ (seedJetSegment p d c 1) v H K =
    c * seedContract J (seedTensorVariation α (seedJetSegment p d c 1) v) := by
  unfold acousticInteriorVariation
  have h (M : SeedHessianJet n) :
      seedContract (H + c • J) M = seedContract H M + c * seedContract J M := by
    rw [seedContract_swap (H + c • J), map_add, map_smul, smul_eq_mul,
      seedContract_swap M H, seedContract_swap M J]
  rw [h]
  ring



/-- The seed difference divided by the correction scale has precisely the
endpoint variation as its derivative. The seed segment budgets guarantee the
denominators at the corrected endpoint. -/
theorem hasDerivAt_acoustic_interior_normalized_endpoint {α δ c B w₀ W₀ : ℝ}
    {p d v : SeedFirstJet n} (H J K : SeedHessianJet n)
    (hc : c ≠ 0) (hw₀ : w₀ ≤ seedSlope p) (hW₀ : W₀ ≤ seedSpacelike p)
    (hwpos : 0 < w₀) (hWpos : 0 < W₀) (hB : 0 ≤ B)
    (htime : |d.1| ≤ B) (hspace : ∑ i, d.2 i ^ 2 ≤ B ^ 2)
    (hwBudget : |c| * B ≤ w₀ / 2)
    (hWBudget : 2 * (|c| * B) + (|c| * B) ^ 2 ≤ W₀ / 2) :
    let q := seedJetSegment p d c 1
    let M := H + c • J
    HasDerivAt (fun s : ℝ =>
      (acousticInteriorResidual α δ (q + (c * s) • v) (M + (c * s) • K) -
        acousticInteriorResidual α δ p H) / c)
      (acousticInteriorVariation α δ q v M K) 0 := by
  intro q M
  obtain ⟨hw, hW⟩ := seed_segment_denominator_lower_bounds hw₀ hW₀ hWpos.le hB
    htime hspace hwBudget hWBudget (right_mem_Icc.mpr zero_le_one)
  have hv : HasDerivAt (fun s : ℝ => q + s • v) v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add q
  have hK : HasDerivAt (fun s : ℝ => M + s • K) K 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const K).const_add M
  have ha := hasDerivAt_acousticInteriorResidual (α := α) (δ := δ) hv hK
    (by simpa only [zero_smul, add_zero] using (lt_of_lt_of_le (half_pos hWpos) hW).ne')
    (by simpa only [zero_smul, add_zero] using (lt_of_lt_of_le (half_pos hwpos) hw).ne')
  have h₀ := ((hasDerivAt_id' (0 : ℝ)).const_mul c)
  have hd := (ha.comp_of_eq 0 h₀ (mul_zero c).symm).sub_const (acousticInteriorResidual α δ p H)
  simpa only [Function.comp_def, zero_smul, add_zero, mul_one, mul_div_cancel_right₀ _ hc] using
    hd.div_const c

section JetBounds

variable {E P F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem norm_iteratedFDeriv_jet (j : ℕ) {f : E → P} {x : E}
    (hf : ContDiffAt ℝ (j + 1 : ℕ) f x) :
    ‖iteratedFDeriv ℝ j (fun y => (f y, fderiv ℝ f y)) x‖ =
      max ‖iteratedFDeriv ℝ j f x‖ ‖iteratedFDeriv ℝ (j + 1) f x‖ := by
  have h₁ : ContDiffAt ℝ (j : ℕ) f x := hf.of_le (by exact_mod_cast Nat.le_succ j)
  have h₂ : ContDiffAt ℝ (j : ℕ) (fderiv ℝ f) x :=
    hf.fderiv_right_succ (n := j)
  rw [iteratedFDeriv_prodMk h₁ h₂ le_rfl, ContinuousMultilinearMap.opNorm_prod,
    norm_iteratedFDeriv_fderiv]

private theorem norm_iteratedFDeriv_jet_sub (j : ℕ) {f g : E → P} {x : E}
    (hf : ContDiffAt ℝ (j + 1 : ℕ) f x) (hg : ContDiffAt ℝ (j + 1 : ℕ) g x) :
    ‖iteratedFDeriv ℝ j ((fun y => (f y, fderiv ℝ f y)) -
      (fun y => (g y, fderiv ℝ g y))) x‖ =
      max ‖iteratedFDeriv ℝ j (f - g) x‖ ‖iteratedFDeriv ℝ (j + 1) (f - g) x‖ := by
  have he : ((fun y => (f y, fderiv ℝ f y)) -
      (fun y => (g y, fderiv ℝ g y))) =ᶠ[𝓝 x]
      fun y => ((f - g) y, fderiv ℝ (f - g) y) := by
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with y hfy hgy
    rw [(hfy.differentiableAt (by simp)).hasFDerivAt.sub
      (hgy.differentiableAt (by simp)).hasFDerivAt |>.fderiv]
    rfl
  rw [(he.iteratedFDeriv ℝ j).self_of_nhds]
  exact norm_iteratedFDeriv_jet j (f := f - g) (hf.sub hg)

/-- A smooth function on a neighborhood of a compact set of bounded jets
acts locally Lipschitzly on every fixed derivative order. The constant is
uniform in the input functions, their evaluation point and their difference.
The compact set of values can have several connected components. -/
theorem exists_norm_iteratedFDeriv_comp_sub_le [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ P] (k : ℕ) {U K : Set P} (hU : IsOpen U)
    (hK : IsCompact K) (hKU : K ⊆ U) {A : P → F} (hA : ContDiffOn ℝ ∞ A U)
    (B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f g : E → P} {x : E} {D : ℝ},
      ContDiffAt ℝ (k : ℕ) f x → ContDiffAt ℝ (k : ℕ) g x →
      f x ∈ K → g x ∈ K →
      (∀ j ≤ k, ‖iteratedFDeriv ℝ j f x‖ ≤ B) →
      (∀ j ≤ k, ‖iteratedFDeriv ℝ j g x‖ ≤ B) →
      (∀ j ≤ k, ‖iteratedFDeriv ℝ j (f - g) x‖ ≤ D) →
      ‖iteratedFDeriv ℝ k (A ∘ f - A ∘ g) x‖ ≤ C * D := by
  induction k generalizing P F with
  | zero =>
    have hloc : LocallyLipschitzOn K A := by
      intro p hp
      have hAt : ContDiffAt ℝ 1 A p :=
        (hA.contDiffAt (hU.mem_nhds (hKU hp))).of_le (by simp)
      obtain ⟨C, s, hs, hAs⟩ := hAt.exists_lipschitzOnWith
      exact ⟨C, s, mem_nhdsWithin_of_mem_nhds hs, hAs⟩
    obtain ⟨C, hC⟩ := hloc.exists_lipschitzOnWith_of_compact hK
    refine ⟨C, C.coe_nonneg, ?_⟩
    intro f g x D _ _ hf hg _ _ hd
    rw [norm_iteratedFDeriv_zero]
    have h := hC.dist_le_mul (f x) hf (g x) hg
    rw [dist_eq_norm, dist_eq_norm] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      (by simpa only [norm_iteratedFDeriv_zero, Pi.sub_apply] using hd 0 le_rfl) C.coe_nonneg)
  | succ k ih =>
    let U' := U ×ˢ (univ : Set (E →L[ℝ] P))
    let K' := K ×ˢ Metric.closedBall (0 : E →L[ℝ] P) B
    let A' : P × (E →L[ℝ] P) → E →L[ℝ] F :=
      fun q => (fderiv ℝ A q.1).comp q.2
    have hU' : IsOpen U' := hU.prod isOpen_univ
    have : ProperSpace (E →L[ℝ] P) := FiniteDimensional.proper ℝ _
    have hK' : IsCompact K' := hK.prod (isCompact_closedBall _ _)
    have hKU' : K' ⊆ U' := fun _ h => ⟨hKU h.1, trivial⟩
    have hA' : ContDiffOn ℝ ∞ A' U' := by
      have hfd : ContDiffOn ℝ ∞ (fderiv ℝ A) U := hA.fderiv_of_isOpen hU (by simp)
      have hl : ContDiffOn ℝ ∞ (fun q : P × (E →L[ℝ] P) => fderiv ℝ A q.1) U' :=
        hfd.comp contDiff_fst.contDiffOn (fun _ h => h.1)
      dsimp only [A']
      exact hl.clm_comp contDiff_snd.contDiffOn
    obtain ⟨C, hC, hbound⟩ := ih hU' hK' hKU' hA'
    refine ⟨C, hC, ?_⟩
    intro f g x D hf hg hfx hgx hfb hgb hdiff
    let j (u : E → P) (y : E) := (u y, fderiv ℝ u y)
    have hj {u : E → P} (hu : ContDiffAt ℝ (k + 1 : ℕ) u x) :
        ContDiffAt ℝ (k : ℕ) (j u) x :=
      (hu.of_le (by exact_mod_cast Nat.le_succ k)).prodMk (hu.fderiv_right_succ (n := k))
    have hmem {u : E → P} (hu : u x ∈ K)
        (hb : ∀ i ≤ k + 1, ‖iteratedFDeriv ℝ i u x‖ ≤ B) : j u x ∈ K' :=
      ⟨hu, by
        change dist (fderiv ℝ u x) 0 ≤ B
        rw [dist_zero_right, ← norm_iteratedFDeriv_zero (𝕜 := ℝ),
          norm_iteratedFDeriv_fderiv]
        exact hb 1 (Nat.succ_le_succ (Nat.zero_le k))⟩
    have hjb {u : E → P} (hu : ContDiffAt ℝ (k + 1 : ℕ) u x)
        (hb : ∀ i ≤ k + 1, ‖iteratedFDeriv ℝ i u x‖ ≤ B) :
        ∀ i ≤ k, ‖iteratedFDeriv ℝ i (j u) x‖ ≤ B := by
      intro i hi
      rw [norm_iteratedFDeriv_jet i (hu.of_le (by exact_mod_cast Nat.succ_le_succ hi))]
      exact max_le (hb i (hi.trans (Nat.le_succ k))) (hb (i + 1) (Nat.succ_le_succ hi))
    have hjd : ∀ i ≤ k, ‖iteratedFDeriv ℝ i (j f - j g) x‖ ≤ D := by
      intro i hi
      rw [norm_iteratedFDeriv_jet_sub i
        (hf.of_le (by exact_mod_cast Nat.succ_le_succ hi))
        (hg.of_le (by exact_mod_cast Nat.succ_le_succ hi))]
      exact max_le (hdiff i (hi.trans (Nat.le_succ k))) (hdiff (i + 1) (Nat.succ_le_succ hi))
    have he {u : E → P} (hu : ContDiffAt ℝ (k + 1 : ℕ) u x) (hux : u x ∈ K) :
        fderiv ℝ (A ∘ u) =ᶠ[𝓝 x] A' ∘ j u := by
      have hnear : ∀ᶠ y in 𝓝 x, u y ∈ U :=
        hu.continuousAt (hU.mem_nhds (hKU hux))
      filter_upwards [hnear, hu.eventually (by simp)] with y hy huy
      exact ((hA.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt.comp y
        (huy.differentiableAt (by simp)).hasFDerivAt |>.fderiv
    have hd : fderiv ℝ (A ∘ f - A ∘ g) =ᶠ[𝓝 x] A' ∘ j f - A' ∘ j g := by
      have hfa := ((hA.contDiffAt (hU.mem_nhds (hKU hfx))).of_le
        (show ((k + 1 : ℕ) : ℕ∞ω) ≤ ∞ by simp)).comp x hf
      have hga := ((hA.contDiffAt (hU.mem_nhds (hKU hgx))).of_le
        (show ((k + 1 : ℕ) : ℕ∞ω) ≤ ∞ by simp)).comp x hg
      filter_upwards [he hf hfx, he hg hgx, hfa.eventually (by simp),
        hga.eventually (by simp)] with y hfy hgy hfa hga
      rw [(hfa.differentiableAt (by simp)).hasFDerivAt.sub
        (hga.differentiableAt (by simp)).hasFDerivAt |>.fderiv]
      exact congrArg₂ (· - ·) hfy hgy
    rw [← norm_iteratedFDeriv_fderiv, (hd.iteratedFDeriv ℝ k).self_of_nhds]
    exact hbound (hj hf) (hj hg) (hmem hfx hfb) (hmem hgx hgb)
      (hjb hf hfb) (hjb hg hgb) hjd


private theorem norm_iteratedFDeriv_pair_const_le {k : ℕ}
    {f : E → P} {x : E} {c : F} {B : ℝ} (hf : ContDiffAt ℝ (k : ℕ) f x)
    (hB : ‖iteratedFDeriv ℝ k f x‖ ≤ B) (hc : ‖c‖ ≤ B) :
    ‖iteratedFDeriv ℝ k (fun y => (f y, c)) x‖ ≤ B := by
  rw [iteratedFDeriv_prodMk hf contDiffAt_const le_rfl, ContinuousMultilinearMap.opNorm_prod]
  refine max_le hB ?_
  by_cases hk : k = 0
  · subst k
    simpa only [norm_iteratedFDeriv_zero] using hc
  · rw [iteratedFDeriv_const_of_ne hk, Pi.zero_apply, norm_zero]
    exact (norm_nonneg c).trans hc

/-- A bounded constant damping and shift may be appended to a jet.
Their differences contribute only in derivative order zero in the input.
The output can include arbitrary smooth dependence on both parameters. -/
theorem exists_norm_iteratedFDeriv_parameter_comp_sub_le [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ P] (k : ℕ) {U : Set (P × (ℝ × ℝ))} {K : Set P} (hU : IsOpen U)
    (hK : IsCompact K) {B : ℝ} (hB : 0 ≤ B)
    (hKU : K ×ˢ Metric.closedBall (0 : ℝ × ℝ) B ⊆ U)
    {A : P × (ℝ × ℝ) → F} (hA : ContDiffOn ℝ ∞ A U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f g : E → P} {x : E} {D δ γ : ℝ}, 0 ≤ D →
      |δ| ≤ B → |γ| ≤ B →
      ContDiffAt ℝ (k : ℕ) f x → ContDiffAt ℝ (k : ℕ) g x →
      f x ∈ K → g x ∈ K →
      (∀ j ≤ k, ‖iteratedFDeriv ℝ j f x‖ ≤ B) →
      (∀ j ≤ k, ‖iteratedFDeriv ℝ j g x‖ ≤ B) →
      (∀ j ≤ k, ‖iteratedFDeriv ℝ j (f - g) x‖ ≤ D) →
      ‖iteratedFDeriv ℝ k (fun y => A (f y, (δ, γ)) - A (g y, 0)) x‖ ≤
        C * (D + |δ| + |γ| + γ ^ 2) := by
  obtain ⟨C, hC, h⟩ := exists_norm_iteratedFDeriv_comp_sub_le (E := E) k hU
    (hK.prod (isCompact_closedBall _ _)) hKU hA B
  refine ⟨C, hC, ?_⟩
  intro f g x D δ γ hD hδ hγ hf hg hfx hgx hfb hgb hdiff
  have hparam : ‖(δ, γ)‖ ≤ B := max_le hδ hγ
  have hzero : ‖(0 : ℝ × ℝ)‖ ≤ B := by simpa only [norm_zero] using hB
  have hmem : (δ, γ) ∈ Metric.closedBall (0 : ℝ × ℝ) B := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hparam
  have hmem₀ : (0 : ℝ × ℝ) ∈ Metric.closedBall 0 B := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hzero
  have hd : ∀ j ≤ k, ‖iteratedFDeriv ℝ j
      ((fun y => (f y, (δ, γ))) - (fun y => (g y, (0 : ℝ × ℝ)))) x‖ ≤
        D + |δ| + |γ| + γ ^ 2 := by
    intro j hj
    rw [show ((fun y => (f y, (δ, γ))) - (fun y => (g y, (0 : ℝ × ℝ)))) =
      (fun y => ((f - g) y, (δ, γ))) by funext y; simp only [Pi.sub_apply, Prod.mk_sub_mk, sub_zero]]
    apply norm_iteratedFDeriv_pair_const_le ((hf.sub hg).of_le (by exact_mod_cast hj))
    · exact (hdiff j hj).trans (by linarith only [abs_nonneg δ, abs_nonneg γ, sq_nonneg γ])
    · change max |δ| |γ| ≤ _
      exact max_le (by linarith only [hD, abs_nonneg γ, sq_nonneg γ])
        (by linarith only [hD, abs_nonneg δ, sq_nonneg γ])
  exact h (hf.prodMk contDiffAt_const) (hg.prodMk contDiffAt_const)
    ⟨hfx, hmem⟩ ⟨hgx, hmem₀⟩
    (fun j hj => norm_iteratedFDeriv_pair_const_le (hf.of_le (by exact_mod_cast hj)) (hfb j hj) hparam)
    (fun j hj => norm_iteratedFDeriv_pair_const_le (hg.of_le (by exact_mod_cast hj)) (hgb j hj) hzero) hd


/-- The first and second derivatives of the graph require two additional
orders of regularity in the coordinate jet norm. -/
theorem norm_iteratedFDeriv_acoustic_graph_jet (k : ℕ) {g : E → ℝ} {x : E}
    (hg : ContDiffAt ℝ (k + 2 : ℕ) g x) :
    ‖iteratedFDeriv ℝ k (fun y => (fderiv ℝ g y, fderiv ℝ (fderiv ℝ g) y)) x‖ =
      max ‖iteratedFDeriv ℝ (k + 1) g x‖ ‖iteratedFDeriv ℝ (k + 2) g x‖ := by
  rw [norm_iteratedFDeriv_jet k (f := fderiv ℝ g) (hg.fderiv_right_succ (n := (k + 1 : ℕ))),
    norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_fderiv]

/-- On a common chart, the difference of the framed jets is the framed jet of
the difference. This identity also holds after differentiating the coefficients. -/
theorem acoustic_graph_frame_sub_eventuallyEq {x : E} {g g₀ : E → ℝ}
    (hg : ContDiffAt ℝ 2 g x) (hg₀ : ContDiffAt ℝ 2 g₀ x)
    (A : E → ((E →L[ℝ] ℝ) × (E →L[ℝ] (E →L[ℝ] ℝ))) →L[ℝ] P) :
    ((fun y => A y (fderiv ℝ g y, fderiv ℝ (fderiv ℝ g) y)) -
      (fun y => A y (fderiv ℝ g₀ y, fderiv ℝ (fderiv ℝ g₀) y))) =ᶠ[𝓝 x]
      fun y => A y (fderiv ℝ (g - g₀) y, fderiv ℝ (fderiv ℝ (g - g₀)) y) := by
  have h : fderiv ℝ (g - g₀) =ᶠ[𝓝 x] fderiv ℝ g - fderiv ℝ g₀ := by
    filter_upwards [hg.eventually (by simp), hg₀.eventually (by simp)] with y hy hy₀
    exact ((hy.differentiableAt (by simp)).hasFDerivAt.sub
      (hy₀.differentiableAt (by simp)).hasFDerivAt).fderiv
  filter_upwards [h, h.fderiv (𝕜 := ℝ), hg.eventually (by simp), hg₀.eventually (by simp)] with
    y hy hdy hg' hg₀'
  rw [hy, hdy, ((hg'.fderiv_right (m := 1) le_rfl).differentiableAt_one.hasFDerivAt.sub
    (hg₀'.fderiv_right (m := 1) le_rfl).differentiableAt_one.hasFDerivAt).fderiv]
  exact (map_sub (A y) _ _).symm


/-- A fixed smooth coordinate frame transfers a raw jet bound with the
Leibniz factor formed from the derivatives of the frame. The frame can
include connection terms and fixed changes of units. -/
theorem norm_iteratedFDeriv_acoustic_frame_apply_le
    {U : Set E} (hU : IsOpen U) {x : E} (hx : x ∈ U)
    {A : E → P →L[ℝ] F} {u : E → P}
    (hA : ContDiffOn ℝ ∞ A U) (hu : ContDiffOn ℝ ∞ u U)
    {k : ℕ} {D : ℝ} (hD : ∀ j ≤ k, ‖iteratedFDeriv ℝ j u x‖ ≤ D) :
    ‖iteratedFDeriv ℝ k (fun y => A y (u y)) x‖ ≤
      (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i A x‖) * D := by
  have h := norm_iteratedFDerivWithin_clm_apply hA hu hU.uniqueDiffOn hx
    (by simp : (k : ℕ∞ω) ≤ ∞)
  simp only [iteratedFDerivWithin_of_isOpen _ hU hx] at h
  refine h.trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (hD (k - i) (Nat.sub_le _ _)) (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _))

/-- Constants for each fixed order give one constant through a prescribed
maximum order. -/
theorem exists_uniform_acoustic_jet_bound {k : ℕ} {P : ℕ → ℝ → Prop}
    (h : ∀ j ≤ k, ∃ C : ℝ, 0 ≤ C ∧ P j C)
    (hmono : ∀ j ≤ k, ∀ C C' : ℝ, C ≤ C' → P j C → P j C') :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j ≤ k, P j C := by
  choose c hc hc' using h
  let a : ℕ → ℝ := fun j => if hj : j ≤ k then c j hj else 0
  have ha (j : ℕ) : 0 ≤ a j := by
    unfold a
    split
    · exact hc _ _
    · exact le_rfl
  refine ⟨∑ j ∈ Finset.range (k + 1), a j, Finset.sum_nonneg (fun j _ => ha j), ?_⟩
  intro j hj
  have hj' : j ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
  have hle := Finset.single_le_sum (f := a) (fun i _ => ha i) hj'
  exact hmono j hj (c j hj) _ (by simpa only [a, dite_eq_left hj] using hle) (hc' j hj)

end JetBounds


section InteriorCoefficients

/-- Physical jet variations indexed by time (`none`) and the spatial frame. -/
@[expose] def acousticInteriorFirstDirection (i : Option (Fin n)) : SeedFirstJet n :=
  (if i = none then 1 else 0, fun j => if i = some j then 1 else 0)

/-- Read the temporal and spatial blocks as the entries of an ordered tensor. -/
@[expose] def acousticInteriorTensorEntry (H : SeedHessianJet n) :
    Option (Fin n) → Option (Fin n) → ℝ
  | none, none => H.2.2
  | none, some j => H.2.1 j
  | some i, none => H.2.1 i
  | some i, some j => H.1 i j

/-- Unshifted variation of the phase operator in the physical jet frame.
The zeroth coefficient of the unshifted operator vanishes since the residual
depends on derivatives of the graph. The mixed tensor entry occurs in both orders. -/
@[expose] noncomputable def acousticInteriorCoefficients (α δ : ℝ) {E : Type*}
    (p : E → SeedFirstJet n) (H : E → SeedHessianJet n) :
    AcousticVariationCoefficients (Option (Fin n)) E where
  principal x i j := (seedSlope (p x) / seedSpacelike (p x)) *
    acousticInteriorTensorEntry (seedTensor α (p x)) i j
  first x i :=
    let v := acousticInteriorFirstDirection i
    let q := p x
    (seedSlope q / seedSpacelike q) * acousticInteriorVariation α δ q v (H x) 0 +
      ((v.1 * seedSpacelike q - seedSlope q * seedSpacelikeVariation q v) /
        seedSpacelike q ^ 2) * acousticInteriorResidual α δ q (H x)
  zeroth _ := 0

private theorem contDiffAt_seedSlope_jet {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {p : P → SeedFirstJet n} {x : P} (hp : ContDiffAt ℝ ∞ p x) :
    ContDiffAt ℝ ∞ (fun y => seedSlope (p y)) x := by
  unfold seedSlope
  fun_prop

private theorem contDiffAt_seedSpacelike_jet {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {p : P → SeedFirstJet n} {x : P} (hp : ContDiffAt ℝ ∞ p x) :
    ContDiffAt ℝ ∞ (fun y => seedSpacelike (p y)) x := by
  unfold seedSpacelike
  fun_prop

private theorem contDiffAt_interior_principal {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {p : P → SeedFirstJet n} {x : P} {α : ℝ} (hp : ContDiffAt ℝ ∞ p x)
    (hW : seedSpacelike (p x) ≠ 0) (hw : seedSlope (p x) ≠ 0)
    (i j : Option (Fin n)) :
    ContDiffAt ℝ ∞ (fun y => (seedSlope (p y) / seedSpacelike (p y)) *
      acousticInteriorTensorEntry (seedTensor α (p y)) i j) x := by
  have hws := contDiffAt_seedSlope_jet hp
  have hWs := contDiffAt_seedSpacelike_jet hp
  have hw₂ := pow_ne_zero 2 hw
  cases i <;> cases j <;> simp only [acousticInteriorTensorEntry, seedTensor] <;>
    fun_prop (disch := assumption)

private theorem contDiffAt_interior_first {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {p : P → SeedFirstJet n} {H : P → SeedHessianJet n} {δ : P → ℝ}
    {x : P} {α : ℝ} (hp : ContDiffAt ℝ ∞ p x) (hH : ContDiffAt ℝ ∞ H x)
    (hδ : ContDiffAt ℝ ∞ δ x) (hW : seedSpacelike (p x) ≠ 0) (hw : seedSlope (p x) ≠ 0)
    (i : Option (Fin n)) :
    ContDiffAt ℝ ∞ (fun y => (acousticInteriorCoefficients α (δ y) p H).first y i) x := by
  let v := acousticInteriorFirstDirection i
  have hws := contDiffAt_seedSlope_jet hp
  have hWs := contDiffAt_seedSpacelike_jet hp
  have hWr : ContDiffAt ℝ ∞ (fun y => seedSpacelikeVariation (p y) v) x := by
    unfold seedSpacelikeVariation
    fun_prop
  have hW₂ := pow_ne_zero 2 hW
  have hw₂ := pow_ne_zero 2 hw
  have hw₄ := pow_ne_zero 2 hw₂
  simp only [acousticInteriorCoefficients, acousticInteriorVariation,
    acousticInteriorResidual, seedResidual, seedContract_apply, seedTensorVariation, seedTensor]
  change ContDiffAt ℝ ∞ (fun y => _) x
  fun_prop (disch := assumption)


/-- Index the zeroth-, first- and second-order coefficient slots of an acoustic variation. -/
abbrev AcousticCoefficientSlot (ι : Type*) := Option (ι ⊕ ι × ι)

/-- Select a coefficient from the explicit shifted operator. -/
@[expose] def AcousticVariationCoefficients.coefficient {ι E : Type*}
    (A : AcousticVariationCoefficients ι E) (x : E) : AcousticCoefficientSlot ι → ℝ
  | none => A.zeroth x
  | some (.inl i) => A.first x i
  | some (.inr (i, j)) => A.principal x i j

/-- The time field has clock rate one and the spatial frame has clock rate zero. -/
@[expose] def acousticClockRate (i : Option (Fin n)) : ℝ := if i = none then 1 else 0

private abbrev InteriorCoefficientData (n : ℕ) :=
  ((SeedFirstJet n × SeedHessianJet n) × ℝ) × (ℝ × ℝ)

private noncomputable def interiorCoefficient (α : ℝ)
    (slot : AcousticCoefficientSlot (Option (Fin n))) (z : InteriorCoefficientData n) : ℝ :=
  z.1.2 * ((acousticInteriorCoefficients α z.2.1
    (fun _ : Unit => z.1.1.1) (fun _ => z.1.1.2)).shift acousticClockRate z.2.2).coefficient () slot

private theorem contDiffAt_interiorCoefficient (α : ℝ)
    (slot : AcousticCoefficientSlot (Option (Fin n))) {z : InteriorCoefficientData n}
    (hW : seedSpacelike z.1.1.1 ≠ 0) (hw : seedSlope z.1.1.1 ≠ 0) :
    ContDiffAt ℝ ∞ (interiorCoefficient α slot) z := by
  let p := fun y : InteriorCoefficientData n => y.1.1.1
  let H := fun y : InteriorCoefficientData n => y.1.1.2
  let δ := fun y : InteriorCoefficientData n => y.2.1
  let A := fun y => acousticInteriorCoefficients α (δ y) p H
  have hp : ContDiffAt ℝ ∞ p z := by dsimp only [p]; fun_prop
  have hH : ContDiffAt ℝ ∞ H z := by dsimp only [H]; fun_prop
  have hδ : ContDiffAt ℝ ∞ δ z := by dsimp only [δ]; fun_prop
  have hP (i j : Option (Fin n)) : ContDiffAt ℝ ∞ (fun y => (A y).principal y i j) z :=
    contDiffAt_interior_principal hp hW hw i j
  have hF (i : Option (Fin n)) : ContDiffAt ℝ ∞ (fun y => (A y).first y i) z :=
    contDiffAt_interior_first hp hH hδ hW hw i
  have hχ : ContDiffAt ℝ ∞ (fun y : InteriorCoefficientData n => y.1.2) z := by fun_prop
  have hγ : ContDiffAt ℝ ∞ (fun y : InteriorCoefficientData n => y.2.2) z := by fun_prop
  have hval : interiorCoefficient α slot = fun y => y.1.2 *
      ((A y).shift acousticClockRate y.2.2).coefficient y slot := by
    funext y
    cases slot with
    | none => rfl
    | some s =>
      rcases s with i | ⟨i, j⟩ <;> rfl
  rw [hval]
  apply hχ.mul
  cases slot with
  | none =>
    simp only [AcousticVariationCoefficients.coefficient, AcousticVariationCoefficients.shift,
      AcousticVariationCoefficients.zerothClock, AcousticVariationCoefficients.quadraticClock]
    change ContDiffAt ℝ ∞ (fun y => (0 : ℝ) - y.2.2 *
      (∑ i, (A y).first y i * acousticClockRate i) +
      y.2.2 ^ 2 * ∑ i, ∑ j, (A y).principal y i j * acousticClockRate i * acousticClockRate j) z
    fun_prop
  | some s =>
    rcases s with i | ⟨i, j⟩
    · simp only [AcousticVariationCoefficients.coefficient, AcousticVariationCoefficients.shift,
        AcousticVariationCoefficients.firstClock]
      fun_prop
    · exact hP i j


/-- Each shifted interior coefficient after multiplication by the common cutoff
has a uniform perturbation bound in derivative order `k`. The inputs are the
actual first and second frame jets and the cutoff, so their order-`k` bounds
require at most order `k + 2` of the graph in a smooth fixed frame. -/
theorem exists_acoustic_interior_coefficient_perturbation
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (k : ℕ) (α : ℝ) (slot : AcousticCoefficientSlot (Option (Fin n)))
    {B η : ℝ} (hB : 0 ≤ B) (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p p₀ : E → SeedFirstJet n} {H H₀ : E → SeedHessianJet n}
      {χ : E → ℝ} {x : E} {D δ γ : ℝ},
      let f := fun y => ((p y, H y), χ y)
      let g := fun y => ((p₀ y, H₀ y), χ y)
      0 ≤ D → |δ| ≤ B → |γ| ≤ B →
      ContDiffAt ℝ (k : ℕ) f x → ContDiffAt ℝ (k : ℕ) g x →
      η ≤ seedSpacelike (p x) → η ≤ seedSpacelike (p₀ x) →
      η ≤ seedSlope (p x) → η ≤ seedSlope (p₀ x) →
      (∀ j ≤ k, ‖iteratedFDeriv ℝ j f x‖ ≤ B) →
      (∀ j ≤ k, ‖iteratedFDeriv ℝ j g x‖ ≤ B) →
      (∀ j ≤ k, ‖iteratedFDeriv ℝ j (f - g) x‖ ≤ D) →
      ‖iteratedFDeriv ℝ k (fun y => χ y *
        (((acousticInteriorCoefficients α δ p H).shift acousticClockRate γ).coefficient y slot -
          (acousticInteriorCoefficients α 0 p₀ H₀).coefficient y slot)) x‖ ≤
        C * (D + |δ| + |γ| + γ ^ 2) := by
  let W := fun q : (SeedFirstJet n × SeedHessianJet n) × ℝ => seedSpacelike q.1.1
  let w := fun q : (SeedFirstJet n × SeedHessianJet n) × ℝ => seedSlope q.1.1
  have hW : Continuous W := continuous_iff_continuousAt.2 fun _ =>
    (contDiffAt_seedSpacelike_jet (by fun_prop)).continuousAt
  have hw : Continuous w := continuous_iff_continuousAt.2 fun _ =>
    (contDiffAt_seedSlope_jet (by fun_prop)).continuousAt
  let K := Metric.closedBall (0 : (SeedFirstJet n × SeedHessianJet n) × ℝ) B ∩
    (W ⁻¹' Ici η ∩ w ⁻¹' Ici η)
  let U := (W ⁻¹' Ioi 0 ∩ w ⁻¹' Ioi 0) ×ˢ (univ : Set (ℝ × ℝ))
  have hK : IsCompact K :=
    (isCompact_closedBall _ _).inter_right ((isClosed_Ici.preimage hW).inter (isClosed_Ici.preimage hw))
  have hU : IsOpen U := ((isOpen_Ioi.preimage hW).inter (isOpen_Ioi.preimage hw)).prod isOpen_univ
  have hKU : K ×ˢ Metric.closedBall (0 : ℝ × ℝ) B ⊆ U :=
    fun _ h => ⟨⟨hη.trans_le h.1.2.1, hη.trans_le h.1.2.2⟩, trivial⟩
  have hA : ContDiffOn ℝ ∞ (interiorCoefficient α slot) U := fun z hz =>
    (contDiffAt_interiorCoefficient α slot (ne_of_gt hz.1.1) (ne_of_gt hz.1.2)).contDiffWithinAt
  obtain ⟨C, hC, h⟩ := exists_norm_iteratedFDeriv_parameter_comp_sub_le (E := E) k
    hU hK hB hKU hA
  refine ⟨C, hC, ?_⟩
  intro p p₀ H H₀ χ x D δ γ f g hD hδ hγ hf hg hWx hW₀ hwx hw₀ hfb hgb hdiff
  have hb {u : E → (SeedFirstJet n × SeedHessianJet n) × ℝ}
      (hu : ∀ j ≤ k, ‖iteratedFDeriv ℝ j u x‖ ≤ B) :
      u x ∈ Metric.closedBall 0 B := by
    simpa only [Metric.mem_closedBall, dist_zero_right, norm_iteratedFDeriv_zero] using hu 0
      (Nat.zero_le k)
  have he := h hD hδ hγ hf hg ⟨hb hfb, hWx, hwx⟩ ⟨hb hgb, hW₀, hw₀⟩ hfb hgb hdiff
  convert he using 3
  funext y
  cases slot with
  | none =>
    simp only [interiorCoefficient, AcousticVariationCoefficients.coefficient,
      AcousticVariationCoefficients.shift,
      acousticInteriorCoefficients, Prod.fst_zero, Prod.snd_zero, mul_zero, zero_mul,
      zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero, add_zero]
    rfl
  | some s =>
    rcases s with i | ⟨i, j⟩
    · simp only [interiorCoefficient, AcousticVariationCoefficients.coefficient,
        AcousticVariationCoefficients.shift, AcousticVariationCoefficients.firstClock,
        acousticInteriorCoefficients, Prod.fst_zero, Prod.snd_zero, zero_mul, sub_zero]
      ring
    · simp only [interiorCoefficient, AcousticVariationCoefficients.coefficient,
        AcousticVariationCoefficients.shift, acousticInteriorCoefficients, mul_sub]
      rfl

end InteriorCoefficients


section Outer

/-- The outer first jet consists of the doubled radial slope, the phase slope,
and the two components of the angular gradient. -/
abbrev AcousticOuterFirstJet := ℝ × ℝ × ℝ × ℝ

/-- The ten second derivatives of the outer jet in the order used by
`acousticOuterJet`. The first two entries are doubled radial derivatives. -/
abbrev AcousticOuterSecondJet := Fin 10 → ℝ

/-- Assemble the first and second derivative entries of the scaled equation. -/
@[expose] def acousticOuterJet (p : AcousticOuterFirstJet) (H : AcousticOuterSecondJet) :
    ScaledAcousticJet :=
  ⟨p.1, H 0, H 1, p.2.1, H 2, p.2.2.1, p.2.2.2, H 3, H 4, H 5, H 6, H 7, H 8, H 9⟩

/-- Separate the first entries of a scaled acoustic jet. -/
@[expose] def acousticOuterFirst (j : ScaledAcousticJet) : AcousticOuterFirstJet :=
  (j.R, j.Ga, j.G₁, j.G₂)

/-- Separate the second entries of a scaled acoustic jet. -/
@[expose] def acousticOuterSecond (j : ScaledAcousticJet) : AcousticOuterSecondJet :=
  ![j.Rκ, j.Ra, j.Gaa, j.Gκ₁, j.Gκ₂, j.Ga₁, j.Ga₂, j.G₁₁, j.G₁₂, j.G₂₂]

/-- Splitting and reassembling the scaled jet preserves all its entries. -/
theorem acousticOuterJet_split (j : ScaledAcousticJet) :
    acousticOuterJet (acousticOuterFirst j) (acousticOuterSecond j) = j := by
  cases j
  rfl

/-- The normalized outer residual in separated jet coordinates. -/
@[expose] noncomputable def acousticOuterResidual (α L κ δ : ℝ)
    (p : AcousticOuterFirstJet) (H : AcousticOuterSecondJet) : ℝ :=
  (acousticOuterJet p H).scaledRhs α L κ δ

/-- The Lorentz numerator depends on the first jet alone. -/
@[expose] noncomputable def acousticOuterNumerator (α L κ : ℝ)
    (p : AcousticOuterFirstJet) : ℝ :=
  (acousticOuterJet p 0).numerator α L κ

/-- The inverse phase slope depends on the first jet alone. -/
@[expose] noncomputable def acousticOuterSlope (α : ℝ) (p : AcousticOuterFirstJet) : ℝ :=
  (acousticOuterJet p 0).slope α

/-- The endpoint principal tensor acts on a second jet by contraction. -/
@[expose] noncomputable def acousticOuterPrincipal (α L κ : ℝ)
    (p : AcousticOuterFirstJet) (K : AcousticOuterSecondJet) : ℝ :=
  acousticOuterResidual α L κ 0 p K - acousticOuterResidual α L κ 0 p 0

/-- The outer residual is affine in its second jet, with principal tensor
independent of the damping parameter. -/
theorem acousticOuterResidual_add_smul (α L κ δ c : ℝ)
    (p : AcousticOuterFirstJet) (H K : AcousticOuterSecondJet) :
    acousticOuterResidual α L κ δ p (H + c • K) =
      acousticOuterResidual α L κ δ p H + c * acousticOuterPrincipal α L κ p K := by
  simp only [acousticOuterResidual, acousticOuterPrincipal, ScaledAcousticJet.scaledRhs,
    ScaledAcousticJet.numeratorκ, ScaledAcousticJet.gradGNumerator, ScaledAcousticJet.numeratorA,
    ScaledAcousticJet.gradGκ, ScaledAcousticJet.gradGa, ScaledAcousticJet.hessGG,
    ScaledAcousticJet.lapG, ScaledAcousticJet.numerator, ScaledAcousticJet.slope,
    ScaledAcousticJet.gradSq, acousticOuterJet, Pi.add_apply, Pi.smul_apply, Pi.zero_apply,
    smul_eq_mul, mul_zero, zero_mul, add_zero, zero_add]
  ring

private theorem contDiffAt_acousticOuterResidual {α L κ δ : ℝ}
    {z : AcousticOuterFirstJet × AcousticOuterSecondJet}
    (_hd : ScaledAcousticJet.chartDenom α L κ ≠ 0)
    (hN : acousticOuterNumerator α L κ z.1 ≠ 0) (hw : acousticOuterSlope α z.1 ≠ 0) :
    ContDiffAt ℝ ∞ (fun q : AcousticOuterFirstJet × AcousticOuterSecondJet =>
      acousticOuterResidual α L κ δ q.1 q.2) z := by
  have hN₂ : 2 * acousticOuterNumerator α L κ z.1 ≠ 0 := mul_ne_zero two_ne_zero hN
  have hw₂ := pow_ne_zero 2 hw
  simp only [acousticOuterResidual, ScaledAcousticJet.scaledRhs,
    ScaledAcousticJet.numeratorκ, ScaledAcousticJet.gradGNumerator, ScaledAcousticJet.numeratorA,
    ScaledAcousticJet.gradGκ, ScaledAcousticJet.gradGa, ScaledAcousticJet.hessGG,
    ScaledAcousticJet.lapG, ScaledAcousticJet.numerator, ScaledAcousticJet.slope,
    ScaledAcousticJet.gradSq, acousticOuterJet]
  fun_prop (disch := first | assumption | exact hN | exact hN₂ | exact hw | exact hw₂)

private theorem acousticOuter_fderiv_apply {α L κ δ : ℝ}
    {p : AcousticOuterFirstJet} {H : AcousticOuterSecondJet}
    (hd : ScaledAcousticJet.chartDenom α L κ ≠ 0)
    (hN : acousticOuterNumerator α L κ p ≠ 0) (hw : acousticOuterSlope α p ≠ 0)
    (v : AcousticOuterFirstJet) (K : AcousticOuterSecondJet) :
    fderiv ℝ (fun q : AcousticOuterFirstJet × AcousticOuterSecondJet =>
        acousticOuterResidual α L κ δ q.1 q.2) (p, H) (v, K) =
      acousticOuterPrincipal α L κ p K +
        fderiv ℝ (fun q => acousticOuterResidual α L κ δ q H) p v := by
  let A := fun q : AcousticOuterFirstJet × AcousticOuterSecondJet =>
    acousticOuterResidual α L κ δ q.1 q.2
  have hA : DifferentiableAt ℝ A (p, H) :=
    (contDiffAt_acousticOuterResidual (δ := δ) (z := (p, H)) hd hN hw).differentiableAt (by simp)
  have h₁ : fderiv ℝ (fun q => acousticOuterResidual α L κ δ q H) p v =
      fderiv ℝ A (p, H) (v, 0) :=
    DFunLike.congr_fun (hA.hasFDerivAt.comp p
      ((hasFDerivAt_id p).prodMk (hasFDerivAt_const H p))).fderiv v
  have hcurve : HasDerivAt (fun s : ℝ => (p, H + s • K)) (0, K) 0 :=
    (hasDerivAt_const (0 : ℝ) p).prodMk
      (by simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const K).const_add H)
  have hbase : HasFDerivAt A (fderiv ℝ A (p, H)) (p, H + (0 : ℝ) • K) := by
    simpa only [zero_smul, add_zero] using hA.hasFDerivAt
  have h₂ := hbase.comp_hasDerivAt 0 hcurve
  have h₂' : HasDerivAt (fun s : ℝ => acousticOuterResidual α L κ δ p (H + s • K))
      (fderiv ℝ A (p, H) (0, K)) 0 := by
    simpa only [Function.comp_def, zero_smul, add_zero] using h₂
  have h₃ : HasDerivAt (fun s : ℝ => acousticOuterResidual α L κ δ p (H + s • K))
      (acousticOuterPrincipal α L κ p K) 0 := by
    simp_rw [acousticOuterResidual_add_smul]
    simpa only [one_mul] using ((hasDerivAt_id' (0 : ℝ)).mul_const
      (acousticOuterPrincipal α L κ p K)).const_add (acousticOuterResidual α L κ δ p H)
  change fderiv ℝ A (p, H) (v, K) = _
  rw [show (v, K) = (0, K) + (v, 0) by simp, map_add, h₂'.unique h₃, h₁]

/-- Differentiate the actual scaled outer residual at the corrected graph.
The scalar first-jet derivative holds the corrected Hessian fixed. -/
theorem hasDerivAt_scaledAcousticGraphRhs {α L κ δ a t : ℝ} {ang : UnitSphere}
    {e : OrthonormalBasis (Fin 3) ℝ Space} {G : ℝ → ℝ × ℝ × Space → ℝ}
    (he : e 0 = (ang : Space))
    (hG : ∀ᶠ s in 𝓝 t, ContDiffAt ℝ 2 (G s) (a, κ, (ang : Space)))
    (hd : ScaledAcousticJet.chartDenom α L κ ≠ 0)
    (hslope : ∀ᶠ s in 𝓝 t, phaseGraphSlope α (G s) (a, κ, (ang : Space)) ≠ 0)
    {v : AcousticOuterFirstJet} {K : AcousticOuterSecondJet} :
    let j := fun s => scaledAcousticGraphJet (nullSphereRadius (α * L)) (G s) a κ ang e
    let p := acousticOuterFirst ∘ j
    let H := acousticOuterSecond ∘ j
    HasDerivAt p v t → HasDerivAt H K t →
    acousticOuterNumerator α L κ (p t) ≠ 0 → acousticOuterSlope α (p t) ≠ 0 →
    HasDerivAt (fun s => scaledAcousticGraphRhs α L δ (G s) a κ ang)
      (acousticOuterPrincipal α L κ (p t) K +
        fderiv ℝ (fun q => acousticOuterResidual α L κ δ q (H t)) (p t) v) t := by
  intro j p H hp hH hN hw
  have hA : DifferentiableAt ℝ (fun q : AcousticOuterFirstJet × AcousticOuterSecondJet =>
      acousticOuterResidual α L κ δ q.1 q.2) (p t, H t) :=
    (contDiffAt_acousticOuterResidual (δ := δ) hd hN hw).differentiableAt (by simp)
  have hcurve : HasDerivAt (fun s => (p s, H s)) (v, K) t := hp.prodMk hH
  have h := hA.hasFDerivAt.comp_hasDerivAt t hcurve
  rw [acousticOuter_fderiv_apply hd hN hw] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [hG, hslope] with s hGs hws
  change scaledAcousticGraphRhs α L δ (G s) a κ ang =
    acousticOuterResidual α L κ δ (acousticOuterFirst (j s)) (acousticOuterSecond (j s))
  rw [acousticOuterResidual, acousticOuterJet_split]
  exact (scaledAcousticGraphJet_scaledRhs_eq he hGs hd hws).symm


/-- The factor converting the scaled chart residual to the physical phase operator. -/
@[expose] noncomputable def acousticOuterPrefactor (α L κ : ℝ)
    (p : AcousticOuterFirstJet) : ℝ :=
  2 * acousticOuterSlope α p / acousticOuterNumerator α L κ p

private theorem contDiff_acousticOuterSlope (α : ℝ) :
    ContDiff ℝ ∞ (acousticOuterSlope α) := by
  unfold acousticOuterSlope ScaledAcousticJet.slope acousticOuterJet
  dsimp only
  fun_prop

private theorem contDiffAt_acousticOuterNumerator {α L : ℝ}
    {z : ℝ × AcousticOuterFirstJet}
    (hd : ScaledAcousticJet.chartDenom α L z.1 ≠ 0) :
    ContDiffAt ℝ ∞ (fun q : ℝ × AcousticOuterFirstJet => acousticOuterNumerator α L q.1 q.2) z := by
  simp only [acousticOuterNumerator, ScaledAcousticJet.numerator, ScaledAcousticJet.gradSq,
    ScaledAcousticJet.angularCoeff, ScaledAcousticJet.chartDenom, acousticOuterJet]
  fun_prop (disch := exact hd)

/-- The prefactor derivative in the outer chart retains the residual of the
current graph. At a solution that term vanishes by the equation itself. -/
theorem hasDerivAt_acousticOuterPhaseOperator {α L κ δ a t : ℝ} {ang : UnitSphere}
    {e : OrthonormalBasis (Fin 3) ℝ Space} {G : ℝ → ℝ × ℝ × Space → ℝ}
    (he : e 0 = (ang : Space))
    (hG : ∀ᶠ s in 𝓝 t, ContDiffAt ℝ 2 (G s) (a, κ, (ang : Space)))
    (hd : ScaledAcousticJet.chartDenom α L κ ≠ 0)
    (hslope : ∀ᶠ s in 𝓝 t, phaseGraphSlope α (G s) (a, κ, (ang : Space)) ≠ 0)
    {v : AcousticOuterFirstJet} {K : AcousticOuterSecondJet} :
    let j := fun s => scaledAcousticGraphJet (nullSphereRadius (α * L)) (G s) a κ ang e
    let p := acousticOuterFirst ∘ j
    let H := acousticOuterSecond ∘ j
    HasDerivAt p v t → HasDerivAt H K t →
    acousticOuterNumerator α L κ (p t) ≠ 0 → acousticOuterSlope α (p t) ≠ 0 →
    HasDerivAt (fun s => acousticOuterPrefactor α L κ (p s) *
      scaledAcousticGraphRhs α L δ (G s) a κ ang)
      (acousticOuterPrefactor α L κ (p t) *
        (acousticOuterPrincipal α L κ (p t) K +
          fderiv ℝ (fun q => acousticOuterResidual α L κ δ q (H t)) (p t) v) +
        fderiv ℝ (acousticOuterPrefactor α L κ) (p t) v *
          scaledAcousticGraphRhs α L δ (G t) a κ ang) t := by
  intro j p H hp hH hN hw
  have hNs : ContDiffAt ℝ ∞ (acousticOuterNumerator α L κ) (p t) :=
    (contDiffAt_acousticOuterNumerator (z := (κ, p t)) hd).comp (p t)
      (contDiffAt_const.prodMk contDiffAt_id)
  have hf : DifferentiableAt ℝ (acousticOuterPrefactor α L κ) (p t) :=
    ((contDiffAt_const.mul (contDiff_acousticOuterSlope α).contDiffAt).div hNs hN).differentiableAt
      (by simp)
  have h := (hf.hasFDerivAt.comp_hasDerivAt t hp).mul
    (hasDerivAt_scaledAcousticGraphRhs (δ := δ) he hG hd hslope hp hH hN hw)
  have h' : HasDerivAt (fun s => acousticOuterPrefactor α L κ (p s) *
      scaledAcousticGraphRhs α L δ (G s) a κ ang)
      (fderiv ℝ (acousticOuterPrefactor α L κ) (p t) v *
          scaledAcousticGraphRhs α L δ (G t) a κ ang +
        acousticOuterPrefactor α L κ (p t) *
          (acousticOuterPrincipal α L κ (p t) K +
            fderiv ℝ (fun q => acousticOuterResidual α L κ δ q (H t)) (p t) v)) t := h
  simpa only [add_comm] using h'

/-- Shifting the temporal member of the first jet subtracts `γ f`. The
radial slope and both angular components retain their original values. -/
@[expose] def acousticOuterShiftFirst (γ f : ℝ) (v : AcousticOuterFirstJet) :
    AcousticOuterFirstJet :=
  (v.1, v.2.1 - γ * f, v.2.2)

/-- Replace each occurrence of the time differentiation of the variation by
the shifted one. Entries 1, 2, 5 and 6 are the radial-time, time-time, and
two angular-time entries. Entry 1 has the factor two already in the radial slope. -/
@[expose] def acousticOuterShiftSecond (γ f : ℝ) (v : AcousticOuterFirstJet)
    (K : AcousticOuterSecondJet) : AcousticOuterSecondJet :=
  fun i => if i = 1 then K i - γ * v.1
    else if i = 2 then K i - 2 * γ * v.2.1 + γ ^ 2 * f
    else if i = 5 then K i - γ * v.2.2.1
    else if i = 6 then K i - γ * v.2.2.2
    else K i

private abbrev OuterResidualData := ℝ × ℝ × AcousticOuterFirstJet × AcousticOuterSecondJet

private noncomputable def outerPhaseResidual (α L : ℝ) (z : OuterResidualData) : ℝ :=
  acousticOuterPrefactor α L z.1 z.2.2.1 *
    acousticOuterResidual α L z.1 z.2.1 z.2.2.1 z.2.2.2

private theorem contDiffAt_outerPhaseResidual {α L : ℝ} {z : OuterResidualData}
    (hd : ScaledAcousticJet.chartDenom α L z.1 ≠ 0)
    (hN : acousticOuterNumerator α L z.1 z.2.2.1 ≠ 0)
    (hw : acousticOuterSlope α z.2.2.1 ≠ 0) :
    ContDiffAt ℝ ∞ (outerPhaseResidual α L) z := by
  have hNs : ContDiffAt ℝ ∞
      (fun q : OuterResidualData => acousticOuterNumerator α L q.1 q.2.2.1) z := by
    have hinner : ContDiffAt ℝ ∞ (fun q : OuterResidualData => (q.1, q.2.2.1)) z := by fun_prop
    exact (contDiffAt_acousticOuterNumerator (z := (z.1, z.2.2.1)) hd).comp z hinner
  have hws : ContDiffAt ℝ ∞ (fun q : OuterResidualData => acousticOuterSlope α q.2.2.1) z :=
    (contDiff_acousticOuterSlope α).contDiffAt.comp z (by fun_prop)
  have hN₂ : 2 * acousticOuterNumerator α L z.1 z.2.2.1 ≠ 0 := mul_ne_zero two_ne_zero hN
  have hw₂ := pow_ne_zero 2 hw
  unfold outerPhaseResidual
  simp only [acousticOuterPrefactor, acousticOuterResidual,
    ScaledAcousticJet.scaledRhs, ScaledAcousticJet.numeratorκ, ScaledAcousticJet.gradGNumerator,
    ScaledAcousticJet.numeratorA, ScaledAcousticJet.gradGκ, ScaledAcousticJet.gradGa,
    ScaledAcousticJet.hessGG, ScaledAcousticJet.lapG, ScaledAcousticJet.numerator,
    ScaledAcousticJet.slope, ScaledAcousticJet.gradSq, ScaledAcousticJet.angularCoeff,
    ScaledAcousticJet.angularCoeffκ, ScaledAcousticJet.chartDenom, acousticOuterJet]
  fun_prop (disch := first | exact hd | exact hN | exact hN₂ | exact hw | exact hw₂)

/-- The shifted outer phase coefficient obtained by reading the endpoint
 differential on a fixed value, first-jet, and second-jet direction. Reading
 it on the individual coordinate directions gives the scalar coefficients. -/
@[expose] noncomputable def acousticOuterShiftedCoefficient (α L κ δ γ f : ℝ)
    (p v : AcousticOuterFirstJet) (H K : AcousticOuterSecondJet) : ℝ :=
  fderiv ℝ (fun z : ℝ × ℝ × AcousticOuterFirstJet × AcousticOuterSecondJet =>
    acousticOuterPrefactor α L z.1 z.2.2.1 *
      acousticOuterResidual α L z.1 z.2.1 z.2.2.1 z.2.2.2) (κ, δ, p, H)
    (0, 0, acousticOuterShiftFirst γ f v, acousticOuterShiftSecond γ f v K)



/-- The shifted outer coefficient retains the derivative of the prefactor
against the residual as well as the endpoint principal and first-order directions. -/
theorem acousticOuterShiftedCoefficient_eq {α L κ δ γ f : ℝ}
    {p v : AcousticOuterFirstJet} {H K : AcousticOuterSecondJet}
    (hd : ScaledAcousticJet.chartDenom α L κ ≠ 0)
    (hN : acousticOuterNumerator α L κ p ≠ 0) (hw : acousticOuterSlope α p ≠ 0) :
    let v' := acousticOuterShiftFirst γ f v
    let K' := acousticOuterShiftSecond γ f v K
    acousticOuterShiftedCoefficient α L κ δ γ f p v H K =
      acousticOuterPrefactor α L κ p *
        (acousticOuterPrincipal α L κ p K' +
          fderiv ℝ (fun q => acousticOuterResidual α L κ δ q H) p v') +
        fderiv ℝ (acousticOuterPrefactor α L κ) p v' * acousticOuterResidual α L κ δ p H := by
  intro v' K'
  let A := fun q : AcousticOuterFirstJet × AcousticOuterSecondJet =>
    acousticOuterResidual α L κ δ q.1 q.2
  let P := acousticOuterPrefactor α L κ
  have hRaw : DifferentiableAt ℝ (outerPhaseResidual α L) (κ, δ, p, H) :=
    (contDiffAt_outerPhaseResidual (z := (κ, δ, p, H)) hd hN hw).differentiableAt (by simp)
  have hI := (hasFDerivAt_const (𝕜 := ℝ) κ (p, H)).prodMk
    ((hasFDerivAt_const (𝕜 := ℝ) δ (p, H)).prodMk (hasFDerivAt_id (p, H)))
  have hraw := DFunLike.congr_fun (hRaw.hasFDerivAt.comp (p, H) hI).fderiv (v', K')
  change fderiv ℝ (fun q => P q.1 * A q) (p, H) (v', K') =
    acousticOuterShiftedCoefficient α L κ δ γ f p v H K at hraw
  rw [← hraw]
  have hN' : ContDiffAt ℝ ∞ (acousticOuterNumerator α L κ) p :=
    (contDiffAt_acousticOuterNumerator (z := (κ, p)) hd).comp p
      (contDiffAt_const.prodMk contDiffAt_id)
  have hP : DifferentiableAt ℝ P p :=
    ((contDiffAt_const.mul (contDiff_acousticOuterSlope α).contDiffAt).div hN' hN).differentiableAt
      (by simp)
  have hA : DifferentiableAt ℝ A (p, H) :=
    (contDiffAt_acousticOuterResidual (δ := δ) (z := (p, H)) hd hN hw).differentiableAt (by simp)
  have hprod := ((hP.hasFDerivAt.comp (p, H) hasFDerivAt_fst).mul hA.hasFDerivAt).fderiv
  change fderiv ℝ (P ∘ Prod.fst * A) (p, H) (v', K') = _
  rw [hprod]
  change P p * fderiv ℝ A (p, H) (v', K') + A (p, H) * fderiv ℝ P p v' = _
  rw [show fderiv ℝ A (p, H) (v', K') = _ from acousticOuter_fderiv_apply hd hN hw v' K']
  dsimp only [P, A]
  ring

private abbrev OuterCoefficientData :=
  ((ℝ × AcousticOuterFirstJet × AcousticOuterSecondJet) × ℝ) × (ℝ × ℝ)

private noncomputable def outerCoefficient (α L f : ℝ)
    (v : AcousticOuterFirstJet) (K : AcousticOuterSecondJet) (z : OuterCoefficientData) : ℝ :=
  z.1.2 * acousticOuterShiftedCoefficient α L z.1.1.1 z.2.1 z.2.2 f
    z.1.1.2.1 v z.1.1.2.2 K

private theorem contDiffAt_outerCoefficient {α L f : ℝ}
    {v : AcousticOuterFirstJet} {K : AcousticOuterSecondJet} {z : OuterCoefficientData}
    (hd : 0 < ScaledAcousticJet.chartDenom α L z.1.1.1)
    (hN : 0 < acousticOuterNumerator α L z.1.1.1 z.1.1.2.1)
    (hw : 0 < acousticOuterSlope α z.1.1.2.1) :
    ContDiffAt ℝ ∞ (outerCoefficient α L f v K) z := by
  let r := fun q : OuterResidualData => ScaledAcousticJet.chartDenom α L q.1
  let N := fun q : OuterResidualData => acousticOuterNumerator α L q.1 q.2.2.1
  let w := fun q : OuterResidualData => acousticOuterSlope α q.2.2.1
  let U := r ⁻¹' Ioi 0 ∩ (N ⁻¹' Ioi 0 ∩ w ⁻¹' Ioi 0)
  have hr : Continuous r := by unfold r ScaledAcousticJet.chartDenom; fun_prop
  have hwc : Continuous w := (contDiff_acousticOuterSlope α).continuous.comp (by fun_prop)
  have hNcont : ContinuousOn N (r ⁻¹' Ioi 0) := by
    intro q hq
    have hh : ScaledAcousticJet.chartDenom α L q.1 ≠ 0 := ne_of_gt hq
    exact ((contDiffAt_acousticOuterNumerator (z := (q.1, q.2.2.1)) hh).comp q
      (show ContDiffAt ℝ ∞ (fun u : OuterResidualData => (u.1, u.2.2.1)) q by fun_prop)).continuousAt.continuousWithinAt
  have hU : IsOpen U := by
    have hd' : IsOpen (r ⁻¹' Ioi 0) := isOpen_Ioi.preimage hr
    change IsOpen (r ⁻¹' Ioi 0 ∩ (N ⁻¹' Ioi 0 ∩ w ⁻¹' Ioi 0))
    rw [← inter_assoc]
    exact (hNcont.isOpen_inter_preimage hd' isOpen_Ioi).inter (isOpen_Ioi.preimage hwc)
  have hR : ContDiffOn ℝ ∞ (outerPhaseResidual α L) U := fun _ h =>
    (contDiffAt_outerPhaseResidual (ne_of_gt h.1) (ne_of_gt h.2.1) (ne_of_gt h.2.2)).contDiffWithinAt
  let q := fun y : OuterCoefficientData => (y.1.1.1, y.2.1, y.1.1.2)
  have hq : q z ∈ U := ⟨hd, hN, hw⟩
  have hfd : ContDiffAt ℝ ∞ (fun y => fderiv ℝ (outerPhaseResidual α L) (q y)) z :=
    ((hR.fderiv_of_isOpen hU (by simp)).contDiffAt (hU.mem_nhds hq)).comp z (by dsimp [q]; fun_prop)
  have hv : ContDiffAt ℝ ∞ (fun y : OuterCoefficientData =>
      (0, 0, acousticOuterShiftFirst y.2.2 f v, acousticOuterShiftSecond y.2.2 f v K) :
      OuterCoefficientData → OuterResidualData) z := by
    apply ContDiffAt.prodMk contDiffAt_const
    apply ContDiffAt.prodMk contDiffAt_const
    apply ContDiffAt.prodMk
    · unfold acousticOuterShiftFirst
      fun_prop
    · apply contDiffAt_pi.2
      intro i
      unfold acousticOuterShiftSecond
      split <;> try fun_prop
      split <;> try fun_prop
      split <;> try fun_prop
      split <;> fun_prop
  exact (show ContDiffAt ℝ ∞ (fun y : OuterCoefficientData => y.1.2) z by fun_prop).mul
    (hfd.clm_apply hv)

/-- Uniform perturbation of a cutoff outer coefficient at any fixed
derivative order. The radial label is a common coordinate of both inputs.
The lower bounds are on the chart, the metric numerator, and the phase slope. -/
theorem exists_acoustic_outer_coefficient_perturbation
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (k : ℕ) (α L f : ℝ) (v : AcousticOuterFirstJet) (J : AcousticOuterSecondJet)
    {B η : ℝ} (hB : 0 ≤ B) (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p p₀ : E → AcousticOuterFirstJet}
      {H H₀ : E → AcousticOuterSecondJet} {κ χ : E → ℝ} {x : E} {D δ γ : ℝ},
      let u := fun y => ((κ y, p y, H y), χ y)
      let u₀ := fun y => ((κ y, p₀ y, H₀ y), χ y)
      0 ≤ D → |δ| ≤ B → |γ| ≤ B →
      ContDiffAt ℝ (k : ℕ) u x → ContDiffAt ℝ (k : ℕ) u₀ x →
      η ≤ ScaledAcousticJet.chartDenom α L (κ x) →
      η ≤ acousticOuterNumerator α L (κ x) (p x) →
      η ≤ acousticOuterNumerator α L (κ x) (p₀ x) →
      η ≤ acousticOuterSlope α (p x) → η ≤ acousticOuterSlope α (p₀ x) →
      (∀ j ≤ k, ‖iteratedFDeriv ℝ j u x‖ ≤ B) →
      (∀ j ≤ k, ‖iteratedFDeriv ℝ j u₀ x‖ ≤ B) →
      (∀ j ≤ k, ‖iteratedFDeriv ℝ j (u - u₀) x‖ ≤ D) →
      ‖iteratedFDeriv ℝ k (fun y => χ y *
        (acousticOuterShiftedCoefficient α L (κ y) δ γ f (p y) v (H y) J -
          acousticOuterShiftedCoefficient α L (κ y) 0 0 f (p₀ y) v (H₀ y) J)) x‖ ≤
        C * (D + |δ| + |γ| + γ ^ 2) := by
  let Q := (ℝ × AcousticOuterFirstJet × AcousticOuterSecondJet) × ℝ
  let d := fun y : Q => ScaledAcousticJet.chartDenom α L y.1.1
  let N := fun y : Q => acousticOuterNumerator α L y.1.1 y.1.2.1
  let w := fun y : Q => acousticOuterSlope α y.1.2.1
  let S := Metric.closedBall (0 : Q) B ∩ d ⁻¹' Ici η
  let V := d ⁻¹' Ioi (0 : ℝ)
  let T := S ∩ (N ⁻¹' Ici η ∩ w ⁻¹' Ici η)
  let U := (V ∩ (N ⁻¹' Ioi 0 ∩ w ⁻¹' Ioi 0)) ×ˢ (univ : Set (ℝ × ℝ))
  have hc : Continuous d := by unfold d ScaledAcousticJet.chartDenom; fun_prop
  have hw : Continuous w := (contDiff_acousticOuterSlope α).continuous.comp (by fun_prop)
  have hV : IsOpen V := isOpen_Ioi.preimage hc
  have hSV : S ⊆ V := fun _ h => hη.trans_le h.2
  have hN : ContinuousOn N V := by
    intro y hy
    have hn : ContDiffAt ℝ ∞ (fun u : ℝ × AcousticOuterFirstJet =>
        acousticOuterNumerator α L u.1 u.2) (y.1.1, y.1.2.1) :=
      contDiffAt_acousticOuterNumerator (ne_of_gt hy)
    exact (hn.comp y
      (show ContDiffAt ℝ ∞ (fun u : Q => (u.1.1, u.1.2.1)) y by fun_prop)).continuousAt.continuousWithinAt
  have hS : IsCompact S := (isCompact_closedBall _ _).inter_right (isClosed_Ici.preimage hc)
  have hT : IsCompact T := by
    change IsCompact (S ∩ (N ⁻¹' Ici η ∩ w ⁻¹' Ici η))
    rw [← inter_assoc]
    have hSc : IsClosed S := Metric.isClosed_closedBall.inter (isClosed_Ici.preimage hc)
    exact (hS.of_isClosed_subset
      ((hN.mono hSV).preimage_isClosed_of_isClosed hSc isClosed_Ici) inter_subset_left).inter_right
      (isClosed_Ici.preimage hw)
  have hU : IsOpen U := by
    change IsOpen ((V ∩ (N ⁻¹' Ioi 0 ∩ w ⁻¹' Ioi 0)) ×ˢ univ)
    rw [← inter_assoc]
    exact ((hN.isOpen_inter_preimage hV isOpen_Ioi).inter (isOpen_Ioi.preimage hw)).prod isOpen_univ
  have hTU : T ×ˢ Metric.closedBall (0 : ℝ × ℝ) B ⊆ U :=
    fun _ h => ⟨⟨hSV h.1.1, hη.trans_le h.1.2.1, hη.trans_le h.1.2.2⟩, trivial⟩
  have hA : ContDiffOn ℝ ∞ (outerCoefficient α L f v J) U := fun _ h =>
    (contDiffAt_outerCoefficient h.1.1 h.1.2.1 h.1.2.2).contDiffWithinAt
  obtain ⟨C, hC, h⟩ := exists_norm_iteratedFDeriv_parameter_comp_sub_le (E := E) k
    hU hT hB hTU hA
  refine ⟨C, hC, ?_⟩
  intro p p₀ H H₀ κ χ x D δ γ u u₀ hD hδ hγ hu hu₀ hd hN₁ hN₀ hw₁ hw₀ hub hub₀ hdiff
  have hb {g : E → Q} (hg : ∀ j ≤ k, ‖iteratedFDeriv ℝ j g x‖ ≤ B) :
      g x ∈ Metric.closedBall 0 B := by
    simpa only [Metric.mem_closedBall, dist_zero_right, norm_iteratedFDeriv_zero] using hg 0
      (Nat.zero_le k)
  have he := h hD hδ hγ hu hu₀ ⟨⟨hb hub, hd⟩, hN₁, hw₁⟩
    ⟨⟨hb hub₀, hd⟩, hN₀, hw₀⟩ hub hub₀ hdiff
  simpa only [outerCoefficient, u, u₀, Prod.fst_zero, Prod.snd_zero, mul_sub] using he

end Outer

end NLW
