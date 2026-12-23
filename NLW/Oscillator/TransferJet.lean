module

public import NLW.Oscillator.HillTransfer
public import NLW.Oscillator.RealGeneratorBounds

import NLW.Oscillator.LinearJet
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FinCases

/-!
# Frequency jets of the regular Hill transfer

For fixed incoming regular coordinates, the frequency derivatives of the actual Hill
evolution satisfy the binomially differentiated regular coefficient equation.
-/

public section

open Set
open scoped Matrix ContDiff

namespace NLW

/-- The outgoing regular free coordinates from incoming coefficients `z` at time `a`. -/
@[expose] noncomputable def hillTransferCoords (u : ℝ) {W : ℝ → ℝ}
    (hW : Continuous W) (a : ℝ) (z : ℝ × ℝ) (t : ℝ) : ℝ × ℝ :=
  realTransferCoords u t (hillSolution u hW a (realTransferPhase u a z) t)

/-- The regular coefficient trajectory is the Hill transfer matrix applied to its input. -/
theorem hill_transfer_mulVec_eq_coords (u : ℝ) {W : ℝ → ℝ} (hW : Continuous W)
    (a : ℝ) (z : ℝ × ℝ) (t : ℝ) :
    hillTransfer u hW a t *ᵥ ![z.1, z.2] =
      ![(hillTransferCoords u hW a z t).1, (hillTransferCoords u hW a z t).2] :=
  hill_transfer_mulVec_hillSolution hW z

/-- The incoming regular coordinates are recovered at the initial time. -/
@[simp] theorem hill_transfer_coords_initial (u : ℝ) {W : ℝ → ℝ} (hW : Continuous W)
    (a : ℝ) (z : ℝ × ℝ) :
    hillTransferCoords u hW a z a = z := by
  rw [hillTransferCoords, hill_solution_initial, real_transfer_coords_phase]

/-- The actual regular coefficients satisfy the regular generator equation at every time. -/
theorem hasDerivAt_hillTransferCoords (u : ℝ) {W : ℝ → ℝ} (hW : Continuous W)
    (a : ℝ) (z : ℝ × ℝ) (t : ℝ) :
    HasDerivAt (hillTransferCoords u hW a z)
      (realTransferGenerator u t (W t) (hillTransferCoords u hW a z t)) t :=
  hasDerivAt_realTransferCoords
    (hasDerivAt_hillPosition hW (realTransferPhase u a z) t)
    (hasDerivAt_hillVelocity hW (realTransferPhase u a z) t)

/-- The ordinary frequency derivative of order `k` of the regular generator. -/
@[expose] noncomputable def realTransferGeneratorJet (k : ℕ) (u t w : ℝ) :
    (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  iteratedDeriv k (fun v => realTransferGenerator v t w) u

/-- The order-zero generator jet is the regular generator. -/
@[simp] theorem real_transfer_generator_jet_zero (u t w : ℝ) :
    realTransferGeneratorJet 0 u t w = realTransferGenerator u t w := by
  simp only [realTransferGeneratorJet, iteratedDeriv_zero]

/-- Consecutive generator jets are related by ordinary frequency differentiation. -/
theorem hasDerivAt_realTransferGeneratorJet (k : ℕ) (u t w : ℝ) :
    HasDerivAt (fun v => realTransferGeneratorJet k v t w)
      (realTransferGeneratorJet (k + 1) u t w) u := by
  simp only [realTransferGeneratorJet, iteratedDeriv_succ]
  exact ((contDiff_realTransferGenerator_freq t w).differentiable_iteratedDeriv k
    (by exact_mod_cast ENat.natCast_lt_top k) u).hasDerivAt

private theorem realTransferGeneratorJet_eq_iteratedFDeriv (k : ℕ) (u t w : ℝ) :
    realTransferGeneratorJet k u t w =
      iteratedFDeriv ℝ k (fun p : (ℝ × ℝ) × ℝ => realTransferGenerator p.1.1 p.1.2 p.2)
        ((u, t), w) (fun _ => ((1, 0), 0)) := by
  let e : ℝ →L[ℝ] (ℝ × ℝ) × ℝ :=
    (ContinuousLinearMap.inl ℝ (ℝ × ℝ) ℝ).comp (ContinuousLinearMap.inl ℝ ℝ ℝ)
  let F : (ℝ × ℝ) × ℝ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    fun p => realTransferGenerator p.1.1 p.1.2 p.2
  let p : (ℝ × ℝ) × ℝ := ((0, t), w)
  have hF : ContDiff ℝ ∞ F := contDiff_realTransferGenerator
  have hshift : ContDiff ℝ ∞ (fun x => F (p + x)) := hF.comp (contDiff_const.add contDiff_id)
  have he (v : ℝ) : p + e v = ((v, t), w) := by
    simp [p, e]
  have hslice : (fun v => realTransferGenerator v t w) = (fun x => F (p + x)) ∘ e := by
    funext v
    change F ((v, t), w) = F (p + e v)
    rw [he]
  rw [realTransferGeneratorJet, iteratedDeriv_eq_iteratedFDeriv, hslice,
    e.iteratedFDeriv_comp_right hshift u (i := k) (by simp),
    iteratedFDeriv_comp_add_left]
  simp only [he, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  rfl

/-- Each generator jet is jointly continuous in frequency, time, and instantaneous
potential value. -/
theorem continuous_realTransferGeneratorJet (k : ℕ) :
    Continuous (fun p : (ℝ × ℝ) × ℝ => realTransferGeneratorJet k p.1.1 p.1.2 p.2) := by
  simp only [realTransferGeneratorJet_eq_iteratedFDeriv]
  exact (ContinuousMultilinearMap.apply ℝ _ _ (fun _ => ((1, 0), 0))).continuous.comp
    (contDiff_realTransferGenerator.continuous_iteratedFDeriv (m := k) (by simp))

/-- The canonical frequency jet of the outgoing regular coordinates with fixed incoming data. -/
@[expose] noncomputable def hillTransferJet (k : ℕ) (u : ℝ) {W : ℝ → ℝ}
    (hW : Continuous W) (a : ℝ) (z : ℝ × ℝ) (t : ℝ) : ℝ × ℝ :=
  iteratedDeriv k (fun v => hillTransferCoords v hW a z t) u

/-- The order-zero transfer jet is the regular coefficient trajectory. -/
@[simp] theorem hill_transfer_jet_zero (u : ℝ) {W : ℝ → ℝ} (hW : Continuous W)
    (a : ℝ) (z : ℝ × ℝ) (t : ℝ) :
    hillTransferJet 0 u hW a z t = hillTransferCoords u hW a z t := by
  simp only [hillTransferJet, iteratedDeriv_zero]

variable {W : ℝ → ℝ} {a b c d : ℝ}

private theorem hillTransferJet_on_rectangle (hW : Continuous W) (hab : a ≤ b)
    (hcd : c < d) (z : ℝ × ℝ) (n : ℕ) :
    (∀ t ∈ Icc a b, ContDiffOn ℝ n (fun v => hillTransferCoords v hW a z t) (Icc c d)) ∧
    (∀ k ≤ n, ContinuousOn (fun p : ℝ × ℝ => hillTransferJet k p.1 hW a z p.2)
      (Ioo c d ×ˢ Icc a b)) ∧
    (∀ u ∈ Ioo c d, ∀ t ∈ Icc a b, HasDerivWithinAt (hillTransferJet n u hW a z)
      (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) •
        realTransferGeneratorJet i u t (W t) (hillTransferJet (n - i) u hW a z t))
      (Icc a b) t) := by
  let Y (u t : ℝ) := hillTransferCoords u hW a z t
  let L (k : ℕ) (u t : ℝ) := realTransferGeneratorJet k u t (W t)
  let g : ℕ → ℝ → ℝ → ℝ × ℝ := fun _ _ _ => 0
  have hL (k : ℕ) : Continuous (fun p : ℝ × ℝ => L k p.1 p.2) :=
    (continuous_realTransferGeneratorJet k).comp (continuous_id.prodMk (hW.comp continuous_snd))
  obtain ⟨hsmooth, hjoint, _, htime⟩ := iteratedDerivWithin_affine_ode hab hcd n
    (L := L) (g := g) (Y := Y) (x₀ := z)
    (fun k _ => (hL k).continuousOn) (fun _ _ => continuousOn_const)
    (fun k _ u _ t _ => hasDerivAt_realTransferGeneratorJet k u t (W t))
    (fun _ _ _ _ _ _ => hasDerivAt_const _ _)
    (fun u _ => HasDerivAt.continuousOn (fun t _ => hasDerivAt_hillTransferCoords u hW a z t))
    (fun u _ => hill_transfer_coords_initial u hW a z)
    (fun u _ t _ => by
      simpa only [Y, L, g, real_transfer_generator_jet_zero, add_zero] using
        hasDerivAt_hillTransferCoords u hW a z t)
  have heq (k : ℕ) (hk : k ≤ n) (u : ℝ) (hu : u ∈ Ioo c d) (t : ℝ) (ht : t ∈ Icc a b) :
      iteratedDerivWithin k (fun v => Y v t) (Icc c d) u = hillTransferJet k u hW a z t :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hcd)
      (((hsmooth t ht).of_le (Nat.cast_le.mpr hk)).contDiffAt (Icc_mem_nhds hu.1 hu.2))
      (Ioo_subset_Icc_self hu)
  refine ⟨hsmooth, ?_, ?_⟩
  · intro k hk
    exact ((hjoint k hk).mono (Set.prod_mono Ioo_subset_Icc_self Subset.rfl)).congr
      (fun p hp => (heq k hk p.1 hp.1 p.2 hp.2).symm)
  · intro u hu t ht
    have h := htime n le_rfl u (Ioo_subset_Icc_self hu) t ht
    rw [add_linearJetForcing_eq_sum L g (fun k u t =>
      iteratedDerivWithin k (fun v => Y v t) (Icc c d) u) n u t] at h
    apply (h.congr_of_mem (fun s hs => (heq n le_rfl u hu s hs).symm) ht).congr_deriv
    simp only [g, add_zero, L, heq _ (Nat.sub_le _ _) u hu t ht]

/-- At each outgoing time, the actual regular coordinates are smooth on the whole
frequency line, including zero. -/
theorem contDiff_hillTransferCoords (hW : Continuous W) (hat : a ≤ t) (z : ℝ × ℝ) :
    ContDiff ℝ ∞ (fun u => hillTransferCoords u hW a z t) := by
  apply contDiff_iff_contDiffAt.mpr
  intro u
  have hu : u ∈ Ioo (u - 1) (u + 1) :=
    ⟨sub_lt_self u zero_lt_one, lt_add_of_pos_right u zero_lt_one⟩
  have hcd := hu.1.trans hu.2
  apply contDiffAt_infty.mpr
  intro n
  exact ((hillTransferJet_on_rectangle hW hat hcd z n).1 t ⟨hat, le_rfl⟩).contDiffAt
    (Icc_mem_nhds hu.1 hu.2)

/-- Every entry of the actual regular Hill transfer matrix is smooth in frequency. -/
theorem contDiff_hillTransfer_entry (hW : Continuous W) (hab : a ≤ b) (i j : Fin 2) :
    ContDiff ℝ ∞ (fun u => hillTransfer u hW a b i j) := by
  have h₀ := contDiff_hillTransferCoords hW hab (1, 0)
  have h₁ := contDiff_hillTransferCoords hW hab (0, 1)
  fin_cases i <;> fin_cases j
  · exact contDiff_fst.comp h₀
  · exact contDiff_fst.comp h₁
  · exact contDiff_snd.comp h₀
  · exact contDiff_snd.comp h₁

/-- Consecutive transfer jets are related by ordinary frequency differentiation. -/
theorem hasDerivAt_hillTransferJet_freq (hW : Continuous W) {t : ℝ} (hat : a ≤ t)
    (z : ℝ × ℝ) (k : ℕ) (u : ℝ) :
    HasDerivAt (fun v => hillTransferJet k v hW a z t) (hillTransferJet (k + 1) u hW a z t) u := by
  simp only [hillTransferJet, iteratedDeriv_succ]
  exact ((contDiff_hillTransferCoords hW hat z).differentiable_iteratedDeriv k
    (by exact_mod_cast ENat.natCast_lt_top k) u).hasDerivAt

/-- Canonical frequency jets are jointly continuous in frequency and time up to
both endpoints of any closed outgoing interval. -/
theorem continuousOn_hillTransferJet (hW : Continuous W) (hab : a ≤ b) (z : ℝ × ℝ) (k : ℕ) :
    ContinuousOn (fun p : ℝ × ℝ => hillTransferJet k p.1 hW a z p.2)
      ((univ : Set ℝ) ×ˢ Icc a b) := by
  apply continuousOn_of_locally_continuousOn
  intro p _
  have hu : p.1 ∈ Ioo (p.1 - 1) (p.1 + 1) :=
    ⟨sub_lt_self p.1 zero_lt_one, lt_add_of_pos_right p.1 zero_lt_one⟩
  refine ⟨Ioo (p.1 - 1) (p.1 + 1) ×ˢ univ, isOpen_Ioo.prod isOpen_univ,
    ⟨hu, mem_univ _⟩, ?_⟩
  simpa only [Set.prod_inter_prod, univ_inter, inter_univ] using
    (hillTransferJet_on_rectangle hW hab (hu.1.trans hu.2) z k).2.1 k le_rfl

/-- The initial jet is the incoming vector at order zero and vanishes at every
positive order because the incoming regular coordinates are frequency independent. -/
theorem hill_transfer_jet_initial (hW : Continuous W) (z : ℝ × ℝ) (k : ℕ) (u : ℝ) :
    hillTransferJet k u hW a z a = if k = 0 then z else 0 := by
  simp only [hillTransferJet, hill_transfer_coords_initial, iteratedDeriv_const]

/-- The ordinary frequency jets satisfy the binomially differentiated ODE on
the closed time interval, with time derivatives taken within the interval. -/
theorem hasDerivWithinAt_hillTransferJet (hW : Continuous W) (z : ℝ × ℝ) (k : ℕ)
    (u : ℝ) {t : ℝ} (ht : t ∈ Icc a b) :
    HasDerivWithinAt (hillTransferJet k u hW a z)
      (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) •
        realTransferGeneratorJet i u t (W t) (hillTransferJet (k - i) u hW a z t))
      (Icc a b) t := by
  have hu : u ∈ Ioo (u - 1) (u + 1) :=
    ⟨sub_lt_self u zero_lt_one, lt_add_of_pos_right u zero_lt_one⟩
  exact (hillTransferJet_on_rectangle hW (ht.1.trans ht.2) (hu.1.trans hu.2) z k).2.2 u hu t ht

/-- Strictly after the initial time, the frequency jets satisfy the binomial ODE
with an ordinary time derivative. -/
theorem hasDerivAt_hillTransferJet_time (hW : Continuous W) (z : ℝ × ℝ) (k : ℕ)
    (u : ℝ) {t : ℝ} (hat : a < t) :
    HasDerivAt (hillTransferJet k u hW a z)
      (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) •
        realTransferGeneratorJet i u t (W t) (hillTransferJet (k - i) u hW a z t)) t := by
  have ht : t < t + 1 := lt_add_of_pos_right t zero_lt_one
  exact (hasDerivWithinAt_hillTransferJet hW z k u ⟨hat.le, ht.le⟩).hasDerivAt
    (Icc_mem_nhds hat ht)

end NLW
