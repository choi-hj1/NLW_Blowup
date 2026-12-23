module

public import NLW.Acoustic.AcousticTubeLimit
public import NLW.Acoustic.GraphTrialSeedFamilyAssembly
import NLW.Radial.WeakPairing
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Removal of the regularization at order `m`

Section 5.6, step 3 of the proof of Proposition 5.3. The solutions of the regularized problems
converge weakly at order zero. A bound of order `m` which is uniform in the regularization and holds
for a dense set of smooth sources passes to the limit, for every weight. The result is a bounded
lift of the supplied low limit map with values in the space of order `m`. No operator and no limit
equation appear, so no right inverse property is asserted here. For the joined slots the lift has
the bounds required of the field `inverse_high` of `SeedAssemblyFrozenInverse`. The last section
records a consequence of the field `frozen_low` of that structure.
-/

public section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace NLW

section Limit

variable {H E₀ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀] [CompleteSpace E₀]
  {W : Type*} {G : W → Type*} [∀ a, NormedAddCommGroup (G a)] [∀ a, InnerProductSpace ℝ (G a)]
  [∀ a, CompleteSpace (G a)]

/-- Section 5.6: weak lower semicontinuity for a family of norms on a closed subspace. The bounded
high order fields `w i` have the order zero parts `j (w i)`, which converge weakly. -/
theorem exists_highOrder_limit {ι : Type*} {l : Filter ι} [l.NeBot] (K : Submodule ℝ H)
    (hK : IsClosed (K : Set H)) (j : H →L[ℝ] E₀) (N : (a : W) → H →L[ℝ] G a) {w : ι → H}
    {e : E₀} {M M₁ : ℝ} (hwK : ∀ᶠ i in l, w i ∈ K) (hM : ∀ᶠ i in l, ‖w i‖ ≤ M)
    (hM₁ : ∀ᶠ i in l, ∀ a, ‖N a (w i)‖ ≤ M₁)
    (he : Tendsto (fun i => toWeakSpace ℝ E₀ (j (w i))) l (𝓝 (toWeakSpace ℝ E₀ e))) :
    ∃ x ∈ K, j x = e ∧ ‖x‖ ≤ M ∧ ∀ a, ‖N a x‖ ≤ M₁ := by
  obtain ⟨g, x, hg, hgl, hx, hlim⟩ := exists_weak_limit_of_eventually_norm_le hM
  have : g.NeBot := hg
  have hinner := tendsto_weakSpace_iff_inner.mp hlim
  refine ⟨x, ?_, ?_, hx, fun a => ?_⟩
  · have : CompleteSpace K := hK.completeSpace_coe
    rw [← K.orthogonal_orthogonal, Submodule.mem_orthogonal]
    intro y hy
    refine tendsto_nhds_unique (hinner y) (tendsto_const_nhds.congr' ?_)
    filter_upwards [hgl hwK] with i hi
    exact ((Submodule.mem_orthogonal' K y).1 hy _ hi).symm
  · refine ext_inner_left ℝ fun y => ?_
    exact tendsto_nhds_unique
      (tendsto_weakSpace_iff_inner.mp (tendsto_weakSpace_apply j hlim) y)
      ((tendsto_weakSpace_iff_inner.mp he y).mono_left hgl)
  · have h₁ := tendsto_weakSpace_iff_inner.mp (tendsto_weakSpace_apply (N a) hlim) (N a x)
    have h₂ : ⟪N a x, N a x⟫_ℝ ≤ ‖N a x‖ * M₁ := by
      refine le_of_tendsto h₁ ?_
      filter_upwards [hgl hM₁] with i hi
      exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hi a) (norm_nonneg _))
    rw [real_inner_self_eq_norm_mul_norm] at h₂
    rcases (norm_nonneg (N a x)).eq_or_lt with h₀ | h₀
    · rw [← h₀]
      obtain ⟨i, hi⟩ := hM₁.exists
      exact (norm_nonneg _).trans (hi a)
    · exact le_of_mul_le_mul_left h₂ h₀

/-- Section 5.6. Let `U` be the weak limit of the regularized solution operators `Uτ i` at order
zero. Suppose that for a dense set `D` of sources of order `m` the regularized solutions have order
`m`, with bounds uniform in the regularization. Then `U ∘ κ` has a bounded lift with values in the
space of order `m` on all sources of order `m`, with the same bounds. No equation for an operator is
concluded. The space of order `m` is a closed subspace `K` on which the order zero part determines
the field. -/
theorem exists_highOrder_inverse_of_regularized {ι F Y : Type*} {l : Filter ι} [l.NeBot]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (K : Submodule ℝ H) (hK : IsClosed (K : Set H)) (j : H →L[ℝ] E₀)
    (hj : ∀ x ∈ K, j x = 0 → x = 0) (N : (a : W) → H →L[ℝ] G a) (κ : Y →L[ℝ] F)
    (Uτ : ι → F →L[ℝ] E₀) (U : F →L[ℝ] E₀)
    (hU : ∀ f, Tendsto (fun i => toWeakSpace ℝ E₀ (Uτ i f)) l (𝓝 (toWeakSpace ℝ E₀ (U f))))
    {D : Set Y} (hD : Dense D) {C C₁ : ℝ}
    (hreg : ∀ y ∈ D, ∀ᶠ i in l, ∃ w ∈ K, j w = Uτ i (κ y) ∧ ‖w‖ ≤ C * ‖y‖ ∧
      ∀ a, ‖N a w‖ ≤ C₁ * ‖y‖) :
    ∃ inv : Y →L[ℝ] H, (∀ y, inv y ∈ K) ∧ (∀ y, j (inv y) = U (κ y)) ∧
      (∀ y, ‖inv y‖ ≤ C * ‖y‖) ∧ ∀ a y, ‖N a (inv y)‖ ≤ C₁ * ‖y‖ := by
  have hsmooth (y : Y) (hy : y ∈ D) : ∃ x ∈ K, j x = U (κ y) ∧ ‖x‖ ≤ C * ‖y‖ ∧
      ∀ a, ‖N a x‖ ≤ C₁ * ‖y‖ := by
    obtain ⟨w, hw⟩ := (hreg y hy).choice
    refine exists_highOrder_limit (l := l) K hK j N (w := w) (hw.mono fun _ h => h.1)
      (hw.mono fun _ h => h.2.2.1) (hw.mono fun _ h => h.2.2.2) ?_
    exact (hU (κ y)).congr' (hw.mono fun i h => congrArg (toWeakSpace ℝ E₀) h.2.1.symm)
  have huniq {x x' : H} (hx : x ∈ K) (hx' : x' ∈ K) (h : j x = j x') : x = x' :=
    sub_eq_zero.1 (hj _ (K.sub_mem hx hx') (by rw [map_sub, h, sub_self]))
  have hall (y : Y) : ∃ x ∈ K, j x = U (κ y) ∧ ‖x‖ ≤ C * ‖y‖ ∧ ∀ a, ‖N a x‖ ≤ C₁ * ‖y‖ := by
    have hne : (𝓝[D] y).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hD y)
    have hδ (δ : ℝ) (hδ : 0 < δ) : ∃ x ∈ K, j x = U (κ y) ∧ ‖x‖ ≤ C * ‖y‖ + δ ∧
        ∀ a, ‖N a x‖ ≤ C₁ * ‖y‖ + δ := by
      have hmem : ∀ᶠ y' in 𝓝[D] y, ∃ x ∈ K, j x = U (κ y') ∧ ‖x‖ ≤ C * ‖y'‖ ∧
          ∀ a, ‖N a x‖ ≤ C₁ * ‖y'‖ :=
        eventually_nhdsWithin_of_forall hsmooth
      obtain ⟨w, hw⟩ := hmem.choice
      have hc (c : ℝ) : ∀ᶠ y' in 𝓝[D] y, c * ‖y'‖ ≤ c * ‖y‖ + δ :=
        (((continuous_const.mul continuous_norm).tendsto y).mono_left nhdsWithin_le_nhds
          |>.eventually_lt_const (lt_add_of_pos_right _ hδ)).mono fun _ h => h.le
      refine exists_highOrder_limit (l := 𝓝[D] y) K hK j N (w := w) (hw.mono fun _ h => h.1)
        ?_ ?_ ?_
      · filter_upwards [hw, hc C] with y' h h'
        exact h.2.2.1.trans h'
      · filter_upwards [hw, hc C₁] with y' h h' a
        exact (h.2.2.2 a).trans h'
      · refine tendsto_weakSpace_iff_inner.mpr fun z => ?_
        have h₁ : Continuous fun y' : Y => ⟪z, U (κ y')⟫_ℝ := by fun_prop
        refine ((h₁.tendsto y).mono_left nhdsWithin_le_nhds).congr' ?_
        filter_upwards [hw] with y' h
        rw [h.2.1]
    obtain ⟨x, hxK, hx, -⟩ := hδ 1 one_pos
    have hx' (δ : ℝ) (h : 0 < δ) : ‖x‖ ≤ C * ‖y‖ + δ ∧ ∀ a, ‖N a x‖ ≤ C₁ * ‖y‖ + δ := by
      obtain ⟨x', hxK', hx₁, hx₂⟩ := hδ δ h
      rwa [huniq hxK hxK' (hx.trans hx₁.symm)]
    exact ⟨x, hxK, hx, le_of_forall_pos_le_add fun δ h => (hx' δ h).1,
      fun a => le_of_forall_pos_le_add fun δ h => (hx' δ h).2 a⟩
  choose inv hinvK hinv hb hb₁ using hall
  let L : Y →ₗ[ℝ] H :=
    { toFun := inv
      map_add' := fun y z => huniq (hinvK _) (K.add_mem (hinvK y) (hinvK z)) (by
        rw [hinv, map_add, map_add, map_add, hinv, hinv])
      map_smul' := fun c y => huniq (hinvK _) (K.smul_mem c (hinvK y)) (by
        rw [RingHom.id_apply, hinv, map_smul, map_smul, map_smul, hinv]) }
  exact ⟨L.mkContinuous C hb, hinvK, hinv, hb, fun a y => hb₁ y a⟩

end Limit

section Slots

variable {S I T Lo : Type*} [Fintype S] {X : S → Type*} {E : S → Type*}
  [∀ i, MeasurableSpace (X i)] [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace ℝ (E i)] {μ : (i : S) → Measure (X i)}
  {ν : I → (i : S) → Measure (X i)}

/-- Section 5.6 in the form of the field `inverse_high` of `SeedAssemblyFrozenInverse`: the estimate
of order `m` for the regularized solutions with smooth sources, uniform in the regularization and in
the weight `i`, gives a bounded lift of the weak limit at order zero with values in the joined
slots. The derivative tests vanish on it, and its low part is that limit. No operator or limit
equation is assumed, so it is not asserted to be a right inverse. The hypothesis `hsep` is the field
`tests_separate`. -/
theorem exists_seedJoined_inverse_high_of_regularized [∀ i, CompleteSpace (E i)]
    [NormedAddCommGroup Lo] [InnerProductSpace ℝ Lo] [CompleteSpace Lo]
    {ι F Y : Type*} {l : Filter ι} [l.NeBot]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (forget : SeedJoinedSlots E μ →L[ℝ] Lo) (tests : T → SeedJoinedSlots E μ →L[ℝ] ℝ)
    (weight : (i : I) → (j : S) → Lp (E j) 2 (μ j) →L[ℝ] Lp (E j) 2 (ν i j))
    (hsep : ∀ u, forget u = 0 → (∀ t, tests t u = 0) → u = 0) (κ : Y →L[ℝ] F)
    (Uτ : ι → F →L[ℝ] Lo) (U : F →L[ℝ] Lo)
    (hU : ∀ f, Tendsto (fun i => toWeakSpace ℝ Lo (Uτ i f)) l (𝓝 (toWeakSpace ℝ Lo (U f))))
    {D : Set Y} (hD : Dense D) {C C₁ : ℝ}
    (hreg : ∀ y ∈ D, ∀ᶠ i in l, ∃ w : SeedJoinedSlots E μ, (∀ t, tests t w = 0) ∧
      forget w = Uτ i (κ y) ∧ ‖w‖ ≤ C * ‖y‖ ∧ ∀ i j, ‖weight i j (w j)‖ ≤ C₁ * ‖y‖) :
    ∃ inverse : Y →L[ℝ] SeedJoinedSlots E μ, (∀ y t, tests t (inverse y) = 0) ∧
      (∀ y, forget (inverse y) = U (κ y)) ∧
      ∀ i y, seedJoinedCenterNorm weight i (inverse y) ≤ Fintype.card S * C₁ * ‖y‖ := by
  let K : Submodule ℝ (SeedJoinedSlots E μ) :=
    ⨅ t, LinearMap.ker (tests t : SeedJoinedSlots E μ →ₗ[ℝ] ℝ)
  have hmem (u : SeedJoinedSlots E μ) : u ∈ K ↔ ∀ t, tests t u = 0 := by
    simp only [K, Submodule.mem_iInf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  have hK : IsClosed (K : Set (SeedJoinedSlots E μ)) := by
    have h₁ : (K : Set (SeedJoinedSlots E μ)) = ⋂ t, {u | tests t u = 0} := by
      ext u
      simp only [SetLike.mem_coe, hmem, mem_iInter, mem_ofPred_eq]
    rw [h₁]
    exact isClosed_iInter fun t => isClosed_eq (tests t).continuous continuous_const
  let N : (a : I × S) → SeedJoinedSlots E μ →L[ℝ] Lp (E a.2) 2 (ν a.1 a.2) := fun a =>
    (weight a.1 a.2).comp (PiLp.proj 2 (fun j => Lp (E j) 2 (μ j)) a.2)
  obtain ⟨inv, h₁, h₂, -, h₃⟩ := exists_highOrder_inverse_of_regularized (l := l) K hK forget
    (fun u hu h => hsep u h ((hmem u).1 hu)) N κ Uτ U hU hD (C := C) (C₁ := C₁)
    (fun y hy => (hreg y hy).mono fun i ⟨w, hw, hwU, hwC, hwN⟩ =>
      ⟨w, (hmem w).2 hw, hwU, hwC, fun a => hwN a.1 a.2⟩)
  refine ⟨inv, fun y => (hmem _).1 (h₁ y), h₂, fun i y => ?_⟩
  calc
    seedJoinedCenterNorm weight i (inv y) ≤ ∑ _j : S, C₁ * ‖y‖ :=
      Finset.sum_le_sum fun j _ => h₃ (i, j) y
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

/-- The field `frozen_low` of `SeedAssemblyFrozenInverse` is required for all tuples of slots and
not only for derivative graphs. With the right inverse it forces the low part of every tuple to
satisfy the Dirichlet condition. The structure can therefore not be used with a map `forget` that
selects independent slots, unless every order zero field is in `dirichlet`. In the paper the order
zero estimate is applied only to fields in the domain. -/
theorem SeedAssemblyFrozenInverse.forget_mem_dirichlet {G Q : Type*}
    [NormedAddCommGroup Lo] [NormedSpace ℝ Lo] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (f : SeedAssemblyFrozenInverse E μ ν T Lo G Q) (u : SeedJoinedSlots E μ) :
    f.forget u ∈ f.dirichlet := by
  have h₁ := (f.norm_le_lowNorm _).trans (f.frozen_low (u - f.inverse (f.frozen u)))
  rw [map_sub f.frozen, f.right_inverse, sub_self, norm_zero, mul_zero] at h₁
  have h₂ := norm_le_zero_iff.1 h₁
  rw [map_sub, sub_eq_zero] at h₂
  rw [h₂]
  exact f.inverse_dirichlet _

end Slots

end NLW
