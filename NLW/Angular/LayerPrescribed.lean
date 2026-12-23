module

public import NLW.Angular.LayerIteration

/-! # Prescribed finite departure-layer recursion

The positive-order mean and potential are chosen using fixed normalized right
inverses. Fast inversion fixes the nonconstant velocity at the next order.
-/

public section

namespace NLW

variable {A : Type*} [CommRing A] [Algebra ℚ A]
variable {L : LayerFormalData A} {B : Subalgebra ℚ A}
variable {M : LayerMeanRules L B} {u₀ : A} {E H : Type*} [Zero E] [Zero H]
variable {meanTrace : A → E} {potentialTrace : A → H}

local notation "½ₐ" => algebraMap ℚ A (1 / 2 : ℚ)

/-- Fixed right inverses for the mean linearization at `u₀`, fast transport on
centered inputs, and radial differentiation. The two trace maps encode the
normalization at zero for higher means and at the left endpoint for potentials. -/
structure LayerPrescribedSolvers (M : LayerMeanRules L B) (u₀ : A)
    (meanTrace : A → E) (potentialTrace : A → H) where
  /-- The angle-independent mean solver. -/
  solveMean : B → B
  /-- The fast solver, with centered output. -/
  solveFast : A → A
  /-- The left-normalized radial primitive. -/
  solveRadial : A → A
  /-- The mean solver inverts the scalar radial linearization. -/
  mean_eq (f : B) :
    (L.gamma + u₀) * L.radial (solveMean f : A) +
      (L.radial u₀ - 1) * (solveMean f : A) = f
  /-- Fast transport recovers any centered forcing. -/
  fast_eq (q : A) : M.mean q = 0 → L.fast (solveFast q) = q
  /-- The solution to the fast equation is centered. -/
  mean_solveFast (q : A) : M.mean (solveFast q) = 0
  /-- Radial differentiation recovers the integrand. -/
  radial_eq (q : A) : L.radial (solveRadial q) = q
  /-- The mean solver has zero initial trace. -/
  meanTrace_solveMean (f : B) : meanTrace (solveMean f : A) = 0
  /-- The radial primitive has zero left trace. -/
  potentialTrace_solveRadial (q : A) : potentialTrace (solveRadial q) = 0

namespace LayerPrescribedSolvers

variable (S : LayerPrescribedSolvers M u₀ meanTrace potentialTrace)

/-- Solve the mean equation with the negative mean of the known residual. -/
@[expose] def meanCorrection (F : A) : A :=
  S.solveMean ⟨-M.mean F, B.neg_mem (M.mean_mem F)⟩

/-- The three prescribed choices at a completed positive order. The next
velocity is constrained only through its centered part, since the next
mean equation will supply its mean. -/
@[expose] def prescribed_at (u h : ℕ → A) (j : ℕ) : Prop :=
  let b := M.mean (u j)
  let F := L.knownCoeff u h j (u j - b)
  b = S.meanCorrection F ∧
    h j = S.solveRadial (L.potentialRhsCoeff u j) ∧
    u (j + 1) - M.mean (u (j + 1)) =
      S.solveFast (-(F - M.mean F) - 2 * L.z * b + ½ₐ * L.angularSquare (h j))

/-- Every prescribed order has zero mean trace at the initial slice and zero
potential trace at the left endpoint. -/
theorem trace_eq_zero_of_prescribed_at {u h : ℕ → A} {j : ℕ}
    (hj : S.prescribed_at u h j) : meanTrace (M.mean (u j)) = 0 ∧ potentialTrace (h j) = 0 := by
  obtain ⟨hb, hp, _⟩ := hj
  rw [hb, hp]
  exact ⟨S.meanTrace_solveMean _, S.potentialTrace_solveRadial _⟩

/-- Earlier choices persist when earlier coefficients and the next centered
velocity agree. -/
theorem prescribed_at_congr {u v h g : ℕ → A} {j : ℕ} (hj : 0 < j)
    (hu : ∀ i ≤ j, u i = v i) (hh : ∀ i ≤ j, h i = g i)
    (hn : u (j + 1) - M.mean (u (j + 1)) = v (j + 1) - M.mean (v (j + 1))) :
    S.prescribed_at u h j ↔ S.prescribed_at v g j := by
  unfold prescribed_at
  dsimp only
  rw [hn, hu j le_rfl, hh j le_rfl, L.potentialRhsCoeff_congr hu,
    L.knownCoeff_congr hj _ (fun i hi ↦ hu i hi.le) (fun i hi ↦ hh i hi.le)]

private theorem mean_sub_mean (x : A) : M.mean (x - M.mean x) = 0 := by
  rw [map_sub, M.mean_const (M.mean_mem _), sub_self]

private theorem exists_extend_prescribed (hΓ : L.gamma ∈ B) (hu₀ : u₀ ∈ B)
    (u h : ℕ → A) (hlead : u 0 = u₀) {j : ℕ} (hj : 0 < j) :
    ∃ v g : ℕ → A,
      (∀ i, i ≠ j → i ≠ j + 1 → v i = u i) ∧
      (∀ i, i ≠ j → g i = h i) ∧
      v j - M.mean (v j) = u j - M.mean (u j) ∧
      M.mean (v (j + 1)) = 0 ∧
      L.residualCoeff v g j = 0 ∧
      L.radial (g j) = L.potentialRhsCoeff v j ∧
      S.prescribed_at v g j := by
  let a := u j - M.mean (u j)
  let F := L.knownCoeff u h j a
  let b := S.meanCorrection F
  let u' := Function.update u j (b + a)
  have hu' (i : ℕ) (hi : i ≠ j) : u' i = u i := Function.update_of_ne hi _ _
  have hcurr : u' j = b + a := Function.update_self _ _ _
  let p := S.solveRadial (L.potentialRhsCoeff u' j)
  let g := Function.update h j p
  have hg (i : ℕ) (hi : i ≠ j) : g i = h i := Function.update_of_ne hi _ _
  have hgj : g j = p := Function.update_self _ _ _
  let q := -(F - M.mean F) - 2 * L.z * b + ½ₐ * L.angularSquare p
  let v := Function.update u' (j + 1) (S.solveFast q)
  have hv (i : ℕ) (hi : i ≠ j + 1) : v i = u' i := Function.update_of_ne hi _ _
  have hn : v (j + 1) = S.solveFast q := Function.update_self _ _ _
  have hvj : v j = b + a := (hv j (by omega)).trans hcurr
  have hb : b ∈ B := (S.solveMean ⟨-M.mean F, B.neg_mem (M.mean_mem F)⟩).property
  have hm : M.mean (v j) = b := by
    rw [hvj, map_add, M.mean_const hb, mean_sub_mean, add_zero]
  have ha : v j - M.mean (v j) = a := by
    rw [hm, hvj, add_sub_cancel_left]
  have hF : L.knownCoeff v g j a = F :=
    L.knownCoeff_congr hj a (fun i hi ↦ (hv i (by omega)).trans (hu' i hi.ne))
      (fun i hi ↦ hg i hi.ne)
  have hpot : L.potentialRhsCoeff v j = L.potentialRhsCoeff u' j :=
    L.potentialRhsCoeff_congr (fun i hi ↦ hv i (by omega))
  have hv₀ : v 0 = u₀ := (hv 0 (by omega)).trans ((hu' 0 hj.ne).trans hlead)
  have hq : M.mean q = 0 := by
    have hsource := M.mean_next_fast_source v g j
    dsimp only at hsource
    rwa [ha, hF, hm, hgj] at hsource
  have hmn : M.mean (v (j + 1)) = 0 := hn ▸ S.mean_solveFast q
  refine ⟨v, g, fun i hi hi' ↦ (hv i hi').trans (hu' i hi), hg, ha, hmn, ?_, ?_, ?_⟩
  · apply (M.residualCoeff_eq_zero_iff hΓ v g (hv₀.symm ▸ hu₀) hj).2
    rw [ha, hF, hm, hgj, hv₀, hmn, sub_zero, hn, S.fast_eq q hq]
    exact ⟨S.mean_eq _, rfl⟩
  · rw [hgj, hpot]
    exact S.radial_eq _
  · unfold prescribed_at
    dsimp only
    rw [ha, hF, hm, hgj, hpot, hmn, sub_zero, hn]
    exact ⟨rfl, rfl, rfl⟩

end LayerPrescribedSolvers

namespace LayerMeanRules

/-- Construct a finite expansion with the original potential and residual
equations through degree `N`. The order-zero fast solve and all completed
positive orders use the prescribed inverses. In particular the higher means
vanish at the initial slice and the higher potentials vanish at the left
endpoint for the specified trace maps. -/
theorem exists_finite_layer_expansion_prescribed (M : LayerMeanRules L B)
    (S : LayerPrescribedSolvers M u₀ meanTrace potentialTrace) (hΓ : L.gamma ∈ B) (hu₀ : u₀ ∈ B)
    {h₀ : A} (hleading : (L.gamma + u₀) * L.radial u₀ = u₀)
    (hangular : L.angularSquare h₀ = 0) (hpotential : L.radial h₀ = ½ₐ * u₀)
    (N : ℕ) :
    ∃ u h : ℕ → A,
      u 0 = u₀ ∧ h 0 = h₀ ∧ L.fast (u 0) = 0 ∧
      u 1 - M.mean (u 1) = S.solveFast (-(2 * L.z * u₀)) ∧
      M.mean (u (N + 1)) = 0 ∧
      (∀ j ≤ N, L.residualCoeff u h j = 0 ∧
        L.radial (h j) = L.potentialRhsCoeff u j) ∧
      (∀ j, 0 < j → j ≤ N → S.prescribed_at u h j ∧
        meanTrace (M.mean (u j)) = 0 ∧ potentialTrace (h j) = 0) ∧
      (∀ j > N + 1, u j = 0) ∧ (∀ j > N, h j = 0) := by
  induction N with
  | zero =>
    let q := -(2 * L.z * u₀)
    have hq : M.mean q = 0 := by
      have htwice : (2 : A) * u₀ ∈ B := by
        simpa only [two_mul] using B.add_mem hu₀ hu₀
      dsimp only [q]
      rw [show (2 : A) * L.z * u₀ = ((2 : A) * u₀) * L.z by ac_rfl, map_neg]
      have hm := M.mean.map_smul (⟨2 * u₀, htwice⟩ : B) L.z
      simp only [Subalgebra.smul_def, smul_eq_mul, M.mean_z, mul_zero] at hm
      rw [hm, neg_zero]
    let u : ℕ → A := Function.update (Function.update 0 0 u₀) 1 (S.solveFast q)
    let h : ℕ → A := Function.update 0 0 h₀
    have hu : u 0 = u₀ := by
      dsimp only [u]
      rw [Function.update_of_ne (by decide : (0 : ℕ) ≠ 1), Function.update_self]
    have hu₁ : u 1 = S.solveFast q := Function.update_self _ _ _
    have hh : h 0 = h₀ := Function.update_self _ _ _
    have hmean₁ : M.mean (u 1) = 0 := by rw [hu₁, S.mean_solveFast]
    refine ⟨u, h, hu, hh, ?_, ?_, hmean₁, ?_, ?_, ?_, ?_⟩
    · rw [hu, M.fast_const hu₀]
    · rw [hmean₁, sub_zero, hu₁]
    · intro j hj
      obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj
      constructor
      · rw [L.residualCoeff_zero_eq u h (by simpa only [hu] using hleading)
          (by simpa only [hu] using M.angular_const hu₀)
          (by simpa only [hh] using hangular), hu, hu₁, S.fast_eq q hq]
        exact neg_add_cancel _
      · rw [hh, hpotential]
        simp only [LayerFormalData.potentialRhsCoeff, hu, layerShift, mul_zero, add_zero]
    · intro j hj hle
      exact (Nat.not_lt_of_ge hle hj).elim
    · intro j hj
      dsimp only [u]
      rw [Function.update_of_ne (show j ≠ 1 by omega),
        Function.update_of_ne (show j ≠ 0 by omega)]
      rfl
    · intro j hj
      dsimp only [h]
      rw [Function.update_of_ne hj.ne']
      rfl
  | succ N ih =>
    obtain ⟨u, h, hu, hh, hfast, hfirst, _, hsol, hpres, hutail, hhtail⟩ := ih
    obtain ⟨v, g, hv, hg, hcenter, hmeanNext, hres, hpot, hnew⟩ :=
      S.exists_extend_prescribed hΓ hu₀ u h hu (Nat.zero_lt_succ N)
    have hv₀ := hv 0 (by omega) (by omega)
    have hg₀ := hg 0 (by omega)
    have hcenterEarly (j : ℕ) (hj : j ≤ N) :
        v (j + 1) - M.mean (v (j + 1)) = u (j + 1) - M.mean (u (j + 1)) := by
      by_cases heq : j + 1 = N + 1
      · rw [heq]
        exact hcenter
      · rw [hv (j + 1) heq (by omega)]
    refine ⟨v, g, hv₀.trans hu, hg₀.trans hh, by rw [hv₀, hfast],
      (hcenterEarly 0 (Nat.zero_le N)).trans hfirst, hmeanNext, ?_, ?_, ?_, ?_⟩
    · intro j hj
      rcases eq_or_lt_of_le hj with rfl | hj'
      · exact ⟨hres, hpot⟩
      · have hvEarly (i : ℕ) (hi : i ≤ j) : v i = u i := hv i (by omega) (by omega)
        have hgEarly (i : ℕ) (hi : i ≤ j) : g i = h i := hg i (by omega)
        have hfastEarly := congrArg (fun x : A ↦ L.fast x)
          (hcenterEarly j (Nat.le_of_lt_succ hj'))
        simp only [map_sub, M.fast_const (M.mean_mem _), sub_zero] at hfastEarly
        obtain ⟨hr, hp⟩ := hsol j (Nat.le_of_lt_succ hj')
        refine ⟨(L.residualCoeff_congr hvEarly hgEarly hfastEarly).trans hr, ?_⟩
        rw [hgEarly j le_rfl, L.potentialRhsCoeff_congr hvEarly]
        exact hp
    · intro j hj hle
      have hp : S.prescribed_at v g j := by
        rcases eq_or_lt_of_le hle with rfl | hj'
        · exact hnew
        · exact (S.prescribed_at_congr hj (fun i hi ↦ hv i (by omega) (by omega))
            (fun i hi ↦ hg i (by omega)) (hcenterEarly j (Nat.le_of_lt_succ hj'))).2
              (hpres j hj (Nat.le_of_lt_succ hj')).1
      exact ⟨hp, S.trace_eq_zero_of_prescribed_at hp⟩
    · intro j hj
      exact (hv j (by omega) (by omega)).trans (hutail j (by omega))
    · intro j hj
      exact (hg j (by omega)).trans (hhtail j (by omega))

end LayerMeanRules

end NLW
