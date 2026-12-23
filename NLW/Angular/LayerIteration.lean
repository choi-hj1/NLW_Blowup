module

public import NLW.Angular.LayerRecursion

/-! # Finite departure-layer iteration

At each positive degree, solve for the current angular mean, integrate the
current potential, and solve for the next oscillatory velocity. Earlier
residuals are preserved because the highest velocity enters through fast
transport, which kills the mean.
-/

public section

namespace NLW

variable {A : Type*} [CommRing A] [Algebra ℚ A]

namespace LayerFormalData

variable (L : LayerFormalData A)

/-- At degree `j`, the residual uses the velocity and potential through `j`
and the fast derivative of the velocity at degree `j + 1`. -/
theorem residualCoeff_congr {u v h g : ℕ → A} {j : ℕ}
    (hu : ∀ i ≤ j, u i = v i) (hh : ∀ i ≤ j, h i = g i)
    (hfast : L.fast (u (j + 1)) = L.fast (v (j + 1))) :
    L.residualCoeff u h j = L.residualCoeff v g j := by
  have hc : layerCauchyCoeff u (fun i ↦ L.radial (u i)) j =
      layerCauchyCoeff v (fun i ↦ L.radial (v i)) j := by
    unfold layerCauchyCoeff
    apply Finset.sum_congr rfl
    intro i hi
    change u i * L.radial (u (j - i)) = v i * L.radial (v (j - i))
    rw [hu i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)), hu (j - i) (Nat.sub_le _ _)]
  unfold residualCoeff
  rw [hfast, hc, hu j le_rfl, hh j le_rfl,
    L.shifted_remainder_congr (fun i hi ↦ hu i hi.le) (fun i hi ↦ hh i hi.le)]

/-- The potential equation at degree `j` uses velocity coefficients through `j`. -/
theorem potentialRhsCoeff_congr {u v : ℕ → A} {j : ℕ}
    (hu : ∀ i ≤ j, u i = v i) :
    L.potentialRhsCoeff u j = L.potentialRhsCoeff v j := by
  cases j with
  | zero =>
    simp only [potentialRhsCoeff, layerShift, hu 0 le_rfl]
  | succ j =>
    rw [L.potentialRhsCoeff_succ, L.potentialRhsCoeff_succ,
      hu (j + 1) le_rfl, hu j (Nat.le_succ j)]

end LayerFormalData

namespace LayerMeanRules

variable {L : LayerFormalData A} {B : Subalgebra ℚ A} (M : LayerMeanRules L B)

local notation "½ₐ" => algebraMap ℚ A (1 / 2 : ℚ)

/-- Solve the current mean and potential equations, then cancel the current
velocity residual with a centered next velocity. The current velocity keeps
its fast derivative, and only the indicated indices can change. -/
theorem exists_extend_layer (hΓ : L.gamma ∈ B) {u : ℕ → A}
    (hinvMean : ∀ f ∈ B, ∃ b ∈ B,
      (L.gamma + u 0) * L.radial b + (L.radial (u 0) - 1) * b = f)
    (hinvFast : ∀ q, M.mean q = 0 → ∃ w, L.fast w = q)
    (hprimitive : ∀ q, ∃ p, L.radial p = q)
    (h₀ : u 0 ∈ B) (h : ℕ → A) {j : ℕ} (hj : 0 < j) :
    ∃ v g : ℕ → A,
      (∀ i, i ≠ j → i ≠ j + 1 → v i = u i) ∧
      (∀ i, i ≠ j → g i = h i) ∧
      L.fast (v j) = L.fast (u j) ∧
      M.mean (v (j + 1)) = 0 ∧
      L.radial (g j) = L.potentialRhsCoeff v j ∧
      L.residualCoeff v g j = 0 := by
  let a := u j - M.mean (u j)
  let F := L.knownCoeff u h j a
  have ha : M.mean a = 0 := by
    simp only [a, map_sub, M.mean_const (M.mean_mem _), sub_self]
  obtain ⟨b, hb, hbEq⟩ := hinvMean (-M.mean F) (B.neg_mem (M.mean_mem F))
  let u' := Function.update u j (b + a)
  have hu' (i : ℕ) (hi : i ≠ j) : u' i = u i := Function.update_of_ne hi _ _
  have hcurrent : u' j = b + a := Function.update_self _ _ _
  have hmean : M.mean (u' j) = b := by
    rw [hcurrent, map_add, M.mean_const hb, ha, add_zero]
  have hosc : u' j - M.mean (u' j) = a := by
    rw [hmean, hcurrent, add_sub_cancel_left]
  obtain ⟨p, hp⟩ := hprimitive (L.potentialRhsCoeff u' j)
  let g := Function.update h j p
  have hg (i : ℕ) (hi : i ≠ j) : g i = h i := Function.update_of_ne hi _ _
  have hlead : u' 0 = u 0 := hu' 0 hj.ne
  have hknown : L.knownCoeff u' g j a = F :=
    L.knownCoeff_congr hj a (fun i hi ↦ hu' i hi.ne) (fun i hi ↦ hg i hi.ne)
  have hmeanEq :
      (L.gamma + u' 0) * L.radial (M.mean (u' j)) +
          (L.radial (u' 0) - 1) * M.mean (u' j) =
        -M.mean (L.knownCoeff u' g j (u' j - M.mean (u' j))) := by
    rw [hlead, hosc, hmean, hknown]
    exact hbEq
  obtain ⟨w, hw, hres⟩ := M.exists_update_next_of_mean hΓ hinvFast u' g
    (hlead.symm ▸ h₀) hj B.zero_mem hmeanEq
  let v := Function.update u' (j + 1) w
  have hv (i : ℕ) (hi : i ≠ j + 1) : v i = u' i := Function.update_of_ne hi _ _
  have hnext : v (j + 1) = w := Function.update_self _ _ _
  refine ⟨v, g, fun i hi hi' ↦ (hv i hi').trans (hu' i hi), hg, ?_, ?_, ?_, hres⟩
  · rw [hv j (Nat.ne_of_lt (Nat.lt_succ_self j)), hcurrent]
    simp only [a, map_add, map_sub, M.fast_const hb, M.fast_const (M.mean_mem _),
      zero_add, sub_zero]
  · rw [hnext, hw]
  · have hgj : g j = p := Function.update_self _ _ _
    rw [hgj, hp, L.potentialRhsCoeff_congr (fun i hi ↦ (hv i (by omega)).symm)]

/-- Construct a finite departure-layer expansion through any residual degree
`N`, including the potential equation at each degree. The last velocity
coefficient has zero mean. The velocity is supported through `N + 1`, and the
potential is supported through `N`. -/
theorem exists_finite_layer_expansion (hΓ : L.gamma ∈ B) {u₀ h₀ : A}
    (hu₀ : u₀ ∈ B) (hleading : (L.gamma + u₀) * L.radial u₀ = u₀)
    (hangular : L.angularSquare h₀ = 0) (hpotential : L.radial h₀ = ½ₐ * u₀)
    (hinvMean : ∀ f ∈ B, ∃ b ∈ B,
      (L.gamma + u₀) * L.radial b + (L.radial u₀ - 1) * b = f)
    (hinvFast : ∀ q, M.mean q = 0 → ∃ w, L.fast w = q)
    (hprimitive : ∀ q, ∃ p, L.radial p = q) (N : ℕ) :
    ∃ u h : ℕ → A,
      u 0 = u₀ ∧ h 0 = h₀ ∧
      L.fast (u 0) = 0 ∧
      M.mean (u (N + 1)) = 0 ∧
      (∀ j ≤ N, L.residualCoeff u h j = 0 ∧
        L.radial (h j) = L.potentialRhsCoeff u j) ∧
      (∀ j > N + 1, u j = 0) ∧ (∀ j > N, h j = 0) := by
  induction N with
  | zero =>
    have hq : M.mean (-(2 * L.z * u₀)) = 0 := by
      have htwice : (2 : A) * u₀ ∈ B := by
        simpa only [two_mul] using B.add_mem hu₀ hu₀
      rw [show (2 : A) * L.z * u₀ = ((2 : A) * u₀) * L.z by ac_rfl, map_neg]
      have hm := M.mean.map_smul (⟨2 * u₀, htwice⟩ : B) L.z
      simp only [Subalgebra.smul_def, smul_eq_mul, M.mean_z, mul_zero] at hm
      rw [hm, neg_zero]
    obtain ⟨w, hw⟩ := hinvFast _ hq
    let u : ℕ → A := Function.update (Function.update 0 0 u₀) 1 (w - M.mean w)
    let h : ℕ → A := Function.update 0 0 h₀
    have hu : u 0 = u₀ := by
      dsimp only [u]
      rw [Function.update_of_ne (by decide : (0 : ℕ) ≠ 1), Function.update_self]
    have hu₁ : u 1 = w - M.mean w := Function.update_self _ _ _
    have hh : h 0 = h₀ := Function.update_self _ _ _
    refine ⟨u, h, hu, hh, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hu, M.fast_const hu₀]
    · simp only [hu₁, map_sub, M.mean_const (M.mean_mem _), sub_self]
    · intro j hj
      obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj
      constructor
      · rw [L.residualCoeff_zero_eq u h (by simpa only [hu] using hleading)
          (by simpa only [hu] using M.angular_const hu₀)
          (by simpa only [hh] using hangular)]
        simp only [hu, hu₁, map_sub, M.fast_const (M.mean_mem _), sub_zero, hw,
          neg_add_cancel]
      · rw [hh, hpotential]
        simp only [LayerFormalData.potentialRhsCoeff, hu, layerShift, mul_zero, add_zero]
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
    obtain ⟨u, h, hu, hh, hfast, _, hsol, hutail, hhtail⟩ := ih
    obtain ⟨v, g, hv, hg, hfastCurrent, hmeanNext, hpot, hres⟩ :=
      M.exists_extend_layer hΓ (u := u) (by simpa only [hu] using hinvMean) hinvFast
        hprimitive (hu.symm ▸ hu₀) h (j := N + 1) (Nat.zero_lt_succ N)
    have hv₀ := hv 0 (by omega) (by omega)
    have hg₀ := hg 0 (by omega)
    refine ⟨v, g, hv₀.trans hu, hg₀.trans hh, by rw [hv₀, hfast], hmeanNext, ?_, ?_, ?_⟩
    · intro j hj
      rcases eq_or_lt_of_le hj with rfl | hj'
      · exact ⟨hres, hpot⟩
      · have hvEarly (i : ℕ) (hi : i ≤ j) : v i = u i := hv i (by omega) (by omega)
        have hgEarly (i : ℕ) (hi : i ≤ j) : g i = h i := hg i (by omega)
        have hfastEarly : L.fast (v (j + 1)) = L.fast (u (j + 1)) := by
          by_cases heq : j + 1 = N + 1
          · rw [heq]
            exact hfastCurrent
          · rw [hv (j + 1) heq (by omega)]
        obtain ⟨hr, hp⟩ := hsol j (Nat.le_of_lt_succ hj')
        refine ⟨(L.residualCoeff_congr hvEarly hgEarly hfastEarly).trans hr, ?_⟩
        rw [hgEarly j le_rfl, L.potentialRhsCoeff_congr hvEarly]
        exact hp
    · intro j hj
      exact (hv j (by omega) (by omega)).trans (hutail j (by omega))
    · intro j hj
      exact (hg j (by omega)).trans (hhtail j (by omega))

end LayerMeanRules

end NLW
