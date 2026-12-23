module

public import NLW.Acoustic.FiniteNonlinearLocalSolution
public import NLW.Angular.PacketBump
import all NLW.Acoustic.FiniteNonlinearTrace

/-! # Physical nonlinear acoustic existence on a spherical cap -/

public section

namespace NLW

open Metric Set
open scoped BigOperators ContDiff InnerProductSpace Matrix Topology

local notation "X" => OuterTorus × UnitSphere
local notation "Letter" => ShiftedAcousticTangentialLetter
local notation "Ambient" => (ℝ × ℝ) × Space

/-- Orthogonal tangent-plane coordinate measured from the polar axis. -/
noncomputable def acousticCapTangent (pole : UnitSphere) (y : Space) : Space :=
  y - ⟪(pole : Space), y⟫_ℝ • (pole : Space)

/-- The ambient open set whose restriction to the sphere is the cap in the
positive hemisphere with tangent-plane radius `r`. -/
@[expose] def acousticSphericalCap (pole : UnitSphere) (r : ℝ) : Set Space :=
  {y | 0 < ⟪(pole : Space), y⟫_ℝ ∧ ‖acousticCapTangent pole y‖ < r}

private theorem acousticCapTangent_contDiff (pole : UnitSphere) :
    ContDiff ℝ ∞ (acousticCapTangent pole) :=
  contDiff_id.sub ((contDiff_const.inner ℝ contDiff_id).smul contDiff_const)

/-- The ambient cap is open, so restriction and precomposition preserve
the local smoothness hypotheses. -/
theorem isOpen_acousticSphericalCap (pole : UnitSphere) (r : ℝ) :
    IsOpen (acousticSphericalCap pole r) := by
  change IsOpen ({y : Space | 0 < ⟪(pole : Space), y⟫_ℝ} ∩ {y : Space | ‖acousticCapTangent pole y‖ < r})
  exact (isOpen_lt continuous_const ((continuous_const : Continuous (fun _ : Space => (pole : Space))).inner
    continuous_id)).inter
    (isOpen_lt (acousticCapTangent_contDiff pole).continuous.norm continuous_const)

private theorem acousticUnitSphere_norm (y : UnitSphere) : ‖(y : Space)‖ = 1 := by
  simpa only [mem_sphere, dist_zero_right] using y.property

private theorem acousticCapTangent_inner (pole : UnitSphere) (y : Space) :
    ⟪(pole : Space), acousticCapTangent pole y⟫_ℝ = 0 := by
  simp [acousticCapTangent, inner_sub_right, real_inner_smul_right]

/-- On the unit sphere this cap is the ordinary strict inner-product cap.
In particular it contains its pole. -/
theorem mem_acousticSphericalCap_iff {pole y : UnitSphere} {r : ℝ} (hr : 0 < r) (hr₁ : r < 1) :
    (y : Space) ∈ acousticSphericalCap pole r ↔ √(1 - r ^ 2) < ⟪(pole : Space), (y : Space)⟫_ℝ := by
  let a := ⟪(pole : Space), (y : Space)⟫_ℝ
  let z := acousticCapTangent pole y
  have hd : a • (pole : Space) + z = (y : Space) := add_sub_cancel _ _
  have hi : ⟪a • (pole : Space), z⟫_ℝ = 0 := by
    rw [real_inner_smul_left, show ⟪(pole : Space), z⟫_ℝ = 0 from acousticCapTangent_inner pole y, mul_zero]
  have hp := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hi
  rw [hd, norm_smul, acousticUnitSphere_norm pole, mul_one, acousticUnitSphere_norm y] at hp
  have hz : a ^ 2 + ‖z‖ ^ 2 = 1 := by
    simpa only [Real.norm_eq_abs, ← pow_two, sq_abs, one_pow] using hp.symm
  have h₁ : 0 ≤ 1 - r ^ 2 := by nlinarith
  change (0 < a ∧ ‖z‖ < r) ↔ √(1 - r ^ 2) < a
  constructor
  · rintro ⟨ha, h⟩
    have hs := (sq_lt_sq₀ (norm_nonneg z) hr.le).mpr h
    apply (sq_lt_sq₀ (Real.sqrt_nonneg _) ha.le).mp
    rw [Real.sq_sqrt h₁]
    linarith
  · intro h
    have ha := (Real.sqrt_nonneg _).trans_lt h
    refine ⟨ha, (sq_lt_sq₀ (norm_nonneg z) hr.le).mp ?_⟩
    have hh := (sq_lt_sq₀ (Real.sqrt_nonneg _) ha.le).mpr h
    rw [Real.sq_sqrt h₁] at hh
    linarith

theorem pole_mem_acousticSphericalCap (pole : UnitSphere) {r : ℝ} (hr : 0 < r) :
    (pole : Space) ∈ acousticSphericalCap pole r := by
  have h : ⟪(pole : Space), (pole : Space)⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, acousticUnitSphere_norm, one_pow]
  change 0 < ⟪(pole : Space), (pole : Space)⟫_ℝ ∧ ‖acousticCapTangent pole pole‖ < r
  simpa only [h, acousticCapTangent, one_smul, sub_self, norm_zero, zero_lt_one, true_and] using hr

private noncomputable def cutoffAcousticCapTangent (pole : UnitSphere) {r s : ℝ}
    (hr : 0 < r) (hrs : r < s) (y : Space) : Space :=
  radialCutoff hr hrs (acousticCapTangent pole y) • acousticCapTangent pole y

private theorem cutoffAcousticCapTangent_norm_lt (pole : UnitSphere) {r s : ℝ}
    (hr : 0 < r) (hrs : r < s) (y : Space) : ‖cutoffAcousticCapTangent pole hr hrs y‖ < s := by
  let u := acousticCapTangent pole y
  change ‖radialCutoff hr hrs u • u‖ < s
  by_cases hu : s ≤ ‖u‖
  · rw [radialCutoff_eq_zero hr hrs hu, zero_smul, norm_zero]
    exact hr.trans hrs
  · have hb := radialCutoff_mem_Icc hr hrs u
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hb.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hb.2).trans_lt (lt_of_not_ge hu)

/-- A smooth ambient map into a prescribed spherical cap that fixes the
smaller cap on the unit sphere. It cuts off the orthogonal tangent-plane
coordinate and then applies the positive hemisphere graph. -/
theorem exists_smooth_acousticSphericalCap_clamp (pole : UnitSphere) {r s : ℝ}
    (hr : 0 < r) (hrs : r < s) (hs : s < 1) :
    ∃ ρ : Space → UnitSphere, ContDiff ℝ ∞ (fun y => (ρ y : Space)) ∧
      (∀ y, (ρ y : Space) ∈ acousticSphericalCap pole s) ∧
      ∀ y : UnitSphere, (y : Space) ∈ acousticSphericalCap pole r → ρ y = y := by
  let z := cutoffAcousticCapTangent pole hr hrs
  have hz (y : Space) : ‖z y‖ < s := cutoffAcousticCapTangent_norm_lt pole hr hrs y
  have hzi (y : Space) : ⟪(pole : Space), z y⟫_ℝ = 0 := by
    simp [z, cutoffAcousticCapTangent, real_inner_smul_right, acousticCapTangent_inner]
  let a (y : Space) := √(1 - ‖z y‖ ^ 2)
  let q (y : Space) := a y • (pole : Space) + z y
  have ha (y : Space) : 0 < 1 - ‖z y‖ ^ 2 := by
    have h := (sq_lt_sq₀ (norm_nonneg (z y)) zero_le_one).mpr ((hz y).trans hs)
    linarith
  have hqa (y : Space) : ⟪(pole : Space), q y⟫_ℝ = a y := by
    simp [q, inner_add_right, real_inner_smul_right, hzi]
  have hqt (y : Space) : acousticCapTangent pole (q y) = z y := by
    rw [acousticCapTangent, hqa]
    exact add_sub_cancel_left _ _
  have hqn (y : Space) : ‖q y‖ = 1 := by
    have horth : ⟪a y • (pole : Space), z y⟫_ℝ = 0 := by rw [real_inner_smul_left, hzi, mul_zero]
    have hh := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
    simp only [norm_smul, Real.norm_eq_abs, acousticUnitSphere_norm, mul_one, ← pow_two] at hh
    change ‖q y‖ ^ 2 = |√(1 - ‖z y‖ ^ 2)| ^ 2 + ‖z y‖ ^ 2 at hh
    rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (ha y).le] at hh
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by change ‖q y‖ ^ 2 = 1 ^ 2; linarith)
  let ρ (y : Space) : UnitSphere := ⟨q y, by simpa only [mem_sphere, dist_zero_right] using hqn y⟩
  have hzc : ContDiff ℝ ∞ z :=
    ((contDiff_radialCutoff hr hrs).comp (acousticCapTangent_contDiff pole)).smul
      (acousticCapTangent_contDiff pole)
  have hac : ContDiff ℝ ∞ a :=
    (contDiff_const.sub ((contDiff_norm_sq ℝ).comp hzc)).sqrt (fun y => (ha y).ne')
  refine ⟨ρ, (hac.smul contDiff_const).add hzc, ?_, ?_⟩
  · intro y
    change 0 < ⟪(pole : Space), q y⟫_ℝ ∧ ‖acousticCapTangent pole (q y)‖ < s
    rw [hqa, hqt]
    exact ⟨Real.sqrt_pos.mpr (ha y), hz y⟩
  · intro y hy
    have hy' : 0 < ⟪(pole : Space), (y : Space)⟫_ℝ ∧ ‖acousticCapTangent pole y‖ < r := hy
    have hzy : z y = acousticCapTangent pole y := by
      simp only [z, cutoffAcousticCapTangent, radialCutoff_eq_one hr hrs hy'.2.le, one_smul]
    have hdecomp : ⟪(pole : Space), (y : Space)⟫_ℝ • (pole : Space) + acousticCapTangent pole y = y :=
      add_sub_cancel _ _
    have horth : ⟪⟪(pole : Space), (y : Space)⟫_ℝ • (pole : Space), acousticCapTangent pole y⟫_ℝ = 0 := by
      rw [real_inner_smul_left, acousticCapTangent_inner, mul_zero]
    have hh := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
    simp only [hdecomp, norm_smul, Real.norm_eq_abs, abs_of_pos hy'.1, acousticUnitSphere_norm, mul_one] at hh
    have hAy : a y = ⟪(pole : Space), (y : Space)⟫_ℝ := by
      show √(1 - ‖z y‖ ^ 2) = _
      rw [hzy, show 1 - ‖acousticCapTangent pole y‖ ^ 2 = ⟪(pole : Space), (y : Space)⟫_ℝ ^ 2 by nlinarith [hh]]
      exact Real.sqrt_sq hy'.1.le
    apply Subtype.ext
    change q y = y
    dsimp only [q]
    rw [hAy, hzy, hdecomp]

/-- The completed physical coefficients at a point, written with the
explicit direction used by the local physical frame. -/
noncomputable def finiteAcousticPhysicalPointCoefficients
    (mode : FiniteGraphNormalization) (ε α ℓ δ γ : ℝ) (p : FiniteAcousticPoint) (y : UnitSphere) :
    FiniteAcousticCoefficientTuple :=
  let jet := finiteAcousticPointJet mode ε γ p
  ((acousticOuterCompletedMass mode ε p.speed α ℓ p.height jet p.shear
    (Matrix.of p.frame) y : Fin 6 → Fin 6 → ℝ),
   fun j => (acousticOuterCompletedFlux mode ε p.speed α ℓ p.height jet p.shear
    (Matrix.of p.frame) y j : Fin 6 → Fin 6 → ℝ),
   (acousticOuterCompletedSecantLower mode ε p.speed α ℓ p.height δ γ jet p.prevFirst
    p.prevSecond p.shear (Matrix.of p.frame) y p.weightGrad p.weightTime p.connection :
    Fin 6 → Fin 6 → ℝ),
   acousticOuterSignedComparisonForcing mode ε p.speed
    (acousticOuterResidual α ℓ p.height δ p.prevFirst p.prevSecond))

private theorem finiteAcousticPointCoefficients_eq_physical
    (mode : FiniteGraphNormalization) (ε α ℓ δ γ : ℝ) (p : FiniteAcousticPoint) (y : UnitSphere)
    (hy : p.sphere = (y : Space)) :
    finiteAcousticPointCoefficients mode ε α ℓ δ γ p =
      finiteAcousticPhysicalPointCoefficients mode ε α ℓ δ γ p y :=
  finiteAcousticPointCoefficients_physical mode ε α ℓ δ γ p y hy

/-- Smooth periodic data on the larger ambient cap, with the physical
initial mass positive on its sphere section, give a pointwise physical
evolution on the smaller cap. The auxiliary global background is obtained
by precomposing with the sphere-valued clamp. -/
theorem exists_finiteAcousticNonlinearLocalSolution_on_cap
    (m : ℕ) (hm : 10 ≤ m) (mode : FiniteGraphNormalization) {ε : ℝ} (hε : ε ≠ 0)
    (α ℓ δ γ : ℝ) {J : ℝ} (Ω : ℝ × ℝ) (hJ : 4 ≤ J) (a : ℝ) (pole : UnitSphere) {r s : ℝ}
    (hr : 0 < r) (hrs : r < s) (hs : s < 1)
    (F : ℝ × Ambient → FiniteAcousticBackground)
    (hF : ContDiffOn ℝ ∞ F {p | p.2.2 ∈ acousticSphericalCap pole s})
    (hF₁ : ∀ (t v : ℝ) (y : UnitSphere), (y : Space) ∈ acousticSphericalCap pole s →
      Function.Periodic (fun u => F (t, ((u, v), y))) 1)
    (hF₂ : ∀ (t u : ℝ) (y : UnitSphere), (y : Space) ∈ acousticSphericalCap pole s →
      Function.Periodic (fun v => F (t, ((u, v), y))) 1)
    (f : Ambient → Fin 6 → ℝ)
    (hf : ContDiffOn ℝ ∞ f {p | p.2 ∈ acousticSphericalCap pole s})
    (hf₁ : ∀ (v : ℝ) (y : UnitSphere), (y : Space) ∈ acousticSphericalCap pole s →
      Function.Periodic (fun u => f ((u, v), y)) 1)
    (hf₂ : ∀ (u : ℝ) (y : UnitSphere), (y : Space) ∈ acousticSphericalCap pole s →
      Function.Periodic (fun v => f ((u, v), y)) 1)
    (hD : ∀ (θ : ℝ × ℝ) (y : UnitSphere), (y : Space) ∈ acousticSphericalCap pole s →
      (F (a, (θ, y)), f (θ, y)) ∈ finiteAcousticPointDomain mode ε α ℓ γ)
    (hy : ∀ (t : ℝ) (θ : ℝ × ℝ) (y : UnitSphere), (y : Space) ∈ acousticSphericalCap pole s →
      FiniteAcousticPoint.sphere (F (t, (θ, y)), (0 : Fin 6 → ℝ)) = (y : Space))
    {c : ℝ} (hc : 0 < c)
    (hM : ∀ (θ : ℝ × ℝ) (y : UnitSphere), (y : Space) ∈ acousticSphericalCap pole s →
      ∀ z : Fin 6 → ℝ, let p : FiniteAcousticPoint := (F (a, (θ, y)), f (θ, y))
      c * (∑ i, z i ^ 2) ≤ z ⬝ᵥ
        (acousticOuterCompletedMass mode ε p.speed α ℓ p.height
          (finiteAcousticPointJet mode ε γ p) p.shear (Matrix.of p.frame) y *ᵥ z)) :
    ∃ T > (0 : ℝ), ∃ (B : ℝ → C(X, FiniteAcousticBackground)) (g : C(X, Fin 6 → ℝ))
      (G : List Letter → ℝ → C(X, Fin 6 → ℝ)) (V : ℝ → C(X, Fin 6 → ℝ)),
      FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B a (a + T) (c / 4) (m - 5) g G V ∧
      (∀ (t : ℝ) (θ : ℝ × ℝ) (y : UnitSphere), (y : Space) ∈ acousticSphericalCap pole r →
        B t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) = F (t, (θ, y))) ∧
      (∀ (θ : ℝ × ℝ) (y : UnitSphere), (y : Space) ∈ acousticSphericalCap pole r →
        G [] a (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) = f (θ, y)) ∧
      ∀ t ∈ Icc a (a + T), ∀ (θ : ℝ × ℝ) (y : UnitSphere), (y : Space) ∈ acousticSphericalCap pole r →
        let x : X := (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y)
        let p : FiniteAcousticPoint := (F (t, (θ, y)), G [] t x)
        let C := finiteAcousticPhysicalPointCoefficients mode ε α ℓ δ γ p y
        p ∈ finiteAcousticPointDomain mode ε α ℓ γ ∧
        HasDerivWithinAt (fun u => G [] u x) (V t x) (Icc a (a + T)) t ∧
        (∀ z : Fin 6 → ℝ, (c / 4) * (∑ i, z i ^ 2) ≤ z ⬝ᵥ (Matrix.of C.1 *ᵥ z)) ∧
        (Matrix.of C.1 *ᵥ V t x) +
          (∑ j, Matrix.of (C.2.1 j) *ᵥ
            finiteAcousticClockDirections Ω (fun i => G [i] t x) j) =
          (Matrix.of C.2.2.1 *ᵥ G [] t x) + C.2.2.2 := by
  obtain ⟨ρ, hρ, hρs, hρr⟩ := exists_smooth_acousticSphericalCap_clamp pole hr hrs hs
  let F' (p : ℝ × Ambient) := F (p.1, (p.2.1, ρ p.2.2))
  let f' (p : Ambient) := f (p.1, ρ p.2)
  have hF' : ContDiff ℝ ∞ F' := hF.comp_contDiff
    (contDiff_fst.prodMk (contDiff_snd.fst.prodMk (hρ.comp contDiff_snd.snd))) (fun p => hρs p.2.2)
  have hf' : ContDiff ℝ ∞ f' :=
    hf.comp_contDiff (contDiff_fst.prodMk (hρ.comp contDiff_snd)) (fun p => hρs p.2)
  obtain ⟨B, hB⟩ := exists_finiteAcousticBackground_of_periodic F' hF'.continuous
    (fun t v y => hF₁ t v (ρ y) (hρs y)) (fun t u y => hF₂ t u (ρ y) (hρs y))
  obtain ⟨g, hg⟩ := exists_shiftedAcousticTrace_of_periodic f' hf'.continuous
    (fun v y => hf₁ v (ρ y) (hρs y)) (fun u y => hf₂ u (ρ y) (hρs y))
  have hD' (x : X) : (B a x, g x) ∈ finiteAcousticPointDomain mode ε α ℓ γ := by
    obtain ⟨⟨θ, y⟩, rfl⟩ := isOpenQuotientMap_traceCoverMap.surjective x
    exact (hB a θ y).symm ▸ (hg θ y).symm ▸ hD θ (ρ y) (hρs y)
  have hM' (x : X) (z : Fin 6 → ℝ) :
      c * (∑ i, z i ^ 2) ≤ z ⬝ᵥ (Matrix.of (finiteAcousticPointCoefficients mode ε α ℓ δ γ
        (B a x, g x)).1 *ᵥ z) := by
    obtain ⟨⟨θ, y⟩, rfl⟩ := isOpenQuotientMap_traceCoverMap.surjective x
    have hB' : B a (traceCoverMap (θ, y)) = F (a, (θ, ρ y)) := hB a θ y
    have hg' : g (traceCoverMap (θ, y)) = f (θ, ρ y) := hg θ y
    rw [hB', hg', finiteAcousticPointCoefficients_eq_physical mode ε α ℓ δ γ
      (F (a, (θ, ρ y)), f (θ, ρ y)) (ρ y) (hy a θ (ρ y) (hρs y))]
    exact hM θ (ρ y) (hρs y) z
  obtain ⟨T, hT, G, V, hsol⟩ :=
    exists_finiteAcousticNonlinearLocalSolution m hm mode hε α ℓ δ γ Ω hJ B F' hF' hB
      a g f' hf' hg hD' hc hM'
  have hRead (t : ℝ) (θ : ℝ × ℝ) (y : UnitSphere) (hy' : (y : Space) ∈ acousticSphericalCap pole r) :
      B t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) = F (t, (θ, y)) := by
    rw [hB t θ y]
    change F (t, (θ, ρ y)) = _
    rw [hρr y hy']
  refine ⟨T, hT, B, g, G, V, hsol, hRead, ?_, ?_⟩
  · intro θ y hy'
    rw [hsol.1, hg θ y]
    change f (θ, ρ y) = _
    rw [hρr y hy']
  · intro t ht θ y hy' x p C
    have hp : (B t x, G [] t x) = p := congrArg (fun q => (q, G [] t x)) (hRead t θ y hy')
    obtain ⟨hDer, hEq⟩ := hsol.2.2.2.2 t ht
    have hDom (x' : X) : (B t x', G [] t x') ∈ finiteAcousticPointDomain mode ε α ℓ γ := (hEq x').1
    let C' := finiteAcousticSectionCoefficientsOfPoint mode hε α ℓ δ γ ((B t).prodMk (G [] t))
    have hys : p.sphere = (y : Space) := hy t θ y ⟨hy'.1, hy'.2.trans hrs⟩
    have hCoeff : (C'.1 x, fun j => C'.2.1 j x, C'.2.2.1 x, C'.2.2.2 x) = C := by
      refine (finiteAcousticSectionCoefficientsOfPoint_apply mode hε α ℓ δ γ
        ((B t).prodMk (G [] t)) hDom x).trans ?_
      change finiteAcousticPointCoefficients mode ε α ℓ δ γ (B t x, G [] t x) = C
      rw [hp]
      exact finiteAcousticPointCoefficients_eq_physical mode ε α ℓ δ γ p y hys
    have hA : C'.1 x = C.1 := congrArg Prod.fst hCoeff
    have hFlux (j : Fin 4) : C'.2.1 j x = C.2.1 j :=
      congrArg (fun q : FiniteAcousticCoefficientTuple => q.2.1 j) hCoeff
    have hLower : C'.2.2.1 x = C.2.2.1 := congrArg (fun q : FiniteAcousticCoefficientTuple => q.2.2.1) hCoeff
    have hSrc : C'.2.2.2 x = C.2.2.2 := congrArg (fun q : FiniteAcousticCoefficientTuple => q.2.2.2) hCoeff
    let ev : C(X, Fin 6 → ℝ) →L[ℝ] (Fin 6 → ℝ) := ContinuousMap.evalCLM ℝ x
    refine ⟨hp ▸ hDom x, ev.hasFDerivAt.comp_hasDerivWithinAt t hDer, ?_, ?_⟩
    · rw [← hA]
      exact (hEq x).2.1
    · simp only [← hA, ← hFlux, ← hLower, ← hSrc]
      exact (hEq x).2.2

end NLW
