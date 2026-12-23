module

public import NLW.Acoustic.FiniteNonlinearLocalSolution
import all NLW.Acoustic.FiniteNonlinearUniqueness
import all NLW.Acoustic.FiniteNonlinearTrace
import NLW.Cauchy.CompactIntegral
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! # Disk energy for the finite acoustic Cauchy system

The localization uses a smooth approximation to the indicator of a superlevel
set of the spherical height. The normal symbol is taken in the actual
transverse generators of the finite system.
-/

public section

namespace NLW

open Filter Function MeasureTheory Set
open scoped BigOperators Matrix Topology ContDiff

local notation "X" => OuterTorus × UnitSphere
local notation "μ" => outerTransverseMeasure
local notation "Letter" => ShiftedAcousticTangentialLetter
local notation "Vec" => Fin 6 → ℝ
local notation "Mat" => Fin 6 → Fin 6 → ℝ
local notation "flow" => finiteAcousticTangentialFlow

local instance : CompactSpace UnitSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)

private theorem disk_integrable {f : X → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem disk_hasDerivAt_integral {a b t : ℝ} {f q : ℝ → X → ℝ}
    (ht : t ∈ Ioo a b)
    (hf : ContinuousOn (uncurry f) (Icc a b ×ˢ (univ : Set X)))
    (hq : ContinuousOn (uncurry q) (Icc a b ×ˢ (univ : Set X)))
    (hd : ∀ s ∈ Ioo a b, ∀ x, HasDerivAt (f · x) (q s x) s) :
    HasDerivAt (fun s ↦ ∫ x, f s x ∂μ) (∫ x, q t x ∂μ) t := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod (isCompact_univ : IsCompact (univ : Set X))).bddAbove_image hq.norm
  have hi (s : ℝ) (hs : s ∈ Ioo a b) : Integrable (f s) μ :=
    disk_integrable (continuousOn_univ.mp (hf.uncurry_left s (Ioo_subset_Icc_self hs)))
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ ↦ M)
    (Ioo_mem_nhds ht.1 ht.2) (eventually_of_mem (Ioo_mem_nhds ht.1 ht.2)
      fun s hs ↦ (hi s hs).aestronglyMeasurable)
    (hi t ht) (continuousOn_univ.mp (hq.uncurry_left t (Ioo_subset_Icc_self ht))).aestronglyMeasurable
    (Eventually.of_forall fun x s hs ↦ hM ⟨(s,x), ⟨Ioo_subset_Icc_self hs, mem_univ _⟩, rfl⟩)
    (integrable_const _) (Eventually.of_forall fun x s hs ↦ hd s hs x)).2

private theorem disk_integral_flow_deriv_zero {J : ℝ} (j : Letter) {f q : X → ℝ}
    (hf : Continuous f) (hq : Continuous q)
    (hd : ∀ s x, HasDerivAt (fun r ↦ f (flow J j r x)) (q (flow J j s x)) s) :
    (∫ x, q x ∂μ) = 0 := by
  have hφ := continuous_finiteAcousticTangentialFlow J j
  have hi := hasDerivAt_compact_integral («μ» := μ)
    (F := fun s x ↦ f (flow J j s x)) (F' := fun s x ↦ q (flow J j s x))
    (hf.comp hφ) (hq.comp hφ) hd 0
  have he (s : ℝ) : (∫ x, f (flow J j s x) ∂μ) = ∫ x, f x ∂μ := by
    have hp := measurePreserving_torusSphereTransform (shiftedAcousticTangentialPhase j s)
      (shiftedAcousticTangentialRotation J j s)
    have hm : AEStronglyMeasurable f (Measure.map (flow J j s) μ) := hf.aestronglyMeasurable
    exact (integral_map hp.measurable.aemeasurable hm).symm.trans (by rw [hp.map_eq])
  rw [show (fun s ↦ ∫ x, f (flow J j s x) ∂μ) = _ from funext he] at hi
  simpa only [finiteAcousticTangentialFlow_zero, ContinuousMap.id_apply] using
    hi.unique (hasDerivAt_const 0 (∫ x, f x ∂μ))

/-- Energy of a state in the actual six-component mass matrix. -/
noncomputable def finiteAcousticDiskDensity (M : Mat) (u : Vec) : ℝ :=
  u ⬝ᵥ (Matrix.of M *ᵥ u)

/-- The signed lateral contribution in height coordinates. The disk is
`height > H(t)`, so increasing `H` moves its boundary inward. -/
noncomputable def finiteAcousticDiskLateral (Ω : ℝ × ℝ)
    (C : FiniteAcousticSectionCoefficients) (x : X) (heightSpeed : ℝ)
    (dh : Letter → ℝ) (u : Vec) : ℝ :=
  (∑ j, dh j * finiteAcousticDiskDensity (finiteAcousticGeneratorFlux Ω C.2.1 j x) u) -
    heightSpeed * finiteAcousticDiskDensity (C.1 x) u

/-- Domains (Section 4.4): the actual normal symbol gives a nonpositive lateral term when the inward
speed dominates its upper quadratic-form bound relative to the mass. The height normal points
inwards; hence only an upper bound is required. -/
theorem finiteAcousticDiskLateral_nonpos_of_speed (Ω : ℝ × ℝ)
    (C : FiniteAcousticSectionCoefficients) (x : X) {speed H c : ℝ}
    (dh : Letter → ℝ) (u : Vec) (hc : 0 ≤ c) (hH : speed ≤ H)
    (hm : c * (∑ i, u i ^ 2) ≤ finiteAcousticDiskDensity (C.1 x) u)
    (hn : (∑ j, dh j * finiteAcousticDiskDensity (finiteAcousticGeneratorFlux Ω C.2.1 j x) u) ≤
      speed * finiteAcousticDiskDensity (C.1 x) u) :
    finiteAcousticDiskLateral Ω C x H dh u ≤ 0 :=
  sub_nonpos.mpr (hn.trans (mul_le_mul_of_nonneg_right hH
    ((mul_nonneg hc (Finset.sum_nonneg fun i _ ↦ sq_nonneg (u i))).trans hm)))

private theorem disk_pair_hasDerivAt {u : ℝ → Vec} {M : ℝ → Mat}
    {v : Vec} {N : Mat} {t : ℝ}
    (hu : HasDerivAt u v t) (hM : HasDerivAt M N t) :
    HasDerivAt (fun s ↦ finiteAcousticDiskDensity (M s) (u s))
      (v ⬝ᵥ (Matrix.of (M t) *ᵥ u t) +
        finiteAcousticDiskDensity N (u t) + u t ⬝ᵥ (Matrix.of (M t) *ᵥ v)) t := by
  have hu' (i : Fin 6) := (ContinuousLinearMap.proj i).hasFDerivAt.comp_hasDerivAt t hu
  have hM' (i j : Fin 6) := (ContinuousLinearMap.proj j).hasFDerivAt.comp_hasDerivAt t
    ((ContinuousLinearMap.proj i).hasFDerivAt.comp_hasDerivAt t hM)
  unfold finiteAcousticDiskDensity
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
  convert HasDerivAt.sum (u := Finset.univ) (fun i _ ↦
    HasDerivAt.sum (u := Finset.univ) (fun j _ ↦ (hu' i).mul ((hM' i j).mul (hu' j)))) using 1 <;> try rfl
  simp only [Function.comp_apply, Pi.mul_apply, ContinuousLinearMap.proj_apply]
  simp only [mul_add, Finset.sum_add_distrib]
  abel

private theorem disk_pair_symmetric {M : Mat} (hM : (Matrix.of M).IsSymm) (u v : Vec) :
    v ⬝ᵥ (Matrix.of M *ᵥ u) = u ⬝ᵥ (Matrix.of M *ᵥ v) := by
  rw [← Matrix.dotProduct_transpose_mulVec, hM.eq]

/-- Smooth inward cutoff of the disk defined by `height > H(t)`. -/
noncomputable def finiteAcousticDiskCutoff (k : ℕ) (H : ℝ → ℝ) (height : X → ℝ)
    (t : ℝ) (x : X) : ℝ := Real.smoothTransition ((k : ℝ) * (height x - H t))

private noncomputable def diskCutFactor (k : ℕ) (H : ℝ → ℝ) (height : X → ℝ)
    (t : ℝ) (x : X) : ℝ :=
  (k : ℝ) * deriv Real.smoothTransition ((k : ℝ) * (height x - H t))

private theorem disk_transition_deriv_zero {z : ℝ} (hz : z ≤ 0) :
    deriv Real.smoothTransition z = 0 := by
  have hc : Real.smoothTransition =ᶠ[𝓝[≤] z] fun _ ↦ 0 := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact Real.smoothTransition.zero_of_nonpos (hy.trans hz)
  have hd := ((Real.smoothTransition.contDiff (n := ⊤)).differentiable (by simp) z).hasDerivAt
  rw [← hd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic _),
    Filter.EventuallyEq.derivWithin_eq hc (Real.smoothTransition.zero_of_nonpos hz)]
  exact congrFun (derivWithin_zero (𝕜 := ℝ) (F := ℝ) _) _

private theorem diskCut_hasDerivAt {k : ℕ} {g : ℝ → ℝ} {u t : ℝ}
    (hg : HasDerivAt g u t) :
    HasDerivAt (fun s ↦ Real.smoothTransition ((k : ℝ) * g s))
      (((k : ℝ) * deriv Real.smoothTransition ((k : ℝ) * g t)) * u) t := by
  have hd : HasDerivAt Real.smoothTransition
      (deriv Real.smoothTransition ((k : ℝ) * g t)) ((k : ℝ) * g t) :=
    ((Real.smoothTransition.contDiff (n := ⊤)).differentiable (by simp)
      ((k : ℝ) * g t)).hasDerivAt
  have hc := hd.comp t (hg.const_mul (k : ℝ))
  exact hc.congr_deriv (by ring)

/-- Localization of a balance law in the actual torus/sphere generators.
The smooth disk cutoffs have a differential inequality, without requiring
second derivatives of the state or a boundary trace of its derivatives. -/
theorem finiteAcousticDisk_cutoff_energy {a b J K : ℝ} {H : ℝ → ℝ}
    (hH : ContDiff ℝ 1 H) {height : X → ℝ} (hh : Continuous height)
    {hx : Letter → X → ℝ} (hhx : ∀ j, Continuous (hx j))
    (hflow : ∀ j s x, HasDerivAt (fun r ↦ height (flow J j r x)) (hx j (flow J j s x)) s)
    {e q B : ℝ → X → ℝ} {p d : Letter → ℝ → X → ℝ}
    (he : ContinuousOn (uncurry e) (Icc a b ×ˢ (univ : Set X)))
    (hq : ContinuousOn (uncurry q) (Icc a b ×ˢ (univ : Set X)))
    (htime : ∀ t ∈ Ioo a b, ∀ x, HasDerivAt (e · x) (q t x) t)
    (hp : ∀ t ∈ Ioo a b, ∀ j, Continuous (p j t))
    (hd : ∀ t ∈ Ioo a b, ∀ j, Continuous (d j t))
    (hspace : ∀ t ∈ Ioo a b, ∀ j s x,
      HasDerivAt (fun r ↦ p j t (flow J j r x)) (d j t (flow J j s x)) s)
    (hbulk : ∀ t ∈ Ioo a b, ∀ x, q t x + ∑ j, d j t x ≤ K * e t x + B t x)
    (hB : ∀ t ∈ Ioo a b, Continuous (B t))
    (hspeed : ∀ t ∈ Ioo a b, ∀ x, H t < height x →
      ∑ j, hx j x * p j t x ≤ deriv H t * e t x)
    (k : ℕ) {t : ℝ} (ht : t ∈ Ioo a b) :
    let E := fun s ↦ ∫ x, finiteAcousticDiskCutoff k H height s x * e s x ∂μ
    HasDerivAt E (deriv E t) t ∧ deriv E t ≤ K * E t +
      ∫ x, finiteAcousticDiskCutoff k H height t x * B t x ∂μ := by
  let χ := finiteAcousticDiskCutoff k H height
  let ψ := diskCutFactor k H height
  let Q (s : ℝ) (x : X) := -(ψ s x * deriv H s) * e s x + χ s x * q s x
  let D (j : Letter) (x : X) := (ψ t x * hx j x) * p j t x + χ t x * d j t x
  have harg : Continuous (fun z : ℝ × X ↦ (k : ℝ) * (height z.2 - H z.1)) :=
    continuous_const.mul ((hh.comp continuous_snd).sub (hH.continuous.comp continuous_fst))
  have hχ : Continuous (uncurry χ) := Real.smoothTransition.continuous.comp harg
  have hψ : Continuous (uncurry ψ) := continuous_const.mul
    (((Real.smoothTransition.contDiff (n := ⊤)).continuous_deriv (by simp)).comp harg)
  have hQ : ContinuousOn (uncurry Q) (Icc a b ×ˢ (univ : Set X)) :=
    ((hψ.mul (hH.continuous_deriv_one.comp continuous_fst)).neg.continuousOn.mul he).add
      (hχ.continuousOn.mul hq)
  have hQa := disk_hasDerivAt_integral (f := fun s x ↦ χ s x * e s x) ht
    (hχ.continuousOn.mul he) hQ (fun s hs x ↦ by
    have h := diskCut_hasDerivAt (k := k)
      ((hasDerivAt_const s (height x)).sub (hH.differentiable one_ne_zero s).hasDerivAt)
    simpa only [Q, χ, ψ, finiteAcousticDiskCutoff, diskCutFactor, Pi.sub_apply, zero_sub, mul_neg, neg_mul] using
      h.fun_mul (htime s hs x))
  have hDc (j : Letter) : Continuous (D j) :=
    (((hψ.uncurry_left t).mul (hhx j)).mul (hp t ht j)).add
      ((hχ.uncurry_left t).mul (hd t ht j))
  have hDz (j : Letter) : (∫ x, D j x ∂μ) = 0 := by
    apply disk_integral_flow_deriv_zero j ((hχ.uncurry_left t).mul (hp t ht j)) (hDc j)
    intro s x
    have h := diskCut_hasDerivAt (k := k) ((hflow j s x).sub_const (H t))
    exact h.mul (hspace t ht j s x)
  have hsum : (∫ x, ∑ j, D j x ∂μ) = 0 := by
    rw [integral_finsetSum _ (fun j _ ↦ disk_integrable (hDc j))]
    simp only [hDz, Finset.sum_const_zero]
  have hiQ := disk_integrable (continuousOn_univ.mp (hQ.uncurry_left t (Ioo_subset_Icc_self ht)))
  have hiD := integrable_finsetSum (Finset.univ : Finset Letter) (fun j _ ↦ disk_integrable (hDc j))
  have hie := disk_integrable ((hχ.uncurry_left t).mul
    (continuousOn_univ.mp (he.uncurry_left t (Ioo_subset_Icc_self ht))))
  have hiB := disk_integrable ((hχ.uncurry_left t).mul (hB t ht))
  dsimp only
  change HasDerivAt (fun s ↦ ∫ x, χ s x * e s x ∂μ) _ t ∧ _
  rw [hQa.deriv]
  refine ⟨hQa, ?_⟩
  change (∫ x, Q t x ∂μ) ≤ K * (∫ x, (χ t * e t) x ∂μ) + ∫ x, (χ t * B t) x ∂μ
  rw [← integral_const_mul, ← integral_add (hie.const_mul K) hiB,
    ← add_zero (∫ x, Q t x ∂μ), ← hsum, ← integral_add hiQ hiD]
  apply integral_mono (hiQ.add hiD) ((hie.const_mul K).add hiB)
  intro x
  have hψ₀ : 0 ≤ ψ t x := mul_nonneg (Nat.cast_nonneg _) (Real.smoothTransition.monotone.deriv_nonneg)
  have hχ₀ : 0 ≤ χ t x := Real.smoothTransition.nonneg _
  have h1 := mul_le_mul_of_nonneg_left (hbulk t ht x) hχ₀
  have h2 : ψ t x * (∑ j, hx j x * p j t x) ≤ ψ t x * (deriv H t * e t x) := by
    by_cases h : H t < height x
    · exact mul_le_mul_of_nonneg_left (hspeed t ht x h) hψ₀
    · have hz : ψ t x = 0 := by
        dsimp only [ψ, diskCutFactor]
        rw [disk_transition_deriv_zero
          (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg k) (sub_nonpos.mpr (le_of_not_gt h))), mul_zero]
      rw [hz, zero_mul, zero_mul]
  change Q t x + (∑ j, D j x) ≤ K * (χ t x * e t x) + χ t x * B t x
  dsimp only [Q, D]
  simp_rw [mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  linarith only [h1, h2]

private theorem disk_continuousOn_eval {E : Type*} [NormedAddCommGroup E]
    {a b : ℝ} {f : ℝ → C(X, E)} (hf : ContinuousOn f (Icc a b)) :
    ContinuousOn (uncurry fun t x ↦ f t x) (Icc a b ×ˢ (univ : Set X)) :=
  continuous_eval.comp_continuousOn
    ((hf.comp (continuous_fst.continuousOn (s := Icc a b ×ˢ (univ : Set X)))
      (fun _ (h : _ ∈ Icc a b ×ˢ (univ : Set X)) ↦ h.1)).prodMk continuous_snd.continuousOn)

private theorem disk_generator_symmetric {C : FiniteAcousticSectionCoefficients} {Ω : ℝ × ℝ}
    {x : X} (h : ∀ j, (Matrix.of (C.2.1 j x)).IsSymm) (j : Letter) :
    (Matrix.of (finiteAcousticGeneratorFlux Ω C.2.1 j x)).IsSymm := by
  rcases j with j | j
  · fin_cases j
    · change (Matrix.of (finiteAcousticGeneratorFlux Ω C.2.1 (Sum.inl 0) x)).IsSymm
      rw [finiteAcousticGeneratorFlux_inl_zero]; exact (h 0).smul Ω.1
    · change (Matrix.of (finiteAcousticGeneratorFlux Ω C.2.1 (Sum.inl 1) x)).IsSymm
      rw [finiteAcousticGeneratorFlux_inl_one]; exact (h 0).smul Ω.2
  · rw [finiteAcousticGeneratorFlux_inr]; exact h j.succ

/-- Section 4.4, Domains: the acoustic evolution has the moving-disk energy inequality for every
smooth inward cutoff. The mass and normal symbol are those of the actual nonlinear coefficient
substitution. `M` bounds the quadratic form of the coefficient derivatives and the reaction term
together; the inhomogeneous forcing is retained as signed work. -/
theorem FiniteAcousticLocalEvolution.disk_cutoff_energy
    {mode : FiniteGraphNormalization} {ε : ℝ} {hε : ε ≠ 0} {α ℓ δ γ J : ℝ} {Ω : ℝ × ℝ}
    {B : ℝ → C(X, FiniteAcousticBackground)} {a b c : ℝ} {k : ℕ} {g : C(X, Vec)}
    {G : List Letter → ℝ → C(X, Vec)} {V : ℝ → C(X, Vec)}
    (hL : FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B a b c k g G V)
    (hk : 1 ≤ k) (hc : 0 < c) {M : ℝ} (hM : 0 ≤ M)
    {H speed : ℝ → ℝ} (hH : ContDiff ℝ 1 H)
    (hReach : ∀ t ∈ Ioo a b, speed t ≤ deriv H t)
    {height : X → ℝ} (hh : Continuous height)
    {hx : Letter → X → ℝ} (hhx : ∀ j, Continuous (hx j))
    (hflow : ∀ j s x, HasDerivAt (fun r ↦ height (flow J j r x)) (hx j (flow J j s x)) s) :
    let C (t : ℝ) := finiteAcousticSectionCoefficientsOfPoint mode hε α ℓ δ γ ((B t).prodMk (G [] t))
    let S (j : Letter) (t : ℝ) := finiteAcousticGeneratorFlux Ω (C t).2.1 j
    ∀ (At : ℝ → C(X, Mat)) (Sx : Letter → ℝ → C(X, Mat)),
    ContinuousOn (fun t ↦ (C t).1) (Icc a b) → ContinuousOn At (Icc a b) →
    (∀ t ∈ Ioo a b, ∀ x, HasDerivAt (fun s ↦ (C s).1 x) (At t x) t) →
    (∀ t ∈ Ioo a b, ∀ j s x, HasDerivAt (fun r ↦ S j t (flow J j r x))
      (Sx j t (flow J j s x)) s) →
    (∀ t ∈ Ioo a b, ∀ x z,
      finiteAcousticDiskDensity (At t x) z + (∑ j, finiteAcousticDiskDensity (Sx j t x) z) +
        2 * finiteAcousticDiskDensity ((C t).2.2.1 x) z ≤ M * ∑ i, z i ^ 2) →
    (∀ t ∈ Ioo a b, ∀ x, H t < height x → ∀ z,
      (∑ j, hx j x * finiteAcousticDiskDensity (S j t x) z) ≤
        speed t * finiteAcousticDiskDensity ((C t).1 x) z) →
    ∀ n t, t ∈ Ioo a b →
      let χ := finiteAcousticDiskCutoff n H height
      let E := fun s ↦ ∫ x, χ s x * finiteAcousticDiskDensity ((C s).1 x) (G [] s x) ∂μ
      HasDerivAt E (deriv E t) t ∧ deriv E t ≤ M / c * E t +
        ∫ x, χ t x * (2 * (G [] t x ⬝ᵥ (C t).2.2.2 x)) ∂μ := by
  intro C S At Sx hAc hAtc hAt hSx hbound hspeed n t ht
  let u := G []
  let pair (A : Mat) (v w : Vec) : ℝ := v ⬝ᵥ (Matrix.of A *ᵥ w)
  have hpcont : Continuous (fun p : Mat × Vec × Vec ↦ pair p.1 p.2.1 p.2.2) := by
    simp only [pair, dotProduct, Matrix.mulVec, Matrix.of_apply]
    fun_prop
  have hpc {A : ℝ × X → Mat} {v w : ℝ × X → Vec} {s : Set (ℝ × X)}
      (ha : ContinuousOn A s) (hv : ContinuousOn v s) (hw : ContinuousOn w s) :
      ContinuousOn (fun y ↦ pair (A y) (v y) (w y)) s :=
    hpcont.comp_continuousOn (ha.prodMk (hv.prodMk hw))
  have hu := disk_continuousOn_eval (hL.2.2.1 [] (Nat.zero_le k))
  have hv := disk_continuousOn_eval hL.2.1
  let e (s : ℝ) (x : X) := pair ((C s).1 x) (u s x) (u s x)
  let q (s : ℝ) (x : X) := pair (At s x) (u s x) (u s x) + 2 * pair ((C s).1 x) (u s x) (V s x)
  let p (j : Letter) (s : ℝ) (x : X) := pair (S j s x) (u s x) (u s x)
  let d (j : Letter) (s : ℝ) (x : X) := pair (Sx j s x) (u s x) (u s x) +
    2 * pair (S j s x) (u s x) (G [j] s x)
  let F (s : ℝ) (x : X) := 2 * (u s x ⬝ᵥ (C s).2.2.2 x)
  have hsym (s : ℝ) (hs : s ∈ Icc a b) (x : X) :
      (Matrix.of ((C s).1 x)).IsSymm ∧ ∀ j, (Matrix.of (S j s x)).IsSymm := by
    rw [show (C s).1 x = (finiteAcousticPointCoefficients mode ε α ℓ δ γ (B s x, u s x)).1 from
      congrArg Prod.fst (finiteAcousticSectionCoefficientsOfPoint_apply mode hε α ℓ δ γ _
        (fun y ↦ (hL.2.2.2.2 s hs).2 y |>.1) x)]
    have hp := finite_point_coefficients_symmetric mode ε α ℓ δ γ (B s x, u s x)
    refine ⟨hp.1, fun j ↦ disk_generator_symmetric (fun l ↦ ?_) j⟩
    rw [show (C s).2.1 l x = (finiteAcousticPointCoefficients mode ε α ℓ δ γ (B s x, u s x)).2.1 l from
      congrArg (fun z : Coefficients ↦ z.2.1 l)
        (finiteAcousticSectionCoefficientsOfPoint_apply mode hε α ℓ δ γ _
          (fun y ↦ (hL.2.2.2.2 s hs).2 y |>.1) x)]
    exact hp.2 l
  have htime (s : ℝ) (hs : s ∈ Ioo a b) (x : X) : HasDerivAt (e · x) (q s x) s := by
    have hd := ((hL.2.2.2.2 s (Ioo_subset_Icc_self hs)).1).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
    have he := disk_pair_hasDerivAt ((ContinuousMap.evalCLM ℝ x).hasFDerivAt.comp_hasDerivAt s hd)
      (hAt s hs x)
    exact he.congr_deriv (by
      rw [disk_pair_symmetric (hsym s (Ioo_subset_Icc_self hs) x).1]
      simp only [q, pair, u, finiteAcousticDiskDensity, ContinuousMap.evalCLM_apply, Function.comp_apply]
      ring)
  have hspace (s : ℝ) (hs : s ∈ Ioo a b) (j : Letter) (r : ℝ) (x : X) :
      HasDerivAt (fun l ↦ p j s (flow J j l x)) (d j s (flow J j r x)) r := by
    have hd := hL.2.2.2.1 s (Ioo_subset_Icc_self hs) [] hk j r
    have he := disk_pair_hasDerivAt ((ContinuousMap.evalCLM ℝ x).hasFDerivAt.comp_hasDerivAt r hd)
      (hSx s hs j r x)
    exact he.congr_deriv (by
      rw [disk_pair_symmetric ((hsym s (Ioo_subset_Icc_self hs) (flow J j r x)).2 j)]
      simp only [d, pair, u, finiteAcousticDiskDensity, ContinuousMap.evalCLM_apply, Function.comp_apply,
        ContinuousMap.comp_apply]
      ring)
  have hbulk (s : ℝ) (hs : s ∈ Ioo a b) (x : X) : q s x + ∑ j, d j s x ≤ M / c * e s x + F s x := by
    obtain ⟨_, hm, hP⟩ := (hL.2.2.2.2 s (Ioo_subset_Icc_self hs)).2 x
    change Matrix.of ((C s).1 x) *ᵥ V s x + _ = _ at hP
    rw [sum_physicalFlux_eq_generator Ω _ (fun j ↦ G [j] s x) x] at hP
    have heq := congrArg (fun y : Vec ↦ u s x ⬝ᵥ y) hP
    simp only [dotProduct_add, dotProduct_sum] at heq
    have h := mul_le_mul_of_nonneg_left (hm (u s x)) (div_nonneg hM hc.le)
    change M / c * (c * _) ≤ M / c * e s x at h
    rw [← mul_assoc, div_mul_cancel₀ _ hc.ne'] at h
    have hb := hbound s hs x (u s x)
    dsimp only [q, d, F, pair]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    dsimp only [finiteAcousticDiskDensity] at hb
    change _ + ∑ j, u s x ⬝ᵥ (Matrix.of (S j s x) *ᵥ G [j] s x) = _ at heq
    linarith only [heq, h, hb]
  have hq : ContinuousOn (uncurry q) (Icc a b ×ˢ (univ : Set X)) := (hpc (disk_continuousOn_eval hAtc) hu hu).add
    (continuousOn_const.mul (hpc (disk_continuousOn_eval hAc) hu hv))
  have hps (s : ℝ) (hs : s ∈ Ioo a b) (j : Letter) : Continuous (p j s) :=
    hpcont.comp ((S j s).continuous.prodMk ((u s).continuous.prodMk (u s).continuous))
  have hds (s : ℝ) (hs : s ∈ Ioo a b) (j : Letter) : Continuous (d j s) :=
    (hpcont.comp ((Sx j s).continuous.prodMk ((u s).continuous.prodMk (u s).continuous))).add
      (continuous_const.mul (hpcont.comp ((S j s).continuous.prodMk
        ((u s).continuous.prodMk (G [j] s).continuous))))
  refine finiteAcousticDisk_cutoff_energy (e := e) (q := q) (p := p) (d := d) (B := F) hH hh hhx hflow
    (hpc (disk_continuousOn_eval hAc) hu hu) hq htime hps hds hspace hbulk ?_ ?_ n ht
  · intro s _
    have hu₀ := (u s).continuous
    have hf₀ := (C s).2.2.2.continuous
    simp only [F, dotProduct]
    fun_prop
  · intro s hs x hx'
    exact sub_nonpos.mp (finiteAcousticDiskLateral_nonpos_of_speed Ω (C s) x (fun j ↦ hx j x) (u s x)
      hc.le (hReach s hs)
      ((hL.2.2.2.2 s (Ioo_subset_Icc_self hs)).2 x |>.2.1 (u s x)) (hspeed s hs x hx' (u s x)))

private theorem disk_gronwall {a b K F : ℝ} {E : ℝ → ℝ}
    (hE : ContinuousOn E (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt E (deriv E t) t ∧ deriv E t ≤ K * E t + F)
    {t : ℝ} (ht : t ∈ Icc a b) : E t ≤ gronwallBound (E a) K F (t - a) := by
  let D (s : ℝ) := gronwallBound (E a) K F (s - a)
  let R (s : ℝ) := Real.exp (-K * (s - a)) * (E s - D s)
  have hD (s : ℝ) : HasDerivAt D (K * D s + F) s := hasDerivAt_gronwallBound_shift _ _ _ _ _
  have hR : ContinuousOn R (Icc a b) :=
    (by fun_prop : Continuous (fun s : ℝ ↦ Real.exp (-K * (s - a)))).continuousOn.mul
      (hE.sub (fun s _ ↦ (hD s).continuousAt.continuousWithinAt))
  have hRd (s : ℝ) (hs : s ∈ Ioo a b) : HasDerivAt R
      (Real.exp (-K * (s - a)) * (deriv E s - K * E s - F)) s := by
    have hh := (((hasDerivAt_id s).sub_const a).const_mul (-K)).exp.fun_mul
      ((hd s hs).1.sub (hD s))
    exact hh.congr_deriv (by simp only [id_eq, mul_one, Pi.sub_apply]; ring)
  have hanti : AntitoneOn R (Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hR
    · rw [interior_Icc]
      exact fun s hs ↦ (hRd s hs).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro s hs
      rw [(hRd s hs).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith only [(hd s hs).2])
  have hRa : R a = 0 := by simp [R, D, gronwallBound_x0]
  have ht₀ := hanti (left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1
  rw [hRa] at ht₀
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right ht₀ (Real.exp_pos _))

private theorem disk_cutoff_continuousOn {a b : ℝ} {e : ℝ → X → ℝ}
    {H : ℝ → ℝ} {height : X → ℝ} (hH : Continuous H) (hh : Continuous height)
    (he : ContinuousOn (uncurry e) (Icc a b ×ˢ (univ : Set X))) (n : ℕ) :
    ContinuousOn (fun s ↦ ∫ x, finiteAcousticDiskCutoff n H height s x * e s x ∂μ) (Icc a b) := by
  have hχ : Continuous (uncurry (finiteAcousticDiskCutoff n H height)) :=
    Real.smoothTransition.continuous.comp (continuous_const.mul
      ((hh.comp continuous_snd).sub (hH.comp continuous_fst)))
  exact continuousOn_integral_of_compact_support isCompact_univ (hχ.continuousOn.mul he)
    (fun _ _ _ hx ↦ (hx (mem_univ _)).elim)

private theorem tendsto_disk_cutoff_integral {H : ℝ → ℝ} {height : X → ℝ}
    (hh : Continuous height) {e : X → ℝ} (he : Integrable e μ) (t : ℝ) :
    Tendsto (fun n : ℕ ↦ ∫ x, finiteAcousticDiskCutoff n H height t x * e x ∂μ) atTop
      (𝓝 (∫ x in {x | H t < height x}, e x ∂μ)) := by
  rw [← integral_indicator (measurableSet_lt measurable_const hh.measurable)]
  apply tendsto_integral_of_dominated_convergence (fun x ↦ ‖e x‖)
  · intro n
    exact (Real.smoothTransition.continuous.comp
      (continuous_const.mul (hh.sub continuous_const))).aestronglyMeasurable.mul he.aestronglyMeasurable
  · exact he.norm
  · intro n
    apply Eventually.of_forall
    intro x
    rw [finiteAcousticDiskCutoff, norm_mul, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)
  · apply Eventually.of_forall
    intro x
    by_cases hx : H t < height x
    · rw [indicator_of_mem (show x ∈ {x | H t < height x} from hx)]
      obtain ⟨n, hn⟩ := exists_nat_ge (1 / (height x - H t))
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop n] with m hm
      rw [finiteAcousticDiskCutoff, Real.smoothTransition.one_of_one_le
        ((div_le_iff₀ (sub_pos.mpr hx)).mp (hn.trans (Nat.cast_le.mpr hm))), one_mul]
    · rw [indicator_of_notMem (show x ∉ {x | H t < height x} from hx)]
      apply tendsto_const_nhds.congr'
      exact Eventually.of_forall fun n ↦ by
        change (0 : ℝ) = finiteAcousticDiskCutoff n H height t x * e x
        rw [finiteAcousticDiskCutoff, Real.smoothTransition.zero_of_nonpos
          (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (sub_nonpos.mpr (le_of_not_gt hx))), zero_mul]

/-- The sharp open-disk energy satisfies the Gronwall bound of the inward
cutoffs, with any common bound `F` on the integrated source work. -/
theorem finiteAcousticDisk_energy_le_gronwall {a b K F : ℝ} {e : ℝ → X → ℝ}
    {H : ℝ → ℝ} {height : X → ℝ} (hH : Continuous H) (hh : Continuous height)
    (he : ContinuousOn (uncurry e) (Icc a b ×ˢ (univ : Set X)))
    (hd : ∀ n : ℕ, ∀ t ∈ Ioo a b,
      let E := fun s ↦ ∫ x, finiteAcousticDiskCutoff n H height s x * e s x ∂μ
      HasDerivAt E (deriv E t) t ∧ deriv E t ≤ K * E t + F)
    {t : ℝ} (ht : t ∈ Icc a b) :
    (∫ x in {x | H t < height x}, e t x ∂μ) ≤
      gronwallBound (∫ x in {x | H a < height x}, e a x ∂μ) K F (t - a) := by
  have ha : a ∈ Icc a b := left_mem_Icc.mpr (ht.1.trans ht.2)
  have hi (s : ℝ) (hs : s ∈ Icc a b) :=
    disk_integrable (continuousOn_univ.mp (he.uncurry_left s hs))
  have hlim := tendsto_disk_cutoff_integral (H := H) hh (hi a ha) a
  have hc : Continuous (fun z ↦ gronwallBound z K F (t - a)) := by
    by_cases h : K = 0
    · simp only [h, gronwallBound_K0]; fun_prop
    · simp only [gronwallBound_of_K_ne_0 h]; fun_prop
  exact le_of_tendsto_of_tendsto (tendsto_disk_cutoff_integral hh (hi t ht) t)
    (hc.continuousAt.tendsto.comp hlim) (Eventually.of_forall fun n ↦
      disk_gronwall (disk_cutoff_continuousOn hH hh he n) (hd n) ht)

local instance : sphereProb.IsOpenPosMeasure := by
  unfold sphereProb
  apply Measure.isOpenPosMeasure_smul
  exact ENNReal.inv_ne_zero.mpr (measure_ne_top _ _)

local instance : outerTransverseMeasure.IsOpenPosMeasure := by
  unfold outerTransverseMeasure outerTorusMeasure
  infer_instance

/-- Finite propagation for the finite acoustic solution (Section 4.4, Domains): vanishing initial
data on the disk and vanishing source on the shrinking disks imply that the state is zero there.
Only first continuous transverse words are needed. -/
theorem FiniteAcousticLocalEvolution.eq_zero_on_shrinking_disk
    {mode : FiniteGraphNormalization} {ε : ℝ} {hε : ε ≠ 0} {α ℓ δ γ J : ℝ} {Ω : ℝ × ℝ}
    {B : ℝ → C(X, FiniteAcousticBackground)} {a b c : ℝ} {k : ℕ} {g : C(X, Vec)}
    {G : List Letter → ℝ → C(X, Vec)} {V : ℝ → C(X, Vec)}
    (hL : FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B a b c k g G V)
    (hk : 1 ≤ k) (hc : 0 < c) {M : ℝ} (hM : 0 ≤ M)
    {H speed : ℝ → ℝ} (hH : ContDiff ℝ 1 H)
    (hReach : ∀ t ∈ Ioo a b, speed t ≤ deriv H t)
    {height : X → ℝ} (hh : Continuous height)
    {hx : Letter → X → ℝ} (hhx : ∀ j, Continuous (hx j))
    (hflow : ∀ j s x, HasDerivAt (fun r ↦ height (flow J j r x)) (hx j (flow J j s x)) s) :
    let C (t : ℝ) := finiteAcousticSectionCoefficientsOfPoint mode hε α ℓ δ γ ((B t).prodMk (G [] t))
    let S (j : Letter) (t : ℝ) := finiteAcousticGeneratorFlux Ω (C t).2.1 j
    ∀ (At : ℝ → C(X, Mat)) (Sx : Letter → ℝ → C(X, Mat)),
    ContinuousOn (fun t ↦ (C t).1) (Icc a b) → ContinuousOn At (Icc a b) →
    (∀ t ∈ Ioo a b, ∀ x, HasDerivAt (fun s ↦ (C s).1 x) (At t x) t) →
    (∀ t ∈ Ioo a b, ∀ j s x, HasDerivAt (fun r ↦ S j t (flow J j r x))
      (Sx j t (flow J j s x)) s) →
    (∀ t ∈ Ioo a b, ∀ x z,
      finiteAcousticDiskDensity (At t x) z + (∑ j, finiteAcousticDiskDensity (Sx j t x) z) +
        2 * finiteAcousticDiskDensity ((C t).2.2.1 x) z ≤ M * ∑ i, z i ^ 2) →
    (∀ t ∈ Ioo a b, ∀ x, H t < height x → ∀ z,
      (∑ j, hx j x * finiteAcousticDiskDensity (S j t x) z) ≤
        speed t * finiteAcousticDiskDensity ((C t).1 x) z) →
    (∀ x, H a < height x → g x = 0) →
    (∀ t ∈ Ioo a b, ∀ x, H t < height x → (C t).2.2.2 x = 0) →
    ∀ t ∈ Icc a b, ∀ x, H t < height x → G [] t x = 0 := by
  intro C S At Sx hAc hAtc hAt hSx hb hn hinit hf t ht x hx'
  let χ := finiteAcousticDiskCutoff 1 H height
  let e (s : ℝ) (y : X) := finiteAcousticDiskDensity ((C s).1 y) (G [] s y)
  let E (s : ℝ) := ∫ y, χ s y * e s y ∂μ
  have hd (s : ℝ) (hs : s ∈ Ioo a b) : HasDerivAt E (deriv E s) s ∧
      deriv E s ≤ M / c * E s + 0 := by
    have he := hL.disk_cutoff_energy hk hc hM hH hReach hh hhx hflow At Sx hAc hAtc hAt hSx hb hn 1 s hs
    have hf₀ (y : X) : χ s y * (2 * (G [] s y ⬝ᵥ (C s).2.2.2 y)) = 0 := by
      by_cases hy : H s < height y
      · rw [hf s hs y hy, dotProduct_zero, mul_zero, mul_zero]
      · rw [show χ s y = 0 from Real.smoothTransition.zero_of_nonpos
          (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (sub_nonpos.mpr (le_of_not_gt hy))), zero_mul]
    dsimp only at he
    change HasDerivAt E (deriv E s) s ∧ deriv E s ≤ M / c * E s +
      (∫ y, χ s y * (2 * (G [] s y ⬝ᵥ (C s).2.2.2 y)) ∂μ) at he
    simpa only [hf₀, integral_zero] using he
  have hE₀ : E a = 0 := by
    have hz (y : X) : χ a y * e a y = 0 := by
      by_cases hy : H a < height y
      · have hv : G [] a y = 0 := hL.1 ▸ hinit y hy
        simp only [e, hv, finiteAcousticDiskDensity, zero_dotProduct, mul_zero]
      · rw [show χ a y = 0 from Real.smoothTransition.zero_of_nonpos
          (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (sub_nonpos.mpr (le_of_not_gt hy))), zero_mul]
    simp only [E, hz, integral_zero]
  have hcont : Continuous (fun p : Mat × Vec ↦ finiteAcousticDiskDensity p.1 p.2) := by
    simp only [finiteAcousticDiskDensity, dotProduct, Matrix.mulVec, Matrix.of_apply]
    fun_prop
  have hec : ContinuousOn (uncurry e) (Icc a b ×ˢ (univ : Set X)) :=
    hcont.comp_continuousOn ((disk_continuousOn_eval hAc).prodMk
      (disk_continuousOn_eval (hL.2.2.1 [] (Nat.zero_le k))))
  have hEt := disk_gronwall (disk_cutoff_continuousOn hH.continuous hh hec 1) hd ht
  change E t ≤ gronwallBound (E a) (M / c) 0 (t - a) at hEt
  rw [hE₀, gronwallBound_ε0_δ0] at hEt
  have hm (y : X) := ((hL.2.2.2.2 t ht).2 y).2.1 (G [] t y)
  have hχ : Continuous (χ t) := Real.smoothTransition.continuous.comp
    (continuous_const.mul (hh.sub continuous_const))
  have hc₀ := hχ.mul (continuousOn_univ.mp (hec.uncurry_left t ht))
  have hn₀ (y : X) : 0 ≤ χ t y * e t y := mul_nonneg (Real.smoothTransition.nonneg _)
    ((mul_nonneg hc.le (Finset.sum_nonneg fun i _ ↦ sq_nonneg (G [] t y i))).trans (hm y))
  have hz := le_antisymm hEt (integral_nonneg hn₀)
  have hae := (integral_eq_zero_iff_of_nonneg hn₀ (disk_integrable hc₀)).mp hz
  have hval : χ t x * e t x = 0 := congrFun ((hc₀.ae_eq_iff_eq μ continuous_zero).mp hae) x
  have hχpos : 0 < χ t x := Real.smoothTransition.pos_of_pos (mul_pos (by norm_num) (sub_pos.mpr hx'))
  have hsq : ∑ i, G [] t x i ^ 2 ≤ 0 :=
    nonpos_of_mul_nonpos_right ((hm x).trans (nonpos_of_mul_nonpos_right hval.le hχpos)) hc
  funext i
  have hi := (Finset.single_le_sum (fun j _ ↦ sq_nonneg (G [] t x j)) (Finset.mem_univ i)).trans hsq
  change G [] t x i = 0
  nlinarith only [hi]

/-- Height used for the northern projection chart. With threshold
`√(1-r²)`, the superlevel set is the disk of projected radius `r`. -/
def finiteAcousticNorthHeight (x : X) : ℝ := (x.2 : Space) 2

/-- The chart disk on the northern hemisphere, written in height coordinates. -/
theorem finiteAcousticNorthHeight_gt_iff {r : ℝ} (hr : 0 < r) (hr₁ : r < 1) (x : X) :
    Real.sqrt (1 - r ^ 2) < finiteAcousticNorthHeight x ↔
      0 < (x.2 : Space) 2 ∧ (x.2 : Space) 0 ^ 2 + (x.2 : Space) 1 ^ 2 < r ^ 2 := by
  let z : Space := x.2
  have hz : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp x.2.property
  have hz' := congrArg (· ^ 2) hz
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, one_pow] at hz'
  have hr' : 0 ≤ 1 - r ^ 2 := by nlinarith only [mul_pos (sub_pos.mpr hr₁) (show 0 < 1 + r by linarith)]
  have hsq := Real.sq_sqrt hr'
  have hnn := Real.sqrt_nonneg (1 - r ^ 2)
  change Real.sqrt (1 - r ^ 2) < z 2 ↔ 0 < z 2 ∧ z 0 ^ 2 + z 1 ^ 2 < r ^ 2
  constructor
  · intro h
    have hpos := hnn.trans_lt h
    have hh := (sq_lt_sq₀ hnn hpos.le).mpr h
    exact ⟨hpos, by linarith only [hz', hh, hsq]⟩
  · rintro ⟨hpos, hh⟩
    apply (sq_lt_sq₀ hnn hpos.le).mp
    linarith only [hz', hh, hsq]

/-- The northern height has continuous derivatives along the actual finite
acoustic generators, including along their full orbits. -/
theorem exists_finiteAcousticNorthHeight_flow_deriv (J : ℝ) :
    ∃ hx : Letter → X → ℝ, (∀ j, Continuous (hx j)) ∧
      ∀ j s x, HasDerivAt (fun r ↦ finiteAcousticNorthHeight (flow J j r x)) (hx j (flow J j s x)) s := by
  let f (q : TraceAmbient) : ℝ := q.2 2
  let L (j : Letter) (p : ℝ × TraceAmbient) := f (traceAmbientFlow J j p.1 p.2)
  let D (j : Letter) (q : TraceAmbient) := fderiv ℝ (L j) (0, q) (1, 0)
  have hL (j : Letter) : ContDiff ℝ ∞ (L j) := by
    let ev : Space →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 2
    have hf : ContDiff ℝ ∞ f := ev.contDiff.comp contDiff_snd
    exact hf.comp (contDiff_traceAmbientFlow J j)
  have hD (j : Letter) : Continuous (D j) :=
    (((hL j).continuous_fderiv (by simp)).comp (continuous_const.prodMk continuous_id)).clm_apply continuous_const
  let z (x : X) : TraceAmbient := (0, (x.2 : Space))
  have hz : Continuous z := continuous_const.prodMk (continuous_subtypeVal.comp continuous_snd)
  have hshift (j : Letter) (q : TraceAmbient) (s : ℝ) :
      HasDerivAt (fun r ↦ f (traceAmbientFlow J j r q))
        (D j (traceAmbientFlow J j s q)) s := by
    let q' := traceAmbientFlow J j s q
    have hd : HasDerivAt (fun r ↦ L j (r, q')) (D j q') 0 :=
      ((hL j).differentiable (by simp) (0, q')).hasFDerivAt.comp_hasDerivAt
        (f := fun r : ℝ ↦ (r, q')) 0
        ((hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const 0 q'))
    have hd' := HasDerivAt.comp_sub_const s s (show HasDerivAt (fun r ↦ L j (r, q')) (D j q') (s - s) by rwa [sub_self])
    apply hd'.congr_of_eventuallyEq
    exact Eventually.of_forall fun r ↦ by
      change f (traceAmbientFlow J j r q) = f (traceAmbientFlow J j (r - s) q')
      rw [← traceAmbientFlow_add, show s + (r - s) = r by ring]
  have hDdep (j : Letter) (q : TraceAmbient) : D j q = D j (0, q.2) := by
    have h1 := hshift j q 0
    have h2 := hshift j (0, q.2) 0
    rw [traceAmbientFlow_zero] at h1 h2
    exact h1.unique h2
  refine ⟨fun j x ↦ D j (z x), fun j ↦ (hD j).comp hz, fun j s x ↦ ?_⟩
  have hd := hshift j (z x) s
  rw [hDdep] at hd
  exact hd

private theorem disk_density_le_norm (A : Mat) (u : Vec) :
    finiteAcousticDiskDensity A u ≤ (36 * ‖A‖) * ∑ i, u i ^ 2 := by
  let U : ℝ := ∑ i, u i ^ 2
  have hU (i : Fin 6) : u i ^ 2 ≤ U :=
    Finset.single_le_sum (fun j _ ↦ sq_nonneg (u j)) (Finset.mem_univ i)
  have hij (i j : Fin 6) : |u i| * |u j| ≤ U := by
    nlinarith only [sq_nonneg (|u i| - |u j|), sq_abs (u i), sq_abs (u j), hU i, hU j]
  unfold finiteAcousticDiskDensity
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
  calc
    _ ≤ ∑ _i : Fin 6, ∑ _j : Fin 6, ‖A‖ * U := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      have hA : |A i j| ≤ ‖A‖ :=
        (Real.norm_eq_abs (A i j)) ▸ (norm_le_pi_norm (A i) j).trans (norm_le_pi_norm A i)
      rw [show u i * (A i j * u j) = A i j * (u i * u j) by ring]
      apply (le_abs_self _).trans
      rw [abs_mul, abs_mul]
      exact mul_le_mul hA (hij i j) (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (norm_nonneg _)
    _ = (36 * ‖A‖) * U := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    _ = _ := Finset.mul_sum ..

/-- The lower-order energy constant and the coefficient derivatives required
for disk localization exist for the actual finite solution, when the
background has continuous first time and flow derivatives. -/
theorem FiniteAcousticLocalEvolution.exists_disk_coefficient_bounds
    {mode : FiniteGraphNormalization} {ε : ℝ} {hε : ε ≠ 0} {α ℓ δ γ J : ℝ} {Ω : ℝ × ℝ}
    {B : ℝ → C(X, FiniteAcousticBackground)} {a b c : ℝ} {k : ℕ} {g : C(X, Vec)}
    {G : List Letter → ℝ → C(X, Vec)} {V : ℝ → C(X, Vec)}
    (hL : FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B a b c k g G V)
    (hk : 1 ≤ k) (hB : ContDiff ℝ 1 B)
    {Bx : Letter → ℝ → C(X, FiniteAcousticBackground)}
    (hBxc : ∀ j, ContinuousOn (Bx j) (Icc a b))
    (hBx : ∀ t ∈ Icc a b, ∀ j s x,
      HasDerivAt (fun r ↦ B t (flow J j r x)) (Bx j t (flow J j s x)) s) :
    let C (t : ℝ) := finiteAcousticSectionCoefficientsOfPoint mode hε α ℓ δ γ ((B t).prodMk (G [] t))
    let S (j : Letter) (t : ℝ) := finiteAcousticGeneratorFlux Ω (C t).2.1 j
    ∃ (At : ℝ → C(X, Mat)) (Sx : Letter → ℝ → C(X, Mat)) (M : ℝ),
      0 ≤ M ∧ ContinuousOn (fun t ↦ (C t).1) (Icc a b) ∧ ContinuousOn At (Icc a b) ∧
      (∀ t ∈ Ioo a b, ∀ x, HasDerivAt (fun s ↦ (C s).1 x) (At t x) t) ∧
      (∀ t ∈ Ioo a b, ∀ j s x, HasDerivAt (fun r ↦ S j t (flow J j r x))
        (Sx j t (flow J j s x)) s) ∧
      (∀ t ∈ Ioo a b, ∀ x z,
        finiteAcousticDiskDensity (At t x) z + (∑ j, finiteAcousticDiskDensity (Sx j t x) z) +
          2 * finiteAcousticDiskDensity ((C t).2.2.1 x) z ≤ M * ∑ i, z i ^ 2) := by
  intro C S
  let P (t : ℝ) := (B t).prodMk (G [] t)
  have hP := section_pair_continuousOn hB.continuous.continuousOn (hL.2.2.1 [] (Nat.zero_le k))
  have hdom (t : ℝ) (ht : t ∈ Icc a b) (x : X) := ((hL.2.2.2.2 t ht).2 x).1
  obtain ⟨F₀, hF₀, hread, _⟩ := extend_actual_coefficients mode hε α ℓ δ γ hP hP hdom hdom
  let F := expandAcousticPointCoefficients Ω ∘ F₀
  have hF : ContDiff ℝ 1 F := (contDiff_expandAcousticPointCoefficients Ω).comp hF₀
  have hread' (t : ℝ) (ht : t ∈ Icc a b) (x : X) :
      F (P t x) = ((C t).1 x, fun j ↦ S j t x, (C t).2.2.1 x, (C t).2.2.2 x) := by
    change expandAcousticPointCoefficients Ω (F₀ (P t x)) = _
    rw [hread t ht x]
    exact expandAcousticPointCoefficients_readback Ω (C t) x
  let PT (t : ℝ) := (deriv B t).prodMk (V t)
  let PX (j : Letter) (t : ℝ) := (Bx j t).prodMk (G [j] t)
  let f₀ (p : FiniteAcousticPoint) := (F p).1
  let fₓ (j : Letter) (p : FiniteAcousticPoint) := (F p).2.1 j
  let fL (p : FiniteAcousticPoint) := (F p).2.2.1
  have hf₀ : ContDiff ℝ 1 f₀ := hF.fst
  have hfₓ (j : Letter) : ContDiff ℝ 1 (fₓ j) := (contDiff_pi.mp hF.snd.fst) j
  have hfL : ContDiff ℝ 1 fL := hF.snd.snd.fst
  let mkD (f : FiniteAcousticPoint → Mat) (hf : ContDiff ℝ 1 f)
      (v : ℝ → C(X, FiniteAcousticPoint)) (s : ℝ) : C(X, Mat) :=
    continuousMapPointwiseApply
      ((⟨fderiv ℝ f, hf.continuous_fderiv one_ne_zero⟩ : C(FiniteAcousticPoint, FiniteAcousticPoint →L[ℝ] Mat)).comp (P s)) (v s)
  let At := mkD f₀ hf₀ PT
  let Sx (j : Letter) := mkD (fₓ j) (hfₓ j) (PX j)
  have hAtc : ContinuousOn At (Icc a b) :=
    postcomp_derivative_continuousOn hf₀ hP
      (section_pair_continuousOn (hB.continuous_deriv_one.continuousOn) hL.2.1)
  have hSxc (j : Letter) : ContinuousOn (Sx j) (Icc a b) :=
    postcomp_derivative_continuousOn (hfₓ j) hP
      (section_pair_continuousOn (hBxc j) (hL.2.2.1 [j] hk))
  have hCc {f : FiniteAcousticPoint → Mat} (hf : Continuous f) {g : ℝ → C(X, Mat)}
      (heq : ∀ t ∈ Icc a b, ∀ x, f (P t x) = g t x) : ContinuousOn g (Icc a b) := by
    apply ((ContinuousMap.continuous_postcomp (⟨f, hf⟩ : C(FiniteAcousticPoint, Mat))).comp_continuousOn hP).congr
    intro t ht
    ext x : 1
    exact (heq t ht x).symm
  have hAc := hCc hf₀.continuous (fun t ht x ↦ congrArg Prod.fst (hread' t ht x))
  have hLc := hCc hfL.continuous (fun t ht x ↦ congrArg (fun r : GeneratorCoefficients ↦ r.2.2.1) (hread' t ht x))
  obtain ⟨K, hK, hK'⟩ := continuousOn_norm_bounded hAtc
  obtain ⟨L, hL₀, hL'⟩ := continuousOn_norm_bounded hLc
  choose N hN hN' using fun j ↦ continuousOn_norm_bounded (hSxc j)
  refine ⟨At, Sx, 36 * K + (∑ j, 36 * N j) + 2 * (36 * L),
    by exact add_nonneg (add_nonneg (mul_nonneg (by norm_num) hK)
      (Finset.sum_nonneg fun j _ ↦ mul_nonneg (by norm_num) (hN j)))
        (mul_nonneg (by norm_num) (mul_nonneg (by norm_num) hL₀)), hAc, hAtc, ?_, ?_, ?_⟩
  · intro t ht x
    have hPT := section_pair_derivative (hB.differentiable one_ne_zero t).hasDerivAt
      ((hL.2.2.2.2 t (Ioo_subset_Icc_self ht)).1.hasDerivAt (Icc_mem_nhds ht.1 ht.2))
    have h := postcomp_derivative hf₀ hPT
    apply ((ContinuousMap.evalCLM ℝ x).hasFDerivAt.comp_hasDerivAt t h).congr_of_eventuallyEq
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
    exact (congrArg Prod.fst (hread' s hs x)).symm
  · intro t ht j s x
    have hs := Ioo_subset_Icc_self ht
    have hG := (ContinuousMap.evalCLM ℝ x).hasFDerivAt.comp_hasDerivAt s
      (hL.2.2.2.1 t hs [] hk j s)
    have h := ((hfₓ j).differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt s
      ((hBx t hs j s x).prodMk hG)
    simp only [Sx, mkD, continuousMapPointwiseApply_apply, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
    change HasDerivAt (fun r ↦ S j t (flow J j r x))
      (fderiv ℝ (fₓ j) (P t (flow J j s x)) (PX j t (flow J j s x))) s
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun r ↦
      (congrArg (fun z : GeneratorCoefficients ↦ z.2.1 j)
        (hread' t hs (flow J j r x))).symm)
  · intro t ht x z
    have ht' := Ioo_subset_Icc_self ht
    have hU : 0 ≤ ∑ i, z i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    have hentry (A : C(X, Mat)) (R : ℝ) (hR : ‖A‖ ≤ R) :
        finiteAcousticDiskDensity (A x) z ≤ (36 * R) * ∑ i, z i ^ 2 :=
      (disk_density_le_norm _ _).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ((ContinuousMap.norm_coe_le_norm A x).trans hR) (by norm_num)) hU)
    have hA := hentry (At t) K (hK' t ht')
    have hS := Finset.sum_le_sum (s := (Finset.univ : Finset Letter))
      (fun j _ ↦ hentry (Sx j t) (N j) (hN' j t ht'))
    have hL := hentry ((C t).2.2.1) L (hL' t ht')
    rw [← Finset.sum_mul] at hS
    linarith only [hA, hS, hL]

/-- The smooth ambient backgrounds used by the horizon theorem supply the
continuous flow derivatives required by the disk coefficient construction. -/
theorem exists_finiteAcousticBackground_disk_flow_deriv (J : ℝ)
    (B : ℝ → C(X, FiniteAcousticBackground))
    (F : ℝ × ((ℝ × ℝ) × Space) → FiniteAcousticBackground) (hF : ContDiff ℝ ∞ F)
    (hB : ∀ (t : ℝ) (θ : ℝ × ℝ) (y : UnitSphere),
      B t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) = F (t, (θ, y))) :
    ContDiff ℝ 1 B ∧ ∃ Bx : Letter → ℝ → C(X, FiniteAcousticBackground),
      (∀ j, Continuous (Bx j)) ∧ ∀ t j s x,
      HasDerivAt (fun r ↦ B t (flow J j r x)) (Bx j t (flow J j s x)) s := by
  obtain ⟨ht, hc, hd⟩ := finiteAcousticBackground_regular_of_ambient J B F hF hB
  let Bx (j : Letter) (t : ℝ) : C(X, FiniteAcousticBackground) :=
    ⟨finiteTrialWord J [j] (B t), (hc [j]).comp (continuous_const.prodMk continuous_id)⟩
  refine ⟨ht.of_le (by simp), Bx, fun j ↦ ContinuousMap.continuous_of_continuous_uncurry _ (hc [j]), ?_⟩
  intro t j s x
  have h0 (y : X) : HasDerivAt (fun r ↦ B t (flow J j r y)) (Bx j t y) 0 :=
    (hd t [] j y 0).hasDerivAt
  obtain ⟨p, rfl⟩ := isOpenQuotientMap_traceCoverMap.surjective x
  have hB' (q : TraceCover) : B t (traceCoverMap q) = F (t, traceCoverAmbient q) := hB t q.1 q.2
  have h (r : ℝ) : B t (flow J j r (traceCoverMap p)) =
      B t (flow J j (r - s) (flow J j s (traceCoverMap p))) := by
    change B t (traceFlow J j r (traceCoverMap p)) =
      B t (traceFlow J j (r - s) (traceFlow J j s (traceCoverMap p)))
    simp only [← traceCoverMap_flow, hB', traceCoverAmbient_flow, ← traceAmbientFlow_add]
    rw [show s + (r - s) = r by ring]
  have hh := HasDerivAt.comp_sub_const s s (show HasDerivAt _ _ (s - s) by
    rw [sub_self]; exact h0 (flow J j s (traceCoverMap p)))
  exact hh.congr_of_eventuallyEq (Eventually.of_forall h)

/-- A coefficient-norm upper bound on the inward normal speed. This estimate
is deliberately not optimized; the quadratic-form speed condition in the
energy theorem can instead use a sharper bound for the actual symbol. -/
theorem finiteAcousticDisk_normal_le_of_norm (Ω : ℝ × ℝ)
    (C : FiniteAcousticSectionCoefficients) (x : X) {c : ℝ} (hc : 0 < c)
    (dh : Letter → ℝ) (u : Vec)
    (hm : c * (∑ i, u i ^ 2) ≤ finiteAcousticDiskDensity (C.1 x) u) :
    (∑ j, dh j * finiteAcousticDiskDensity (finiteAcousticGeneratorFlux Ω C.2.1 j x) u) ≤
      ((∑ j, 36 * |dh j| * ‖finiteAcousticGeneratorFlux Ω C.2.1 j x‖) / c) *
        finiteAcousticDiskDensity (C.1 x) u := by
  let S (j : Letter) := finiteAcousticGeneratorFlux Ω C.2.1 j x
  let U : ℝ := ∑ i, u i ^ 2
  let N (j : Letter) := 36 * |dh j| * ‖S j‖
  have habs (A : Mat) : |finiteAcousticDiskDensity A u| ≤ (36 * ‖A‖) * U := by
    apply abs_le.mpr
    refine ⟨?_, disk_density_le_norm A u⟩
    have h := disk_density_le_norm (-A) u
    rw [norm_neg] at h
    change u ⬝ᵥ ((-Matrix.of A) *ᵥ u) ≤ (36 * ‖A‖) * U at h
    rw [Matrix.neg_mulVec, dotProduct_neg] at h
    exact neg_le.mp h
  have hN : 0 ≤ ∑ j, N j := Finset.sum_nonneg fun j _ ↦ by dsimp [N]; positivity
  change (∑ j, dh j * finiteAcousticDiskDensity (S j) u) ≤
    ((∑ j, N j) / c) * finiteAcousticDiskDensity (C.1 x) u
  calc
    _ ≤ ∑ j, N j * U := Finset.sum_le_sum fun j _ ↦ by
      apply (le_abs_self _).trans
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (habs (S j)) (abs_nonneg _)).trans_eq (by dsimp only [N]; ring)
    _ = ((∑ j, N j) / c) * (c * U) := by
      rw [← Finset.sum_mul, ← mul_assoc, div_mul_cancel₀ _ hc.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left hm (div_nonneg hN hc.le)

end NLW
