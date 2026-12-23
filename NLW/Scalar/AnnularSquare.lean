module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # Smooth real factors of two-component annular symbols -/

public section

open Set
open scoped ContDiff Matrix Matrix.Norms.Elementwise

namespace NLW

local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ

/-- The two-by-two upper triangular Cholesky factor, given by the leading pivot
and its Schur complement. -/
@[expose] noncomputable def cholesky2 (M : Mat) : Mat :=
  !![Real.sqrt (M 0 0), M 0 1 / Real.sqrt (M 0 0);
     0, Real.sqrt (M 1 1 - (M 0 1)^2 / M 0 0)]

private theorem quadratic_fin_two (M : Mat) (x : Fin 2 → ℝ) :
    star x ⬝ᵥ (M *ᵥ x) =
      x 0 * (M 0 0 * x 0 + M 0 1 * x 1) + x 1 * (M 1 0 * x 0 + M 1 1 * x 1) := by
  simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two]

private theorem quadratic_fin_two_split {M : Mat} (ha : M 0 0 ≠ 0)
    (hb : M 1 0 = M 0 1) (x : Fin 2 → ℝ) :
    star x ⬝ᵥ (M *ᵥ x) =
      M 0 0 * (x 0 + M 0 1 / M 0 0 * x 1)^2 +
        (M 1 1 - (M 0 1)^2 / M 0 0) * (x 1)^2 := by
  rw [quadratic_fin_two, hb]
  field_simp
  ring

/-- Sylvester's criterion in Schur-complement form for a real symmetric two-by-two matrix. -/
theorem posDef_fin_two_iff {M : Mat} (hM : M.IsSymm) :
    M.PosDef ↔ 0 < M 0 0 ∧ 0 < M 1 1 - (M 0 1)^2 / M 0 0 := by
  have hb : M 1 0 = M 0 1 := hM.apply 0 1
  constructor
  · intro h
    have hv : (![1, 0] : Fin 2 → ℝ) ≠ 0 := by
      intro he
      have := congrFun he 0
      simp at this
    have ha : 0 < M 0 0 := by
      have hp := h.dotProduct_mulVec_pos hv
      rw [quadratic_fin_two] at hp
      simpa using hp
    refine ⟨ha, ?_⟩
    have hw : (![-(M 0 1 / M 0 0), 1] : Fin 2 → ℝ) ≠ 0 := by
      intro he
      have := congrFun he 1
      simp at this
    have hp := h.dotProduct_mulVec_pos hw
    rw [quadratic_fin_two_split ha.ne' hb] at hp
    simpa using hp
  · rintro ⟨ha, hd⟩
    apply Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr hM)
    intro x hx
    rw [quadratic_fin_two_split ha.ne' hb]
    by_cases hx1 : x 1 = 0
    · have hx0 : x 0 ≠ 0 := by
        intro hx0
        apply hx
        funext i
        fin_cases i
        · exact hx0
        · exact hx1
      simpa [hx1] using mul_pos ha (sq_pos_of_ne_zero hx0)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg ha.le (sq_nonneg _))
        (mul_pos hd (sq_pos_of_ne_zero hx1))

/-- The Cholesky factor recovers a positive definite real matrix as a transpose square. -/
theorem transpose_cholesky2_mul_self {M : Mat} (hM : M.PosDef) :
    (cholesky2 M)ᵀ * cholesky2 M = M := by
  have hsym := hM.isHermitian.isSymm
  have hb : M 1 0 = M 0 1 := hsym.apply 0 1
  obtain ⟨ha, hd⟩ := (posDef_fin_two_iff hsym).mp hM
  have hs := (Real.sqrt_pos.2 ha).ne'
  have hs2 := Real.sq_sqrt ha.le
  have hd2 := Real.sq_sqrt hd.le
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cholesky2, Matrix.mul_apply, Fin.sum_univ_two, ← pow_two]
  · exact hs2
  · field_simp
  · rw [hb]
    field_simp
  · rw [div_pow, hs2, hd2]
    ring

section Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem contDiffOn_entry {M : E → Mat} {U : Set E} {n : ℕ∞ω}
    (hM : ContDiffOn ℝ n M U) (i j : Fin 2) :
    ContDiffOn ℝ n (fun x => M x i j) U :=
  contDiffOn_pi.mp (contDiffOn_pi.mp hM i) j

/-- The explicit factor is jointly smooth wherever the jointly smooth matrix field
is positive definite, with the same order of differentiability. -/
theorem contDiffOn_cholesky2 {M : E → Mat} {U : Set E} {n : ℕ∞ω}
    (hM : ContDiffOn ℝ n M U) (hpos : ∀ x ∈ U, (M x).PosDef) :
    ContDiffOn ℝ n (fun x => cholesky2 (M x)) U := by
  have hp x (hx : x ∈ U) := (posDef_fin_two_iff (hpos x hx).isHermitian.isSymm).mp (hpos x hx)
  have ha := contDiffOn_entry hM 0 0
  have hb := contDiffOn_entry hM 0 1
  have hd := contDiffOn_entry hM 1 1
  have hr := ha.sqrt fun x hx => (hp x hx).1.ne'
  have hs := (hd.sub ((hb.pow 2).div ha fun x hx => (hp x hx).1.ne')).sqrt
    fun x hx => (hp x hx).2.ne'
  apply contDiffOn_pi.mpr
  intro i
  apply contDiffOn_pi.mpr
  intro j
  fin_cases i <;> fin_cases j
  · exact hr
  · exact hb.div hr fun x hx => (Real.sqrt_pos.2 (hp x hx).1).ne'
  · exact contDiffOn_const
  · exact hs

/-- Every joint derivative of a smooth two-by-two symbol is bounded on a compact
subset of its open domain, in the operator norm on continuous multilinear maps. -/
theorem exists_bound_iteratedFDeriv_matrix {F : E → Mat} {U K : Set E}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hF : ContDiffOn ℝ ∞ F U) (j : ℕ) :
    ∃ C : ℝ, ∀ x ∈ K, ‖iteratedFDeriv ℝ j F x‖ ≤ C :=
  hK.exists_bound_of_continuousOn ((ContinuousOn.continuousOn_iteratedFDeriv hF hU (k := j) (by simp)).mono hKU)

/-- Multiplying the factor by a real cutoff gives the transpose square of the
localized symbol with the squared cutoff. -/
theorem transpose_smul_cholesky2_mul_self {M : Mat} (hM : M.PosDef) (χ : ℝ) :
    (χ • cholesky2 M)ᵀ * (χ • cholesky2 M) = χ^2 • M := by
  rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
    transpose_cholesky2_mul_self hM, smul_smul, pow_two]

/-- The cutoff Cholesky factor is smooth on the positivity domain. -/
theorem contDiffOn_localized_cholesky2 {M : E → Mat} {χ : E → ℝ} {U : Set E}
    (hM : ContDiffOn ℝ ∞ M U) (hχ : ContDiffOn ℝ ∞ χ U)
    (hpos : ∀ x ∈ U, (M x).PosDef) :
    ContDiffOn ℝ ∞ (fun x => χ x • cholesky2 (M x)) U :=
  hχ.smul (contDiffOn_cholesky2 hM hpos)

open scoped Topology

/-- A real compactly supported cutoff inside the positivity domain gives a globally
smooth Cholesky symbol, a pointwise square identity, and global bounds for every finite
range of joint derivative orders. -/
theorem localized_cholesky2_symbol {M : E → Mat} {χ : E → ℝ} {U : Set E}
    (hU : IsOpen U) (hM : ContDiffOn ℝ ∞ M U) (hχ : ContDiff ℝ ∞ χ)
    (hK : HasCompactSupport χ) (hKU : tsupport χ ⊆ U)
    (hpos : ∀ x ∈ U, (M x).PosDef) :
    let R := fun x => χ x • cholesky2 (M x)
    ContDiff ℝ ∞ R ∧ (∀ x, (R x)ᵀ * R x = (χ x)^2 • M x) ∧
      ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ j ≤ m, ∀ x, ‖iteratedFDeriv ℝ j R x‖ ≤ C := by
  dsimp only
  have hR : ContDiff ℝ ∞ (fun x => χ x • cholesky2 (M x)) := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ U
    · exact (contDiffOn_localized_cholesky2 hM hχ.contDiffOn hpos).contDiffAt (hU.mem_nhds hx)
    · have hz : χ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (hKU h))
      refine (contDiffAt_const (c := (0 : Mat))).congr_of_eventuallyEq ?_
      filter_upwards [hz] with y hy
      rw [show χ y = 0 from hy, zero_smul]
  have hRK : HasCompactSupport (fun x => χ x • cholesky2 (M x)) := by
    apply HasCompactSupport.of_support_subset_isCompact hK
    intro x hx
    apply subset_tsupport χ
    intro hzero
    exact hx (by simp [hzero])
  refine ⟨hR, ?_, hRK.exists_bound_iteratedFDeriv hR⟩
  intro x
  by_cases hx : x ∈ U
  · exact transpose_smul_cholesky2_mul_self (hpos x hx) (χ x)
  · have hz := image_eq_zero_of_notMem_tsupport (f := χ) (fun h => hx (hKU h))
    simp [hz]

end Smooth

section Positivity

variable {X : Type*} [TopologicalSpace X]

/-- Positive definiteness is a relatively open condition on continuous real symmetric
two-by-two matrices. -/
theorem isOpen_posDef_fin_two {M : X → Mat} {U : Set X}
    (hU : IsOpen U) (hM : ContinuousOn M U) (hsym : ∀ x ∈ U, (M x).IsSymm) :
    IsOpen {x | x ∈ U ∧ (M x).PosDef} := by
  have entry (i j : Fin 2) := continuousOn_pi.mp (continuousOn_pi.mp hM i) j
  let V := U ∩ (fun x => M x 0 0) ⁻¹' Ioi 0
  have hV : IsOpen V := (entry 0 0).isOpen_inter_preimage hU isOpen_Ioi
  have hVU : V ⊆ U := inter_subset_left
  have hs : ContinuousOn (fun x => M x 1 1 - (M x 0 1)^2 / M x 0 0) V :=
    ((entry 1 1).mono hVU).sub
      ((((entry 0 1).mono hVU).pow 2).div ((entry 0 0).mono hVU)
        fun x hx => (show 0 < M x 0 0 from hx.2).ne')
  convert hs.isOpen_inter_preimage hV (t := Ioi 0) isOpen_Ioi using 1
  ext x
  change x ∈ U ∧ (M x).PosDef ↔
    (x ∈ U ∧ 0 < M x 0 0) ∧ 0 < M x 1 1 - (M x 0 1)^2 / M x 0 0
  constructor
  · rintro ⟨hx, hp⟩
    obtain ⟨ha, hd⟩ := (posDef_fin_two_iff (hsym x hx)).mp hp
    exact ⟨⟨hx, ha⟩, hd⟩
  · rintro ⟨⟨hx, ha⟩, hd⟩
    exact ⟨hx, (posDef_fin_two_iff (hsym x hx)).mpr ⟨ha, hd⟩⟩

private theorem posDef_smul_identity {c : ℝ} (hc : 0 < c) :
    (c • (1 : Mat)).PosDef := by
  rw [posDef_fin_two_iff (Matrix.isSymm_one.smul c)]
  simpa [Matrix.smul_apply, Matrix.one_apply] using hc

/-- A lower bound by the identity implies a strict lower bound by any smaller
scalar multiple of the identity. -/
theorem posDef_sub_smul_one_of_sub_one_posSemidef {M : Mat}
    (hM : (M - 1).PosSemidef) {c : ℝ} (hc : c < 1) :
    (M - c • (1 : Mat)).PosDef := by
  have h := (posDef_smul_identity (sub_pos.mpr hc)).add_posSemidef hM
  rwa [add_comm, sub_smul, one_smul, sub_add_sub_cancel] at h

/-- If a continuous symmetric matrix is bounded below by the identity on a closed
interval times a compact set, it is strictly above any fixed smaller multiple of the
identity on a product neighborhood extending past both ends of the interval. -/
theorem exists_open_interval_posDef_fin_two {K : Set X} {a b c : ℝ}
    {M : ℝ × X → Mat} {U : Set (ℝ × X)}
    (hab : a ≤ b) (hc : c < 1) (hK : IsCompact K)
    (hU : IsOpen U) (hM : ContinuousOn M U) (hsym : ∀ x ∈ U, (M x).IsSymm)
    (hKU : Icc a b ×ˢ K ⊆ U)
    (hpos : ∀ x ∈ Icc a b ×ˢ K, (M x - 1).PosSemidef) :
    ∃ (a' b' : ℝ) (W : Set X), a' < a ∧ b < b' ∧ IsOpen W ∧ K ⊆ W ∧
      Ioo a' b' ×ˢ W ⊆ U ∧
      ∀ x ∈ Ioo a' b' ×ˢ W, (M x - c • (1 : Mat)).PosDef := by
  have hopen := isOpen_posDef_fin_two hU (hM.sub continuousOn_const)
    (fun x hx => (hsym x hx).sub (Matrix.isSymm_one.smul c))
  have hsub : Icc a b ×ˢ K ⊆ {x | x ∈ U ∧ (M x - c • (1 : Mat)).PosDef} :=
    fun x hx => ⟨hKU hx, posDef_sub_smul_one_of_sub_one_posSemidef (hpos x hx) hc⟩
  obtain ⟨V, W, hV, hW, hIV, hKW, hVW⟩ :=
    generalized_tube_lemma isCompact_Icc hK hopen hsub
  obtain ⟨a', ar, ⟨ha', har⟩, haV⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp (hV.mem_nhds (hIV ⟨le_rfl, hab⟩))
  obtain ⟨bl, b', ⟨hbl, hb'⟩, hbV⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp (hV.mem_nhds (hIV ⟨hab, le_rfl⟩))
  have hVV : Ioo a' b' ⊆ V := by
    intro t ht
    by_cases hta : t < a
    · exact haV ⟨ht.1, hta.trans har⟩
    by_cases hbt : b < t
    · exact hbV ⟨hbl.trans hbt, ht.2⟩
    exact hIV ⟨le_of_not_gt hta, le_of_not_gt hbt⟩
  refine ⟨a', b', W, ha', hb', hW, hKW, ?_, ?_⟩
  · exact fun _ hx => (hVW ⟨hVV hx.1, hx.2⟩).1
  · exact fun _ hx => (hVW ⟨hVV hx.1, hx.2⟩).2

end Positivity

section Annular

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The annular energy matrix, the left side of (9.21). The direction e selects the angle derivative
among all joint variables. -/
@[expose] noncomputable def annularEnergyMatrix (S A : E → Mat) (e : E) (x : E) : Mat :=
  fderiv ℝ S x e + (A x)ᵀ * S x + S x * A x - 1

private noncomputable def transposeCLM : Mat →L[ℝ] Mat :=
  LinearMap.toContinuousLinearMap (Matrix.transposeLinearEquiv (Fin 2) (Fin 2) ℝ ℝ).toLinearMap

private theorem contDiffOn_mat_mul {M N : E → Mat} {U : Set E}
    (hM : ContDiffOn ℝ ∞ M U) (hN : ContDiffOn ℝ ∞ N U) :
    ContDiffOn ℝ ∞ (fun x => M x * N x) U := by
  apply contDiffOn_pi.mpr
  intro i
  apply contDiffOn_pi.mpr
  intro j
  simpa only [Matrix.mul_apply, Fin.sum_univ_two] using
    ((contDiffOn_entry hM i 0).mul (contDiffOn_entry hN 0 j)).add
      ((contDiffOn_entry hM i 1).mul (contDiffOn_entry hN 1 j))

/-- The annular energy symbol is jointly smooth on an open domain where its two
matrix fields are jointly smooth. -/
theorem contDiffOn_annularEnergyMatrix {S A : E → Mat} {U : Set E} (e : E)
    (hU : IsOpen U) (hS : ContDiffOn ℝ ∞ S U) (hA : ContDiffOn ℝ ∞ A U) :
    ContDiffOn ℝ ∞ (annularEnergyMatrix S A e) U := by
  have hD : ContDiffOn ℝ ∞ (fun x => fderiv ℝ S x e) U :=
    (hS.fderiv_of_isOpen hU (m := ∞) (by simp)).clm_apply contDiffOn_const
  have hT : ContDiffOn ℝ ∞ (fun x => (A x)ᵀ) U :=
    transposeCLM.contDiff.comp_contDiffOn hA
  exact ((hD.add (contDiffOn_mat_mul hT hS)).add (contDiffOn_mat_mul hS hA)).sub contDiffOn_const

/-- The annular energy symbol is real symmetric on an open domain where the metric
field is real symmetric and differentiable. -/
theorem isSymm_annularEnergyMatrix {S A : E → Mat} {U : Set E} (e : E)
    (hU : IsOpen U) (hS : DifferentiableOn ℝ S U) (hsym : ∀ x ∈ U, (S x).IsSymm)
    {x : E} (hx : x ∈ U) :
    (annularEnergyMatrix S A e x).IsSymm := by
  have heq : (fun y => transposeCLM (S y)) =ᶠ[nhds x] S :=
    Filter.mem_of_superset (hU.mem_nhds hx) fun y hy => hsym y hy
  have hD : HasFDerivAt S (fderiv ℝ S x) x :=
    (hS.differentiableAt (hU.mem_nhds hx)).hasFDerivAt
  have hDT := (transposeCLM.hasFDerivAt.comp x hD).congr_of_eventuallyEq heq.symm
  have h := congrArg (fun L : E →L[ℝ] Mat => L e) hDT.fderiv
  have hprod : (S x * A x)ᵀ = (A x)ᵀ * S x := by
    rw [Matrix.transpose_mul, show (S x)ᵀ = S x from hsym x hx]
  change ((fderiv ℝ S x e + (A x)ᵀ * S x) + S x * A x - 1).IsSymm
  rw [add_assoc, ← hprod]
  exact ((show (fderiv ℝ S x e).IsSymm from h.symm).add
    (Matrix.isSymm_transpose_add_self _)).sub Matrix.isSymm_one

/-- The annular energy matrix (compare (9.21)) has a smooth real Cholesky factor on an open domain
where its quadratic form is bounded below by the identity. -/
theorem exists_smooth_annular_factor {S A : E → Mat} {U : Set E} (e : E)
    (hU : IsOpen U) (hS : ContDiffOn ℝ ∞ S U) (hA : ContDiffOn ℝ ∞ A U)
    (hpos : ∀ x ∈ U, (annularEnergyMatrix S A e x - 1).PosSemidef) :
    ∃ R : E → Mat, ContDiffOn ℝ ∞ R U ∧
      ∀ x ∈ U, (R x)ᵀ * R x = annularEnergyMatrix S A e x := by
  have hp x (hx : x ∈ U) : (annularEnergyMatrix S A e x).PosDef := by
    simpa only [zero_smul, sub_zero] using
      posDef_sub_smul_one_of_sub_one_posSemidef (hpos x hx) (show (0 : ℝ) < 1 from zero_lt_one)
  exact ⟨fun x => cholesky2 (annularEnergyMatrix S A e x),
    contDiffOn_cholesky2 (contDiffOn_annularEnergyMatrix e hU hS hA) hp,
    fun x hx => transpose_cholesky2_mul_self (hp x hx)⟩

/-- On a compact slab, the annular bound by the identity yields an open interval
past both endpoints, a strict lower bound by half the identity, and a jointly smooth
real factorization on the enlarged product. -/
theorem exists_open_interval_annular_factor {S A : ℝ × E → Mat} {U : Set (ℝ × E)}
    {K : Set E} {a b : ℝ} (e : ℝ × E)
    (hab : a ≤ b) (hK : IsCompact K) (hU : IsOpen U)
    (hS : ContDiffOn ℝ ∞ S U) (hA : ContDiffOn ℝ ∞ A U)
    (hsym : ∀ x ∈ U, (S x).IsSymm) (hKU : Icc a b ×ˢ K ⊆ U)
    (hpos : ∀ x ∈ Icc a b ×ˢ K, (annularEnergyMatrix S A e x - 1).PosSemidef) :
    ∃ (a' b' : ℝ) (W : Set E) (R : ℝ × E → Mat),
      a' < a ∧ b < b' ∧ IsOpen W ∧ K ⊆ W ∧ Ioo a' b' ×ˢ W ⊆ U ∧
      ContDiffOn ℝ ∞ R (Ioo a' b' ×ˢ W) ∧
      ∀ x ∈ Ioo a' b' ×ˢ W,
        (annularEnergyMatrix S A e x - (1/2 : ℝ) • (1 : Mat)).PosDef ∧
          (R x)ᵀ * R x = annularEnergyMatrix S A e x := by
  have hM := contDiffOn_annularEnergyMatrix e hU hS hA
  have hSymM x (hx : x ∈ U) :=
    isSymm_annularEnergyMatrix (A := A) e hU (hS.differentiableOn (by simp)) hsym hx
  obtain ⟨a', b', W, ha', hb', hW, hKW, hsub, hmargin⟩ :=
    exists_open_interval_posDef_fin_two hab (half_lt_self zero_lt_one) hK hU
      hM.continuousOn hSymM hKU hpos
  have hp x (hx : x ∈ Ioo a' b' ×ˢ W) : (annularEnergyMatrix S A e x).PosDef := by
    simpa only [sub_add_cancel] using
      (hmargin x hx).add (posDef_smul_identity (half_pos zero_lt_one))
  exact ⟨a', b', W, fun x => cholesky2 (annularEnergyMatrix S A e x),
    ha', hb', hW, hKW, hsub, contDiffOn_cholesky2 (hM.mono hsub) hp,
    fun x hx => ⟨hmargin x hx, transpose_cholesky2_mul_self (hp x hx)⟩⟩

end Annular

end NLW
