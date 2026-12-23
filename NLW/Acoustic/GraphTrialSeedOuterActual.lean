module

public import NLW.Acoustic.GraphTrialSeedFamilyAssembly
import all NLW.Acoustic.FinitePhysicalFrames
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Topology.Homeomorph.Lemmas

/-! # Fixed-height sections, hairy-ball obstruction, and scalar readout for the outer seed

The common background in the seed assembly has a frame row on the entire
sphere. Reading this row on a smooth fixed-height section reconstructs a
smooth unit tangent field on the two-sphere. By Milnor's volume-polynomial
proof of the hairy ball theorem, this implies that a `SeedAssemblyOuterSlab`
with positive cut parameter `0 < K` cannot exist. The scalar potential row
also gives the order-zero similarity readout when the two evolutions use
common height and reference functions.
-/

public section

noncomputable section

open MeasureTheory Polynomial Set
open scoped BigOperators ContDiff Pointwise Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Phys" => AcousticPhysicalSectionPoint
local notation "XO" => OuterTorus × UnitSphere
local notation "Vec" => Fin 6 → ℝ
local notation "Cover" => Angles × ℝ × Space
local notation "Torus[" L₁ "," L₂ "]" => (AddCircle L₁ × AddCircle L₂)

/-- A bracketed height in the outer continuation of Section 6.3 has a continuous section time on the
whole sphere at any fixed angle. -/
theorem exists_continuous_acoustic_height_section {a b K κ : ℝ}
    (hab : a < b) (height : Phys → ℝ) (hh : ContDiff ℝ ∞ height)
    (hspeed : ∀ x : Phys, fderiv ℝ height x (1, (0, 0), 0) ≠ 0)
    (θ : Angles) (ha : ∀ y : UnitSphere, K ≤ height (a, θ, y))
    (hb : ∀ y : UnitSphere, height (b, θ, y) ≤ -(1 / 4 : ℝ))
    (hκ : κ ∈ Ioo (-(1 / 4 : ℝ)) K) :
    ∃ s : UnitSphere → ℝ, Continuous s ∧
      ∀ y : UnitSphere, s y ∈ Ioo a b ∧ height (s y, θ, y) = κ := by
  classical
  have hex (y : UnitSphere) :=
    exists_mem_Ioo_acoustic_height_eq hab height hh.continuous θ y (ha y) (hb y) hκ
  have hinj (y : UnitSphere) :
      Function.Injective (fun t : ℝ ↦ height (t, θ, (y : Space))) := by
    let f (t : ℝ) := height (t, θ, (y : Space))
    have hd (t : ℝ) :
        HasDerivAt f (fderiv ℝ height (t, θ, y) (1, (0, 0), 0)) t :=
      ((hh.differentiable (by simp) (t, θ, (y : Space))).hasFDerivAt).comp_hasDerivAt t
        ((hasDerivAt_id' t).prodMk (hasDerivAt_const t (θ, (y : Space))))
    have hc : Continuous f := continuous_iff_continuousAt.mpr
      (fun t ↦ (hd t).continuousAt)
    have hnlt (u v : ℝ) (huv : u < v) (heq : f u = f v) : False := by
      obtain ⟨t, _, ht⟩ :=
        exists_hasDerivAt_eq_zero huv hc.continuousOn heq (fun t _ ↦ hd t)
      exact hspeed (t, θ, y) ht
    intro u v heq
    rcases lt_trichotomy u v with huv | huv | hvu
    · exact (hnlt u v huv heq).elim
    · exact huv
    · exact (hnlt v u hvu heq.symm).elim
  let Z : Set (ℝ × UnitSphere) :=
    {q | q.1 ∈ Icc a b ∧ height (q.1, θ, (q.2 : Space)) = κ}
  have hc : Continuous (fun q : ℝ × UnitSphere ↦ height (q.1, θ, (q.2 : Space))) :=
    hh.continuous.comp
      (continuous_fst.prodMk
        (continuous_const.prodMk (continuous_subtypeVal.comp continuous_snd)))
  have hprod : IsCompact (Icc a b ×ˢ (univ : Set UnitSphere)) :=
    isCompact_Icc.prod isCompact_univ
  have hZ : IsCompact Z := by
    have heq : (Icc a b ×ˢ (univ : Set UnitSphere)) ∩
        {q : ℝ × UnitSphere | height (q.1, θ, (q.2 : Space)) = κ} = Z := by
      ext q
      simp [Z]
    rw [← heq]
    exact hprod.inter_right (isClosed_eq hc continuous_const)
  let GraphTrialSeedOuterActualCompactLevel : CompactSpace Z :=
    isCompact_iff_compactSpace.mp hZ
  let π (q : Z) : UnitSphere := q.1.2
  have hπ : Function.Bijective π := by
    constructor
    · intro u v huv
      have hy : u.1.2 = v.1.2 := huv
      have hu : height (u.1.1, θ, (u.1.2 : Space)) = κ := u.2.2
      have hv : height (v.1.1, θ, (v.1.2 : Space)) = κ := v.2.2
      rw [← hy] at hv
      exact Subtype.ext (Prod.ext (hinj u.1.2 (hu.trans hv.symm)) hy)
    · intro y
      obtain ⟨t, ht, heq⟩ := hex y
      exact ⟨⟨(t, y), Ioo_subset_Icc_self ht, heq⟩, rfl⟩
  let e : Z ≃ UnitSphere := Equiv.ofBijective π hπ
  have he : Continuous (e : Z → UnitSphere) :=
    continuous_snd.comp continuous_subtypeVal
  refine ⟨fun y ↦ (e.symm y).1.1,
    (continuous_fst.comp continuous_subtypeVal).comp
      he.continuous_symm_of_equiv_compact_to_t2, ?_⟩
  intro y
  have hy : (e.symm y).1.2 = y := e.apply_symm_apply y
  have hheight : height ((e.symm y).1.1, θ, ((e.symm y).1.2 : Space)) = κ :=
    (e.symm y).2.2
  rw [hy] at hheight
  obtain ⟨t, ht, hty⟩ := hex y
  have heq : (e.symm y).1.1 = t := hinj y (hheight.trans hty.symm)
  refine ⟨?_, hheight⟩
  change (e.symm y).1.1 ∈ Ioo a b
  rw [heq]
  exact ht

private theorem exists_real_root_cubic {a₀ a₁ a₂ a₃ : ℝ} (h₃ : a₃ ≠ 0) :
    ∃ t : ℝ, a₀ + a₁ * t + a₂ * t ^ 2 + a₃ * t ^ 3 = 0 := by
  suffices ∀ b₀ b₁ b₂ b₃ : ℝ, 0 < b₃ →
      ∃ t : ℝ, b₀ + b₁ * t + b₂ * t ^ 2 + b₃ * t ^ 3 = 0 by
    rcases lt_or_gt_of_ne h₃ with hneg | hpos
    · obtain ⟨t, ht⟩ := this (-a₀) (-a₁) (-a₂) (-a₃) (by linarith only [hneg])
      exact ⟨t, by linarith only [ht]⟩
    · exact this a₀ a₁ a₂ a₃ hpos
  intro b₀ b₁ b₂ b₃ hb₃
  let R : ℝ := 1 + (|b₀| + |b₁| + |b₂|) / b₃
  have hR1 : 1 ≤ R := by
    have : 0 ≤ (|b₀| + |b₁| + |b₂|) / b₃ := by positivity
    linarith only [this]
  have hR_pos : 0 < R := lt_of_lt_of_le one_pos hR1
  have hdom : |b₀| + |b₁| + |b₂| < b₃ * R := by
    have hmul : b₃ * R = b₃ + (|b₀| + |b₁| + |b₂|) := by
      dsimp only [R]; field_simp
    linarith only [hmul, hb₃]
  have hlo : |b₀| + |b₁| * R + |b₂| * R ^ 2 < b₃ * R ^ 3 := by
    have hR2 : 1 ≤ R ^ 2 := by nlinarith only [hR1]
    have hRR2 : R ≤ R ^ 2 := by nlinarith only [hR1]
    have h1 : |b₀| ≤ |b₀| * R ^ 2 := le_mul_of_one_le_right (abs_nonneg b₀) hR2
    have h2 : |b₁| * R ≤ |b₁| * R ^ 2 := mul_le_mul_of_nonneg_left hRR2 (abs_nonneg b₁)
    have h3 : (|b₀| + |b₁| + |b₂|) * R ^ 2 < (b₃ * R) * R ^ 2 :=
      mul_lt_mul_of_pos_right hdom (by positivity)
    linarith only [h1, h2, h3]
  let f (t : ℝ) : ℝ := b₀ + b₁ * t + b₂ * t ^ 2 + b₃ * t ^ 3
  have hposR : 0 < f R := by
    have h0 := neg_abs_le b₀
    have h1 := mul_le_mul_of_nonneg_right (neg_abs_le b₁) hR_pos.le
    have h2 := mul_le_mul_of_nonneg_right (neg_abs_le b₂) (sq_nonneg R)
    dsimp only [f]
    linarith only [h0, h1, h2, hlo]
  have hnegR : f (-R) < 0 := by
    have h0 := le_abs_self b₀
    have h1 := mul_le_mul_of_nonneg_right (neg_abs_le b₁) hR_pos.le
    have h2 := mul_le_mul_of_nonneg_right (le_abs_self b₂) (sq_nonneg R)
    dsimp only [f]
    have hpow : (-R) ^ 2 = R ^ 2 ∧ (-R) ^ 3 = -(R ^ 3) := ⟨by ring, by ring⟩
    rw [hpow.1, hpow.2]
    linarith only [h0, h1, h2, hlo]
  have hc : Continuous f := by continuity
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc (by linarith only [hR_pos] : -R ≤ R)
    hc.continuousOn ⟨hnegR.le, hposR.le⟩
  exact ⟨t, ht⟩

private theorem no_real_cubic_sq_eq_one_add_sq_cube {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ)
    {c₀ c₁ c₂ c₃ : ℝ}
    (hp : ∀ t ∈ Icc 0 δ,
      c₀ + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3 = c * Real.sqrt ((1 + t ^ 2) ^ 3)) : False := by
  let p : ℝ[X] := C c₀ + C c₁ * X + C c₂ * X ^ 2 + C c₃ * X ^ 3
  let q : ℝ[X] := p ^ 2 - C (c ^ 2) * (1 + X ^ 2) ^ 3
  have hq_zero : ∀ t ∈ Icc 0 δ, q.eval t = 0 := by
    intro t ht
    have hpt : p.eval t = c * Real.sqrt ((1 + t ^ 2) ^ 3) := by
      simpa only [p, eval_add, eval_mul, eval_pow, eval_C, eval_X] using hp t ht
    have hnn : 0 ≤ (1 + t ^ 2) ^ 3 := by positivity
    simp only [q, eval_sub, eval_pow, eval_mul, eval_C, eval_add, eval_one, eval_X, hpt,
      mul_pow, Real.sq_sqrt hnn, sub_self]
  have hq : q = 0 := by
    by_contra hne
    have hsub : Icc 0 δ ⊆ (q.roots.toFinset : Set ℝ) := fun t ht ↦ by
      simp only [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hne, IsRoot.def]
      exact hq_zero t ht
    exact (Set.Icc_infinite hδ) ((q.roots.toFinset.finite_toSet).subset hsub)
  have heq : p ^ 2 = C (c ^ 2) * (1 + X ^ 2) ^ 3 := sub_eq_zero.mp hq
  have hrhs_deg : (C (c ^ 2) * (1 + X ^ 2) ^ 3).natDegree = 6 := by
    have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc.ne'
    have h1 : (1 + X ^ 2 : ℝ[X]).natDegree = 2 := by compute_degree!
    rw [natDegree_C_mul hc2, natDegree_pow, h1]
  have hp_deg : p.natDegree = 3 := by
    have h2 : (p ^ 2).natDegree = 2 * p.natDegree := natDegree_pow p 2
    rw [heq, hrhs_deg] at h2
    omega
  have hc₃_ne : c₃ ≠ 0 := by
    intro h0
    have hle : p.natDegree ≤ 2 := by
      have : p = C c₀ + C c₁ * X + C c₂ * X ^ 2 := by simp [p, h0]
      rw [this]
      compute_degree!
    omega
  obtain ⟨t₀, ht₀⟩ := exists_real_root_cubic (a₀ := c₀) (a₁ := c₁) (a₂ := c₂) hc₃_ne
  have h0 : q.eval t₀ = 0 := by rw [hq, eval_zero]
  have hp0 : p.eval t₀ = 0 := by
    simpa only [p, eval_add, eval_mul, eval_pow, eval_C, eval_X] using ht₀
  simp only [q, eval_sub, eval_pow, eval_mul, eval_C, eval_add, eval_one, eval_X,
    hp0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_sub,
    neg_eq_zero] at h0
  have hpos : 0 < c ^ 2 * (1 + t₀ ^ 2) ^ 3 := by positivity
  linarith only [h0, hpos]

private def spaceMatrix (B : Space →L[ℝ] Space) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ (B (EuclideanSpace.single j 1)) i

private theorem spaceMatrix_eq_toMatrix (B : Space →L[ℝ] Space) :
    spaceMatrix B = LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis B.toLinearMap := by
  ext i j
  simp [spaceMatrix, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply]

private def detPolyC1 (B : Space →L[ℝ] Space) : ℝ :=
  let M := spaceMatrix B
  M 0 0 + M 1 1 + M 2 2

private def detPolyC2 (B : Space →L[ℝ] Space) : ℝ :=
  let M := spaceMatrix B
  M 0 0 * M 1 1 + M 0 0 * M 2 2 + M 1 1 * M 2 2 -
    M 0 1 * M 1 0 - M 0 2 * M 2 0 - M 1 2 * M 2 1

private def detPolyC3 (B : Space →L[ℝ] Space) : ℝ :=
  (spaceMatrix B).det

private theorem det_one_add_smul_eq_cubic (B : Space →L[ℝ] Space) (t : ℝ) :
    LinearMap.det ((ContinuousLinearMap.id ℝ Space + t • B).toLinearMap) =
      1 + detPolyC1 B * t + detPolyC2 B * t ^ 2 + detPolyC3 B * t ^ 3 := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have hdet : LinearMap.det ((ContinuousLinearMap.id ℝ Space + t • B).toLinearMap) =
      ((1 : Matrix (Fin 3) (Fin 3) ℝ) + t • spaceMatrix B).det := by
    rw [← LinearMap.det_toMatrix b, spaceMatrix_eq_toMatrix]
    congr 1
    ext i j
    simp only [LinearMap.toMatrix_apply, Matrix.add_apply, Matrix.one_apply,
      Matrix.smul_apply, smul_eq_mul, b, ContinuousLinearMap.coe_coe,
      OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
      OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
    fin_cases i <;> fin_cases j <;> simp [EuclideanSpace.single]
  rw [hdet, Matrix.det_fin_three, detPolyC1, detPolyC2, detPolyC3, Matrix.det_fin_three]
  simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
    Fin.isValue, ↓reduceIte]
  norm_num
  ring

private def hermiteCutoff (t : ℝ) : ℝ :=
  if t ≤ 1 / 8 then 0 else if 1 / 4 ≤ t then 1 else (8 * t - 1) ^ 2 * (3 - 2 * (8 * t - 1))

private theorem hermiteCutoff_zero {t : ℝ} (ht : t ≤ 1 / 8) : hermiteCutoff t = 0 :=
  ite_eq_left ht

private theorem hermiteCutoff_one {t : ℝ} (ht : 1 / 4 ≤ t) : hermiteCutoff t = 1 := by
  unfold hermiteCutoff
  rw [ite_eq_right (by linarith only [ht]), ite_eq_left ht]

private theorem contDiff_hermiteCutoff : ContDiff ℝ 1 hermiteCutoff := by
  let dm (s : ℝ) : ℝ := 48 * (8 * s - 1) * (2 - 8 * s)
  have hdm_cont : Continuous dm := by
    dsimp only [dm]
    fun_prop
  let d (t : ℝ) : ℝ :=
    if t ≤ 1 / 8 then 0 else if 1 / 4 ≤ t then 0 else dm t
  have hd_mid (t : ℝ) :
      HasDerivAt (fun s : ℝ ↦ (8 * s - 1) ^ 2 * (3 - 2 * (8 * s - 1))) (dm t) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ 8 * s - 1) 8 t := by
      have := ((hasDerivAt_id' t).const_mul (8 : ℝ)).sub_const 1
      simpa only [mul_one] using this
    have h2 : HasDerivAt (fun s : ℝ ↦ (8 * s - 1) * (8 * s - 1))
        (8 * (8 * t - 1) + (8 * t - 1) * 8) t := h1.mul h1
    have h3 : HasDerivAt (fun s : ℝ ↦ 3 - 2 * (8 * s - 1)) (0 - 2 * 8) t :=
      (hasDerivAt_const t (3 : ℝ)).sub (h1.const_mul (2 : ℝ))
    have hfeq : (fun s : ℝ ↦ (8 * s - 1) ^ 2 * (3 - 2 * (8 * s - 1))) =
        fun s : ℝ ↦ ((8 * s - 1) * (8 * s - 1)) * (3 - 2 * (8 * s - 1)) := by
      funext s; ring
    rw [hfeq]
    convert h2.mul h3 using 1
    dsimp only [dm]; ring
  have hhas (t : ℝ) : HasDerivAt hermiteCutoff (d t) t := by
    by_cases h1 : t < 1 / 8
    · have hev : hermiteCutoff =ᶠ[𝓝 t] 0 := by
        filter_upwards [isOpen_Iio.mem_nhds h1] with s hs
        exact hermiteCutoff_zero hs.le
      rw [show d t = 0 from ite_eq_left h1.le]
      exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
    · by_cases h2 : t = 1 / 8
      · subst h2
        rw [show d (1 / 8) = 0 from ite_eq_left le_rfl]
        have hleft : HasDerivWithinAt hermiteCutoff 0 (Iic (1 / 8)) (1 / 8) :=
          (hasDerivWithinAt_const (1 / 8) (Iic (1 / 8)) (0 : ℝ)).congr
            (fun s hs ↦ hermiteCutoff_zero hs) (hermiteCutoff_zero le_rfl)
        have hright : HasDerivWithinAt hermiteCutoff 0 (Ici (1 / 8)) (1 / 8) := by
          have hmid := (hd_mid (1 / 8)).hasDerivWithinAt (s := Ici (1 / 8))
          rw [show dm (1 / 8) = 0 by dsimp only [dm]; norm_num] at hmid
          refine hmid.congr_of_eventuallyEq ?_ (by rw [hermiteCutoff_zero le_rfl]; norm_num)
          filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (1 / 8 : ℝ) < 1 / 4)),
            self_mem_nhdsWithin] with s hs1 hs2
          by_cases hs : s = 1 / 8
          · subst hs; rw [hermiteCutoff_zero le_rfl]; norm_num
          · have hgt : ¬ s ≤ 1 / 8 := not_le.mpr (lt_of_le_of_ne hs2 (Ne.symm hs))
            unfold hermiteCutoff
            rw [ite_eq_right hgt, ite_eq_right (not_le.mpr hs1)]
        have hu : Iic (1 / 8 : ℝ) ∪ Ici (1 / 8) = univ := Iic_union_Ici
        exact hasDerivWithinAt_univ.mp (hu ▸ hleft.union hright)
      · by_cases h3 : t < 1 / 4
        · have hgt : 1 / 8 < t := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)
          have hev : hermiteCutoff =ᶠ[𝓝 t]
              fun s : ℝ ↦ (8 * s - 1) ^ 2 * (3 - 2 * (8 * s - 1)) := by
            filter_upwards [isOpen_Ioo.mem_nhds ⟨hgt, h3⟩] with s hs
            unfold hermiteCutoff
            rw [ite_eq_right (not_le.mpr hs.1), ite_eq_right (not_le.mpr hs.2)]
          rw [show d t = dm t by
            dsimp only [d]; rw [ite_eq_right (not_le.mpr hgt), ite_eq_right (not_le.mpr h3)]]
          exact (hd_mid t).congr_of_eventuallyEq hev
        · by_cases h4 : t = 1 / 4
          · subst h4
            rw [show d (1 / 4) = 0 by
              dsimp only [d]; rw [ite_eq_right (by norm_num), ite_eq_left le_rfl]]
            have hright : HasDerivWithinAt hermiteCutoff 0 (Ici (1 / 4)) (1 / 4) :=
              (hasDerivWithinAt_const (1 / 4) (Ici (1 / 4)) (1 : ℝ)).congr
                (fun s hs ↦ hermiteCutoff_one hs) (hermiteCutoff_one le_rfl)
            have hleft : HasDerivWithinAt hermiteCutoff 0 (Iic (1 / 4)) (1 / 4) := by
              have hmid := (hd_mid (1 / 4)).hasDerivWithinAt (s := Iic (1 / 4))
              rw [show dm (1 / 4) = 0 by dsimp only [dm]; norm_num] at hmid
              refine hmid.congr_of_eventuallyEq ?_ (by rw [hermiteCutoff_one le_rfl]; norm_num)
              filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (1 / 8 : ℝ) < 1 / 4)),
                self_mem_nhdsWithin] with s hs1 hs2
              by_cases hs : s = 1 / 4
              · subst hs; rw [hermiteCutoff_one le_rfl]; norm_num
              · have hlt : ¬ 1 / 4 ≤ s := not_le.mpr (lt_of_le_of_ne hs2 hs)
                unfold hermiteCutoff
                rw [ite_eq_right (not_le.mpr hs1), ite_eq_right hlt]
            have hu : Iic (1 / 4 : ℝ) ∪ Ici (1 / 4) = univ := Iic_union_Ici
            exact hasDerivWithinAt_univ.mp (hu ▸ hleft.union hright)
          · have hgt : 1 / 4 < t := lt_of_le_of_ne (not_lt.mp h3) (Ne.symm h4)
            have hev : hermiteCutoff =ᶠ[𝓝 t] 1 := by
              filter_upwards [isOpen_Ioi.mem_nhds hgt] with s hs
              exact hermiteCutoff_one hs.le
            rw [show d t = 0 by
              dsimp only [d]
              rw [ite_eq_right (by linarith only [hgt]), ite_eq_left hgt.le]]
            exact (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq hev
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (hhas t).differentiableAt, ?_⟩
  have heq : deriv hermiteCutoff = d := funext fun t ↦ (hhas t).deriv
  rw [heq]
  refine continuous_iff_continuousAt.mpr fun t ↦ ?_
  by_cases h1 : t < 1 / 8
  · exact (continuousAt_const (y := (0 : ℝ))).congr (by
      filter_upwards [isOpen_Iio.mem_nhds h1] with s hs
      exact (ite_eq_left hs.le).symm)
  · by_cases h2 : t = 1 / 8
    · subst h2
      have hleft : ContinuousWithinAt d (Iic (1 / 8)) (1 / 8) :=
        continuousWithinAt_const.congr
          (fun s hs ↦ ite_eq_left hs) (ite_eq_left le_rfl)
      have hright : ContinuousWithinAt d (Ici (1 / 8)) (1 / 8) := by
        refine hdm_cont.continuousAt.continuousWithinAt.congr_of_eventuallyEq ?_
          (by dsimp only [d, dm]; rw [ite_eq_left le_rfl]; norm_num)
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (1 / 8 : ℝ) < 1 / 4)),
          self_mem_nhdsWithin] with s hs1 hs2
        by_cases hs : s = 1 / 8
        · subst hs; dsimp only [d, dm]; rw [ite_eq_left le_rfl]; norm_num
        · dsimp only [d]
          rw [ite_eq_right (not_le.mpr (lt_of_le_of_ne hs2 (Ne.symm hs))),
            ite_eq_right (not_le.mpr hs1)]
      change Filter.Tendsto d (𝓝 (1 / 8)) (𝓝 (d (1 / 8)))
      simpa only [Iic_union_Ici, ContinuousWithinAt, nhdsWithin_univ] using hleft.union hright
    · by_cases h3 : t < 1 / 4
      · have hgt : 1 / 8 < t := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)
        exact hdm_cont.continuousAt.congr (by
          filter_upwards [isOpen_Ioo.mem_nhds ⟨hgt, h3⟩] with s hs
          dsimp only [d]
          rw [ite_eq_right (not_le.mpr hs.1), ite_eq_right (not_le.mpr hs.2)])
      · by_cases h4 : t = 1 / 4
        · subst h4
          have hd4 : d (1 / 4) = 0 := by
            dsimp only [d]; rw [ite_eq_right (by norm_num), ite_eq_left le_rfl]
          have hright : ContinuousWithinAt d (Ici (1 / 4)) (1 / 4) :=
            continuousWithinAt_const.congr
              (fun s hs ↦ by
                have hle : 1 / 4 ≤ s := hs
                dsimp only [d]
                rw [ite_eq_right (by linarith only [hle]), ite_eq_left hle]) hd4
          have hleft : ContinuousWithinAt d (Iic (1 / 4)) (1 / 4) := by
            refine hdm_cont.continuousAt.continuousWithinAt.congr_of_eventuallyEq ?_
              (by rw [hd4]; dsimp only [dm]; norm_num)
            filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (1 / 8 : ℝ) < 1 / 4)),
              self_mem_nhdsWithin] with s hs1 hs2
            by_cases hs : s = 1 / 4
            · subst hs; rw [hd4]; dsimp only [dm]; norm_num
            · dsimp only [d]
              rw [ite_eq_right (not_le.mpr hs1),
                ite_eq_right (not_le.mpr (lt_of_le_of_ne hs2 hs))]
          change Filter.Tendsto d (𝓝 (1 / 4)) (𝓝 (d (1 / 4)))
          simpa only [Iic_union_Ici, ContinuousWithinAt, nhdsWithin_univ] using hleft.union hright
        · have hgt : 1 / 4 < t := lt_of_le_of_ne (not_lt.mp h3) (Ne.symm h4)
          exact (continuousAt_const (y := (0 : ℝ))).congr (by
            filter_upwards [isOpen_Ioi.mem_nhds hgt] with s hs
            have hlt : 1 / 4 < s := hs
            dsimp only [d]
            rw [ite_eq_right (by linarith only [hlt]), ite_eq_left hlt.le])

private theorem not_exists_c1_unit_tangent_annulus
    (W : Space → Space) (hW : ContDiff ℝ 1 W)
    (hnorm : ∀ x : Space, 1 / 4 ≤ ‖x‖ → ‖x‖ ≤ 5 / 4 → ‖W x‖ = ‖x‖)
    (horth : ∀ x : Space, inner ℝ x (W x) = 0) : False := by
  let A : Set Space := {x | 1 / 2 < ‖x‖ ∧ ‖x‖ < 1}
  let K : Set Space := Metric.closedBall (0 : Space) (5 / 4) \ Metric.ball (0 : Space) (1 / 4)
  have hK_compact : IsCompact K :=
    (isCompact_closedBall (0 : Space) (5 / 4)).diff Metric.isOpen_ball
  have hK_bounds (x : Space) (hx : x ∈ K) : 1 / 4 ≤ ‖x‖ ∧ ‖x‖ ≤ 5 / 4 :=
    ⟨by
      have h := hx.2
      rw [Metric.mem_ball, dist_zero_right, not_lt] at h
      exact h,
     mem_closedBall_zero_iff.mp hx.1⟩
  have hAK : A ⊆ K := fun x hx ↦ ⟨by rw [mem_closedBall_zero_iff]; linarith only [hx.2],
    by rw [Metric.mem_ball, dist_zero_right]; linarith only [hx.1]⟩
  have hA_open : IsOpen A :=
    (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)
  have hA_meas : MeasurableSet A := hA_open.measurableSet
  have hA_pos : 0 < (volume A).toReal := by
    have hne : A.Nonempty := by
      refine ⟨(3 / 4 : ℝ) • EuclideanSpace.single (0 : Fin 3) 1, ?_⟩
      simp [A, norm_smul]
      norm_num
    have hvol_pos : 0 < volume A := hA_open.measure_pos volume hne
    have hvol_fin : volume A ≠ ⊤ :=
      (measure_mono (fun x hx ↦ by
        rw [mem_closedBall_zero_iff]; exact hx.2.le : A ⊆ Metric.closedBall 0 1)).trans_lt
        (isCompact_closedBall (0 : Space) 1).measure_lt_top |>.ne
    exact ENNReal.toReal_pos hvol_pos.ne' hvol_fin
  obtain ⟨M, hM_nn, hM⟩ : ∃ M ≥ (0 : ℝ), ∀ x ∈ K, ‖fderiv ℝ W x‖ ≤ M := by
    have hc : ContinuousOn (fun x ↦ ‖fderiv ℝ W x‖) K :=
      ((hW.continuous_fderiv one_ne_zero).norm).continuousOn
    obtain ⟨M, hM⟩ := hK_compact.bddAbove_image hc
    refine ⟨max M 0, le_max_right _ _, fun x hx ↦ (hM ⟨x, hx, rfl⟩).trans (le_max_left _ _)⟩
  let F (t : ℝ) (x : Space) : Space := x + t • W x
  have hF_norm (t : ℝ) (x : Space) (hx : x ∈ K) :
      ‖F t x‖ = Real.sqrt (1 + t ^ 2) * ‖x‖ := by
    have hxb := hK_bounds x hx
    have hsq : ‖F t x‖ ^ 2 = (1 + t ^ 2) * ‖x‖ ^ 2 := by
      rw [show F t x = x + t • W x from rfl, norm_add_sq_real, real_inner_smul_right,
        horth x, mul_zero, mul_zero, add_zero, norm_smul, Real.norm_eq_abs,
        hnorm x hxb.1 hxb.2, mul_pow, sq_abs]
      ring
    have hnn : 0 ≤ Real.sqrt (1 + t ^ 2) * ‖x‖ := by positivity
    nlinarith [Real.sq_sqrt (show 0 ≤ 1 + t ^ 2 by positivity), norm_nonneg (F t x)]
  let δ : ℝ := min (1 / (8 * (M + 1))) (1 / 16)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδM : δ * M ≤ 1 / 8 := by
    calc
      δ * M ≤ (1 / (8 * (M + 1))) * (M + 1) :=
        mul_le_mul (min_le_left _ _) (by linarith only) hM_nn (by positivity)
      _ = 1 / 8 := by field_simp
  have hδ_le : δ ≤ 1 / 16 := min_le_right _ _
  have hsqrt_sub (t : ℝ) (ht : t ∈ Icc 0 δ) : Real.sqrt (1 + t ^ 2) - 1 ≤ 1 / 8 := by
    have hsq : 1 + t ^ 2 ≤ (9 / 8 : ℝ) ^ 2 := by
      have : t ≤ 1 / 16 := ht.2.trans hδ_le
      nlinarith only [ht.1, this]
    have hle : Real.sqrt (1 + t ^ 2) ≤ 9 / 8 := by
      nlinarith [Real.sq_sqrt (show 0 ≤ 1 + t ^ 2 by positivity),
        Real.sqrt_nonneg (1 + t ^ 2)]
    linarith only [hle]
  have hF_inj (t : ℝ) (ht : t ∈ Icc 0 δ) : InjOn (F t) A := by
    intro x hx y hy hxy
    by_contra hne
    have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hsub : x - y = t • (W y - W x) := by
      calc
        x - y = (x + t • W x) - (y + t • W y) + t • (W y - W x) := by module
        _ = 0 + t • (W y - W x) := by rw [show x + t • W x = y + t • W y from hxy, sub_self]
        _ = t • (W y - W x) := zero_add _
    by_cases hseg : ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) • x + s • y ∈ K
    · have hlip : ‖W y - W x‖ ≤ M * ‖y - x‖ := by
        have hcvx : Convex ℝ (segment ℝ x y) := convex_segment x y
        have hs : segment ℝ x y ⊆ K := by
          intro z hz
          rw [segment_eq_image] at hz
          obtain ⟨s, hs, rfl⟩ := hz
          exact hseg s hs
        exact hcvx.norm_image_sub_le_of_norm_fderiv_le
          (fun z _ ↦ hW.differentiable one_ne_zero z)
          (fun z hz ↦ hM z (hs hz)) (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
      have h1 : ‖x - y‖ ≤ (t * M) * ‖x - y‖ := by
        nth_rw 1 [hsub]
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1, mul_assoc]
        simpa [norm_sub_rev] using mul_le_mul_of_nonneg_left hlip ht.1
      have h2 : t * M ≤ 1 / 8 := (mul_le_mul_of_nonneg_right ht.2 hM_nn).trans hδM
      nlinarith only [hpos, h1, h2]
    · push Not at hseg
      obtain ⟨s, hs, hnot⟩ := hseg
      have hnorm_seg : ‖(1 - s) • x + s • y‖ < 1 / 4 := by
        by_contra hge
        push Not at hge
        have hle : ‖(1 - s) • x + s • y‖ ≤ 5 / 4 := by
          calc
            ‖(1 - s) • x + s • y‖ ≤ (1 - s) * ‖x‖ + s * ‖y‖ := by
              refine (norm_add_le _ _).trans ?_
              rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
                abs_of_nonneg (sub_nonneg.mpr hs.2), abs_of_nonneg hs.1]
            _ ≤ (1 - s) * 1 + s * 1 := by
              have h1 := mul_le_mul_of_nonneg_left hx.2.le (sub_nonneg.mpr hs.2)
              have h2 := mul_le_mul_of_nonneg_left hy.2.le hs.1
              linarith only [h1, h2]
            _ = 1 := by ring
            _ ≤ 5 / 4 := by norm_num
        exact hnot ⟨by rw [mem_closedBall_zero_iff]; exact hle,
          by rw [Metric.mem_ball, dist_zero_right]; linarith only [hge]⟩
      have hdist : 1 / 4 ≤ ‖x - y‖ := by
        have htri : ‖x‖ ≤ ‖(1 - s) • x + s • y‖ + ‖x - ((1 - s) • x + s • y)‖ := by
          have := norm_add_le ((1 - s) • x + s • y) (x - ((1 - s) • x + s • y))
          simpa using this
        have h2 : x - ((1 - s) • x + s • y) = s • (x - y) := by module
        rw [h2, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1] at htri
        nlinarith only [htri, hnorm_seg, hx.1, hs.2, norm_nonneg (x - y)]
      have hbound : ‖x - y‖ ≤ 2 * t := by
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
        have hxb := hK_bounds x (hAK hx)
        have hyb := hK_bounds y (hAK hy)
        have hwy : ‖W y - W x‖ ≤ 2 := by
          calc
            ‖W y - W x‖ ≤ ‖W y‖ + ‖W x‖ := norm_sub_le _ _
            _ = ‖y‖ + ‖x‖ := by rw [hnorm y hyb.1 hyb.2, hnorm x hxb.1 hxb.2]
            _ ≤ 1 + 1 := add_le_add hy.2.le hx.2.le
            _ = 2 := by norm_num
        nlinarith only [ht.1, hwy]
      linarith only [hdist, hbound, ht.2, hδ_le]
  have hF_img (t : ℝ) (ht : t ∈ Icc 0 δ) :
      F t '' A = Real.sqrt (1 + t ^ 2) • A := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨(Real.sqrt (1 + t ^ 2))⁻¹ • F t x, ?_, ?_⟩
      · have hs : 0 < Real.sqrt (1 + t ^ 2) := by positivity
        change 1 / 2 < ‖(Real.sqrt (1 + t ^ 2))⁻¹ • F t x‖ ∧
          ‖(Real.sqrt (1 + t ^ 2))⁻¹ • F t x‖ < 1
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hs.le),
          hF_norm t x (hAK hx), inv_mul_cancel_left₀ hs.ne']
        exact hx
      · have hs : 0 < Real.sqrt (1 + t ^ 2) := by positivity
        simp [smul_smul, hs.ne']
    · rintro ⟨y, hy, rfl⟩
      let B : Set Space := Metric.closedBall y (1 / 4)
      have hBK : B ⊆ K := by
        intro u hu
        rw [Metric.mem_closedBall, dist_eq_norm] at hu
        have h1 : ‖y‖ - ‖u - y‖ ≤ ‖u‖ := by
          have := norm_sub_norm_le y u
          rw [norm_sub_rev] at this
          linarith only [this]
        have h2 : ‖u‖ ≤ ‖y‖ + ‖u - y‖ := by
          have := norm_add_le (u - y) y
          rw [sub_add_cancel] at this
          linarith only [this]
        exact ⟨by rw [mem_closedBall_zero_iff]; linarith only [h2, hu, hy.2],
          by rw [Metric.mem_ball, dist_zero_right]; linarith only [h1, hu, hy.1]⟩
      let S (u : Space) : Space := Real.sqrt (1 + t ^ 2) • y - t • W u
      have hS_maps : MapsTo S B B := by
        intro u hu
        rw [Metric.mem_closedBall, dist_eq_norm]
        have hub := hK_bounds u (hBK hu)
        have hdiff : S u - y = (Real.sqrt (1 + t ^ 2) - 1) • y - t • W u := by
          simp only [S, sub_smul, one_smul]; abel
        rw [hdiff]
        calc
          ‖(Real.sqrt (1 + t ^ 2) - 1) • y - t • W u‖
              ≤ (Real.sqrt (1 + t ^ 2) - 1) * ‖y‖ + t * ‖W u‖ := by
                refine (norm_sub_le _ _).trans ?_
                have hsnn : 0 ≤ Real.sqrt (1 + t ^ 2) - 1 := by
                  nlinarith [Real.sq_sqrt (show 0 ≤ 1 + t ^ 2 by positivity),
                    Real.sqrt_nonneg (1 + t ^ 2), sq_nonneg t]
                rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
                  abs_of_nonneg hsnn, abs_of_nonneg ht.1]
          _ ≤ (1 / 8) * 1 + (1 / 16) * (5 / 4) := by
                rw [hnorm u hub.1 hub.2]
                have h1 := mul_le_mul (hsqrt_sub t ht) hy.2.le (norm_nonneg y) (by norm_num)
                have h2 := mul_le_mul (ht.2.trans hδ_le) hub.2 (norm_nonneg u) (by norm_num)
                linarith only [h1, h2]
          _ ≤ 1 / 4 := by norm_num
      have hS_contr : ContractingWith (1 / 2 : NNReal) (hS_maps.restrict S B B) := by
        refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩
        change ‖S u.1 - S v.1‖ ≤ (1 / 2 : ℝ) * ‖u.1 - v.1‖
        have hsub : S u.1 - S v.1 = t • (W v.1 - W u.1) := by
          simp only [S]; rw [smul_sub]; abel
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
        have hlip : ‖W v.1 - W u.1‖ ≤ M * ‖v.1 - u.1‖ :=
          (convex_closedBall y (1 / 4)).norm_image_sub_le_of_norm_fderiv_le
            (fun w _ ↦ hW.differentiable one_ne_zero w)
            (fun w hw ↦ hM w (hBK hw)) u.2 v.2
        have htm : t * M ≤ 1 / 2 :=
          (mul_le_mul_of_nonneg_right ht.2 hM_nn).trans (hδM.trans (by norm_num))
        calc
          t * ‖W v.1 - W u.1‖ ≤ t * (M * ‖v.1 - u.1‖) :=
            mul_le_mul_of_nonneg_left hlip ht.1
          _ = (t * M) * ‖u.1 - v.1‖ := by rw [norm_sub_rev]; ring
          _ ≤ (1 / 2) * ‖u.1 - v.1‖ :=
            mul_le_mul_of_nonneg_right htm (norm_nonneg _)
      let _ : CompleteSpace B :=
        (Metric.isClosed_closedBall (x := y) (ε := 1 / 4)).completeSpace_coe
      let yB : B := ⟨y, Metric.mem_closedBall_self (by norm_num)⟩
      obtain ⟨x, hxfix, -, -⟩ :=
        ContractingWith.exists_fixedPoint hS_contr yB (edist_ne_top yB (hS_maps.restrict S B B yB))
      have hFeq : F t x.1 = Real.sqrt (1 + t ^ 2) • y := by
        have hx' : Real.sqrt (1 + t ^ 2) • y - t • W x.1 = x.1 := congrArg Subtype.val hxfix
        have hadd := congrArg (fun v : Space ↦ v + t • W x.1) hx'
        rw [sub_add_cancel] at hadd
        exact hadd.symm
      have hxn : ‖x.1‖ = ‖y‖ := by
        have hs : 0 < Real.sqrt (1 + t ^ 2) := by positivity
        have := congrArg norm hFeq
        rw [hF_norm t x.1 (hBK x.2), norm_smul, Real.norm_eq_abs,
          abs_of_nonneg hs.le] at this
        exact mul_left_cancel₀ hs.ne' this
      exact ⟨x.1, by simpa [A, hxn] using hy, hFeq⟩
  have hentry_cont (i j : Fin 3) :
      Continuous (fun x : Space ↦ spaceMatrix (fderiv ℝ W x) i j) := by
    dsimp only [spaceMatrix, Matrix.of_apply]
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
      (((ContinuousLinearMap.apply ℝ Space (EuclideanSpace.single j (1 : ℝ))).continuous).comp
        (hW.continuous_fderiv one_ne_zero))
  have hint0 : IntegrableOn (fun _ : Space ↦ (1 : ℝ)) A :=
    (continuousOn_const.integrableOn_compact hK_compact).mono_set hAK
  have hint1 : IntegrableOn (fun x ↦ detPolyC1 (fderiv ℝ W x)) A := by
    have hc : Continuous (fun x ↦ detPolyC1 (fderiv ℝ W x)) := by
      unfold detPolyC1
      exact ((hentry_cont 0 0).add (hentry_cont 1 1)).add (hentry_cont 2 2)
    exact (hc.continuousOn.integrableOn_compact hK_compact).mono_set hAK
  have hint2 : IntegrableOn (fun x ↦ detPolyC2 (fderiv ℝ W x)) A := by
    have hc : Continuous (fun x ↦ detPolyC2 (fderiv ℝ W x)) := by
      unfold detPolyC2
      exact ((((((hentry_cont 0 0).mul (hentry_cont 1 1)).add
          ((hentry_cont 0 0).mul (hentry_cont 2 2))).add
          ((hentry_cont 1 1).mul (hentry_cont 2 2))).sub
          ((hentry_cont 0 1).mul (hentry_cont 1 0))).sub
          ((hentry_cont 0 2).mul (hentry_cont 2 0))).sub
          ((hentry_cont 1 2).mul (hentry_cont 2 1))
    exact (hc.continuousOn.integrableOn_compact hK_compact).mono_set hAK
  have hint3 : IntegrableOn (fun x ↦ detPolyC3 (fderiv ℝ W x)) A := by
    have hc : Continuous (fun x ↦ detPolyC3 (fderiv ℝ W x)) := by
      unfold detPolyC3
      have hmat : Continuous (fun x : Space ↦ spaceMatrix (fderiv ℝ W x)) :=
        continuous_matrix hentry_cont
      exact hmat.matrix_det
    exact (hc.continuousOn.integrableOn_compact hK_compact).mono_set hAK
  let c₀ : ℝ := ∫ _ in A, (1 : ℝ)
  let c₁ : ℝ := ∫ x in A, detPolyC1 (fderiv ℝ W x)
  let c₂ : ℝ := ∫ x in A, detPolyC2 (fderiv ℝ W x)
  let c₃ : ℝ := ∫ x in A, detPolyC3 (fderiv ℝ W x)
  have hjac (t : ℝ) (ht : t ∈ Icc 0 δ) :
      c₀ + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3 =
        (volume A).toReal * Real.sqrt ((1 + t ^ 2) ^ 3) := by
    have hfderiv (x : Space) :
        fderiv ℝ (F t) x = ContinuousLinearMap.id ℝ Space + t • fderiv ℝ W x :=
      ((hasFDerivAt_id x).add
        ((hW.differentiable one_ne_zero x).hasFDerivAt.const_smul t)).fderiv
    have hdet_pos (x : Space) (hx : x ∈ A) :
        0 < LinearMap.det (fderiv ℝ (F t) x).toLinearMap := by
      have hcont : ContinuousOn
          (fun s : ℝ ↦
            LinearMap.det ((ContinuousLinearMap.id ℝ Space + s • fderiv ℝ W x).toLinearMap))
          (Icc 0 t) := by
        refine Continuous.continuousOn ?_
        simp_rw [det_one_add_smul_eq_cubic]
        fun_prop
      have hne (s : ℝ) (hs : s ∈ Icc 0 t) :
          LinearMap.det ((ContinuousLinearMap.id ℝ Space + s • fderiv ℝ W x).toLinearMap) ≠ 0 := by
        let T : Space →ₗ[ℝ] Space :=
          (ContinuousLinearMap.id ℝ Space + s • fderiv ℝ W x).toLinearMap
        have hinj : Function.Injective T := by
          intro v₁ v₂ hv
          have hsub0 : T (v₁ - v₂) = 0 := by rw [map_sub, hv, sub_self]
          have heq : v₁ - v₂ = -(s • fderiv ℝ W x (v₁ - v₂)) :=
            eq_neg_of_add_eq_zero_left hsub0
          have hnorm_v : ‖v₁ - v₂‖ ≤ (s * M) * ‖v₁ - v₂‖ := by
            calc
              ‖v₁ - v₂‖ = s * ‖fderiv ℝ W x (v₁ - v₂)‖ := by
                nth_rw 1 [heq]
                rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
              _ ≤ s * (‖fderiv ℝ W x‖ * ‖v₁ - v₂‖) :=
                mul_le_mul_of_nonneg_left ((fderiv ℝ W x).le_opNorm _) hs.1
              _ ≤ s * (M * ‖v₁ - v₂‖) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right (hM x (hAK hx)) (norm_nonneg _)) hs.1
              _ = (s * M) * ‖v₁ - v₂‖ := by ring
          have hsm : s * M ≤ 1 / 8 :=
            (mul_le_mul_of_nonneg_right (hs.2.trans ht.2) hM_nn).trans hδM
          have hle8 : (s * M) * ‖v₁ - v₂‖ ≤ (1 / 8) * ‖v₁ - v₂‖ :=
            mul_le_mul_of_nonneg_right hsm (norm_nonneg _)
          exact sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith only [hnorm_v, hle8]))
        have hsurj : Function.Surjective T := LinearMap.injective_iff_surjective.mp hinj
        let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
        have hu : IsUnit (LinearMap.det T) := by
          rw [← LinearMap.det_toMatrix b T]
          exact (LinearEquiv.ofBijective T ⟨hinj, hsurj⟩).isUnit_det b b
        exact hu.ne_zero
      rw [hfderiv x]
      by_contra hle
      push Not at hle
      have h0 : LinearMap.det
          ((ContinuousLinearMap.id ℝ Space + (0 : ℝ) • fderiv ℝ W x).toLinearMap) = 1 := by
        simp
      obtain ⟨s, hs, hsz⟩ := intermediate_value_Icc' ht.1 hcont
        ⟨hle, by linarith only [h0]⟩
      exact hne s hs hsz
    have hvol_eq : (volume (F t '' A)).toReal =
        (volume A).toReal * Real.sqrt ((1 + t ^ 2) ^ 3) := by
      rw [hF_img t ht, Measure.addHaar_smul,
        show Module.finrank ℝ Space = 3 by simp [Space]]
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
      rw [abs_of_nonneg (by positivity), mul_comm]
      congr 1
      have hs : 0 ≤ 1 + t ^ 2 := by positivity
      have hsq : (Real.sqrt (1 + t ^ 2) ^ 3) ^ 2 = (Real.sqrt ((1 + t ^ 2) ^ 3)) ^ 2 := by
        rw [← pow_mul, mul_comm 3 2, pow_mul, Real.sq_sqrt hs, Real.sq_sqrt (by positivity)]
      nlinarith only [pow_nonneg (Real.sqrt_nonneg (1 + t ^ 2)) 3,
        Real.sqrt_nonneg ((1 + t ^ 2) ^ 3), hsq]
    have hcov := integral_image_eq_integral_abs_det_fderiv_smul volume hA_meas
      (f := F t)
      (fun x _ ↦ ((hasFDerivAt_id x).add
        ((hW.differentiable one_ne_zero x).hasFDerivAt.const_smul t)).hasFDerivWithinAt)
      (hF_inj t ht) (fun _ ↦ (1 : ℝ))
    simp only [setIntegral_const, smul_eq_mul, mul_one, Measure.real] at hcov
    rw [hvol_eq] at hcov
    have hcov' : ∫ x in A,
        (1 + detPolyC1 (fderiv ℝ W x) * t + detPolyC2 (fderiv ℝ W x) * t ^ 2 +
          detPolyC3 (fderiv ℝ W x) * t ^ 3) =
        (volume A).toReal * Real.sqrt ((1 + t ^ 2) ^ 3) := by
      rw [hcov]
      refine setIntegral_congr_fun hA_meas fun x hx ↦ ?_
      rw [← det_one_add_smul_eq_cubic, ← hfderiv x, abs_of_pos (hdet_pos x hx)]
    calc
      c₀ + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3
          = (∫ x in A, (1 : ℝ)) +
            (∫ x in A, detPolyC1 (fderiv ℝ W x) * t) +
            (∫ x in A, detPolyC2 (fderiv ℝ W x) * t ^ 2) +
            (∫ x in A, detPolyC3 (fderiv ℝ W x) * t ^ 3) := by
              simp only [c₀, c₁, c₂, c₃, integral_mul_const]
      _ = ∫ x in A,
            ((1 + detPolyC1 (fderiv ℝ W x) * t) + detPolyC2 (fderiv ℝ W x) * t ^ 2) +
              detPolyC3 (fderiv ℝ W x) * t ^ 3 := by
              have h1 := (integral_add hint0 (hint1.mul_const t)).symm
              have h2 := (integral_add (hint0.add (hint1.mul_const t))
                (hint2.mul_const (t ^ 2))).symm
              have h3 := (integral_add
                ((hint0.add (hint1.mul_const t)).add (hint2.mul_const (t ^ 2)))
                (hint3.mul_const (t ^ 3))).symm
              exact (congrArg₂ (· + ·) (congrArg₂ (· + ·) h1 rfl) rfl).trans
                ((congrArg₂ (· + ·) h2 rfl).trans h3)
      _ = (volume A).toReal * Real.sqrt ((1 + t ^ 2) ^ 3) := hcov'
  exact no_real_cubic_sq_eq_one_add_sq_cube hA_pos hδ hjac

/-- Obstruction from the hairy ball theorem: a `SeedAssemblyOuterSlab` with
`0 < K` cannot exist, because its ambient background and `section_jets`
reconstruct a smooth unit tangent vector field on the entire two-sphere. -/
theorem SeedAssemblyOuterSlab.false_of_pos_cut
    {α L K ε cap c₀ C₀ A L₁ L₂ r : ℝ} {hε : ε ≠ 0} {Ω : Angles}
    {g : ℝ → ℝ} {ball : ℝ → Torus[L₁,L₂] × Space → ℝ}
    (o : SeedAssemblyOuterSlab α L K ε cap c₀ C₀ A L₁ L₂ r hε Ω g ball)
    (hK : 0 < K) {δ : ℝ} (hδ : δ ∈ Icc 0 cap) : False := by
  let θ : Angles := 0
  obtain ⟨s, hs, hsec⟩ := exists_continuous_acoustic_height_section
    o.slab_pos (o.height δ) (o.height_smooth δ hδ) (o.height_speed δ hδ) θ
    (fun y ↦ (by linarith only [hK] : K ≤ 2 * K).trans (o.height_start δ hδ θ y))
    (o.height_stop δ hδ θ) (κ := 0) ⟨by norm_num, hK⟩
  let u (x : Space) : UnitSphere :=
    ⟨if x = 0 then EuclideanSpace.single (0 : Fin 3) 1 else ‖x‖⁻¹ • x,
      mem_sphere_zero_iff_norm.mpr (by
        by_cases hx : x = 0
        · simp [hx]
        · simp only [hx, ↓reduceIte]
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)])⟩
  let S (x : Space) : ℝ := if x = 0 then 0 else s (u x)
  have hS_cont (x : Space) (hx : x ≠ 0) : ContinuousAt S x := by
    let u₀ : {z : Space // z ≠ 0} → UnitSphere := fun z ↦ u z.1
    have hu₀ : Continuous u₀ := by
      refine continuous_induced_rng.mpr ?_
      have heq : (Subtype.val ∘ u₀) = fun z : {z : Space // z ≠ 0} ↦ ‖z.1‖⁻¹ • z.1 := by
        funext z
        simp [u₀, u, z.2]
      rw [heq]
      exact ((continuous_subtypeVal.norm).inv₀
        (fun z : {z : Space // z ≠ 0} ↦ norm_ne_zero_iff.mpr z.2)).smul continuous_subtypeVal
    have hu_on : ContinuousOn u {z : Space | z ≠ 0} :=
      continuousOn_iff_continuous_domRestrict.mpr hu₀
    have hus : ContinuousAt (fun z : Space ↦ s (u z)) x :=
      hs.continuousAt.comp (hu_on.continuousAt (isOpen_ne.mem_nhds hx))
    refine hus.congr ?_
    filter_upwards [isOpen_ne.mem_nhds hx] with z hz
    simp [S, hz]
  let G (q : ℝ × Space) : ℝ × Space :=
    (o.height δ (q.1, θ, ‖q.2‖⁻¹ • q.2), q.2)
  have hS_c1 (x : Space) (hx : x ≠ 0) : ContDiffAt ℝ 1 S x := by
    have hnorm_cd : ContDiffAt ℝ 1 (fun z : Space ↦ ‖z‖⁻¹ • z) x :=
      ((contDiffAt_id.norm ℝ hx).inv (norm_ne_zero_iff.mpr hx)).smul contDiffAt_id
    have hG_cd : ContDiffAt ℝ 1 G (S x, x) :=
      (((o.height_smooth δ hδ).of_le (by simp)).contDiffAt.comp (S x, x)
        (contDiffAt_fst.prodMk
          (contDiffAt_const.prodMk (hnorm_cd.comp (S x, x) contDiffAt_snd)))).prodMk
        contDiffAt_snd
    have hG_inv : (fderiv ℝ G (S x, x)).IsInvertible := by
      let dt : ℝ := fderiv ℝ (o.height δ) (S x, θ, ‖x‖⁻¹ • x) (1, (0, 0), 0)
      have hdt : dt ≠ 0 := o.height_speed δ hδ (S x, θ, ‖x‖⁻¹ • x)
      let L : ℝ × Space →L[ℝ] ℝ × Space :=
        (dt⁻¹ • (ContinuousLinearMap.fst ℝ ℝ Space -
          ((ContinuousLinearMap.fst ℝ ℝ Space).comp
            ((fderiv ℝ G (S x, x)).comp
              ((ContinuousLinearMap.inr ℝ ℝ Space).comp
                (ContinuousLinearMap.snd ℝ ℝ Space)))))).prod
        (ContinuousLinearMap.snd ℝ ℝ Space)
      have hf1 (t : ℝ) : (fderiv ℝ G (S x, x) (t, 0)).1 = dt * t := by
        have hd : HasDerivAt (fun τ : ℝ ↦ o.height δ (τ, θ, ‖x‖⁻¹ • x)) dt (S x) :=
          ((o.height_smooth δ hδ).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt (S x)
            ((hasDerivAt_id' (S x)).prodMk (hasDerivAt_const _ _))
        have hG_d : HasDerivAt (fun τ : ℝ ↦ G (τ, x)) (fderiv ℝ G (S x, x) (1, 0)) (S x) :=
          (hG_cd.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt (S x)
            ((hasDerivAt_id' (S x)).prodMk (hasDerivAt_const (S x) x))
        have hG1 : HasDerivAt (fun τ : ℝ ↦ (G (τ, x)).1)
            (fderiv ℝ G (S x, x) (1, 0)).1 (S x) :=
          (ContinuousLinearMap.fst ℝ ℝ Space).hasFDerivAt.comp_hasDerivAt (S x) hG_d
        have heq : (fderiv ℝ G (S x, x) (1, 0)).1 = dt := hG1.unique hd
        have hsmul : (t, (0 : Space)) = t • (1, (0 : Space)) :=
          Prod.ext (mul_one t).symm (smul_zero t).symm
        rw [hsmul, map_smul, Prod.smul_fst, smul_eq_mul, heq, mul_comm]
      have hf2 (p : ℝ × Space) : (fderiv ℝ G (S x, x) p).2 = p.2 := by
        have hG2 : HasFDerivAt (fun p : ℝ × Space ↦ (G p).2)
            (ContinuousLinearMap.snd ℝ ℝ Space) (S x, x) := hasFDerivAt_snd
        have hG2' : HasFDerivAt (fun p : ℝ × Space ↦ (G p).2)
            ((ContinuousLinearMap.snd ℝ ℝ Space).comp (fderiv ℝ G (S x, x))) (S x, x) :=
          (hG_cd.differentiableAt one_ne_zero).hasFDerivAt.snd
        exact congrArg (fun T ↦ T p) (hG2'.unique hG2)
      have hcomp1 : (fderiv ℝ G (S x, x)).comp L = ContinuousLinearMap.id ℝ (ℝ × Space) := by
        apply ContinuousLinearMap.ext
        intro q
        apply Prod.ext
        · have hdecomp : fderiv ℝ G (S x, x) (L q) =
              fderiv ℝ G (S x, x) ((L q).1, 0) + fderiv ℝ G (S x, x) (0, (L q).2) := by
            rw [← map_add]; simp
          rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hdecomp,
            Prod.fst_add, hf1]
          change dt * (dt⁻¹ * (q.1 - (fderiv ℝ G (S x, x) (0, q.2)).1)) +
            (fderiv ℝ G (S x, x) (0, q.2)).1 = q.1
          rw [mul_inv_cancel_left₀ hdt, sub_add_cancel]
        · exact hf2 (L q)
      have hcomp2 : L.comp (fderiv ℝ G (S x, x)) = ContinuousLinearMap.id ℝ (ℝ × Space) := by
        apply ContinuousLinearMap.ext
        intro q
        apply Prod.ext
        · have hdecomp : fderiv ℝ G (S x, x) q =
              fderiv ℝ G (S x, x) (q.1, 0) + fderiv ℝ G (S x, x) (0, q.2) := by
            rw [← map_add]; simp
          change dt⁻¹ * ((fderiv ℝ G (S x, x) q).1 -
            (fderiv ℝ G (S x, x) (0, (fderiv ℝ G (S x, x) q).2)).1) = q.1
          rw [hf2, hdecomp, Prod.fst_add, add_sub_cancel_right, hf1, inv_mul_cancel_left₀ hdt]
        · exact hf2 q
      exact ⟨ContinuousLinearEquiv.ofContinuousLinearMap (fderiv ℝ G (S x, x)) L hcomp1 hcomp2, rfl⟩
    let e := hG_inv.choose
    have hfe : HasFDerivAt G (e : ℝ × Space →L[ℝ] ℝ × Space) (S x, x) := by
      rw [hG_inv.choose_spec]
      exact (hG_cd.differentiableAt one_ne_zero).hasFDerivAt
    have he : HasStrictFDerivAt G (e : ℝ × Space →L[ℝ] ℝ × Space) (S x, x) :=
      hG_cd.hasStrictFDerivAt hfe one_ne_zero
    let φ := he.toOpenPartialHomeomorph G
    have hG_eq (z : Space) (hz : z ≠ 0) : G (S z, z) = (0, z) := by
      have hu_val : (u z : Space) = ‖z‖⁻¹ • z := by simp [u, hz]
      have hs_val : S z = s (u z) := by simp [S, hz]
      apply Prod.ext
      · change o.height δ (S z, θ, ‖z‖⁻¹ • z) = 0
        rw [hs_val, ← hu_val]
        exact (hsec (u z)).2
      · rfl
    have hinv_cd : ContDiffAt ℝ 1 (fun z : Space ↦ (φ.symm (0, z)).1) x := by
      have hsymm_cd : ContDiffAt ℝ 1 φ.symm (0, x) := by
        rw [← hG_eq x hx]
        exact hG_cd.to_localInverse hfe one_ne_zero
      exact contDiffAt_fst.comp x (hsymm_cd.comp x (contDiffAt_const.prodMk contDiffAt_id))
    refine hinv_cd.congr_of_eventuallyEq ?_
    have hcont : ContinuousAt (fun z : Space ↦ (S z, z)) x := (hS_cont x hx).prodMk continuousAt_id
    filter_upwards [isOpen_ne.mem_nhds hx,
      hcont.eventually (φ.open_source.mem_nhds (he.mem_toOpenPartialHomeomorph_source))]
      with z hz hsrc
    have := congrArg Prod.fst (φ.left_inv hsrc)
    rw [show φ (S z, z) = G (S z, z) from rfl, hG_eq z hz] at this
    exact this.symm
  let V (x : Space) : Space :=
    ∑ j : Fin 3, (o.ambient δ (S x, (θ, ‖x‖⁻¹ • x))).1.1.2.2 0 j •
      acousticOuterRotationVector (‖x‖⁻¹ • x) j
  let W (x : Space) : Space := ‖x‖ • V x
  have hW_cd : ContDiffOn ℝ 1 W {x : Space | x ≠ 0} := by
    intro x hx
    have hnorm_cd : ContDiffAt ℝ 1 (fun z : Space ↦ ‖z‖⁻¹ • z) x :=
      ((contDiffAt_id.norm ℝ hx).inv (norm_ne_zero_iff.mpr hx)).smul contDiffAt_id
    have hB_cd : ContDiffAt ℝ 1 (fun z : Space ↦ o.ambient δ (S z, (θ, ‖z‖⁻¹ • z))) x :=
      ((o.ambient_smooth δ hδ).of_le (by simp)).contDiffAt.comp x
        ((hS_c1 x hx).prodMk (contDiffAt_const.prodMk hnorm_cd))
    have hV_cd : ContDiffAt ℝ 1 V x := by
      refine ContDiffAt.sum fun j _ ↦ ?_
      have hc : ContDiffAt ℝ 1
          (fun z : Space ↦ (o.ambient δ (S z, (θ, ‖z‖⁻¹ • z))).1.1.2.2 0 j) x :=
        ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3) (φ := fun _ ↦ ℝ) j).contDiff.contDiffAt.comp x
          ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ Fin 3 → ℝ) 0).contDiff.contDiffAt.comp x
            (contDiffAt_snd.comp x (contDiffAt_snd.comp x
              (contDiffAt_fst.comp x (contDiffAt_fst.comp x hB_cd))))))
      exact hc.smul (((contDiff_acousticOuterRotationVector j).of_le (by simp)).contDiffAt.comp x hnorm_cd)
    exact ((contDiffAt_id.norm ℝ hx).smul hV_cd).contDiffWithinAt
  have hV_props (x : Space) (hx : x ≠ 0) :
      ‖V x‖ = 1 ∧ inner ℝ (‖x‖⁻¹ • x) (V x) = 0 := by
    let y : UnitSphere := u x
    have hy_val : (y : Space) = ‖x‖⁻¹ • x := by simp [y, u, hx]
    have hκ : o.height δ (s y, θ, y) ∈ Ioo (-(1 / 4 : ℝ)) K := by
      rw [(hsec y).2]
      exact ⟨by norm_num, hK⟩
    obtain ⟨pole, hpole, hframe, _, _, _⟩ :=
      o.section_jets δ hδ (s y) (hsec y).1 θ y hκ
    have hrot : (o.ambient δ (S x, (θ, (y : Space)))).1.1.2.2 =
        acousticCapRotationCoordinates pole y := by
      simp only [S, hx, ↓reduceIte]
      rw [← o.ambient_eq δ hδ (s y) θ y, hframe]
      rfl
    have heq : V x = acousticCapFrame pole y 0 := by
      dsimp only [V]
      rw [← hy_val, hrot]
      simpa only [inv_one, one_smul] using
        acousticCapRotationCoordinates_resolve pole y hpole (1 : ℝ) (0 : Fin 2)
    rw [heq, ← hy_val]
    have hon := acousticCapFrame_orthonormal pole y hpole
    exact ⟨hon.norm_eq_one (1 : Fin 3),
      hon.inner_eq_zero (show (0 : Fin 3) ≠ 1 by decide)⟩
  let W_global (x : Space) : Space := hermiteCutoff ‖x‖ • W x
  have hW_global_cd : ContDiff ℝ 1 W_global := by
    refine contDiff_iff_contDiffAt.mpr fun x ↦ ?_
    by_cases hx : ‖x‖ < 1 / 8
    · have hev : W_global =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx] with z hz
        simp [W_global, hermiteCutoff_zero hz.le]
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · have hxne : x ≠ 0 := by
        intro h0; simp [h0] at hx
      have hχ_cd : ContDiffAt ℝ 1 (fun z : Space ↦ hermiteCutoff ‖z‖) x :=
        contDiff_hermiteCutoff.contDiffAt.comp x (contDiffAt_id.norm ℝ hxne)
      have hW_at : ContDiffAt ℝ 1 W x :=
        (hW_cd x hxne).contDiffAt (isOpen_ne.mem_nhds hxne)
      exact hχ_cd.smul hW_at
  exact not_exists_c1_unit_tangent_annulus W_global hW_global_cd
    (fun x hlo _ ↦ by
      have hxne : x ≠ 0 := norm_ne_zero_iff.mp (by linarith only [hlo])
      simp [W_global, hermiteCutoff_one hlo, W, norm_smul, (hV_props x hxne).1])
    (fun x ↦ by
      by_cases hx : x = 0
      · simp [hx]
      · rw [show W_global x = hermiteCutoff ‖x‖ • W x from rfl, real_inner_smul_right,
          show W x = ‖x‖ • V x from rfl, real_inner_smul_right]
        have h := (hV_props x hx).2
        rw [real_inner_smul_left] at h
        have h0 : inner ℝ x (V x) = 0 :=
          (mul_eq_zero.mp h).resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr hx))
        simp [h0])

private theorem seedOuter_null_mem_of_radius
    {α L K ρ : ℝ} (hα : 0 < α) (hL : 0 < L) (hK : 0 < K)
    (hαL : α * L < 1) (hρ : 0 ≤ ρ)
    (hlo : interiorSimilarityRadius α L K < ρ)
    (hhi : ρ < fullConeSimilarityRadius α L) :
    (nullPlaneCoords (α * L) 1 ρ).2 ∈ Ioo (-(1 / 4 : ℝ)) K := by
  rw [interiorSimilarityRadius, div_lt_iff₀ (by positivity : 0 < 1 + α * L * K)] at hlo
  rw [fullConeSimilarityRadius,
    lt_div_iff₀ (by linarith only [hαL] : 0 < 1 - α * L / 4)] at hhi
  have hd : 0 < α * L * (1 + ρ) := by positivity
  change -(1 / 4 : ℝ) < (1 - ρ) / (α * L * (1 + ρ)) ∧
    (1 - ρ) / (α * L * (1 + ρ)) < K
  rw [lt_div_iff₀ hd, div_lt_iff₀ hd]
  exact ⟨by linarith only [hhi], by linarith only [hlo]⟩

/-- Order zero of the readout for the limit `δ → 0` in Corollary 6.4 follows from the potential row
and the reach of the heights. The common reference cancels at the common section time. -/
theorem seedAssemblyOuterTrace_zero_readout
    {α L K ε a b τ : ℝ} (hα : 0 < α) (hL : 0 < L) (hK : 0 < K)
    (hαL : α * L < 1) (hε : ε ≠ 0) (hab : a < b)
    (mode : FiniteGraphNormalization) (Ω : Angles)
    (height : Phys → ℝ) (hh : Continuous height)
    (ha : ∀ (θ : Angles) (y : UnitSphere), K ≤ height (a, θ, y))
    (hb : ∀ (θ : Angles) (y : UnitSphere), height (b, θ, y) ≤ -(1 / 4 : ℝ))
    (U V reference : Cover → ℝ) (u v : ℝ → C(XO, Vec))
    (hu : ∀ t ∈ Icc a b, ∀ (θ : Angles) (y : UnitSphere),
      u t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) 0 =
        (mode.potentialVariationScale ε)⁻¹ *
          (U (θ, height (t, θ, y), (y : Space)) -
            reference (θ, height (t, θ, y), (y : Space))))
    (hv : ∀ t ∈ Icc a b, ∀ (θ : Angles) (y : UnitSphere),
      v t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) 0 =
        (mode.potentialVariationScale ε)⁻¹ *
          (V (θ, height (t, θ, y), (y : Space)) -
            reference (θ, height (t, θ, y), (y : Space))))
    (hτ : ∀ t ∈ Icc a b, ‖u t - v t‖ ≤ τ)
    (z : ℝ × Space) (hz : interiorSimilarityRadius α L K < ‖z.2‖)
    (hr : ‖z.2‖ < fullConeSimilarityRadius α L) :
    ‖iteratedFDeriv ℝ 0
      (seedAssemblyOuterTrace α L ε Ω U - seedAssemblyOuterTrace α L ε Ω V) z‖ ≤
      (‖α‖ * ‖mode.potentialVariationScale ε‖) * τ := by
  let θ : Angles := z.1 • (ε⁻¹ • Ω)
  let κ := (nullPlaneCoords (α * L) 1 ‖z.2‖).2
  let y := sphereNormalize z.2
  let x : XO := (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y)
  let q : Cover := (θ, κ, (y : Space))
  let σ := mode.potentialVariationScale ε
  have hσ : σ ≠ 0 := by
    cases mode
    · exact pow_ne_zero _ hε
    · exact neg_ne_zero.mpr hε
  have hκ : κ ∈ Ioo (-(1 / 4 : ℝ)) K :=
    seedOuter_null_mem_of_radius hα hL hK hαL (norm_nonneg _) hz hr
  obtain ⟨t, ht, hty⟩ :=
    exists_mem_Ioo_acoustic_height_eq hab height hh θ y (ha θ y) (hb θ y) hκ
  have ht' := Ioo_subset_Icc_self ht
  have hu' : u t x 0 = σ⁻¹ * (U q - reference q) := by
    simpa only [x, q, σ, hty] using hu t ht' θ y
  have hv' : v t x 0 = σ⁻¹ * (V q - reference q) := by
    simpa only [x, q, σ, hty] using hv t ht' θ y
  have hd : U q - V q = σ * (u t x 0 - v t x 0) := by
    rw [hu', hv', ← mul_sub, ← mul_assoc, mul_inv_cancel₀ hσ, one_mul]
    ring
  have hn : ‖u t x 0 - v t x 0‖ ≤ τ :=
    (norm_le_pi_norm ((u t - v t) x) (0 : Fin 6)).trans
      (((u t - v t).norm_coe_le_norm x).trans (hτ t ht'))
  rw [norm_iteratedFDeriv_zero]
  let l := Real.log (1 + ‖z.2‖)
  change ‖(α * U q + l) - (α * V q + l)‖ ≤ (‖α‖ * ‖σ‖) * τ
  have he : (α * U q + l) - (α * V q + l) = (α * σ) * (u t x 0 - v t x 0) := by
    calc
      _ = α * (U q - V q) := by ring
      _ = _ := by rw [hd, mul_assoc]
  rw [he, norm_mul, norm_mul]
  exact mul_le_mul_of_nonneg_left hn (mul_nonneg (norm_nonneg _) (norm_nonneg _))

end NLW
