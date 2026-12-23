module

public import NLW.Acoustic.OuterExactCutoff
public import NLW.Acoustic.BaseFamilyOuterPrefixEmbedding
import all NLW.Acoustic.BaseFamilyOuterPrefixEmbedding
import all NLW.Acoustic.FinitePhysicalMixedTame
import all NLW.Acoustic.FinitePhysicalMixedWords
import all NLW.Acoustic.FiniteTrialCoefficientJets
import all NLW.Acoustic.BaseFamilyOuterPrefixBulk

/-! # Local Sobolev embedding on unit disks, uniformly in the radius

Section 6.2: local embedding controls the short words of the differences by the energies at all
centers. On the torus times the sphere of radius `J`, four tangential orders in the weighted `L²`
norm centered at a point bound the value at that point. The constant is numerical. It does not
depend on `J`, which is exponentially large in the application, because the global embedding is
applied to a cutoff of the field on a unit disk.
-/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff Matrix Topology

namespace NLW

local notation "X" => OuterTorus × UnitSphere
local notation "μ" => outerTransverseMeasure
local notation "L" => ShiftedAcousticTangentialLetter
local notation "Vec" => Fin 6 → ℝ
local notation "Mat" => Fin 6 → Fin 6 → ℝ
local notation "flow" => finiteAcousticTangentialFlow
local notation "MixedLetter" => AcousticMixedLetter
local notation "Jet" => AcousticJet
local notation "toL2" => shiftedAcousticArrayToL2
local notation "𝒲" => graphWordsThrough MixedLetter

local instance instCompactSpaceUnitSphereOuterExactEmbedding : CompactSpace UnitSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)

/-- The cutoff as a scalar multiple of the identity matrix. -/
private noncomputable def cutoffMatrixJet (J : ℝ) (p : UnitSphere) : Jet Mat := fun w t x ↦
  ContinuousLinearMap.toSpanSingleton ℝ (fun i j ↦ (1 : Matrix (Fin 6) (Fin 6) ℝ) i j : Mat)
    (outerExactCutoffJet J p w t x)

private theorem norm_cutoffMatrixJet_le (J : ℝ) (p : UnitSphere) (w : List MixedLetter) (t : ℝ)
    (x : X) : ‖cutoffMatrixJet J p w t x‖ ≤ ‖outerExactCutoffJet J p w t x‖ := by
  rw [cutoffMatrixJet, ContinuousLinearMap.toSpanSingleton_apply, norm_smul]
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦
    (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j ↦ ?_
  rw [Matrix.one_apply]
  split_ifs <;> simp

private theorem continuous_productJet {A : Jet Mat} {u : Jet Vec} {w : List MixedLetter} {t : ℝ}
    (hA : ∀ v, v.length ≤ w.length → Continuous (A v t))
    (hu : ∀ v, v.length ≤ w.length → Continuous (u v t)) : Continuous (productJet A u w t) := by
  unfold productJet
  have h (l : List (List MixedLetter × List MixedLetter))
      (hl : ∀ q ∈ l, q.1.length ≤ w.length ∧ q.2.length ≤ w.length) : Continuous fun x ↦
      (l.map fun q ↦ Matrix.of (A q.1 t x) *ᵥ u q.2 t x).sum := by
    induction l with
    | nil => simpa using continuous_const
    | cons q l ih =>
      simp only [List.map_cons, List.sum_cons]
      refine Continuous.add ?_ (ih fun q hq ↦ hl q (List.mem_cons_of_mem _ hq))
      have h₁ := hA q.1 (hl q List.mem_cons_self).1
      have h₂ := hu q.2 (hl q List.mem_cons_self).2
      exact Continuous.matrix_mulVec (A := fun x ↦ Matrix.of (A q.1 t x)) h₁ h₂
  exact h _ fun q hq ↦ by
    have := graphWordSplits_length hq
    omega

/-- Continuous mixed jets at a fixed time give the strong tangential words of
the corresponding square-integrable classes. -/
theorem HasMixedJets.outerExact_hasShiftedTangentialWord {σ J a b : ℝ} {k : ℕ} {u : Jet Vec}
    (hu : HasMixedJets σ J a b k u) {t : ℝ} (ht : t ∈ Ioo a b)
    (g : List L → C(X, Vec)) (hg : ∀ p, p.length ≤ k → ∀ x, g p x = u (p.map some) t x)
    (p : List L) (hp : p.length ≤ k) :
    HasShiftedAcousticTangentialWord J p (toL2 (g [])) (toL2 (g p)) := by
  induction p with
  | nil => rfl
  | cons j p ih =>
    have hp' : p.length < k := Nat.lt_of_succ_le hp
    refine ⟨toL2 (g p), ih hp'.le, hasShiftedAcousticTangentialDeriv_of_flow fun r x ↦ ?_⟩
    have h := hu (p.map some) (by simpa only [List.length_map] using hp') (some j) t ht
      (flow J j r x)
    have h' : HasDerivAt (fun s ↦ u (p.map some) t (flow J j s (flow J j r x)))
        (u (some j :: p.map some) t (flow J j r x)) (r - r) := by
      rw [sub_self]
      exact h
    have h₂ := h'.comp_sub_const r r
    rw [hg (j :: p) hp, List.map_cons]
    refine h₂.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
    change g p (flow J j s x) = u (p.map some) t (flow J j (s - r) (flow J j r x))
    rw [hg p hp'.le, ← finiteFlow_add, show r + (s - r) = s by ring]

private theorem norm_cutoff_productJet_sq_le {ε J K : ℝ} (hK : ∀ (p : UnitSphere)
      (w : List MixedLetter), w.length ≤ 4 → ∀ (t : ℝ) (x : X),
      J ^ 2 * ‖outerExactCutoffJet J p w t x‖ ^ 2 ≤ K * outerExactWeight ε J p x)
    (p : UnitSphere) (u : Jet Vec) (w : List MixedLetter) (hw : w.length ≤ 4) (t : ℝ) (x : X) :
    J ^ 2 * ‖productJet (cutoffMatrixJet J p) u w t x‖ ^ 2 ≤
      36 * ((graphWordSplits w).length : ℝ) ^ 2 * ((𝒲 4).card : ℝ) * K *
        (outerExactWeight ε J p x * ∑ v ∈ 𝒲 4, ∑ i, u v t x i ^ 2) := by
  classical
  let U := √(∑ v ∈ 𝒲 4, ‖u v t x‖ ^ 2)
  let R := √(K * outerExactWeight ε J p x)
  have hU (v : List MixedLetter) (hv : v.length ≤ 4) : ‖u v t x‖ ≤ U := by
    refine Real.le_sqrt_of_sq_le ?_
    exact Finset.single_le_sum (f := fun v ↦ ‖u v t x‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
      (mem_graphWordsThrough.mpr hv)
  have hKρ : 0 ≤ K * outerExactWeight ε J p x :=
    (mul_nonneg (sq_nonneg J) (sq_nonneg _)).trans (hK p [] (by simp) t x)
  have hR (v : List MixedLetter) (hv : v.length ≤ 4) : |J| * ‖outerExactCutoffJet J p v t x‖ ≤ R := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, sq_abs]
    exact hK p v hv t x
  have h : ‖|J| • productJet (cutoffMatrixJet J p) u w t x‖ ≤
      ((graphWordSplits w).length : ℝ) * (6 * (R * U)) := by
    rw [productJet, List.smul_sum, List.map_map]
    refine norm_listSum_le _ _ fun q hq ↦ ?_
    have hl := graphWordSplits_length hq
    rw [Function.comp_apply, norm_smul, Real.norm_eq_abs, abs_abs]
    calc
      _ ≤ |J| * (6 * ‖cutoffMatrixJet J p q.1 t x‖ * ‖u q.2 t x‖) :=
        mul_le_mul_of_nonneg_left (norm_mixed_mulVec_le _ _) (abs_nonneg _)
      _ ≤ |J| * (6 * ‖outerExactCutoffJet J p q.1 t x‖ * ‖u q.2 t x‖) := by
        gcongr
        exact norm_cutoffMatrixJet_le ..
      _ = 6 * ((|J| * ‖outerExactCutoffJet J p q.1 t x‖) * ‖u q.2 t x‖) := by ring
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul (hR _ (by omega)) (hU _ (by omega))
          (norm_nonneg _) (Real.sqrt_nonneg _)) (by norm_num)
  rw [norm_smul, Real.norm_eq_abs, abs_abs] at h
  have h₂ := pow_le_pow_left₀ (by positivity) h 2
  rw [mul_pow, sq_abs] at h₂
  refine h₂.trans ?_
  have hR₂ : R ^ 2 = K * outerExactWeight ε J p x := Real.sq_sqrt hKρ
  have hU₂ : U ^ 2 ≤ ∑ v ∈ 𝒲 4, ∑ i, u v t x i ^ 2 := by
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    exact Finset.sum_le_sum fun v _ ↦ norm_sq_le_sum_sq _
  have hS : 0 ≤ ∑ v ∈ 𝒲 4, ∑ i, u v t x i ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hcard : (1 : ℝ) ≤ ((𝒲 4).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨[], mem_graphWordsThrough.mpr (by simp)⟩
  calc
    _ = 36 * ((graphWordSplits w).length : ℝ) ^ 2 * (R ^ 2 * U ^ 2) := by ring
    _ ≤ 36 * ((graphWordSplits w).length : ℝ) ^ 2 *
        (K * outerExactWeight ε J p x * ∑ v ∈ 𝒲 4, ∑ i, u v t x i ^ 2) := by
      rw [hR₂]
      gcongr
    _ ≤ 36 * ((graphWordSplits w).length : ℝ) ^ 2 * (((𝒲 4).card : ℝ) *
        (K * outerExactWeight ε J p x * ∑ v ∈ 𝒲 4, ∑ i, u v t x i ^ 2)) := by
      exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (mul_nonneg hKρ hS) hcard)
        (by positivity)
    _ = _ := by ring

/-- Section 6.2, local embedding on the torus times the sphere of radius `J`: four orders of mixed
words, integrated against the weight centered at the sphere point `x.2`, bound the value at `x`. The
constant depends neither on the radius `J` nor on `ε`. The weight includes the area factor `J ^ 2`.
-/
theorem exists_norm_sq_le_outerExactWeight :
    ∃ K ≥ (0 : ℝ), ∀ {ε J a b : ℝ}, |ε| ≤ 1 → 4 ≤ J → ∀ {u : Jet Vec},
      HasMixedJets 1 J a b 4 u → ∀ {t : ℝ}, t ∈ Ioo a b →
      (∀ v, v.length ≤ 4 → Continuous (u v t)) → ∀ x : X,
      ‖u [] t x‖ ^ 2 ≤ K * ∑ v ∈ 𝒲 4, ∫ y, outerExactWeight ε J x.2 y * ∑ i, u v t y i ^ 2 ∂μ := by
  obtain ⟨K, hK₀, hK⟩ := exists_outerExactCutoffJet_sq_le
  let S : ℝ := ∑ p ∈ graphWordsThrough L 4,
    6 * (36 * ((graphWordSplits (p.map some)).length : ℝ) ^ 2 * ((𝒲 4).card : ℝ) * K)
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ by positivity
  refine ⟨536 ^ 2 * (4 * Real.pi) * S, by positivity, ?_⟩
  intro ε J a b hε hJ u hu t ht hc x
  have hJ₁ : 1 ≤ J := by linarith only [hJ]
  let A := cutoffMatrixJet J x.2
  let P := productJet A u
  have hA : HasMixedJets 1 J a b 4 A :=
    (hasMixedJets_outerExactCutoffJet 1 J a b 4 x.2).clm _
  have hP : HasMixedJets 1 J a b 4 P := hA.product hu
  have hAc (v : List MixedLetter) : Continuous (A v t) :=
    (ContinuousLinearMap.toSpanSingleton ℝ
      (fun i j ↦ (1 : Matrix (Fin 6) (Fin 6) ℝ) i j : Mat)).continuous.comp
      (continuous_outerExactCutoffJet J x.2 v t)
  have hPc (w : List L) (hw : w.length ≤ 4) : Continuous (P (w.map some) t) :=
    continuous_productJet (fun v _ ↦ hAc v) fun v hv ↦
      hc v (hv.trans (by simpa only [List.length_map] using hw))
  let g (w : List L) : C(X, Vec) := if h : w.length ≤ 4 then ⟨P (w.map some) t, hPc w h⟩ else 0
  have hg (w : List L) (hw : w.length ≤ 4) (y : X) : g w y = P (w.map some) t y := by
    simp only [g, hw, dite_true]
    rfl
  have hsob := norm_le_of_shiftedAcousticTangentialWords hJ (g []) (fun w ↦ toL2 (g w))
    (hP.outerExact_hasShiftedTangentialWord ht g hg)
  let I (v : List MixedLetter) := ∫ y, outerExactWeight ε J x.2 y * ∑ i, u v t y i ^ 2 ∂μ
  have hint (v : List MixedLetter) (hv : v ∈ 𝒲 4) :
      Integrable (fun y ↦ outerExactWeight ε J x.2 y * ∑ i, u v t y i ^ 2) μ := by
    have := hc v (mem_graphWordsThrough.mp hv)
    exact integrable_of_continuous_outerTransverse (by fun_prop)
  have hI : 0 ≤ ∑ v ∈ 𝒲 4, I v := Finset.sum_nonneg fun v _ ↦ integral_nonneg fun y ↦
    mul_nonneg (outerExactWeight_nonneg ..) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hterm (w : List L) (hw : w ∈ graphWordsThrough L 4) : J ^ 2 * ‖toL2 (g w)‖ ^ 2 ≤
      6 * (36 * ((graphWordSplits (w.map some)).length : ℝ) ^ 2 * ((𝒲 4).card : ℝ) * K) *
        ∑ v ∈ 𝒲 4, I v := by
    have hw' := mem_graphWordsThrough.mp hw
    rw [norm_sq_shiftedAcousticArrayToL2, ← integral_const_mul,
      ← integral_finsetSum _ hint, ← integral_const_mul]
    refine integral_mono (integrable_of_continuous_outerTransverse (by fun_prop))
      ((integrable_finsetSum _ hint).const_mul _) fun y ↦ ?_
    have h₁ : ∑ i, g w y i ^ 2 ≤ 6 * ‖P (w.map some) t y‖ ^ 2 := by
      rw [hg w hw' y]
      calc
        _ ≤ ∑ _i : Fin 6, ‖P (w.map some) t y‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm (P (w.map some) t y) i) 2
        _ = _ := by simp
    have h₂ := norm_cutoff_productJet_sq_le (ε := ε) (J := J) (K := K)
      (fun p w hw t x ↦ hK hε hJ₁ p w hw t x) x.2 u (w.map some)
      (by simpa only [List.length_map] using hw') t y
    change J ^ 2 * (∑ i, g w y i ^ 2) ≤ _ * (∑ v ∈ 𝒲 4, _ * _)
    rw [← Finset.mul_sum]
    calc
      _ ≤ J ^ 2 * (6 * ‖P (w.map some) t y‖ ^ 2) := mul_le_mul_of_nonneg_left h₁ (sq_nonneg J)
      _ = 6 * (J ^ 2 * ‖P (w.map some) t y‖ ^ 2) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left h₂ (by norm_num)).trans_eq (by ring)
  have hx : g [] x = u [] t x := by
    rw [hg [] (by simp), List.map_nil]
    change productJet A u [] t x = _
    rw [productJet_nil]
    have h₁ : outerExactCutoffJet J x.2 [] t x = 1 := outerExactCutoffJet_center J x.2 t x.1
    have h₂ : Matrix.of (A [] t x) = (1 : Matrix (Fin 6) (Fin 6) ℝ) := by
      change Matrix.of (cutoffMatrixJet J x.2 [] t x) = _
      rw [cutoffMatrixJet, h₁, ContinuousLinearMap.toSpanSingleton_apply, one_smul]
      rfl
    rw [h₂, Matrix.one_mulVec]
  have hval := ((g []).norm_coe_le_norm x).trans hsob
  rw [hx] at hval
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hval 2
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity),
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hsq
  refine hsq.trans ?_
  calc
    _ = 536 ^ 2 * (4 * Real.pi) * ∑ w ∈ graphWordsThrough L 4, J ^ 2 * ‖toL2 (g w)‖ ^ 2 := by
      rw [← Finset.mul_sum]
      ring
    _ ≤ 536 ^ 2 * (4 * Real.pi) * ∑ w ∈ graphWordsThrough L 4,
        6 * (36 * ((graphWordSplits (w.map some)).length : ℝ) ^ 2 * ((𝒲 4).card : ℝ) * K) *
          ∑ v ∈ 𝒲 4, I v :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)
    _ = _ := by
      rw [← Finset.sum_mul]
      ring

end NLW
