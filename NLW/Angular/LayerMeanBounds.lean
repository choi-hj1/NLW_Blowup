module

public import NLW.Angular.LayerLinear
public import NLW.Angular.LayerRootJets
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Inward bounds for the forced layer mean

The integral formula preserves the exponential tail under joint differentiation
in the positive layer coefficient and the radial variable.
-/

public section

open Set MeasureTheory
open scoped ContDiff BigOperators Topology

namespace NLW

private abbrev Point := ℝ × ℝ
private def positiveLayer : Set Point := {p | 0 < p.1}
private def leftLayer (a b : ℝ) : Set Point := {p | a ≤ p.1 ∧ p.1 ≤ b ∧ p.2 ≤ 0}
private noncomputable def radiusWeight (p : Point) : ℝ := 1 + |p.2|
private noncomputable def inwardWeight (p : Point) : ℝ := Real.exp (p.2 / p.1)

private theorem radiusWeight_ge_one (p : Point) : 1 ≤ radiusWeight p :=
  le_add_of_nonneg_right (abs_nonneg _)

private theorem isOpen_positiveLayer : IsOpen positiveLayer :=
  isOpen_lt continuous_const continuous_fst

private theorem mem_positiveLayer {a b : ℝ} (ha : 0 < a) {p : Point}
    (hp : p ∈ leftLayer a b) : p ∈ positiveLayer :=
  ha.trans_le hp.1

private def TailBound (S : Set Point) (w : Point → ℝ) (f : Point → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ p ∈ S, f p ≤ C * radiusWeight p ^ N * w p

private def JetBound (S : Set Point) (w : Point → ℝ) (f : Point → ℝ) : Prop :=
  ∀ n : ℕ, TailBound S w (fun p ↦ ‖iteratedFDeriv ℝ n f p‖)

private theorem tailBound_uniform {ι : Type*} (s : Finset ι) {S : Set Point}
    {w : Point → ℝ} (hw : ∀ p ∈ S, 0 ≤ w p) {F : ι → Point → ℝ}
    (hF : ∀ i ∈ s, TailBound S w (F i)) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ i ∈ s, ∀ p ∈ S, F i p ≤ C * radiusWeight p ^ N * w p := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, 0, by simp⟩
  | insert i s hi ih =>
    obtain ⟨C, hC, N, hc⟩ := hF i (Finset.mem_insert_self i s)
    obtain ⟨D, hD, M, hd⟩ := ih (fun j hj ↦ hF j (Finset.mem_insert_of_mem hj))
    refine ⟨max C D, hC.trans_le (le_max_left _ _), max N M, ?_⟩
    intro j hj p hp
    have hR := radiusWeight_ge_one p
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact (hc p hp).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul (le_max_left _ _) (pow_le_pow_right₀ (radiusWeight_ge_one p)
          (le_max_left _ _)) (by positivity) (hC.le.trans (le_max_left _ _))) (hw p hp))
    · exact (hd j hj p hp).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul (le_max_right _ _) (pow_le_pow_right₀ (radiusWeight_ge_one p)
          (le_max_right _ _)) (by positivity) (hD.le.trans (le_max_right _ _))) (hw p hp))

private theorem jetBound_of_evaluations {S : Set Point} {w f : Point → ℝ}
    (hw : ∀ p ∈ S, 0 ≤ w p)
    (hf : ∀ (n : ℕ) (v : Fin n → Point), TailBound S w (fun p ↦ |iteratedFDeriv ℝ n f p v|)) :
    JetBound S w f := by
  classical
  intro n
  let e : Bool → Point := fun i ↦ if i then (1, 0) else (0, 1)
  obtain ⟨C, hC, N, hc⟩ := tailBound_uniform (Finset.univ : Finset (Fin n → Bool)) hw
    (fun i _ ↦ hf n (e ∘ i))
  have hcard : 0 < (Fintype.card (Fin n → Bool) : ℝ) := by exact_mod_cast Fintype.card_pos
  refine ⟨(Fintype.card (Fin n → Bool) : ℝ) * C, mul_pos hcard hC, N, fun p hp ↦ ?_⟩
  have hR := radiusWeight_ge_one p
  have hw₀ := hw p hp
  let A := iteratedFDeriv ℝ n f p
  apply ContinuousMultilinearMap.opNorm_le_bound (f := A) (by positivity)
  intro v
  let c : Fin n → Bool → ℝ := fun i j ↦ if j then (v i).1 else (v i).2
  have hv : (fun i ↦ ∑ j : Bool, c i j • e j) = v := by
    funext i
    simp [c, e, Prod.smul_mk]
  calc
    ‖A v‖ = ‖∑ j : Fin n → Bool, (∏ i, c i (j i)) • A (e ∘ j)‖ := by
      rw [← hv]
      change ‖A.toMultilinearMap (fun i ↦ ∑ j, c i j • e j)‖ = _
      rw [A.toMultilinearMap.map_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      exact A.map_smul_univ (fun i ↦ c i (j i)) (e ∘ j)
    _ ≤ ∑ j : Fin n → Bool, ‖(∏ i, c i (j i)) • A (e ∘ j)‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin n → Bool, (C * radiusWeight p ^ N * w p) * ∏ i, ‖v i‖ := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_smul, norm_prod, mul_comm]
      apply mul_le_mul
      · simpa only [Real.norm_eq_abs, A] using hc j (Finset.mem_univ j) p hp
      · apply Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
        intro i _
        cases j i <;> simp only [c, Bool.false_eq_true, ite_false, ite_true]
        · exact norm_snd_le (v i)
        · exact norm_fst_le (v i)
      · positivity
      · positivity
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

private theorem JetBound.mul {a b : ℝ} {w z f g : Point → ℝ} (ha : 0 < a)
    (hw : ∀ p ∈ leftLayer a b, 0 ≤ w p) (hz : ∀ p ∈ leftLayer a b, 0 ≤ z p)
    (hf : ContDiffOn ℝ ∞ f positiveLayer) (hg : ContDiffOn ℝ ∞ g positiveLayer)
    (bf : JetBound (leftLayer a b) w f) (bg : JetBound (leftLayer a b) z g) :
    JetBound (leftLayer a b) (fun p ↦ w p * z p) (fun p ↦ f p * g p) := by
  intro n
  obtain ⟨C, hC, N, hc⟩ := tailBound_uniform (Finset.range (n + 1)) hw (fun i _ ↦ bf i)
  obtain ⟨D, hD, M, hd⟩ := tailBound_uniform (Finset.range (n + 1)) hz (fun i _ ↦ bg i)
  refine ⟨(1 + ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ)) * C * D, by positivity,
    N + M, fun p hp ↦ ?_⟩
  have hx := mem_positiveLayer ha hp
  have hpw := hw p hp
  have hpz := hz p hp
  have hR := radiusWeight_ge_one p
  have h := norm_iteratedFDerivWithin_mul_le hf hg isOpen_positiveLayer.uniqueDiffOn hx
    (n := n) (by simp)
  simp only [iteratedFDerivWithin_of_isOpen _ isOpen_positiveLayer hx] at h
  apply h.trans
  calc
    _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
        (C * radiusWeight p ^ N * w p) * (D * radiusWeight p ^ M * z p) := by
      apply Finset.sum_le_sum
      intro i hi
      have hj : n - i ∈ Finset.range (n + 1) :=
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le _ _))
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hc i hi p hp) (by positivity))
        (hd (n - i) hj p hp) (norm_nonneg _) (by positivity)
    _ = (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ)) *
        (C * radiusWeight p ^ N * w p) * (D * radiusWeight p ^ M * z p) := by
      simp only [Finset.sum_mul]
    _ ≤ _ := by
      rw [pow_add]
      have hnon : 0 ≤ C * D * (radiusWeight p ^ N * radiusWeight p ^ M) * (w p * z p) := by
        have := hw p hp
        have := hz p hp
        have := radiusWeight_ge_one p
        positivity
      calc
        _ = (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ)) *
            (C * D * (radiusWeight p ^ N * radiusWeight p ^ M) * (w p * z p)) := by ring
        _ ≤ (1 + ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ)) *
            (C * D * (radiusWeight p ^ N * radiusWeight p ^ M) * (w p * z p)) :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hnon
        _ = _ := by ring

private theorem norm_iteratedFDeriv_const_mul {f : Point → ℝ} {p : Point} {n : ℕ}
    (hf : ContDiffAt ℝ n f p) (c : ℝ) :
    ‖iteratedFDeriv ℝ n (fun q ↦ c * f q) p‖ = |c| * ‖iteratedFDeriv ℝ n f p‖ := by
  have he : iteratedFDeriv ℝ n (fun q ↦ c * f q) p = c • iteratedFDeriv ℝ n f p := by
    exact iteratedFDeriv_const_smul_apply' (a := c) hf
  rw [he, norm_smul, Real.norm_eq_abs]

/-- Normalize the denominator by its value at the point of differentiation.
The derivatives of the outer reciprocal are then evaluated at one. -/
private theorem JetBound.inv {a b : ℝ} {w f : Point → ℝ} (ha : 0 < a)
    (hw : ∀ p ∈ leftLayer a b, 0 < w p)
    (hf : ContDiffOn ℝ ∞ f positiveLayer) (hfpos : ∀ p ∈ positiveLayer, 0 < f p)
    (bf : JetBound (leftLayer a b) w f)
    {c : ℝ} (hc : 0 < c) (hlower : ∀ p ∈ leftLayer a b, c * w p ≤ f p) :
    JetBound (leftLayer a b) (fun p ↦ (w p)⁻¹) (fun p ↦ (f p)⁻¹) := by
  intro n
  obtain ⟨C, hC, N, hCbound⟩ := tailBound_uniform (Finset.range (n + 1))
    (fun p hp ↦ (hw p hp).le) (fun i _ ↦ bf i)
  let invJet : ℕ → ℝ := fun i ↦
    ‖iteratedFDerivWithin ℝ i (fun x : ℝ ↦ x⁻¹) (Ioi 0) 1‖
  let B := 1 + ∑ i ∈ Finset.range (n + 1), invJet i
  have hB : 0 < B := by
    exact add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  have hB' (i : ℕ) (hi : i ≤ n) : invJet i ≤ B :=
    (Finset.single_le_sum (f := invJet) (fun _ _ ↦ norm_nonneg _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))).trans
      (le_add_of_nonneg_left zero_le_one)
  refine ⟨c⁻¹ * ((n.factorial : ℝ) * B * (1 + C / c) ^ n), by positivity, N * n, ?_⟩
  intro p hp
  have hx := mem_positiveLayer ha hp
  have hfp := hfpos p hx
  have hwp := hw p hp
  have hR := radiusWeight_ge_one p
  have hfinv : (f p)⁻¹ ≤ c⁻¹ * (w p)⁻¹ := by
    rw [← mul_inv]
    exact inv_anti₀ (mul_pos hc (hw p hp)) (hlower p hp)
  let g : Point → ℝ := fun q ↦ (f p)⁻¹ * f q
  have hg : ContDiffOn ℝ ∞ g positiveLayer := contDiffOn_const.mul hf
  have hgpos : MapsTo g positiveLayer (Ioi (0 : ℝ)) :=
    fun q hq ↦ mul_pos (inv_pos.mpr hfp) (hfpos q hq)
  have hgone : g p = 1 := inv_mul_cancel₀ hfp.ne'
  have hiSmooth : ContDiffOn ℝ ∞ (fun x : ℝ ↦ x⁻¹) (Ioi (0 : ℝ)) :=
    contDiffOn_id.inv (fun _ hx ↦ (mem_Ioi.mp hx).ne')
  let D := (1 + C / c) * radiusWeight p ^ N
  have hDbase : 1 ≤ D := by
    apply one_le_mul_of_one_le_of_one_le
    · exact le_add_of_nonneg_right (div_nonneg hC.le hc.le)
    · exact one_le_pow₀ (radiusWeight_ge_one p)
  have hgBound (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ n) :
      ‖iteratedFDerivWithin ℝ i g positiveLayer p‖ ≤ D ^ i := by
    rw [iteratedFDerivWithin_of_isOpen _ isOpen_positiveLayer hx]
    change ‖iteratedFDeriv ℝ i (fun q ↦ (f p)⁻¹ * f q) p‖ ≤ _
    rw [norm_iteratedFDeriv_const_mul
      (((hf p hx).contDiffAt (isOpen_positiveLayer.mem_nhds hx)).of_le (by simp)),
      abs_of_pos (inv_pos.mpr hfp)]
    calc
      _ ≤ (c⁻¹ * (w p)⁻¹) * (C * radiusWeight p ^ N * w p) :=
        mul_le_mul hfinv (hCbound i (Finset.mem_range.mpr (Nat.lt_succ_of_le hin)) p hp)
          (norm_nonneg _) (by positivity)
      _ = (C / c) * radiusWeight p ^ N := by
        rw [div_eq_mul_inv]
        field_simp [(hw p hp).ne']
      _ ≤ D := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)
      _ ≤ D ^ i := by simpa only [pow_one] using pow_le_pow_right₀ hDbase hi
  have hcomp := norm_iteratedFDerivWithin_comp_le hiSmooth hg (n := n) (by simp)
    isOpen_Ioi.uniqueDiffOn isOpen_positiveLayer.uniqueDiffOn hgpos hx
    (C := B) (D := D) (by rw [hgone]; exact hB') hgBound
  rw [iteratedFDerivWithin_of_isOpen _ isOpen_positiveLayer hx] at hcomp
  have he : (fun q ↦ (f q)⁻¹) = fun q ↦ (f p)⁻¹ * ((fun x : ℝ ↦ x⁻¹) ∘ g) q := by
    funext q
    simp only [Function.comp_apply, g, mul_inv, inv_inv]
    rw [← mul_assoc, inv_mul_cancel₀ hfp.ne', one_mul]
  change ‖iteratedFDeriv ℝ n (fun q ↦ (f q)⁻¹) p‖ ≤ _
  rw [he, norm_iteratedFDeriv_const_mul
    (((hiSmooth.comp hg hgpos) p hx).contDiffAt (isOpen_positiveLayer.mem_nhds hx) |>.of_le
      (by simp)), abs_of_pos (inv_pos.mpr hfp)]
  calc
    _ ≤ (c⁻¹ * (w p)⁻¹) * ((n.factorial : ℝ) * B * D ^ n) :=
      mul_le_mul hfinv hcomp (norm_nonneg _) (by positivity)
    _ = _ := by dsimp only [D]; rw [mul_pow, pow_mul]; ring

private theorem iteratedFDeriv_setIntegral_unit {G : Point × ℝ → ℝ}
    (hG : ContDiffOn ℝ ∞ G (positiveLayer ×ˢ univ)) {p : Point}
    (hp : p ∈ positiveLayer) (n : ℕ) :
    iteratedFDeriv ℝ n (fun q : Point ↦ ∫ t in Ioc (0 : ℝ) 1, G (q, t)) p =
      ∫ t in Ioc (0 : ℝ) 1, iteratedFDeriv ℝ n (fun q : Point ↦ G (q, t)) p := by
  let U := positiveLayer ×ˢ (univ : Set ℝ)
  have hU : IsOpen U := isOpen_positiveLayer.prod isOpen_univ
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_positiveLayer.mem_nhds hp)
  let V := Metric.ball p (ε / 2)
  have hV : IsOpen V := Metric.isOpen_ball
  have hpV : p ∈ V := Metric.mem_ball_self (by positivity)
  have hcl : Metric.closedBall p (ε / 2) ⊆ positiveLayer :=
    (Metric.closedBall_subset_ball (by linarith)).trans hball
  let K := Metric.closedBall p (ε / 2) ×ˢ Icc (0 : ℝ) 1
  have hK : IsCompact K := (isCompact_closedBall _ _).prod isCompact_Icc
  have hKU : K ⊆ U := fun _ h ↦ ⟨hcl h.1, mem_univ _⟩
  have hViK : V ×ˢ Ioc (0 : ℝ) 1 ⊆ K :=
    fun _ h ↦ ⟨Metric.ball_subset_closedBall h.1, Ioc_subset_Icc_self h.2⟩
  have hb (i : ℕ) : ∃ C : ℝ, ∀ z ∈ K, ‖iteratedFDerivWithin ℝ i G U z‖ ≤ C := by
    have hcont := ((hG.continuousOn_iteratedFDerivWithin
      (m := i) (by simp) hU.uniqueDiffOn).mono hKU).norm
    obtain ⟨C, hC⟩ := hK.bddAbove_image hcont
    exact ⟨C, fun z hz ↦ hC (mem_image_of_mem _ hz)⟩
  choose C hC using hb
  have hP := (hG.of_le (show (n : ℕ∞ω) ≤ ∞ by simp)).ftaylorSeriesWithin hU.uniqueDiffOn
  have hI := hasFTaylorSeriesUpToOn_setIntegral_of_le_const (C := C) (μ := volume)
    (p := ftaylorSeriesWithin ℝ G U) (F := fun q t ↦ G (q, t)) hV
    (isCompact_Icc.isSeparable.mono (Ioc_subset_Icc_self : Ioc (0 : ℝ) 1 ⊆ Icc 0 1))
    measurableSet_Ioc (measure_Ioc_lt_top.ne)
    (hP.mono (hViK.trans hKU))
    (fun q hq t ht i _ ↦ hC i (q, t) (hViK ⟨hq, ht⟩))
  rw [← iteratedFDerivWithin_of_isOpen n hV hpV,
    ← hI.eq_iteratedFDerivWithin_of_uniqueDiffOn (m := n) le_rfl hV.uniqueDiffOn hpV]
  apply integral_congr_ae
  apply ae_restrict_of_forall_mem measurableSet_Ioc
  intro t _
  let j : Point →ᴬ[ℝ] Point × ℝ :=
    { toFun := fun q ↦ (q, t)
      linear := LinearMap.inl ℝ Point ℝ
      map_vadd' := by
        intro q v
        change (v + q, t) = (v + q, 0 + t)
        rw [zero_add]
      cont := continuous_id.prodMk continuous_const }
  have hm : MapsTo j positiveLayer U := fun q hq ↦ ⟨hq, mem_univ _⟩
  have hh := (hP.comp_continuousAffineMap j).mono hm
  change (ftaylorSeriesWithin ℝ G U (p, t) n).compContinuousLinearMap
    (fun _ ↦ ContinuousLinearMap.inl ℝ Point ℝ) = iteratedFDeriv ℝ n (G ∘ j) p
  rw [← iteratedFDerivWithin_of_isOpen n isOpen_positiveLayer hp]
  exact hh.eq_iteratedFDerivWithin_of_uniqueDiffOn (m := n) le_rfl
    isOpen_positiveLayer.uniqueDiffOn hp

private noncomputable def rescaleRadius (t : ℝ) : Point →L[ℝ] Point :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (t • ContinuousLinearMap.snd ℝ ℝ ℝ)

private theorem rescaleRadius_apply (t : ℝ) (p : Point) :
    rescaleRadius t p = (p.1, t * p.2) := rfl

private theorem contDiff_rescaleRadius :
    ContDiff ℝ ∞ (fun q : Point × ℝ ↦ rescaleRadius q.2 q.1) := by
  simp only [rescaleRadius_apply]
  exact (contDiff_fst.comp contDiff_fst).prodMk
    (contDiff_snd.mul (contDiff_snd.comp contDiff_fst))

private theorem norm_rescaleRadius_le {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖rescaleRadius t‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro p
  rw [one_mul, rescaleRadius_apply, norm_prod_le_iff]
  refine ⟨norm_fst_le p, ?_⟩
  rw [norm_mul, Real.norm_eq_abs t, abs_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (norm_snd_le p)

private theorem JetBound.integral_unit {a b : ℝ} {f : Point → ℝ}
    (ha : 0 < a) (hf : ContDiffOn ℝ ∞ f positiveLayer)
    (bf : JetBound (leftLayer a b) (fun _ ↦ 1) f) :
    JetBound (leftLayer a b) (fun _ ↦ 1)
      (fun p ↦ ∫ t in Ioc (0 : ℝ) 1, f (rescaleRadius t p)) := by
  let G : Point × ℝ → ℝ := fun q ↦ f (rescaleRadius q.2 q.1)
  have hG : ContDiffOn ℝ ∞ G (positiveLayer ×ˢ univ) :=
    hf.comp contDiff_rescaleRadius.contDiffOn (fun _ h ↦ h.1)
  intro n
  obtain ⟨C, hC, N, hb⟩ := bf n
  refine ⟨C, hC, N, fun p hp ↦ ?_⟩
  have hx := mem_positiveLayer ha hp
  change ‖iteratedFDeriv ℝ n (fun q ↦ ∫ t in Ioc (0 : ℝ) 1, G (q, t)) p‖ ≤ _
  rw [iteratedFDeriv_setIntegral_unit hG hx]
  refine (norm_setIntegral_le_of_norm_le_const (C := C * radiusWeight p ^ N * 1)
    measure_Ioc_lt_top ?_).trans_eq ?_
  swap
  · simp [Measure.real, Real.volume_Ioc]
  intro t ht
  have ht' := (Ioc_subset_Icc_self ht : t ∈ Icc (0 : ℝ) 1)
  have hq : rescaleRadius t p ∈ positiveLayer := hx
  have he : (rescaleRadius t) ⁻¹' positiveLayer = positiveLayer := rfl
  have h := (rescaleRadius t).iteratedFDerivWithin_comp_right hf
    isOpen_positiveLayer.uniqueDiffOn (by rw [he]; exact isOpen_positiveLayer.uniqueDiffOn)
    hq (i := n) (by simp)
  rw [he, iteratedFDerivWithin_of_isOpen n isOpen_positiveLayer hx,
    iteratedFDerivWithin_of_isOpen n isOpen_positiveLayer hq] at h
  change ‖iteratedFDeriv ℝ n (f ∘ rescaleRadius t) p‖ ≤ _
  rw [h]
  have hpr : rescaleRadius t p ∈ leftLayer a b :=
    ⟨hp.1, hp.2.1, mul_nonpos_of_nonneg_of_nonpos ht'.1 hp.2.2⟩
  have hR : radiusWeight (rescaleRadius t p) ≤ radiusWeight p := by
    unfold radiusWeight
    rw [rescaleRadius_apply, abs_mul, abs_of_nonneg ht'.1]
    exact add_le_add_right (mul_le_of_le_one_left (abs_nonneg _) ht'.2) 1
  calc
    _ ≤ ‖iteratedFDeriv ℝ n f (rescaleRadius t p)‖ *
        ∏ _i : Fin n, ‖rescaleRadius t‖ :=
      ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ ≤ ‖iteratedFDeriv ℝ n f (rescaleRadius t p)‖ * 1 := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      simpa using pow_le_one₀ (norm_nonneg _) (norm_rescaleRadius_le ht') (n := n)
    _ ≤ _ := by
      rw [mul_one]
      exact (hb _ hpr).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ ((zero_le_one : (0 : ℝ) ≤ 1).trans (radiusWeight_ge_one _)) hR N)
          hC.le) zero_le_one)

private theorem jetBound_fst (a b : ℝ) :
    JetBound (leftLayer a b) (fun _ ↦ 1) (Prod.fst : Point → ℝ) := by
  intro n
  refine ⟨1 + |a| + |b|, by positivity, 0, fun p hp ↦ ?_⟩
  simp only [pow_zero, mul_one]
  cases n with
  | zero =>
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
    have h₁ := hp.1
    have h₂ := hp.2.1
    have h₃ := neg_abs_le a
    have h₄ := le_abs_self b
    exact abs_le.mpr ⟨by linarith [abs_nonneg b], by linarith [abs_nonneg a]⟩
  | succ n =>
    let L := ContinuousLinearMap.fst ℝ ℝ ℝ
    have hL : fderiv ℝ (Prod.fst : Point → ℝ) = fun _ ↦ L :=
      funext fun _ ↦ L.fderiv
    rw [← norm_iteratedFDeriv_fderiv, hL]
    cases n with
    | zero =>
      rw [norm_iteratedFDeriv_zero]
      have hn : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one
        (fun q ↦ by
          change ‖q.1‖ ≤ 1 * ‖q‖
          simpa only [one_mul] using norm_fst_le q)
      exact hn.trans (by linarith [abs_nonneg a, abs_nonneg b])
    | succ n =>
      rw [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]
      positivity

private theorem jetBound_snd (a b : ℝ) :
    JetBound (leftLayer a b) (fun _ ↦ 1) (Prod.snd : Point → ℝ) := by
  intro n
  refine ⟨1, zero_lt_one, 1, fun p _ ↦ ?_⟩
  simp only [pow_one, one_mul, mul_one]
  have hR := radiusWeight_ge_one p
  cases n with
  | zero =>
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
    exact le_add_of_nonneg_left zero_le_one
  | succ n =>
    let L := ContinuousLinearMap.snd ℝ ℝ ℝ
    have hL : fderiv ℝ (Prod.snd : Point → ℝ) = fun _ ↦ L :=
      funext fun _ ↦ L.fderiv
    rw [← norm_iteratedFDeriv_fderiv, hL]
    cases n with
    | zero =>
      rw [norm_iteratedFDeriv_zero]
      have hn : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one
        (fun q ↦ by
          change ‖q.2‖ ≤ 1 * ‖q‖
          simpa only [one_mul] using norm_snd_le q)
      exact hn.trans hR
    | succ n =>
      rw [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]
      exact zero_le_one.trans hR

private theorem JetBound.add_polynomial {a b : ℝ} {f g : Point → ℝ} (ha : 0 < a)
    (hf : ContDiffOn ℝ ∞ f positiveLayer) (hg : ContDiffOn ℝ ∞ g positiveLayer)
    (bf : JetBound (leftLayer a b) (fun _ ↦ 1) f)
    (bg : JetBound (leftLayer a b) (fun _ ↦ 1) g) :
    JetBound (leftLayer a b) (fun _ ↦ 1) (fun p ↦ f p + g p) := by
  intro n
  obtain ⟨C, hC, N, hc⟩ := bf n
  obtain ⟨D, hD, M, hd⟩ := bg n
  refine ⟨C + D, add_pos hC hD, max N M, fun p hp ↦ ?_⟩
  have hnear := isOpen_positiveLayer.mem_nhds (mem_positiveLayer ha hp)
  have hfat := (hf p (mem_positiveLayer ha hp)).contDiffAt hnear
  have hgat := (hg p (mem_positiveLayer ha hp)).contDiffAt hnear
  change ‖iteratedFDeriv ℝ n (f + g) p‖ ≤ _
  rw [iteratedFDeriv_add_apply (hfat.of_le (by simp)) (hgat.of_le (by simp))]
  apply (norm_add_le _ _).trans
  simp only [mul_one] at hc hd ⊢
  rw [add_mul]
  exact add_le_add
    ((hc p hp).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (radiusWeight_ge_one p) (le_max_left _ _)) hC.le))
    ((hd p hp).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (radiusWeight_ge_one p) (le_max_right _ _)) hD.le))

/-- Every fixed joint derivative of the zero-data mean response has a polynomial
times exponential bound on the inward half-line, uniform on the coefficient interval.
The hypothesis controls the source in fixed directions, and the conclusion bounds
the full multilinear operator, including all mixed coefficient and radial partials. -/
theorem norm_iteratedFDeriv_layerLinear_left_bound {F : ℝ × ℝ → ℝ} {Γmin Γmax : ℝ}
    (hmin : 0 < Γmin) (hF : ContDiffOn ℝ ∞ F {p : ℝ × ℝ | 0 < p.1})
    (hsource : ∀ (k : ℕ) (v : Fin k → ℝ × ℝ), ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ,
      ∀ Γ r : ℝ, Γmin ≤ Γ → Γ ≤ Γmax → r ≤ 0 →
        |iteratedFDeriv ℝ k F (Γ, r) v| ≤ C * (1 + |r|) ^ N * Real.exp (r / Γ))
    (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ Γ r : ℝ, Γmin ≤ Γ → Γ ≤ Γmax → r ≤ 0 →
      ‖iteratedFDeriv ℝ n (fun p : ℝ × ℝ ↦
        layerLinear p.1 (layerRoot p.1) (fun t ↦ F (p.1, t)) p.2) (Γ, r)‖ ≤
        C * (1 + |r|) ^ N * Real.exp (r / Γ) := by
  let S := leftLayer Γmin Γmax
  let u : Point → ℝ := fun p ↦ layerRoot p.1 p.2
  have hu : ContDiffOn ℝ ∞ u positiveLayer :=
    fun p hp ↦ (contDiffAt_layer_root (Γ := p.1) (r := p.2) hp).contDiffWithinAt
  have hupos : ∀ p ∈ positiveLayer, 0 < u p := fun _ hp ↦ layer_root_pos hp
  have hWpos (p : Point) : 0 < inwardWeight p := Real.exp_pos _
  have hWle (p : Point) (hp : p ∈ S) : inwardWeight p ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg hp.2.2 (hmin.trans_le hp.1).le)
  have htoJet {f : Point → ℝ}
      (h : ∀ (k : ℕ) (v : Fin k → Point), ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ,
        ∀ Γ r : ℝ, Γmin ≤ Γ → Γ ≤ Γmax → r ≤ 0 →
        |iteratedFDeriv ℝ k f (Γ, r) v| ≤ C * (1 + |r|) ^ N * Real.exp (r / Γ)) :
      JetBound S inwardWeight f := by
    apply jetBound_of_evaluations (fun p _ ↦ (hWpos p).le)
    intro k v
    obtain ⟨C, hC, N, hb⟩ := h k v
    exact ⟨C, hC, N, fun p hp ↦ hb p.1 p.2 hp.1 hp.2.1 hp.2.2⟩
  have bu : JetBound S inwardWeight u :=
    htoJet (iteratedFDeriv_layer_root_left_bound hmin)
  have buPoly : JetBound S (fun _ ↦ 1) u := by
    intro k
    obtain ⟨C, hC, N, hb⟩ := bu k
    refine ⟨C, hC, N, fun p hp ↦ (hb p hp).trans ?_⟩
    exact mul_le_mul_of_nonneg_left (hWle p hp)
      (mul_nonneg hC.le (pow_nonneg (zero_le_one.trans (radiusWeight_ge_one p)) _))
  have hlow (p : Point) (hp : p ∈ S) :
      Real.exp (-1 / Γmin) * inwardWeight p ≤ u p := by
    refine (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (hWpos p).le).trans
      (layer_root_left_bounds (hmin.trans_le hp.1) hp.2.2).1
    simpa only [neg_div] using neg_le_neg (one_div_le_one_div_of_le hmin hp.1)
  have buInv := JetBound.inv hmin (fun p _ ↦ hWpos p) hu hupos bu (Real.exp_pos _) hlow
  have huInv := hu.inv (fun p hp ↦ (hupos p hp).ne')
  let f : Point → ℝ := fun p ↦ F p * (u p)⁻¹
  have hf : ContDiffOn ℝ ∞ f positiveLayer := hF.mul huInv
  have bf : JetBound S (fun _ ↦ 1) f := by
    have h := (htoJet hsource).mul hmin (fun p _ ↦ (hWpos p).le)
      (fun p _ ↦ (inv_pos.mpr (hWpos p)).le) hF huInv buInv
    simpa only [mul_inv_cancel₀ (Real.exp_ne_zero _), inwardWeight, Pi.inv_apply] using h
  let d : Point → ℝ := fun p ↦ p.1 + u p
  have hd : ContDiffOn ℝ ∞ d positiveLayer := contDiff_fst.contDiffOn.add hu
  have hdpos (p : Point) (hp : p ∈ positiveLayer) : 0 < d p := add_pos hp (hupos p hp)
  have bd := (jetBound_fst Γmin Γmax).add_polynomial hmin contDiff_fst.contDiffOn hu buPoly
  have bdInv : JetBound S (fun _ ↦ 1) (fun p ↦ (d p)⁻¹) := by
    simpa only [inv_one] using JetBound.inv hmin (fun _ _ ↦ zero_lt_one) hd hdpos bd hmin
      (fun p hp ↦ (mul_one Γmin).trans_le
        (hp.1.trans (le_add_of_nonneg_right (hupos p (mem_positiveLayer hmin hp)).le)))
  let A : Point → ℝ := fun p ↦ u p * (d p)⁻¹
  have hA : ContDiffOn ℝ ∞ A positiveLayer := hu.mul (hd.inv fun p hp ↦ (hdpos p hp).ne')
  have bA : JetBound S inwardWeight A := by
    simpa only [mul_one, Pi.inv_apply] using bu.mul hmin (fun p _ ↦ (hWpos p).le)
      (fun _ _ ↦ zero_le_one) hu (hd.inv fun p hp ↦ (hdpos p hp).ne') bdInv
  let I : Point → ℝ := fun p ↦ ∫ t in Ioc (0 : ℝ) 1, f (rescaleRadius t p)
  have bI := bf.integral_unit hmin hf
  have hI : ContDiffOn ℝ ∞ I positiveLayer := by
    apply ContDiffOn.parametric_integral isOpen_positiveLayer isCompact_Icc
      Ioc_subset_Icc_self _ measure_Ioc_lt_top.ne
    exact hf.comp contDiff_rescaleRadius.contDiffOn (fun _ hx ↦ hx.1)
  have bR : JetBound S (fun _ ↦ 1) (fun p ↦ p.2 * I p) := by
    simpa only [mul_one] using (jetBound_snd Γmin Γmax).mul hmin
      (fun _ _ ↦ zero_le_one) (fun _ _ ↦ zero_le_one) contDiff_snd.contDiffOn hI bI
  have bB : JetBound S inwardWeight (fun p ↦ A p * (p.2 * I p)) := by
    simpa only [mul_one] using bA.mul hmin (fun p _ ↦ (hWpos p).le)
      (fun _ _ ↦ zero_le_one) hA (contDiff_snd.contDiffOn.mul hI) bR
  have hformula : (fun p : Point ↦
      layerLinear p.1 (layerRoot p.1) (fun t ↦ F (p.1, t)) p.2) =
      fun p ↦ A p * (p.2 * I p) := by
    funext p
    rw [layerLinear_apply]
    change u p / d p * (∫ t in 0..p.2, f (p.1, t)) = A p * (p.2 * I p)
    rw [div_eq_mul_inv]
    congr 1
    unfold I
    rw [← intervalIntegral.integral_of_le zero_le_one]
    simpa only [rescaleRadius_apply, smul_eq_mul, mul_zero, mul_one, mul_comm p.2, zero_mul, one_mul] using
      (intervalIntegral.smul_integral_comp_mul_left (a := (0 : ℝ)) (b := (1 : ℝ))
        (f := fun t ↦ f (p.1, t)) p.2).symm
  rw [hformula]
  obtain ⟨C, hC, N, hb⟩ := bB n
  exact ⟨C, hC, N, fun Γ r hlo hhi hr ↦ hb (Γ, r) ⟨hlo, hhi, hr⟩⟩

end NLW
