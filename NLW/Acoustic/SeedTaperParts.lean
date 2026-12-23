module

public import NLW.Acoustic.SeedTaperPackets
public import NLW.Acoustic.SeedTaperGood
public import NLW.Angular.InverseWords
import NLW.Angular.EnvelopeWords
import NLW.Angular.InwardResidualHeat
import NLW.Angular.TaperJets
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Functions on the sphere in the class of the slices

Section 3.4, (3.30). A function of the null height and of the point of the sphere whose radial
derivatives and scaled rotation words are bounded belongs to the class of the slices `|x| < 2` of
the packet atlas, in the scaled variable `x = (κ - 1)/ε`. The packet tapers belong to the class.
Both statements assume `12 D ≤ J`, and the first also smoothness on a half line containing `|κ - 1|
≤ 2 ε` with bounds uniform over the charts.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)

/-- Composition with an affine map whose linear part is a contraction does not
increase the norms of the derivatives. -/
theorem seedTaper_norm_iteratedFDeriv_comp_affine_le {E F G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
    [NormedSpace ℝ G] (L : E →L[ℝ] F) (hL : ‖L‖ ≤ 1) (c : F) {f : F → G} {x : E}
    (hf : ContDiffAt ℝ ∞ f (L x + c)) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun z ↦ f (L z + c)) x‖ ≤ ‖iteratedFDeriv ℝ n f (L x + c)‖ := by
  let g : F → G := fun y ↦ f (y + c)
  have hg : ContDiffAt ℝ ∞ g (L x) :=
    ContDiffAt.comp (f := fun y : F ↦ y + c) (L x) hf (contDiffAt_id.add contDiffAt_const)
  have hn : (n : ℕ∞ω) ≤ ∞ := by simp
  obtain ⟨U, hU, hx, hs⟩ := hg.contDiffOn' hn (by simp)
  rw [insert_eq_of_mem (mem_univ (L x)), univ_inter] at hs
  have hV : IsOpen (L ⁻¹' U) := hU.preimage L.continuous
  have h1 := L.iteratedFDerivWithin_comp_right hs hU.uniqueDiffOn hV.uniqueDiffOn hx
    (i := n) le_rfl
  rw [iteratedFDerivWithin_of_isOpen n hV hx, iteratedFDerivWithin_of_isOpen n hU hx] at h1
  have h2 : iteratedFDeriv ℝ n g (L x) = iteratedFDeriv ℝ n f (L x + c) :=
    iteratedFDeriv_comp_add_right n c (L x)
  change ‖iteratedFDeriv ℝ n (g ∘ L) x‖ ≤ _
  rw [h1, h2]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hL)

/-- Compositions with affine contractions of functions with uniform bounds of the
derivatives, smooth and periodic in the two angles, belong to the class. -/
theorem seedTaperClass_of_affine {K F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {W : SeedTaperWindow K} (L : K → Lift →L[ℝ] F) (hL : ∀ k, ‖L k‖ ≤ 1) (c : K → F)
    {f : K → F → ℝ} (hf : ∀ k, ∀ q ∈ W.dom k, ContDiffAt ℝ ∞ (f k) (L k q + c k))
    {B : ℕ → ℝ} (hB0 : ∀ j, 0 ≤ B j)
    (hB : ∀ k, ∀ q ∈ W.dom k, ∀ j, ‖iteratedFDeriv ℝ j (f k) (L k q + c k)‖ ≤ B j)
    (hp₁ : ∀ k, ∀ z ∈ W.slab k, ∀ t,
      Function.Periodic (fun s ↦ f k (L k (z, (s, t)) + c k)) (2 * Real.pi))
    (hp₂ : ∀ k, ∀ z ∈ W.slab k, ∀ s,
      Function.Periodic (fun t ↦ f k (L k (z, (s, t)) + c k)) (2 * Real.pi)) :
    SeedTaperClass W fun k q ↦ f k (L k q + c k) := by
  refine fun n ↦ ⟨⟨fun k q hq ↦ ?_, hp₁, hp₂⟩, ∑ j ∈ Finset.range (n + 1), B j,
    Finset.sum_nonneg fun j _ ↦ hB0 j, 0, fun k q hq j hj ↦ ?_⟩
  · exact (ContDiffAt.comp (f := fun z ↦ L k z + c k) q (hf k q hq)
      ((L k).contDiff.contDiffAt.add contDiffAt_const)).contDiffWithinAt
  · rw [pow_zero, mul_one]
    exact (seedTaper_norm_iteratedFDeriv_comp_affine_le (L k) (hL k) (c k) (hf k q hq) j).trans
      ((hB k q hq j).trans (Finset.single_le_sum (f := B) (fun k _ ↦ hB0 k)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))))

namespace SeedTaperPacketFamily

variable {ι : Type*} {N Λ : ℕ} {aStar : ℝ} (P : SeedTaperPacketFamily ι N Λ aStar)

private def slowCLM (e : ℝ) : Lift →L[ℝ] ProfilePoint :=
  ((e • (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))).prod (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).comp
    (ContinuousLinearMap.fst ℝ (ℝ × (ℝ × ℝ)) (ℝ × ℝ))

private theorem norm_slowCLM_le {e : ℝ} (he : 0 ≤ e) (he₁ : e ≤ 1) : ‖slowCLM e‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q ↦ ?_
  rw [one_mul]
  refine max_le ?_ ((norm_snd_le q.1).trans (norm_fst_le q))
  change ‖e * q.1.1‖ ≤ _
  rw [norm_mul, Real.norm_of_nonneg he]
  exact (mul_le_of_le_one_left (norm_nonneg _) he₁).trans ((norm_fst_le q.1).trans (norm_fst_le q))

/-- (3.30) for the slow part: functions of the null height and of the point of the sphere with
bounded radial derivatives and scaled rotation words, in the scaled variable `x = (κ - 1)/ε`. -/
theorem slow_class (h12 : ∀ i, 12 * P.D i ≤ P.J i) {a : P.ChartIndex → ℝ}
    (ha : ∀ k, a k ≤ 1 - 2 * P.eps k.1) {G : P.ChartIndex → ℝ × Space → ℝ}
    (hG : ∀ k, ContDiffOn ℝ ∞ (G k) (Ici (a k) ×ˢ (univ : Set Space))) {W : ℕ → ℝ}
    (hW : ∀ n, 0 ≤ W n) (hword : ∀ n k m (w : List (Fin 3 × Fin 3)), m + w.length ≤ n →
      ∀ t ≥ a k, ∀ y : UnitSphere, |scaledSphereWord (P.J k.1) w (fun x ↦ iteratedDerivWithin m
        (fun s ↦ G k (s, (x : Space))) (Ici (a k)) t) y| ≤ W n) :
    SeedTaperClass P.atlas.toSeedTaperWindow
      fun k q ↦ G k (1 + P.eps k.1 * q.1.1, (P.atlas.point k q.1.2 : Space)) := by
  obtain ⟨A, hA, hchart⟩ := exists_jetSeminorm_inwardChartSlowPotential_le
  have hD (k : P.ChartIndex) : 1 ≤ P.D k.1 := le_trans (by norm_num) (P.D_ge k.1)
  have hD0 (k : P.ChartIndex) : 0 < P.D k.1 := zero_lt_one.trans_le (hD k)
  have hB5 (k : P.ChartIndex) : (0 : ℝ) < 5 * P.D k.1 := mul_pos (by norm_num) (hD0 k)
  have hBC (k : P.ChartIndex) : 5 * P.D k.1 < 6 * P.D k.1 := by linarith only [hD0 k]
  have hCJ (k : P.ChartIndex) : 6 * P.D k.1 < P.J k.1 := by linarith only [hD0 k, h12 k.1]
  let f (k : P.ChartIndex) : ProfilePoint → ℂ := inwardChartSlowPotential (P.chartCenter k)
    (P.J k.1) (hB5 k) (hBC k) (Complex.ofRealCLM ∘ G k)
  have hf (k : P.ChartIndex) : ContDiffOn ℝ ∞ (f k) (profileDomain (a k)) :=
    contDiffOn_inwardChartSlowPotential _ (hB5 k) (hBC k) (hCJ k)
      (Complex.ofRealCLM.contDiff.comp_contDiffOn (hG k))
  let c : ProfilePoint := (1, 0)
  have hLc (k : P.ChartIndex) (q : Lift) :
      slowCLM (P.eps k.1) q + c = (1 + P.eps k.1 * q.1.1, q.1.2) :=
    Prod.ext (add_comm _ _) (add_zero _)
  have hmem {k : P.ChartIndex} {q : Lift} (hq : q ∈ P.atlas.dom k) :
      a k < 1 + P.eps k.1 * q.1.1 := by
    have h1 : -2 < q.1.1 := hq.1.1.1
    have h2 := mul_lt_mul_of_pos_left h1 (P.eps_pos k.1)
    linarith only [h2, ha k]
  have hnhds {k : P.ChartIndex} {q : Lift} (hq : q ∈ P.atlas.dom k) :
      profileDomain (a k) ∈ 𝓝 (slowCLM (P.eps k.1) q + c) := by
    rw [hLc]
    exact prod_mem_nhds (Ici_mem_nhds (hmem hq)) univ_mem
  have hsm {k : P.ChartIndex} {q : Lift} (hq : q ∈ P.atlas.dom k) :
      ContDiffAt ℝ ∞ (f k) (slowCLM (P.eps k.1) q + c) := (hf k).contDiffAt (hnhds hq)
  have hval {k : P.ChartIndex} {q : Lift} (hq : q ∈ P.atlas.dom k) :
      G k (1 + P.eps k.1 * q.1.1, (P.atlas.point k q.1.2 : Space)) =
        (f k (slowCLM (P.eps k.1) q + c)).re := by
    have h1 : frameChartPlanarNorm q.1.2 ≤ 5 * P.D k.1 :=
      (show frameChartPlanarNorm q.1.2 < P.chartRadius k from hq.1.2).le.trans (P.chartRadius_le k)
    have h2 : (inwardPlanarBump (hB5 k) (hBC k) !₂[q.1.2.1, q.1.2.2] : ℝ) = 1 := by
      apply ContDiffBump.one_of_mem_closedBall
      rw [mem_closedBall_zero_iff]
      exact h1
    have h3 : (P.atlas.point k q.1.2 : Space) =
        (P.J k.1)⁻¹ • frameChart (P.chartCenter k) (P.J k.1) q.1.2 := P.atlas.coe_point hq.1.2
    rw [hLc]
    simp only [f, inwardChartSlowPotential, h2, Complex.ofReal_one, one_mul, Function.comp_apply]
    rw [h3]
    rfl
  have hre (k : P.ChartIndex) (q : Lift) (hq : q ∈ P.atlas.dom k) :
      ContDiffAt ℝ ∞ (fun z ↦ (f k z).re) (slowCLM (P.eps k.1) q + c) :=
    Complex.reCLM.contDiff.contDiffAt.comp _ (hsm hq)
  refine SeedTaperClass.congr (seedTaperClass_of_affine (W := P.atlas.toSeedTaperWindow)
    (fun k ↦ slowCLM (P.eps k.1)) (fun k ↦ norm_slowCLM_le (P.eps_pos k.1).le (P.eps_le_one k.1))
    (fun _ ↦ c) (f := fun k z ↦ (f k z).re) hre (B := fun n ↦ A n * W n)
    (fun n ↦ mul_nonneg (hA n) (hW n)) (fun k q hq n ↦ ?_) (fun _ _ _ _ _ ↦ rfl)
    fun _ _ _ _ _ ↦ rfl) fun k q hq ↦ hval hq
  have h1 := Complex.reCLM.norm_iteratedFDeriv_comp_left (n := n) (hsm hq) (by simp)
  have h2 : ‖Complex.reCLM‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
    rw [one_mul]
    exact Complex.abs_re_le_norm z
  refine h1.trans ((mul_le_of_le_one_left (norm_nonneg _) h2).trans ?_)
  have h3 := hchart (hD k) (h12 k.1) (P.chartCenter k) (u := fun t y ↦ G k (t, (y : Space)))
    (hG k) (fun _ _ _ ↦ rfl) (fun _ ↦ W n) (fun _ _ ↦ hW n) n 0
    (fun m w hw t ht y ↦ hword n k m w hw t ht y)
    ⟨slowCLM (P.eps k.1) q + c, mem_of_mem_nhds (hnhds hq)⟩
  rw [jetSeminorm_zeroMode_eq_norm_iteratedFDerivWithin] at h3
  rwa [iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_profile_domain (a k))
    ((hsm hq).of_le (by simp)) (mem_of_mem_nhds (hnhds hq))] at h3

/-- The taper of the packet of a chart, zero on the charts away from the tapers. -/
@[expose] def taper : P.ChartIndex → Lift → ℝ
  | ⟨i, .inl k⟩, q => radialCutoff (P.packet i).taper_pos (P.packet i).taper_lt
      ((P.atlas.point ⟨i, .inl k⟩ q.1.2 : Space) - ((P.packet i).centers k : Space))
  | ⟨_, .inr _⟩, _ => 0

/-- The packet tapers belong to the class. -/
theorem taper_class (h12 : ∀ i, 12 * P.D i ≤ P.J i) :
    SeedTaperClass P.atlas.toSeedTaperWindow P.taper := by
  let g : P.ChartIndex → Space → ℝ
    | ⟨i, .inl k⟩ => fun x ↦ radialCutoff (P.packet i).taper_pos (P.packet i).taper_lt
        (x - ((P.packet i).centers k : Space))
    | ⟨_, .inr _⟩ => fun _ ↦ 0
  have hg (k : P.ChartIndex) : ContDiff ℝ ∞ (g k) := by
    obtain ⟨i, k | c⟩ := k
    · exact (contDiff_radialCutoff _ _).comp (contDiff_id.sub contDiff_const)
    · exact contDiff_const
  choose C hC hb using exists_bound_iteratedFDeriv_radialCutoff_three_four
  have hjet (k : P.ChartIndex) (n : ℕ) (x : Space) :
      ‖iteratedFDeriv ℝ n (g k) x‖ ≤ C n * ((1 / P.J k.1)⁻¹) ^ n := by
    have hJ := P.J_pos k.1
    have hD : 1 ≤ P.D k.1 := le_trans (by norm_num) (P.D_ge k.1)
    obtain ⟨i, k | c⟩ := k
    · refine (hb n hJ (zero_lt_one.trans_le hD) (P.packet i).taper_pos (P.packet i).taper_lt
        ((P.packet i).centers k : Space) n le_rfl x).trans ?_
      rw [one_div, inv_inv]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (div_nonneg hJ.le (zero_le_one.trans hD)) (div_le_self hJ.le hD) n) (hC n)
    · change ‖iteratedFDeriv ℝ n (fun _ : Space ↦ (0 : ℝ)) x‖ ≤ _
      rw [iteratedFDeriv_fun_zero]
      exact norm_zero.trans_le (mul_nonneg (hC n) (by positivity))
  choose W hW hword using exists_bound_scaledSphereWord_of_iteratedFDeriv C
  have h1 := P.slow_class h12 (a := fun k ↦ 1 - 2 * P.eps k.1) (fun _ ↦ le_rfl)
    (G := fun k z ↦ g k z.2) (fun k ↦ ((hg k).comp contDiff_snd).contDiffOn) (W := W) hW
    fun n k m w hw t ht y ↦ by
      cases m with
      | zero =>
        simp only [iteratedDerivWithin_zero]
        exact hword n (P.packet k.1).radius_ge_one le_rfl (hg k) (fun j _ y ↦ hjet k j y) w
          (by omega) y
      | succ m =>
        have h2 (x : UnitSphere) : iteratedDerivWithin (m + 1) (fun _ : ℝ ↦ g k (x : Space))
            (Ici (1 - 2 * P.eps k.1)) t = 0 := by
          rw [iteratedDerivWithin_const, ite_eq_right (Nat.succ_ne_zero m)]
        simp only [h2]
        have h3 := scaledSphereWord_const_mul (P.J k.1) w 0 (fun _ : UnitSphere ↦ (0 : ℝ))
        simp only [zero_mul] at h3
        rw [h3, abs_zero]
        exact hW n
  refine h1.congr fun k q _ ↦ ?_
  obtain ⟨i, k | c⟩ := k <;> rfl

end SeedTaperPacketFamily

end NLW
