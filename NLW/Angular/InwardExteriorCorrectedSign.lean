module

public import NLW.Angular.InwardGlobalSign
public import NLW.Angular.InwardSlowVelocityJets
public import NLW.Angular.InwardSignedTilt

import all NLW.Angular.InwardSlowEvaluatedRemainder
import all NLW.Angular.InwardSlowLogRemainder
import NLW.Angular.InwardMeanError
import NLW.Angular.HeatIntrinsic
import NLW.Angular.MixedLaplacian
import NLW.Angular.InverseWords
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Data.Fin.VecNotation

/-! # Exterior estimates for the cubic-corrected inward graph -/

public section

open Set Filter
open scoped ContDiff Topology BigOperators

namespace NLW

local notation "Plane" => ℝ × ℝ

private theorem slow_mixed_jet_sum {ι : Type*} {a J t : ℝ} (s : Finset ι)
    {F : ι → ℝ × Space → ℝ} (hF : ∀ j ∈ s, ContDiffOn ℝ ∞ (F j) (Ici a ×ˢ univ))
    (ht : a ≤ t) (l : ℕ) (w : List (Fin 3 × Fin 3)) (y : UnitSphere) :
    inwardSlowMixedJet a J l w (fun k x ↦ ∑ j ∈ s, F j (k, x)) t y =
      ∑ j ∈ s, inwardSlowMixedJet a J l w (fun k x ↦ F j (k, x)) t y := by
  have he : EqOn (fun k ↦ scaledSphereWord J w
      (fun x ↦ ∑ j ∈ s, F j (k, (x : Space))) y)
      (fun k ↦ ∑ j ∈ s, scaledSphereWord J w (fun x ↦ F j (k, x)) y) (Ici a) := by
    intro k hk
    have hslice (j) (hj : j ∈ s) : ContDiff ℝ ∞ (fun x : Space ↦ F j (k, x)) :=
      (hF j hj).comp_contDiff (contDiff_const.prodMk contDiff_id) (fun x ↦ ⟨hk, mem_univ x⟩)
    dsimp only
    rw [scaledSphereWord_restrict J w (ContDiff.sum hslice),
      scaledAngularWord_finset_sum s J w hslice]
    exact Finset.sum_congr rfl fun j hj ↦ (congrFun (scaledSphereWord_restrict J w (hslice j hj)) y).symm
  unfold inwardSlowMixedJet
  rw [iteratedDerivWithin_congr he ht, iteratedDerivWithin_fun_sum ht (uniqueDiffOn_Ici a)]
  exact fun j hj ↦ ((contDiffOn_inward_scaledSphereWord (hF j hj) w y) t ht).of_le (by simp)

namespace InwardSequenceStage

open SlowProfile

/-- On the closed angular annulus, the mixed radial and scaled rotation jets
of the flat-cutoff model difference gain two powers of epsilon from the
potential weights. The cutoff is locally constant at the evaluation radius. -/
theorem exists_acousticModelGraphRhs_sphereSlow_sub_exterior_annulus_mixedJet_le
    {ι : Type*} {a ε D D₁ J d : ι → ℝ} {aStar : ℝ} {N Λ M : ℕ}
    (P : ∀ u, InwardPacketData N Λ aStar (J u) (D u) (d u))
    (hN : 0 < N) (hΛ : 4 ≤ Λ) (c : ℕ → ℝ) (ℓ : ℝ)
    (p : ∀ u k, InitialProfile (a u) (incidentLabels hN hΛ) ((P u).envelope k))
    (S : ∀ u, ℕ → InwardSequenceStage (a u) (fun _ : Unit ↦ (P u).count))
    (ha : ∀ u, 0 ≤ a u) (hε : ∀ u, 0 < ε u) (hε₁ : ∀ u, ε u ≤ 1)
    (hD : ∀ u, D u = ε u ^ (-(1 / 256 : ℝ)))
    (hD₁ : ∀ u, 1 ≤ D₁ u) (hscale : ∀ u, D₁ u ≤ ε u ^ (-(1 / 128 : ℝ)))
    (hJ : ∀ u, 12 * D u ≤ J u)
    (hS : ∀ u k, (tsupport ((P u).envelope k)).Nonempty)
    (hbound : ∀ n q b s : ℕ, ∃ B ≥ (0 : ℝ),
      (∀ r ≤ M, ∀ u k j, j ≤ r + 2 → ∀ l ≤ n, ∀ w ≤ q, ∀ z : profileDomain (a u),
        profileSlowWeight (tsupport ((P u).envelope k)) b s z *
          ((S u r).fast () k j).jetSeminorm l w z ≤ B * D₁ u ^ (8 * j)) ∧
      (∀ r ≤ M, ∀ u j, j ≤ r → ∀ l (w : List (Fin 3 × Fin 3)), l + w.length ≤ n →
        ∀ t ≥ a u, ∀ y : UnitSphere,
          |scaledSphereWord (J u) w (fun x ↦ iteratedDerivWithin l
            (fun s ↦ ((S u r).slow () j).value (s, x)) (Ici (a u)) t) y| ≤
            B * D₁ u ^ (8 * j + 2) / (1 + t / D₁ u ^ 2) ^ b))
    (hist : ∀ u, History (fun _ : Unit ↦ P u) (fun _ ↦ D₁ u) hN hΛ
      (fun _ ↦ p u) c ℓ M (S u))
    (hfirst : ∀ u r, r ≤ M → SolvesInwardSphericalHeat (J u)
      (inwardStepHeatSource (P u) (incidentLabels hN hΛ) c ℓ 2
        ((S u r).fast ()) ((S u r).slow ())) ((S u r).slow () 0))
    (m L : ℕ) (q : ℝ) :
    ∃ C ≥ (0 : ℝ), ∀ u r, r ≤ M → ∀ k (κ : Ici (a u)) (y : UnitSphere),
      3 * D u ≤ dist (J u • (y : Space)) (J u • ((P u).centers k : Space)) →
      dist (J u • (y : Space)) (J u • ((P u).centers k : Space)) ≤ 4 * D u →
      ∀ (w : List (Fin 3 × Fin 3)), w.length ≤ L →
      ∀ (K L₀ δ : ℝ), (κ : ℝ) / K < 1 / 4 →
      ∀ (Ω : Plane) (Gb : ℝ → ℝ) (t : ℝ),
        |inwardSlowMixedJet (a u) (J u) m w (fun s z ↦
          acousticModelGraphRhs (J u) L₀ δ
            (inwardPhysicalTaperedGraph K (ε u) Ω Gb ((S u r).sphereSlow (P u) r (ε u))) t s z -
          exteriorSlowModelRhs (P u) (S u r) c ℓ r (ε u) K L₀ δ Gb s z) κ y| ≤
            C * ε u ^ (q + 2) := by
  obtain ⟨C, hC, hdefect⟩ := exists_inward_heat_defect_annulus_le_rpow P (incidentLabels hN hΛ)
    c ℓ S ha hε hε₁ hD hD₁ hscale hJ hS hbound m L q
  refine ⟨2 * (M + 1 : ℕ) * C, by positivity, ?_⟩
  intro u r hr k κ y hlo hhi w hw K L₀ δ hcut Ω Gb t
  let F := (S u r).fast ()
  let H := (S u r).slow ()
  let Hc := fun j ↦ Complex.ofRealCLM ∘ (H j).value
  let A := incidentLabels hN hΛ
  let f (j : ℕ) (z : ℝ × Space) :=
    inwardStepHeatSource (P u) A c ℓ (j + 2) F H z.1 z.2 -
      (inwardSlowHeatSource (a u) c ℓ Hc (j + 2) z.1 z.2).re
  have hH (j : ℕ) : ContDiffOn ℝ ∞ (Hc j) (Ici (a u) ×ˢ univ) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn (H j).smooth
  have hf (j : ℕ) : ContDiffOn ℝ ∞ (f j) (Ici (a u) ×ˢ univ) := by
    apply ContDiffOn.sub
    · exact Complex.reCLM.contDiff.comp_contDiffOn
        (contDiffOn_inwardPacketHeatSourceAmbient A.P A.d Λ c ℓ Hc hH F (P u).centers
          (P u).taper_pos (P u).taper_lt (P u).chart_pos (P u).chart_lt (P u).chart_inside (j + 2))
    · exact Complex.reCLM.contDiff.comp_contDiffOn (contDiffOn_inwardSlowHeatSource c ℓ hH (j + 2))
  let b (j : ℕ) := -2 * ε u ^ (j + 2)
  let G (s : ℝ) (z : UnitSphere) := ∑ j ∈ Finset.range (r + 1), b j * f j (s, z)
  have hnear : ∀ᶠ s : ℝ in 𝓝[ Ici (a u)] (κ : ℝ), s / K < 1 / 4 :=
    nhdsWithin_le_nhds ((continuous_id.div_const K).continuousAt.eventually (Iio_mem_nhds hcut))
  have he : (fun s ↦ scaledSphereWord (J u) w (fun z ↦
      acousticModelGraphRhs (J u) L₀ δ
        (inwardPhysicalTaperedGraph K (ε u) Ω Gb ((S u r).sphereSlow (P u) r (ε u))) t s z -
          exteriorSlowModelRhs (P u) (S u r) c ℓ r (ε u) K L₀ δ Gb s z) y)
      =ᶠ[𝓝[ Ici (a u)] (κ : ℝ)] (fun s ↦ scaledSphereWord (J u) w (G s) y) := by
    filter_upwards [hnear, self_mem_nhdsWithin] with s hs ha
    congr 1
    funext z
    rw [(hist u).acousticModelGraphRhs_sphereSlow_sub_exterior_eq_heat_defect (P u) hr
      (hfirst u r hr) (ε u) K L₀ δ Ω Gb t ⟨s, ha⟩ z,
      inwardRadialCutoff_eq_one hs.le, mul_one, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ (mul_assoc (-2) (ε u ^ (j + 2)) (f j (s, z))).symm
  have he₀ := he.eq_of_nhdsWithin κ.property
  change |iteratedDerivWithin m _ _ _| ≤ _
  rw [he.iteratedDerivWithin_eq (n := m) he₀]
  change |inwardSlowMixedJet (a u) (J u) m w G κ y| ≤ _
  rw [slow_mixed_jet_sum (Finset.range (r + 1))
    (F := fun j z ↦ b j * f j z) (fun j _ ↦ contDiffOn_const.mul (hf j)) κ.property]
  simp only [inwardSlowMixedJet, scaledSphereWord_const_mul, iteratedDerivWithin_const_mul_field]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ Finset.range (r + 1), 2 * ε u ^ 2 * (C * ε u ^ q) := by
      apply Finset.sum_le_sum
      intro j hj
      have hjr : j ≤ r := Finset.mem_range_succ_iff.mp hj
      have hd := hdefect r hr (j + 2) (by omega) (by omega) u k κ y hlo hhi w hw
      rw [abs_mul]
      apply mul_le_mul _ hd (abs_nonneg _) (by positivity)
      dsimp only [b]
      rw [abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
        abs_of_nonneg (pow_nonneg (hε u).le _), pow_add]
      exact mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_left (sq_nonneg (ε u)) (pow_le_one₀ (hε u).le (hε₁ u)))
        (by norm_num)
    _ = (r + 1 : ℕ) * (2 * ε u ^ 2 * (C * ε u ^ q)) := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (M + 1 : ℕ) * (2 * ε u ^ 2 * (C * ε u ^ q)) := mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ hr)
      (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
        (mul_nonneg hC (Real.rpow_nonneg (hε u).le _)))
    _ = _ := by rw [Real.rpow_add (hε u), Real.rpow_two]; ring

end InwardSequenceStage

section Reciprocal

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A fast velocity difference stays fast after taking the reciprocal and
dividing by epsilon squared, even when higher velocity jets have polynomial
growth. The reciprocal margins are only required on the estimating set. -/
theorem exists_rapid_normalized_reciprocal_sub_jets
    {ε : ι → ℝ} (hε : ∀ i, 0 < ε i) (hε₁ : ∀ i, ε i ≤ 1)
    (X : ι → Set E) {V W : ι → E → ℝ}
    (hV : ∀ i, ContDiff ℝ ∞ (V i)) (hW : ∀ i, ContDiff ℝ ∞ (W i))
    (hV₀ : ∀ i x, x ∈ X i → V i x ≠ 0)
    (hW₀ : ∀ i x, x ∈ X i → W i x ≠ 0)
    (hVpoly : ∀ n : ℕ, ∃ (C : ℝ) (b : ℕ), 0 ≤ C ∧ ∀ i x, x ∈ X i →
      ‖iteratedFDeriv ℝ n (V i) x‖ ≤ C * (ε i)⁻¹ ^ b)
    (hWpoly : ∀ n : ℕ, ∃ (C : ℝ) (b : ℕ), 0 ≤ C ∧ ∀ i x, x ∈ X i →
      ‖iteratedFDeriv ℝ n (W i) x‖ ≤ C * (ε i)⁻¹ ^ b)
    (A : ℝ) (a : ℕ)
    (hVi : ∀ i x, x ∈ X i → |(V i x)⁻¹| ≤ A * (ε i)⁻¹ ^ a)
    (hWi : ∀ i x, x ∈ X i → |(W i x)⁻¹| ≤ A * (ε i)⁻¹ ^ a)
    (hfast : ∀ (n : ℕ) (q : ℝ), ∃ C ≥ 0, ∀ i x, x ∈ X i →
      ‖iteratedFDeriv ℝ n (V i - W i) x‖ ≤ C * ε i ^ q)
    (n : ℕ) (q : ℝ) :
    ∃ C ≥ 0, ∀ i x, x ∈ X i →
      ‖iteratedFDeriv ℝ n (fun z ↦ (1 / W i z - 1 / V i z) / ε i ^ 2) x‖ ≤ C * ε i ^ q := by
  let U (i : ι) : Set E := {x | V i x ≠ 0 ∧ W i x ≠ 0}
  have hU i : IsOpen (U i) :=
    ((hV i).continuous.isOpen_preimage _ isClosed_singleton.isOpen_compl).inter
      ((hW i).continuous.isOpen_preimage _ isClosed_singleton.isOpen_compl)
  have hX i : X i ⊆ U i := fun x hx ↦ ⟨hV₀ i x hx, hW₀ i x hx⟩
  have hVp := exists_polynomial_jets_inv_family hε hε₁ hV hV₀ hVpoly A a hVi
  have hWp := exists_polynomial_jets_inv_family hε hε₁ hW hW₀ hWpoly A a hWi
  have hVs i : ContDiffOn ℝ ∞ (fun z ↦ (V i z)⁻¹) (U i) :=
    (hV i).contDiffOn.inv (fun _ hz ↦ hz.1)
  have hWs i : ContDiffOn ℝ ∞ (fun z ↦ (W i z)⁻¹) (U i) :=
    (hW i).contDiffOn.inv (fun _ hz ↦ hz.2)
  have hfirst := exists_rapid_jets_mul_polynomial_jets ε hε U X hU hX
    (fun i ↦ ((hV i).sub (hW i)).contDiffOn) hVs hfast hVp
  obtain ⟨C, hC, hbound⟩ := exists_rapid_jets_mul_polynomial_jets ε hε U X hU hX
    (fun i ↦ (((hV i).sub (hW i)).contDiffOn).mul (hVs i)) hWs hfirst hWp n (q + 2)
  refine ⟨C, hC, fun i x hx ↦ ?_⟩
  let f (z : E) := ((V i z - W i z) * (V i z)⁻¹) * (W i z)⁻¹
  have he : (fun z ↦ (1 / W i z - 1 / V i z) / ε i ^ 2) =ᶠ[𝓝 x]
      (fun z ↦ (ε i ^ 2)⁻¹ • f z) := by
    filter_upwards [(hU i).mem_nhds (hX i hx)] with z hz
    change V i z ≠ 0 ∧ W i z ≠ 0 at hz
    simp only [f, smul_eq_mul, div_eq_mul_inv, one_mul]
    field_simp [hz.1, hz.2]
  have hf : ContDiffAt ℝ n f x :=
    (((((hV i).sub (hW i)).contDiffAt.mul ((hV i).contDiffAt.inv (hV₀ i x hx))).mul
      ((hW i).contDiffAt.inv (hW₀ i x hx))).of_le (by simp))
  rw [(he.iteratedFDeriv ℝ n).eq_of_nhds, iteratedFDeriv_const_smul_apply' hf, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg (ε i)))]
  refine (mul_le_mul_of_nonneg_left (hbound i x hx) (inv_nonneg.mpr (sq_nonneg (ε i)))).trans_eq ?_
  rw [Real.rpow_add (hε i), Real.rpow_two]
  field_simp [(hε i).ne']

end Reciprocal

section Displacement

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem norm_radial_graph_path_jet_le {H : E → ℝ} (hH : ContDiff ℝ ∞ H)
    {t B D : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hD : 1 ≤ D) {k : ℕ} (hk : 1 ≤ k) (x : E)
    (hj : ‖iteratedFDeriv ℝ k H x‖ ≤ D) :
    ‖iteratedFDeriv ℝ k (fun y ↦ (B + t * H y, y)) x‖ ≤ D ^ k := by
  have hth := hH.const_smul t
  have he : (fun y ↦ B + t * H y) = fun y ↦ B + t • H y := rfl
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hfirst : ContDiff ℝ ∞ (fun y ↦ B + t * H y) :=
    contDiff_const.add (contDiff_const.mul hH)
  have hsecond : ContDiff ℝ ∞ (fun y : E ↦ y) := contDiff_id
  rw [iteratedFDeriv_prodMk hfirst.contDiffAt hsecond.contDiffAt (by simp),
    ContinuousMultilinearMap.opNorm_prod, max_le_iff]
  have hpow : D ≤ D ^ (j + 1) := by simpa only [pow_one] using pow_le_pow_right₀ hD hk
  constructor
  · rw [he]
    change ‖iteratedFDeriv ℝ (j + 1) ((fun _ : E ↦ B) + fun y ↦ t • H y) x‖ ≤ _
    rw [iteratedFDeriv_add_apply (contDiff_const.contDiffAt (n := j + 1))
      (hth.contDiffAt.of_le (by simp)), iteratedFDeriv_succ_const, Pi.zero_apply, zero_add,
      iteratedFDeriv_const_smul_apply' (hH.contDiffAt.of_le (by simp)), norm_smul, Real.norm_of_nonneg ht.1]
    exact ((mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hj).trans hpow
  · have hi : ‖iteratedFDeriv ℝ (j + 1) (id : E → E) x‖ ≤ 1 := by
      cases j with
      | zero =>
        rw [norm_iteratedFDeriv_one, fderiv_id]
        exact ContinuousLinearMap.norm_id_le
      | succ j =>
        rw [← norm_iteratedFDeriv_fderiv, show fderiv ℝ (id : E → E) = fun _ ↦
          ContinuousLinearMap.id ℝ E from funext fun _ ↦ fderiv_id,
          iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]
        exact zero_le_one
    exact hi.trans (hD.trans hpow)

/-- A rapid displacement of a constant graph changes the restricted velocity
by a rapid amount if the velocity has polynomial mixed jets along the radial
segment. The polynomial bounds are on the original velocity. -/
theorem exists_rapid_velocity_sub_const_height_jets
    {ε : ι → ℝ} (hε : ∀ i, 0 < ε i) (hε₁ : ∀ i, ε i ≤ 1)
    (X : ι → Set E) (B : ι → ℝ) {H : ι → E → ℝ} {R : ι → ℝ × E → ℝ}
    (hH : ∀ i, ContDiff ℝ ∞ (H i)) (hR : ∀ i, ContDiff ℝ ∞ (R i))
    (hfast : ∀ (n : ℕ) (q : ℝ), ∃ C ≥ 0, ∀ i x, x ∈ X i →
      ‖iteratedFDeriv ℝ n (H i) x‖ ≤ C * ε i ^ q)
    (hpoly : ∀ n : ℕ, ∃ (C : ℝ) (b : ℕ), 0 ≤ C ∧ ∀ i x, x ∈ X i →
      ∀ t ∈ Icc (0 : ℝ) 1,
        ‖iteratedFDeriv ℝ n (R i) (B i + t * H i x, x)‖ ≤ C * (ε i)⁻¹ ^ b)
    (n : ℕ) (q : ℝ) :
    ∃ C ≥ 0, ∀ i x, x ∈ X i →
      ‖iteratedFDeriv ℝ n (fun y ↦ R i (B i + H i y, y) - R i (B i, y)) x‖ ≤ C * ε i ^ q := by
  classical
  choose A ha hA using fun j ↦ hfast j 0
  choose C b hC hc using hpoly
  let D := 1 + ∑ j ∈ Finset.range (n + 1), A j
  let C₀ := ∑ j ∈ Finset.range (n + 1), C (j + 1)
  let b₀ := ∑ j ∈ Finset.range (n + 1), b (j + 1)
  have hD : 1 ≤ D := le_add_of_nonneg_right (Finset.sum_nonneg fun j _ ↦ ha j)
  have hC₀ : 0 ≤ C₀ := Finset.sum_nonneg fun j _ ↦ hC (j + 1)
  choose F hF hf using fun j ↦ hfast j (q + b₀)
  let T := ∑ j ∈ Finset.range (n + 1),
    (n.choose j : ℝ) * (F j * ((n.factorial : ℝ) * C₀ * D ^ n))
  have hD₀ : 0 ≤ D := zero_le_one.trans hD
  refine ⟨T, Finset.sum_nonneg (fun j _ ↦ mul_nonneg (Nat.cast_nonneg _)
    (mul_nonneg (hF j) (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hC₀) (pow_nonneg hD₀ _)))),
    fun i x hx ↦ ?_⟩
  have he : 1 ≤ (ε i)⁻¹ := (one_le_inv₀ (hε i)).mpr (hε₁ i)
  have hHj j (hj : j ≤ n) : ‖iteratedFDeriv ℝ j (H i) x‖ ≤ D := by
    simpa only [Real.rpow_zero, mul_one] using
      (hA j i x hx).trans (mul_le_mul_of_nonneg_right
        ((Finset.single_le_sum (fun l _ ↦ ha l) (Finset.mem_range_succ_iff.mpr hj)).trans
          (le_add_of_nonneg_left zero_le_one)) (Real.rpow_nonneg (hε i).le (0 : ℝ)))
  have hsmooth i : ContDiff ℝ ∞ (fun z : ℝ × E ↦ fderiv ℝ (R i) z (1, 0)) :=
    ((hR i).fderiv_right (by simp)).clm_apply contDiff_const
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖iteratedFDeriv ℝ n (fun y ↦ H i y * fderiv ℝ (R i) (B i + t * H i y, y) (1, 0)) x‖
        ≤ T * ε i ^ q := by
    intro t ht
    let g (y : E) := (B i + t * H i y, y)
    let d (z : ℝ × E) := fderiv ℝ (R i) z (1, 0)
    have hg : ContDiff ℝ ∞ g :=
      (contDiff_const.add (contDiff_const.mul (hH i))).prodMk contDiff_id
    have hd := (hsmooth i).comp hg
    have hdj j (hj : j ≤ n) : ‖iteratedFDeriv ℝ j (d ∘ g) x‖ ≤
        ((n.factorial : ℝ) * C₀ * D ^ n) * (ε i)⁻¹ ^ b₀ := by
      have houter k (hk : k ≤ j) :
          ‖iteratedFDeriv ℝ k d (g x)‖ ≤ C₀ * (ε i)⁻¹ ^ b₀ := by
        have hmem := Finset.mem_range_succ_iff.mpr (hk.trans hj)
        have hh := norm_iteratedFDeriv_clm_apply_const (x := g x) (c := ((1, 0) : ℝ × E))
          ((hR i).fderiv_right (m := ∞) (by simp)).contDiffAt
          (by simp : (k : ℕ∞ω) ≤ ∞)
        rw [norm_iteratedFDeriv_fderiv,
          show ‖((1, 0) : ℝ × E)‖ = 1 by simp [Prod.norm_def], one_mul] at hh
        exact hh.trans ((hc (k + 1) i x hx t ht).trans
          (mul_le_mul (Finset.single_le_sum (fun l _ ↦ hC (l + 1)) hmem)
            (pow_le_pow_right₀ he (Finset.single_le_sum (f := fun l ↦ b (l + 1)) (fun _ _ ↦ Nat.zero_le _) hmem))
            (pow_nonneg (inv_nonneg.mpr (hε i).le) _) hC₀))
      have hh := norm_iteratedFDeriv_comp_le (hsmooth i) hg (by simp : (j : ℕ∞ω) ≤ ∞)
        x houter (fun k hk hkj ↦ norm_radial_graph_path_jet_le (hH i) ht hD hk x
          (hHj k (hkj.trans hj)))
      refine hh.trans ?_
      calc
        _ = (C₀ * (ε i)⁻¹ ^ b₀) * ((j.factorial : ℝ) * D ^ j) := by ring
        _ ≤ (C₀ * (ε i)⁻¹ ^ b₀) * ((n.factorial : ℝ) * D ^ n) :=
          mul_le_mul_of_nonneg_left (mul_le_mul
            (by exact_mod_cast Nat.factorial_le hj) (pow_le_pow_right₀ hD hj)
            (pow_nonneg hD₀ _) (Nat.cast_nonneg _))
            (mul_nonneg hC₀ (pow_nonneg (zero_le_one.trans he) _))
        _ = _ := by ring
    have hmul := norm_iteratedFDerivWithin_mul_le (hH i).contDiffOn hd.contDiffOn
      uniqueDiffOn_univ (Set.mem_univ x) (n := n) (by simp)
    simp only [iteratedFDerivWithin_univ] at hmul
    refine hmul.trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    rw [mul_assoc, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    have hjn := Finset.mem_range_succ_iff.mp hj
    refine (mul_le_mul (hf j i x hx) (hdj (n - j) (Nat.sub_le _ _)) (norm_nonneg _)
      (mul_nonneg (hF j) (Real.rpow_nonneg (hε i).le _))).trans_eq ?_
    rw [Real.rpow_add (hε i), Real.rpow_natCast, inv_pow]
    have hne : ε i ^ b₀ ≠ 0 := pow_ne_zero _ (hε i).ne'
    field_simp
  have h := norm_iteratedFDeriv_inward_segment_sub_le (δ := 1) (hR i) (hH i)
    (contDiff_const (c := B i)) n x (by simpa only [one_mul] using hseg)
  simpa only [one_mul, abs_one] using h

end Displacement

section RoundTilt

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem rapid_add_sub {ε : ι → ℝ}
    {U X : ι → Set E} (hU : ∀ i, IsOpen (U i)) (hX : ∀ i, X i ⊆ U i)
    {f g : ι → E → ℝ} (hf : ∀ i, ContDiffOn ℝ ∞ (f i) (U i))
    (hg : ∀ i, ContDiffOn ℝ ∞ (g i) (U i))
    (n : ℕ) (q : ℝ)
    (hF : ∃ C ≥ 0, ∀ i x, x ∈ X i → ‖iteratedFDeriv ℝ n (f i) x‖ ≤ C * ε i ^ q)
    (hG : ∃ C ≥ 0, ∀ i x, x ∈ X i → ‖iteratedFDeriv ℝ n (g i) x‖ ≤ C * ε i ^ q) :
    (∃ C ≥ 0, ∀ i x, x ∈ X i →
      ‖iteratedFDeriv ℝ n (fun y ↦ f i y + g i y) x‖ ≤ C * ε i ^ q) ∧
    (∃ C ≥ 0, ∀ i x, x ∈ X i →
      ‖iteratedFDeriv ℝ n (fun y ↦ f i y - g i y) x‖ ≤ C * ε i ^ q) := by
  obtain ⟨A, hA, ha⟩ := hF
  obtain ⟨B, hB, hb⟩ := hG
  constructor <;> refine ⟨A + B, add_nonneg hA hB, fun i x hx ↦ ?_⟩
  all_goals
    have hfx : ContDiffAt ℝ n (f i) x :=
      (((hf i) x (hX i hx)).contDiffAt ((hU i).mem_nhds (hX i hx))).of_le (by simp)
    have hgx : ContDiffAt ℝ n (g i) x :=
      (((hg i) x (hX i hx)).contDiffAt ((hU i).mem_nhds (hX i hx))).of_le (by simp)
    have hbound : ‖iteratedFDeriv ℝ n (f i) x‖ + ‖iteratedFDeriv ℝ n (g i) x‖ ≤
        (A + B) * ε i ^ q := by
      rw [add_mul]
      exact add_le_add (ha i x hx) (hb i x hx)
  · change ‖iteratedFDeriv ℝ n (f i + g i) x‖ ≤ _
    rw [iteratedFDeriv_add_apply hfx hgx]
    exact (norm_add_le _ _).trans hbound
  · change ‖iteratedFDeriv ℝ n (f i - g i) x‖ ≤ _
    rw [iteratedFDeriv_sub_apply hfx hgx]
    exact (norm_sub_le _ _).trans hbound

private theorem rapid_smul_of_polynomial {ε : ι → ℝ} (hε : ∀ i, 0 < ε i)
    {U X : ι → Set E} (hU : ∀ i, IsOpen (U i)) (hX : ∀ i, X i ⊆ U i)
    {f : ι → E → ℝ} (hf : ∀ i, ContDiffOn ℝ ∞ (f i) (U i))
    (c : ι → ℝ) (A : ℝ) (b : ℕ) (hA : 0 ≤ A)
    (hc : ∀ i, |c i| ≤ A * (ε i)⁻¹ ^ b)
    (hfast : ∀ (n : ℕ) (q : ℝ), ∃ C ≥ 0, ∀ i x, x ∈ X i →
      ‖iteratedFDeriv ℝ n (f i) x‖ ≤ C * ε i ^ q)
    (n : ℕ) (q : ℝ) :
    ∃ C ≥ 0, ∀ i x, x ∈ X i →
      ‖iteratedFDeriv ℝ n (fun y ↦ c i * f i y) x‖ ≤ C * ε i ^ q := by
  obtain ⟨C, hC, h⟩ := hfast n (q + b)
  refine ⟨A * C, mul_nonneg hA hC, fun i x hx ↦ ?_⟩
  have hfx : ContDiffAt ℝ n (f i) x :=
    (((hf i) x (hX i hx)).contDiffAt ((hU i).mem_nhds (hX i hx))).of_le (by simp)
  change ‖iteratedFDeriv ℝ n (fun y ↦ c i • f i y) x‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply' hfx, norm_smul, Real.norm_eq_abs]
  refine (mul_le_mul (hc i) (h i x hx) (norm_nonneg _)
    (mul_nonneg hA (pow_nonneg (inv_nonneg.mpr (hε i).le) _))).trans_eq ?_
  rw [Real.rpow_add (hε i), Real.rpow_natCast, inv_pow]
  field_simp [pow_ne_zero b (hε i).ne']

private theorem rapid_fderiv_apply {ε : ι → ℝ} (hε : ∀ i, 0 < ε i) (X : ι → Set E)
    {H : ι → E → ℝ} {v : ι → E → E} (hH : ∀ i, ContDiff ℝ ∞ (H i))
    (hv : ∀ i, ContDiff ℝ ∞ (v i))
    (hfast : ∀ (n : ℕ) (q : ℝ), ∃ C ≥ 0, ∀ i x, x ∈ X i →
      ‖iteratedFDeriv ℝ n (H i) x‖ ≤ C * ε i ^ q)
    (hpoly : ∀ n : ℕ, ∃ (A : ℝ) (b : ℕ), 0 ≤ A ∧ ∀ i x, x ∈ X i →
      ‖iteratedFDeriv ℝ n (v i) x‖ ≤ A * (ε i)⁻¹ ^ b)
    (n : ℕ) (q : ℝ) :
    ∃ C ≥ 0, ∀ i x, x ∈ X i →
      ‖iteratedFDeriv ℝ n (fun y ↦ fderiv ℝ (H i) y (v i y)) x‖ ≤ C * ε i ^ q := by
  classical
  choose A b hA ha using hpoly
  choose C hC hc using fun j ↦ hfast (j + 1) (q + b (n - j))
  refine ⟨∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * (C j * A (n - j)),
    Finset.sum_nonneg (fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hC j) (hA (n - j)))),
    fun i x hx ↦ ?_⟩
  refine (norm_iteratedFDeriv_clm_apply ((hH i).fderiv_right (m := ∞) (by simp)) (hv i) x
    (by simp : (n : ℕ∞ω) ≤ ∞)).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [mul_assoc, mul_assoc, norm_iteratedFDeriv_fderiv]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  refine (mul_le_mul (hc j i x hx) (ha (n - j) i x hx) (norm_nonneg _)
    (mul_nonneg (hC j) (Real.rpow_nonneg (hε i).le _))).trans_eq ?_
  rw [Real.rpow_add (hε i), Real.rpow_natCast, inv_pow]
  field_simp [pow_ne_zero (b (n - j)) (hε i).ne']

/-- The geometric terms of the round tilt at a rapidly displaced constant
height are rapid after division by epsilon squared. The direction fields
may have polynomial jet growth, as in a translated projection chart. -/
theorem exists_rapid_inwardRoundTilt_geometry_jets
    {ε J : ι → ℝ} (hε : ∀ i, 0 < ε i) (hJ : ∀ i, 1 ≤ J i)
    (X : ι → Set E) {H : ι → E → ℝ} (hH : ∀ i, ContDiff ℝ ∞ (H i))
    (v : Fin 4 → ι → E → E) (hv : ∀ k i, ContDiff ℝ ∞ (v k i))
    (hfast : ∀ (n : ℕ) (q : ℝ), ∃ C ≥ 0, ∀ i x, x ∈ X i →
      ‖iteratedFDeriv ℝ n (H i) x‖ ≤ C * ε i ^ q)
    (hpoly : ∀ (k : Fin 4) (n : ℕ), ∃ (A : ℝ) (b : ℕ), 0 ≤ A ∧ ∀ i x, x ∈ X i →
      ‖iteratedFDeriv ℝ n (v k i) x‖ ≤ A * (ε i)⁻¹ ^ b)
    (n : ℕ) (q : ℝ) :
    ∃ C ≥ 0, ∀ i x, x ∈ X i →
      ‖iteratedFDeriv ℝ n (fun y ↦ (H i y - fderiv ℝ (H i) y (v 0 i y) / ε i +
        ((fderiv ℝ (H i) y (v 1 i y)) ^ 2 + (fderiv ℝ (H i) y (v 2 i y)) ^ 2 -
          (J i ^ 2)⁻¹ * (fderiv ℝ (H i) y (v 3 i y)) ^ 2) / (4 * ε i ^ 2)) / ε i ^ 2)
        x‖ ≤ C * ε i ^ q := by
  let U : ι → Set E := fun _ ↦ univ
  have hU (i : ι) : IsOpen (U i) := isOpen_univ
  have hX (i : ι) : X i ⊆ U i := subset_univ _
  let f (k : Fin 4) (i : ι) (y : E) := fderiv ℝ (H i) y (v k i y)
  have hf k i : ContDiff ℝ ∞ (f k i) :=
    ((hH i).fderiv_right (m := ∞) (by simp)).clm_apply (hv k i)
  have hfj k := rapid_fderiv_apply hε X hH (hv k) hfast (hpoly k)
  have hsq (k : Fin 4) (m : ℕ) (s : ℝ) :
      ∃ C ≥ 0, ∀ i x, x ∈ X i →
        ‖iteratedFDeriv ℝ m (fun y ↦ (f k i y) ^ 2) x‖ ≤ C * ε i ^ s := by
    have hfp j : ∃ (A : ℝ) (b : ℕ), 0 ≤ A ∧ ∀ i x, x ∈ X i →
        ‖iteratedFDeriv ℝ j (f k i) x‖ ≤ A * (ε i)⁻¹ ^ b := by
      obtain ⟨A, hA, ha⟩ := hfj k j 0
      exact ⟨A, 0, hA, fun i x hx ↦ by simpa only [Real.rpow_zero, pow_zero] using ha i x hx⟩
    simpa only [pow_two] using exists_rapid_jets_mul_polynomial_jets (f := f k) (g := f k)
      ε hε U X hU hX (fun i ↦ (hf k i).contDiffOn) (fun i ↦ (hf k i).contDiffOn) (hfj k) hfp m s
  let g (k : Fin 4) (i : ι) (y : E) := (f k i y) ^ 2
  have hg k i : ContDiffOn ℝ ∞ (g k i) (U i) := ((hf k i).pow 2).contDiffOn
  let a (i : ι) (y : E) := (ε i)⁻¹ * f 0 i y
  let c (i : ι) (y : E) := (J i ^ 2)⁻¹ * g 3 i y
  have ha i : ContDiffOn ℝ ∞ (a i) (U i) := contDiffOn_const.mul (hf 0 i).contDiffOn
  have hc i : ContDiffOn ℝ ∞ (c i) (U i) := contDiffOn_const.mul (hg 3 i)
  have haj := rapid_smul_of_polynomial hε hU hX (fun i ↦ (hf 0 i).contDiffOn)
    (fun i ↦ (ε i)⁻¹) 1 1 zero_le_one (fun i ↦ by
      rw [abs_of_nonneg (inv_nonneg.mpr (hε i).le), pow_one, one_mul]) (hfj 0)
  have hcj := rapid_smul_of_polynomial hε hU hX (hg 3)
    (fun i ↦ (J i ^ 2)⁻¹) 1 0 zero_le_one (fun i ↦ by
      have hh : 1 ≤ J i ^ 2 := one_le_pow₀ (hJ i)
      rw [abs_of_nonneg (inv_nonneg.mpr (sq_nonneg _)), pow_zero, one_mul]
      exact inv_le_one_of_one_le₀ hh) (hsq 3)
  let L (i : ι) (y : E) := g 1 i y + g 2 i y - c i y
  have hL i : ContDiffOn ℝ ∞ (L i) (U i) := ((hg 1 i).add (hg 2 i)).sub (hc i)
  have hLj m s := (rapid_add_sub (ε := ε) hU hX (fun i ↦ (hg 1 i).add (hg 2 i))
    hc m s (rapid_add_sub (ε := ε) hU hX (hg 1) (hg 2) m s (hsq 1 m s) (hsq 2 m s)).1 (hcj m s)).2
  let K (i : ι) (y : E) := (4 * ε i ^ 2)⁻¹ * L i y
  have hK i : ContDiffOn ℝ ∞ (K i) (U i) := contDiffOn_const.mul (hL i)
  have hKj := rapid_smul_of_polynomial hε hU hX hL (fun i ↦ (4 * ε i ^ 2)⁻¹)
    (1 / 4) 2 (by norm_num) (fun i ↦ by
      rw [abs_of_nonneg (inv_nonneg.mpr (by positivity)), mul_inv, inv_pow, one_div]) hLj
  let G (i : ι) (y : E) := H i y - a i y + K i y
  have hG i : ContDiffOn ℝ ∞ (G i) (U i) := (((hH i).contDiffOn).sub (ha i)).add (hK i)
  have hGj m s := (rapid_add_sub (ε := ε) hU hX (fun i ↦ ((hH i).contDiffOn).sub (ha i))
    hK m s (rapid_add_sub (ε := ε) hU hX (fun i ↦ (hH i).contDiffOn) ha m s
      (hfast m s) (haj m s)).2 (hKj m s)).1
  have hb := rapid_smul_of_polynomial hε hU hX hG (fun i ↦ (ε i ^ 2)⁻¹)
    1 2 zero_le_one (fun i ↦ by rw [abs_of_nonneg (inv_nonneg.mpr (sq_nonneg _)), one_mul, inv_pow])
    hGj n q
  obtain ⟨C, hC, hb⟩ := hb
  refine ⟨C, hC, fun i x hx ↦ ?_⟩
  have he : (fun y ↦ (ε i ^ 2)⁻¹ * G i y) = fun y ↦
      (H i y - f 0 i y / ε i + (g 1 i y + g 2 i y - (J i ^ 2)⁻¹ * g 3 i y) /
        (4 * ε i ^ 2)) / ε i ^ 2 := by
    funext y
    simp only [G, a, K, L, c, div_eq_mul_inv]
    ring
  rw [← he]
  exact hb i x hx

end RoundTilt

section CorrectedReciprocal

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The slow fixed-height velocity also approximates the reciprocal on the
displaced graph. The lower margin of the slow velocity supplies a reciprocal
margin on the new graph after shrinking epsilon. -/
theorem exists_rapid_corrected_reciprocal_sub_slow_jets
    {ε : ι → ℝ} (hε : ∀ i, 0 < ε i) (hε₁ : ∀ i, ε i ≤ 1)
    (X : ι → Set E) (B : ι → ℝ) {H W : ι → E → ℝ} {R : ι → ℝ × E → ℝ}
    (hH : ∀ i, ContDiff ℝ ∞ (H i)) (hR : ∀ i, ContDiff ℝ ∞ (R i))
    (hW : ∀ i, ContDiff ℝ ∞ (W i)) (hmargin : ∀ i x, x ∈ X i → 1 / 4 ≤ W i x)
    (hfast : ∀ (n : ℕ) (q : ℝ), ∃ C ≥ 0, ∀ i x, x ∈ X i →
      ‖iteratedFDeriv ℝ n (H i) x‖ ≤ C * ε i ^ q)
    (hfixed : ∀ (n : ℕ) (q : ℝ), ∃ C ≥ 0, ∀ i x, x ∈ X i →
      ‖iteratedFDeriv ℝ n (fun y ↦ R i (B i, y) - W i y) x‖ ≤ C * ε i ^ q)
    (hpoly : ∀ n : ℕ, ∃ (C : ℝ) (b : ℕ), 0 ≤ C ∧ ∀ i x, x ∈ X i →
      ∀ t ∈ Icc (0 : ℝ) 1,
        ‖iteratedFDeriv ℝ n (R i) (B i + t * H i x, x)‖ ≤ C * (ε i)⁻¹ ^ b)
    (hWpoly : ∀ n : ℕ, ∃ (C : ℝ) (b : ℕ), 0 ≤ C ∧ ∀ i x, x ∈ X i →
      ‖iteratedFDeriv ℝ n (W i) x‖ ≤ C * (ε i)⁻¹ ^ b) :
    ∃ δ > (0 : ℝ), ∀ (n : ℕ) (q : ℝ), ∃ C ≥ 0, ∀ i, ε i ≤ δ → ∀ x, x ∈ X i →
      ‖iteratedFDeriv ℝ n (fun z ↦ (1 / W i z - 1 / R i (B i + H i z, z)) / ε i ^ 2) x‖ ≤
        C * ε i ^ q := by
  let V₀ (i : ι) (z : E) := R i (B i, z)
  let V (i : ι) (z : E) := R i (B i + H i z, z)
  have hV₀ i : ContDiff ℝ ∞ (V₀ i) := (hR i).comp (contDiff_const.prodMk contDiff_id)
  have hV i : ContDiff ℝ ∞ (V i) :=
    (hR i).comp ((contDiff_const.add (hH i)).prodMk contDiff_id)
  let U : ι → Set E := fun _ ↦ univ
  have hU (i : ι) : IsOpen (U i) := isOpen_univ
  have hX (i : ι) : X i ⊆ U i := subset_univ _
  have hVW (n : ℕ) (q : ℝ) : ∃ C ≥ 0, ∀ i x, x ∈ X i →
      ‖iteratedFDeriv ℝ n (V i - W i) x‖ ≤ C * ε i ^ q := by
    have he i : V i - W i = fun z ↦ (V i z - V₀ i z) + (V₀ i z - W i z) :=
      funext fun z ↦ (sub_add_sub_cancel _ _ _).symm
    obtain ⟨C, hC, hc⟩ := (rapid_add_sub (ε := ε) hU hX
      (fun i ↦ ((hV i).sub (hV₀ i)).contDiffOn) (fun i ↦ ((hV₀ i).sub (hW i)).contDiffOn)
      n q (exists_rapid_velocity_sub_const_height_jets hε hε₁ X B hH hR hfast hpoly n q)
      (hfixed n q)).1
    exact ⟨C, hC, fun i x hx ↦ by rw [he]; exact hc i x hx⟩
  have hVpoly n : ∃ (C : ℝ) (b : ℕ), 0 ≤ C ∧ ∀ i x, x ∈ X i →
      ‖iteratedFDeriv ℝ n (V i) x‖ ≤ C * (ε i)⁻¹ ^ b := by
    obtain ⟨C, b, hC, hc⟩ := hWpoly n
    obtain ⟨D, hD, hd⟩ := hVW n 0
    refine ⟨C + D, b, add_nonneg hC hD, fun i x hx ↦ ?_⟩
    have he : V i = W i + (V i - W i) :=
      funext fun z ↦ by
        change V i z = W i z + (V i z - W i z)
        ring
    conv_lhs => rw [he]
    rw [iteratedFDeriv_add_apply ((hW i).contDiffAt.of_le (by simp))
      (show ContDiffAt ℝ n (V i - W i) x from ((hV i).sub (hW i)).contDiffAt.of_le (by simp)),
      add_mul]
    refine (norm_add_le _ _).trans (add_le_add (hc i x hx) ?_)
    have hh := hd i x hx
    rw [Real.rpow_zero, mul_one] at hh
    exact hh.trans (le_mul_of_one_le_right hD (one_le_pow₀ ((one_le_inv₀ (hε i)).mpr (hε₁ i))))
  have hdiff : ∃ C ≥ 0, ∀ i x, x ∈ X i →
      ‖iteratedFDeriv ℝ 0 (W i - V i) x‖ ≤ C * ε i := by
    obtain ⟨C, hC, hc⟩ := hVW 0 1
    refine ⟨C, hC, fun i x hx ↦ ?_⟩
    have h := hc i x hx
    rw [norm_iteratedFDeriv_zero, Real.rpow_one] at h
    rw [norm_iteratedFDeriv_zero, Pi.sub_apply, ← neg_sub, norm_neg]
    exact h
  obtain ⟨δ, hδ, hm⟩ := exists_exterior_reciprocal_velocity_bounds hε
    (B := fun _ ↦ 2) (fun _ ↦ by norm_num) (fun _ ↦ le_rfl) X W V
    (fun i x hx ↦ by simpa only [show (1 : ℝ) / (2 * 2) = 1 / 4 by norm_num] using hmargin i x hx)
    hdiff
  let I := {i : ι // ε i ≤ δ}
  have hm' (i : I) x hx := hm i i.property x hx
  refine ⟨δ, hδ, fun n q ↦ ?_⟩
  obtain ⟨C, hC, hc⟩ := exists_rapid_normalized_reciprocal_sub_jets
    (ε := fun i : I ↦ ε i) (fun i ↦ hε i) (fun i ↦ hε₁ i) (fun i ↦ X i)
    (fun i ↦ hV i) (fun i ↦ hW i)
    (fun i x hx ↦ (hm' i x hx).2.1.ne') (fun i x hx ↦ (hm' i x hx).1.ne')
    (fun j ↦ by obtain ⟨A, b, hA, ha⟩ := hVpoly j; exact ⟨A, b, hA, fun i ↦ ha i⟩)
    (fun j ↦ by obtain ⟨A, b, hA, ha⟩ := hWpoly j; exact ⟨A, b, hA, fun i ↦ ha i⟩)
    8 0 (fun i x hx ↦ by simpa only [pow_zero, mul_one] using (hm' i x hx).2.2.2)
    (fun i x hx ↦ by simpa only [pow_zero, mul_one] using (hm' i x hx).2.2.1)
    (fun j s ↦ by obtain ⟨A, hA, ha⟩ := hVW j s; exact ⟨A, hA, fun i ↦ ha i⟩) n q
  exact ⟨C, hC, fun i hi ↦ hc ⟨i, hi⟩⟩

end CorrectedReciprocal

section Chart

variable {ι : Type*}

local notation "Phase" => Plane × Plane

private noncomputable def chartDirections (ε : ℝ) (N Λ : ℕ) : Fin 4 → Phase → Phase :=
  ![fun _ ↦ (angularTime N, 0),
    fun _ ↦ (angularX N Λ, ε • (1, 0)),
    fun _ ↦ (angularY N Λ, ε • (0, 1)),
    fun z ↦ (z.2.1 • angularX N Λ + z.2.2 • angularY N Λ, ε • z.2)]

private noncomputable def chartRadialDirection (ε : ℝ) (N Λ : ℕ) : Plane →L[ℝ] Phase :=
  (((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (angularX N Λ)) +
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (angularY N Λ))).prod
      (ε • ContinuousLinearMap.id ℝ Plane)

private theorem chart_radial_direction_apply (ε : ℝ) (N Λ : ℕ) (x : Plane) :
    chartRadialDirection ε N Λ x = (x.1 • angularX N Λ + x.2 • angularY N Λ, ε • x) := rfl

private theorem contDiff_chartDirections (ε : ℝ) (N Λ : ℕ) (k : Fin 4) :
    ContDiff ℝ ∞ (chartDirections ε N Λ k) := by
  fin_cases k
  · exact contDiff_const
  · exact contDiff_const
  · exact contDiff_const
  · exact ((chartRadialDirection ε N Λ).contDiff.comp contDiff_snd)

private theorem chart_direction_jets_le {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (N Λ : ℕ) (k : Fin 4) (n : ℕ) (z : Phase) (hx : ‖z.2‖ ≤ ε⁻¹) :
    ‖iteratedFDeriv ℝ n (chartDirections ε N Λ k) z‖ ≤
      (1 + ‖angularTime N‖ + ‖angularX N Λ‖ + ‖angularY N Λ‖) * ε⁻¹ := by
  let C := 1 + ‖angularTime N‖ + ‖angularX N Λ‖ + ‖angularY N Λ‖
  have hC : 1 ≤ C := by
    dsimp only [C]
    linarith [norm_nonneg (angularTime N), norm_nonneg (angularX N Λ), norm_nonneg (angularY N Λ)]
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  have hCe : C ≤ C * ε⁻¹ := le_mul_of_one_le_right hC₀ ((one_le_inv₀ hε).mpr hε₁)
  have htime : ‖angularTime N‖ ≤ C := by dsimp only [C]; linarith [norm_nonneg (angularX N Λ), norm_nonneg (angularY N Λ)]
  have hX : ‖angularX N Λ‖ ≤ C := by dsimp only [C]; linarith [norm_nonneg (angularTime N), norm_nonneg (angularY N Λ)]
  have hY : ‖angularY N Λ‖ ≤ C := by dsimp only [C]; linarith [norm_nonneg (angularTime N), norm_nonneg (angularX N Λ)]
  have hconst (b : Phase) (hb : ‖b‖ ≤ C) :
      ‖iteratedFDeriv ℝ n (fun _ : Phase ↦ b) z‖ ≤ C * ε⁻¹ := by
    cases n with
    | zero => rw [norm_iteratedFDeriv_zero]; exact hb.trans hCe
    | succ n =>
      rw [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]
      exact mul_nonneg hC₀ (inv_nonneg.mpr hε.le)
  fin_cases k
  · exact hconst _ (by rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]; exact htime)
  · exact hconst _ (by
      rw [Prod.norm_def, norm_smul, Real.norm_of_nonneg hε.le]
      apply max_le hX
      simpa only [Prod.norm_def, norm_one, norm_zero, max_eq_left zero_le_one, mul_one]
        using hε₁.trans hC)
  · exact hconst _ (by
      rw [Prod.norm_def, norm_smul, Real.norm_of_nonneg hε.le]
      apply max_le hY
      simpa only [Prod.norm_def, norm_one, norm_zero, max_eq_right zero_le_one, mul_one]
        using hε₁.trans hC)
  · let L := chartRadialDirection ε N Λ
    have hL : ‖L‖ ≤ C := by
      apply ContinuousLinearMap.opNorm_le_bound _ hC₀
      intro y
      change ‖chartRadialDirection ε N Λ y‖ ≤ C * ‖y‖
      rw [chart_radial_direction_apply, Prod.norm_def, max_le_iff, norm_smul, Real.norm_of_nonneg hε.le]
      constructor
      · have h₁ : ‖y.1‖ ≤ ‖y‖ := le_max_left _ _
        have h₂ : ‖y.2‖ ≤ ‖y‖ := le_max_right _ _
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul]
        calc
          _ ≤ ‖y‖ * ‖angularX N Λ‖ + ‖y‖ * ‖angularY N Λ‖ :=
            add_le_add (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _))
              (mul_le_mul_of_nonneg_right h₂ (norm_nonneg _))
          _ = (‖angularX N Λ‖ + ‖angularY N Λ‖) * ‖y‖ := by ring
          _ ≤ C * ‖y‖ := mul_le_mul_of_nonneg_right (by
            dsimp only [C]; linarith [norm_nonneg (angularTime N)]) (norm_nonneg _)
      · exact mul_le_mul_of_nonneg_right (hε₁.trans hC) (norm_nonneg _)
    let M := L.comp (ContinuousLinearMap.snd ℝ Plane Plane)
    change ‖iteratedFDeriv ℝ n M z‖ ≤ _
    cases n with
    | zero =>
      rw [norm_iteratedFDeriv_zero]
      exact (L.le_opNorm z.2).trans (mul_le_mul hL hx (norm_nonneg _) hC₀)
    | succ n =>
      cases n with
      | zero =>
        rw [norm_iteratedFDeriv_one, M.fderiv]
        exact ((ContinuousLinearMap.opNorm_comp_le _ _).trans
          ((mul_le_of_le_one_right (norm_nonneg L) (ContinuousLinearMap.norm_snd_le _ _ _)).trans hL)).trans hCe
      | succ n =>
        rw [← norm_iteratedFDeriv_fderiv, show fderiv ℝ M = fun _ ↦ M from funext fun _ ↦ M.fderiv,
          iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]
        exact mul_nonneg hC₀ (inv_nonneg.mpr hε.le)

private theorem norm_chart_slice_jet_le {f : Phase → ℝ} (hf : ContDiff ℝ ∞ f)
    (n : ℕ) (θ x : Plane) :
    ‖iteratedFDeriv ℝ n (fun y ↦ f (θ, y)) x‖ ≤ ‖iteratedFDeriv ℝ n f (θ, x)‖ := by
  let L := ContinuousLinearMap.inr ℝ Plane Plane
  let g : Phase → ℝ := fun z ↦ f ((θ, 0) + z)
  have hg : ContDiff ℝ ∞ g := hf.comp (contDiff_const.add contDiff_id)
  have he : (fun y ↦ f (θ, y)) = g ∘ L := by
    funext y
    change f (θ, y) = f (θ + 0, 0 + y)
    rw [add_zero, zero_add]
  rw [he, L.iteratedFDeriv_comp_right hg x (by simp)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [iteratedFDeriv_comp_add_left n (θ, 0) (L x)]
  refine (mul_le_mul_of_nonneg_left (Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg L)
    (fun _ _ ↦ ContinuousLinearMap.norm_inr_le_one ℝ Plane Plane)) (norm_nonneg _)).trans ?_
  simp only [L, mul_one, ContinuousLinearMap.inr_apply, Prod.mk_add_mk, add_zero, zero_add, le_refl]

/-- On an exterior chart, the exact mean of the actual cubic graph differs
rapidly from the signed slow reciprocal at quadratic height. Both the
radial displacement and the round normal terms are included. -/
theorem exists_rapid_inwardInitialGamma_sub_slow_reciprocal_jets
    {ε J : ι → ℝ} {N Λ : ℕ} (c₀ : ℝ)
    (hε : ∀ i, 0 < ε i) (hε₁ : ∀ i, ε i ≤ 1) (hJ : ∀ i, 1 ≤ J i)
    (X : ι → Set Plane) (hsize : ∀ i x, x ∈ X i → ‖x‖ ≤ (ε i)⁻¹)
    (R : ι → ℝ × Phase → ℝ) (Q : ι → Phase → ℝ) (W : ι → Plane → ℝ)
    (hR : ∀ i, ContDiff ℝ ∞ (R i)) (hQ : ∀ i, ContDiff ℝ ∞ (Q i))
    (hW : ∀ i, ContDiff ℝ ∞ (W i))
    (hflat : ∀ i x, x ∈ X i → ∀ θ, Q i =ᶠ[𝓝 (θ, x)] (fun _ ↦ 0))
    (hW₀ : ∀ i x, W i x ≠ 0) (hWmargin : ∀ i x, x ∈ X i → 1 / 4 ≤ W i x) :
    let B (i : ι) := 1 + ε i ^ 2 * c₀
    let H (i : ι) (z : Phase) := ε i ^ 3 * inwardInitialCorrector (ε i) c₀ N Λ (R i) (Q i) z
    (∀ i, ContDiff ℝ ∞ (H i)) →
    (∀ i z, R i (inwardInitialHeight (ε i) c₀ N Λ (R i) (Q i) z, z) ≠ 0) →
    (∀ (n : ℕ) (q : ℝ), ∃ C ≥ 0, ∀ i x, x ∈ X i → ∀ θ,
      ‖iteratedFDeriv ℝ n (H i) (θ, x)‖ ≤ C * ε i ^ q) →
    (∀ (n : ℕ) (q : ℝ), ∃ C ≥ 0, ∀ i x, x ∈ X i → ∀ θ,
      ‖iteratedFDeriv ℝ n (fun z ↦ R i (B i, z) - W i z.2) (θ, x)‖ ≤ C * ε i ^ q) →
    (∀ n : ℕ, ∃ (C : ℝ) (b : ℕ), 0 ≤ C ∧ ∀ i x, x ∈ X i → ∀ θ,
      ∀ t ∈ Icc (0 : ℝ) 1,
        ‖iteratedFDeriv ℝ n (R i) (B i + t * H i (θ, x), (θ, x))‖ ≤ C * (ε i)⁻¹ ^ b) →
    (∀ n : ℕ, ∃ (C : ℝ) (b : ℕ), 0 ≤ C ∧ ∀ i x, x ∈ X i → ∀ θ,
      ‖iteratedFDeriv ℝ n (fun z : Phase ↦ W i z.2) (θ, x)‖ ≤ C * (ε i)⁻¹ ^ b) →
    ∃ δ > (0 : ℝ), ∀ (n : ℕ) (q : ℝ), ∃ C ≥ 0, ∀ i, ε i ≤ δ → ∀ x, x ∈ X i →
      ‖iteratedFDeriv ℝ n (fun y ↦ inwardInitialGamma (J i) (ε i) c₀ N Λ (R i) (Q i) y +
        (B i - 1 / W i y) / ε i ^ 2) x‖ ≤ C * ε i ^ q := by
  intro B H hH hV₀ hfast hfixed hpoly hWpoly
  let Y (i : ι) : Set Phase := {z | z.2 ∈ X i}
  let W' (i : ι) (z : Phase) := W i z.2
  have hW' i : ContDiff ℝ ∞ (W' i) := (hW i).comp contDiff_snd
  have hf (n : ℕ) (q : ℝ) : ∃ C ≥ 0, ∀ i z, z ∈ Y i →
      ‖iteratedFDeriv ℝ n (H i) z‖ ≤ C * ε i ^ q := by
    obtain ⟨C, hC, hc⟩ := hfast n q
    exact ⟨C, hC, fun i z hz ↦ hc i z.2 hz z.1⟩
  obtain ⟨δ, hδ, hrec⟩ := exists_rapid_corrected_reciprocal_sub_slow_jets hε hε₁ Y B hH hR
    hW' (fun i z hz ↦ hWmargin i z.2 hz) hf
    (fun n q ↦ by obtain ⟨C, hC, hc⟩ := hfixed n q; exact ⟨C, hC, fun i z hz ↦ hc i z.2 hz z.1⟩)
    (fun n ↦ by obtain ⟨C, b, hC, hc⟩ := hpoly n; exact ⟨C, b, hC, fun i z hz ↦ hc i z.2 hz z.1⟩)
    (fun n ↦ by obtain ⟨C, b, hC, hc⟩ := hWpoly n; exact ⟨C, b, hC, fun i z hz ↦ hc i z.2 hz z.1⟩)
  let v (k : Fin 4) (i : ι) := chartDirections (ε i) N Λ k
  have hv (k : Fin 4) i : ContDiff ℝ ∞ (v k i) := contDiff_chartDirections (ε i) N Λ k
  have hgeom := exists_rapid_inwardRoundTilt_geometry_jets hε hJ Y hH v hv hf (fun k n ↦
    ⟨1 + ‖angularTime N‖ + ‖angularX N Λ‖ + ‖angularY N Λ‖, 1, by positivity,
      fun i z hz ↦ by simpa only [pow_one] using
        chart_direction_jets_le (hε i) (hε₁ i) N Λ k n z (hsize i z.2 hz)⟩)
  let b (i : ι) := inwardInitialHeight (ε i) c₀ N Λ (R i) (Q i)
  let V (i : ι) (z : Phase) := R i (b i z, z)
  let T (i : ι) := inwardInitialRoundTilt (J i) (ε i) c₀ N Λ (R i) (Q i)
  let g (i : ι) (z : Phase) := (B i - 1 / W' i z) / ε i ^ 2
  let F (i : ι) (z : Phase) := g i z - T i z / ε i ^ 2
  have hb i : ContDiff ℝ ∞ (b i) := by
    change ContDiff ℝ ∞ (fun z ↦ 1 + ε i ^ 2 * (Q i z + c₀) + H i z)
    exact (contDiff_const.add (contDiff_const.mul ((hQ i).add contDiff_const))).add (hH i)
  have hV i : ContDiff ℝ ∞ (V i) := (hR i).comp ((hb i).prodMk contDiff_id)
  have ht i : ContDiff ℝ ∞ (T i) := by
    let d (k : Fin 4) (z : Phase) := fderiv ℝ (b i) z (v k i z)
    have hd k : ContDiff ℝ ∞ (d k) := ((hb i).fderiv_right (m := ∞) (by simp)).clm_apply (hv k i)
    change ContDiff ℝ ∞ (fun z ↦ b i z - 1 / V i z - d 0 z / ε i +
      (d 1 z ^ 2 + d 2 z ^ 2 - (J i ^ 2)⁻¹ * d 3 z ^ 2) / (4 * ε i ^ 2))
    exact (((hb i).sub (contDiff_const.div (hV i) (hV₀ i))).sub ((hd 0).div_const _)).add
      (((((hd 1).pow 2).add ((hd 2).pow 2)).sub (contDiff_const.mul ((hd 3).pow 2))).div_const _)
  have hg i : ContDiff ℝ ∞ (g i) :=
    (contDiff_const.sub (contDiff_const.div (hW' i) (fun z ↦ hW₀ i z.2))).div_const _
  have hF i : ContDiff ℝ ∞ (F i) := (hg i).sub ((ht i).div_const _)
  refine ⟨δ, hδ, fun n q ↦ ?_⟩
  obtain ⟨C, hC, hc⟩ := hrec n q
  obtain ⟨A, hA, ha⟩ := hgeom n q
  refine ⟨C + A, add_nonneg hC hA, fun i hi x hx ↦ ?_⟩
  have hpoint (θ : Plane) : ‖iteratedFDeriv ℝ n (F i) (θ, x)‖ ≤ (C + A) * ε i ^ q := by
    let r (z : Phase) := (1 / W' i z - 1 / R i (B i + H i z, z)) / ε i ^ 2
    let S (z : Phase) := (H i z - fderiv ℝ (H i) z (v 0 i z) / ε i +
      ((fderiv ℝ (H i) z (v 1 i z)) ^ 2 + (fderiv ℝ (H i) z (v 2 i z)) ^ 2 -
        (J i ^ 2)⁻¹ * (fderiv ℝ (H i) z (v 3 i z)) ^ 2) / (4 * ε i ^ 2)) / ε i ^ 2
    have he : b i =ᶠ[𝓝 (θ, x)] (fun z ↦ B i + H i z) := by
      filter_upwards [hflat i x hx θ] with z hz
      change 1 + ε i ^ 2 * (Q i z + c₀) + H i z = B i + H i z
      rw [hz, zero_add]
    have hder := he.fderiv (𝕜 := ℝ)
    have heG : F i =ᶠ[𝓝 (θ, x)] (fun z ↦ -(r z + S z)) := by
      filter_upwards [he, hder] with z hz hd
      have hd' : fderiv ℝ (b i) z = fderiv ℝ (H i) z := by
        rw [hd]
        exact (((hH i).differentiable (by simp) z).hasFDerivAt.const_add (B i)).fderiv
      change g i z - inwardRoundTilt (J i) (ε i) (V i z) (b i) z
        (v 0 i z) (v 1 i z) (v 2 i z) (v 3 i z) / ε i ^ 2 = _
      unfold inwardRoundTilt
      simp only [hz, hd', V, r, S, g]
      ring
    have hr₀ : R i (B i + H i (θ, x), (θ, x)) ≠ 0 := by
      rw [← he.eq_of_nhds]
      exact hV₀ i (θ, x)
    have hVr : ContDiff ℝ ∞ (fun z ↦ R i (B i + H i z, z)) :=
      (hR i).comp ((contDiff_const.add (hH i)).prodMk contDiff_id)
    have hr : ContDiffAt ℝ n r (θ, x) :=
      (((contDiffAt_const.div (hW' i).contDiffAt (hW₀ i x)).sub
        (contDiffAt_const.div hVr.contDiffAt hr₀)).div_const _).of_le (by simp)
    have hS : ContDiffAt ℝ n S (θ, x) := by
      have hd (k : Fin 4) : ContDiff ℝ ∞ (fun z ↦ fderiv ℝ (H i) z (v k i z)) :=
        ((hH i).fderiv_right (m := ∞) (by simp)).clm_apply (hv k i)
      exact (((hH i).sub ((hd 0).div_const _)).add
        (((((hd 1).pow 2).add ((hd 2).pow 2)).sub
          (contDiff_const.mul ((hd 3).pow 2))).div_const _)).div_const _ |>.contDiffAt.of_le (by simp)
    rw [(heG.iteratedFDeriv ℝ n).eq_of_nhds]
    change ‖iteratedFDeriv ℝ n (-(r + S)) (θ, x)‖ ≤ _
    rw [iteratedFDeriv_neg_apply, norm_neg, iteratedFDeriv_add_apply hr hS, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hc i hi _ hx) (ha i _ hx))
  have hmean := norm_iteratedFDeriv_angularMean_slices_le (hF i) n x
    (fun a b _ _ ↦ (norm_chart_slice_jet_le (hF i) n (a, b) x).trans (hpoint (a, b)))
  have hemean : (fun y ↦ angularMean (fun θ ↦ F i (θ, y))) =
      fun y ↦ inwardInitialGamma (J i) (ε i) c₀ N Λ (R i) (Q i) y +
        (B i - 1 / W i y) / ε i ^ 2 := by
    funext y
    have hT : Continuous (fun θ : Plane ↦ T i (θ, y)) :=
      (ht i).continuous.comp (continuous_id.prodMk continuous_const)
    change angularMean (fun θ ↦ (B i - 1 / W i y) / ε i ^ 2 - T i (θ, y) / ε i ^ 2) = _
    rw [angularMean_sub continuous_const (hT.div_const _), angularMean_const]
    simp only [inwardInitialGamma, show inwardInitialRoundTilt (J i) (ε i) c₀ N Λ (R i) (Q i) = T i from rfl,
      div_eq_mul_inv, mul_comm _ ((ε i ^ 2)⁻¹), angularMean_const_mul]
    ring
  rw [← hemean]
  exact hmean

/-- The packet corrector supplies the rapid displacement in the cubic mean
comparison. This applies to the chart representatives of the physical and
slow velocities at every packet-exterior point in the closed taper. -/
theorem exists_rapid_inwardPacket_exterior_Gamma_sub_slow_reciprocal
    {N Λ : ℕ} {aStar d c₀ : ℝ} {ε J D : ι → ℝ}
    (P : ∀ i, InwardPacketData N Λ aStar (J i) (D i) d) (k : ∀ i, Fin (P i).count)
    (R : ι → ℝ × InwardTraceParameters → ℝ) (S : ι → ℝ × Plane → ℝ)
    (hε : ∀ i, 0 < ε i) (hε₁ : ∀ i, ε i ≤ 1)
    (hR : ∀ i, ContDiff ℝ ∞ (R i)) (hS : ∀ i, ContDiff ℝ ∞ (S i)) :
    let B (i : ι) := 1 + ε i ^ 2 * c₀
    let Q (i : ι) (z : InwardTraceParameters) :=
      angularPotential N (incidentAmplitude N Λ ((P i).envelope (k i)) z.1) z.2
    let V (i : ι) (z : InwardTraceParameters) := R i (B i, z)
    let W (i : ι) (y : Plane) := S i (B i, y)
    let X (i : ι) : Set Plane := {x | ∃ y : UnitSphere,
      (∀ j p, p ∈ (P i).packets j → (d / 10 + 1) / J i ≤ dist y p) ∧
      dist y ((P i).centers (k i)) ≤ 4 * D i / J i ∧
      x = frameProjection ((P i).centers (k i)) (J i • (y : Space))}
    let R' (i : ι) (z : ℝ × Phase) := R i (z.1, z.2.2, z.2.1)
    let Q' (i : ι) (z : Phase) := Q i (z.2, z.1)
    let H (i : ι) (z : Phase) := ε i ^ 3 * inwardInitialCorrector (ε i) c₀ N Λ (R' i) (Q' i) z
    let U (i : ι) := inwardQuadraticNormalizedTilt (ε i) c₀ (10 * N) Λ (R i) (Q i)
    (∀ i x, x ∈ X i → ‖x‖ ≤ (ε i)⁻¹) →
    (∀ i x, W i x ≠ 0) →
    (∀ i x, x ∈ X i → 1 / 4 ≤ W i x) →
    (∀ i, ContDiff ℝ ∞ (U i)) →
    (∀ i y t, Function.Periodic (fun s ↦ U i (y, s, t)) (2 * Real.pi)) →
    (∀ i y s, Function.Periodic (fun t ↦ U i (y, s, t)) (2 * Real.pi)) →
    (∀ i, ContDiff ℝ ∞ (H i)) →
    (∀ i z, R' i (inwardInitialHeight (ε i) c₀ N Λ (R' i) (Q' i) z, z) ≠ 0) →
    (∀ i x, x ∈ X i → ∀ θ, V i (x, θ) ≠ 0 ∧ W i x ≠ 0) →
    (∀ n : ℕ, ∃ (C : ℝ) (b : ℕ), 0 ≤ C ∧ ∀ i x, x ∈ X i → ∀ θ,
      ‖iteratedFDeriv ℝ n (V i) (x, θ)‖ ≤ C * (ε i)⁻¹ ^ b ∧
      ‖iteratedFDeriv ℝ n (fun z : InwardTraceParameters ↦ W i z.1) (x, θ)‖ ≤ C * (ε i)⁻¹ ^ b) →
    (∃ (C : ℝ) (b : ℕ), 0 ≤ C ∧ ∀ i x, x ∈ X i → ∀ θ,
      |(V i (x, θ))⁻¹| ≤ C * (ε i)⁻¹ ^ b ∧ |(W i x)⁻¹| ≤ C * (ε i)⁻¹ ^ b) →
    (∀ (n : ℕ) (q : ℝ), ∃ C ≥ 0, ∀ i x, x ∈ X i → ∀ θ,
      ‖iteratedFDeriv ℝ n (fun z ↦ V i z - W i z.1) (x, θ)‖ ≤ C * ε i ^ q) →
    (∀ n : ℕ, ∃ (C : ℝ) (b : ℕ), 0 ≤ C ∧ ∀ i x, x ∈ X i → ∀ θ, ∀ t ∈ Icc (0 : ℝ) 1,
        ‖iteratedFDeriv ℝ n (R' i) (B i + t * H i (θ, x), (θ, x))‖ ≤ C * (ε i)⁻¹ ^ b) →
    ∃ δ > (0 : ℝ), ∀ (n : ℕ) (q : ℝ), ∃ C ≥ 0, ∀ i, ε i ≤ δ → ∀ x, x ∈ X i →
      ‖iteratedFDeriv ℝ n (fun y ↦ inwardInitialGamma (J i) (ε i) c₀ N Λ (R' i) (Q' i) y +
        (B i - 1 / W i y) / ε i ^ 2) x‖ ≤ C * ε i ^ q := by
  intro B Q V W X R' Q' H U hsize hW₀ hWm hU hp₁ hp₂ hH hV' hne hj hmargin hfast hseg
  have hW i : ContDiff ℝ ∞ (W i) := (hS i).comp (contDiff_const.prodMk contDiff_id)
  let A (i : ι) (y : Plane) := (B i - (W i y)⁻¹) / ε i ^ 2
  have hA i : ContDiff ℝ ∞ (A i) :=
    (contDiff_const.sub ((hW i).inv (hW₀ i))).div_const _
  have hdiff := exists_rapid_inwardQuadraticNormalizedTilt_sub_slow_jets P k R S hε hε₁ hR hS
    hne hj hmargin hfast
  have hcorrector := exists_rapid_inwardQuadraticTilt_mode_and_cubic_jets hε hε₁ c₀ 0
    (10 * N) Λ R Q A X hA hU hp₁ hp₂ hdiff
  let swap := LinearIsometryEquiv.prodComm ℝ Plane Plane
  have hswap (f : InwardTraceParameters → ℝ) (n : ℕ) (θ x : Plane) :
      ‖iteratedFDeriv ℝ n (fun z : Phase ↦ f (z.2, z.1)) (θ, x)‖ =
        ‖iteratedFDeriv ℝ n f (x, θ)‖ :=
    swap.norm_iteratedFDeriv_comp_right f (θ, x) n
  have hR' i : ContDiff ℝ ∞ (R' i) := (hR i).comp (contDiff_fst.prodMk
    (contDiff_snd.snd.prodMk contDiff_snd.fst))
  have hQ' i : ContDiff ℝ ∞ (Q' i) := by
    have henv := ((P i).envelope_smooth (k i)).comp (contDiff_snd (𝕜 := ℝ) (E := Plane))
    unfold Q' Q incidentAmplitude angularPotential
    exact ContDiff.sum fun j _ ↦
      (((contDiff_const.mul henv).div_const _).div_const _).mul
        ((contDiff_angularSin N j).comp contDiff_fst)
  have hflat i x (hx : x ∈ X i) (θ : Plane) : Q' i =ᶠ[𝓝 (θ, x)] (fun _ ↦ 0) := by
    obtain ⟨y, hy, hk, rfl⟩ := hx
    have h := (P i).eventually_envelope_eq_zero_and_correction_eq_const y hy (k i) hk
    filter_upwards [continuous_snd.continuousAt.tendsto.eventually h] with z hz
    simp only [Q', Q, incidentAmplitude, hz.1, mul_zero, zero_div, angularPotential,
      zero_mul, Finset.sum_const_zero]
  refine exists_rapid_inwardInitialGamma_sub_slow_reciprocal_jets c₀ hε hε₁
    (fun i ↦ (P i).radius_ge_one) X hsize R' Q' W hR' hQ' hW hflat hW₀ hWm hH hV' ?_ ?_ hseg ?_
  · intro n q
    obtain ⟨C, hC, hc⟩ := hcorrector n 0 q
    refine ⟨C, hC, fun i x hx θ ↦ ?_⟩
    let f (z : InwardTraceParameters) := ε i ^ 3 *
      inwardQuadraticTiltCorrector (ε i) c₀ (10 * N) Λ (R i) (Q i) z.1 z.2
    change ‖iteratedFDeriv ℝ n (fun z : Phase ↦ f (z.2, z.1)) (θ, x)‖ ≤ _
    rw [hswap]
    simpa only [zero_div, zero_smul, add_zero, f] using (hc i x hx).2 θ
  · intro n q
    obtain ⟨C, hC, hc⟩ := hfast n q
    refine ⟨C, hC, fun i x hx θ ↦ ?_⟩
    change ‖iteratedFDeriv ℝ n (fun z : Phase ↦ (fun w ↦ V i w - W i w.1) (z.2, z.1))
      (θ, x)‖ ≤ _
    rw [hswap (fun w : InwardTraceParameters ↦ V i w - W i w.1) n θ x]
    exact hc i x hx θ
  · intro n
    obtain ⟨C, b, hC, hc⟩ := hj n
    refine ⟨C, b, hC, fun i x hx θ ↦ ?_⟩
    change ‖iteratedFDeriv ℝ n (fun z : Phase ↦ (fun w : InwardTraceParameters ↦ W i w.1) (z.2, z.1))
      (θ, x)‖ ≤ _
    rw [hswap (fun w : InwardTraceParameters ↦ W i w.1) n θ x]
    exact (hc i x hx θ).2

end Chart

namespace InwardSequenceStage

variable {a aStar J D d : ℝ} {N Λ : ℕ} {c : ℕ → ℝ} {ℓ : ℝ} {r : ℕ}
variable (P : InwardPacketData N Λ aStar J D d)
variable (T : InwardSequenceStage a (fun _ : Unit ↦ P.count))

/-- In the flat radial cutoff region the scalar exterior model is exactly
its evaluated logarithmic remainder, even on the angular taper. The scalar
source is the derivative of the radial-subtracted log coefficient. -/
theorem exteriorSlowModelRhsWithin_eq_log_tail_of_flat
    (hc : c 0 = 1)
    (hrec : ∀ n : ℕ, 0 < n →
      (n : ℝ) * radialStationaryLogCoeff c n = c n - (if n = 1 then 2 else 0))
    (ε K : ℝ) {Gb : ℝ → ℝ} (hGb : ContDiffOn ℝ ∞ Gb (Ici a))
    (t : Ici a) (y : UnitSphere)
    (hcut : (t : ℝ) / K ≤ 1 / 4) (ht : (t : ℝ) ≠ 0)
    (hR₀ : 1 + inwardTaperedSlowArgument P T r ε K Gb t y ≠ 0) :
    exteriorSlowModelRhsWithin P T c ℓ r ε K Gb t y =
      exteriorSlowLogTailWithin P T c ℓ r ε K Gb t y := by
  let G := inwardTaperedGraph K Gb (fun z : ℝ × Space ↦ T.sphereSlow P r ε (z.1, z.2, 0))
  let R (k : ℝ) := inwardGraphRadial a G (k, (y : Space))
  let H := fun j ↦ (T.slow () j).value
  let V := fun i k ↦ inwardRealSlowVelocity a c ℓ H i k (y : Space)
  let F (k : ℝ) := ∑ j ∈ Finset.range (r + 1), ε ^ (j + 2) *
    logCoeff k (fun i ↦ V i k) (j + 2)
  let B (j : ℕ) := 2 * derivWithin (fun k ↦ H j (k, (y : Space))) (Ici a) t -
    2 * (inwardSlowHeatSource a c ℓ (fun i z ↦ (H i z : ℂ)) (j + 2) t y).re
  have hG : ContDiffOn ℝ ∞ G (slowSlab a) := smooth_slow_tapered P T hGb r ε K
  have hU := ((slow_slice (contDiffOn_slow_radial hG) (y : Space)).differentiableOn
    (by simp) t t.property).hasDerivWithinAt
  have hne : 1 + ((t : ℝ) * R t - 1) ≠ 0 := hR₀
  have hmul : 1 + ((t : ℝ) * R t - 1) = (t : ℝ) * R t := by ring
  have hRt : R t ≠ 0 := (mul_ne_zero_iff.mp (hmul ▸ hne)).2
  have hlog := derivWithin_inwardStationaryLog_velocity
    (uniqueDiffOn_Ici a t t.property) hU ht hRt
  have hV : ∀ i, ContDiffOn ℝ ∞ (fun k ↦ k * V i k) (Ici a) := fun i ↦
    slow_slice (contDiffOn_slow_velocity c ℓ (T.slow ()) i) (y : Space)
  have hcoeff (j : ℕ) : ContDiffOn ℝ ∞ (fun k ↦ logCoeff k (fun i ↦ V i k) (j + 2)) (Ici a) := by
    simpa only [logCoeff, one_mul] using contDiffOn_logCoeff_slow hV (j + 2)
  have hF : HasDerivWithinAt F (∑ j ∈ Finset.range (r + 1), ε ^ (j + 2) *
      derivWithin (fun k ↦ logCoeff k (fun i ↦ V i k) (j + 2)) (Ici a) t) (Ici a) t :=
    HasDerivWithinAt.fun_sum fun j _ ↦
      (((hcoeff j).differentiableOn (by simp) t t.property).hasDerivWithinAt.const_mul _)
  have hlogDiff : DifferentiableWithinAt ℝ
      (fun k ↦ inwardStationaryLog (k * R k - 1)) (Ici a) (t : ℝ) := by
    have hw := (((hasDerivAt_id' (t : ℝ)).hasDerivWithinAt (s := Ici a)).mul hU).sub_const 1
    exact (hw.sub ((Real.hasDerivAt_log hne).comp_hasDerivWithinAt (t : ℝ)
      (hw.const_add 1))).differentiableWithinAt
  have hdegree (j : ℕ) : derivWithin (fun k ↦ logCoeff k (fun i ↦ V i k) (j + 2)) (Ici a) t -
      V (j + 2) t + 2 * ℓ * (if j = 0 then 1 else 0) + B j = 0 := by
    have hH (i : ℕ) : ContDiffOn ℝ ∞ (fun k ↦ H i (k, (y : Space))) (Ici a) :=
      (T.slow () i).smooth.comp (contDiff_id.prodMk contDiff_const).contDiffOn
        (fun _ hk ↦ ⟨hk, mem_univ _⟩)
    let b (k : ℝ) := logCoeff k (radialProfileVelocity c ℓ k) (j + 2)
    let f (k : ℝ) := logCoeff k (fun i ↦ V i k) (j + 2)
    let db := radialProfileVelocity c ℓ t (j + 2) - 2 * ℓ * (if j = 0 then 1 else 0)
    have hb : HasDerivWithinAt b db (Ici a) t := by
      have hd := (hasDerivAt_logCoeff_radialProfileVelocity_of_log_identity hc hrec ℓ
        (t : ℝ) (j + 2)).hasDerivWithinAt (s := Ici a)
      simpa only [b, db, show (j + 2 = 2) = (j = 0) from propext (by omega)] using hd
    have he : HasDerivWithinAt f
        (derivWithin (fun k ↦ f k - b k) (Ici a) t + db) (Ici a) t := by
      have hv := contDiffOn_inwardRealSlowVelocity_slice c ℓ H hH
      have hf := (contDiffOn_logCoeff_real hv (j + 2)).differentiableOn (by simp) t t.property
      have hdiff := (hf.sub hb.differentiableWithinAt).hasDerivWithinAt
      exact (hdiff.add hb).congr (fun k _ ↦ (sub_add_cancel (f k) (b k)).symm)
        (sub_add_cancel (f t) (b t)).symm
    change derivWithin f (Ici a) t - V (j + 2) t + _ + B j = 0
    rw [he.derivWithin (uniqueDiffOn_Ici a t t.property)]
    unfold B V
    rw [two_mul_inwardSlowHeatSource_re t.property c ℓ H hH, inwardRealSlowVelocity,
      ite_eq_left (by omega : 2 ≤ j + 2), Nat.add_sub_cancel]
    change derivWithin (fun k ↦ f k - b k) (Ici a) t + db -
      _ + _ + (2 * derivWithin _ (Ici a) t - derivWithin (fun k ↦ f k - b k) (Ici a) t) = 0
    dsimp only [db]
    ring
  have hsub : (∑ j ∈ Finset.range (r + 1), ε ^ (j + 2) *
      derivWithin (fun k ↦ logCoeff k (fun i ↦ V i k) (j + 2)) (Ici a) t) -
      (∑ j ∈ Finset.range (r + 1), ε ^ (j + 2) * V (j + 2) t) +
      2 * (ε ^ 2 * ℓ) + ∑ j ∈ Finset.range (r + 1), ε ^ (j + 2) * B j = 0 := by
    have hz : ∑ j ∈ Finset.range (r + 1), ε ^ (j + 2) *
        (2 * ℓ * (if j = 0 then 1 else 0)) = 2 * (ε ^ 2 * ℓ) := by
      rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.zero_lt_succ r))]
      · simp only [ite_true, mul_one, Nat.zero_add]; ring
      · intro j _ hj
        rw [ite_eq_right hj, mul_zero, mul_zero]
    rw [← hz, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro j hj
    rw [← mul_sub, ← mul_add, ← mul_add, hdegree j, mul_zero]
  unfold exteriorSlowModelRhsWithin exteriorSlowLogTailWithin
  rw [inwardRadialCutoff_eq_one hcut]
  change ((t : ℝ) - 1 / R t) * derivWithin R (Ici a) t + 2 * (ε ^ 2 * ℓ) +
      1 * (∑ j ∈ Finset.range (r + 1), ε ^ (j + 2) * B j) =
    derivWithin (fun k ↦ inwardStationaryLog (k * R k - 1) - F k) (Ici a) t -
      (R t - (t : ℝ)⁻¹ - _) + (1 - 1) * _
  rw [hlog, derivWithin_fun_sub hlogDiff hF.differentiableWithinAt,
    hF.derivWithin (uniqueDiffOn_Ici a t t.property), one_div, sub_self, zero_mul, add_zero, one_mul]
  linarith only [hsub]

private theorem exterior_slow_model_normal_eq_of_flat
    (hc : c 0 = 1)
    (hrec : ∀ n : ℕ, 0 < n →
      (n : ℝ) * radialStationaryLogCoeff c n = c n - (if n = 1 then 2 else 0))
    (ε K : ℝ) {Gb : ℝ → ℝ} (hGb : ContDiffOn ℝ ∞ Gb (Ici a))
    {b : ℝ} (hab : a < b) (ha : 0 < a) {z : ℝ × Space} (hz : z.1 ∈ Icc a b)
    (hn : 3 / 4 ≤ ‖J⁻¹ • z.2‖)
    (hcut : z.1 / K ≤ 1 / 4) :
    let H := fun j ↦ (T.slow () j).value
    let U := slowNormal J (inwardTaperedSlowArgument P T r ε K Gb)
    let F := fun i ↦ slowNormal J (fun t y ↦ t * inwardRealSlowVelocity a c ℓ H i t y)
    let W (x : ℝ × Space) := ∑ i ∈ Finset.range (r + 2 + 1), ε ^ i * F i x
    let L (x : ℝ × Space) := ∑ i ∈ Finset.range (r + 2 + 1),
      ε ^ i * logCoeff (1 : ℝ) (fun j ↦ F j x) i
    1 + U z ≠ 0 →
    exteriorSlowModelRhsWithin P T c ℓ r ε K Gb z.1 (sphereNormalize (J⁻¹ • z.2)) =
      fderivWithin ℝ (fun x ↦ inwardStationaryLog (U x) - L x) (Icc a b ×ˢ univ) z (1, 0) -
        (U z - W z) / z.1 := by
  intro H U F W L hU₀
  let y := sphereNormalize (J⁻¹ • z.2)
  let G := inwardTaperedGraph K Gb (fun q : ℝ × Space ↦ T.sphereSlow P r ε (q.1, q.2, 0))
  let R (t : ℝ) := inwardGraphRadial a G (t, (y : Space))
  let V (i : ℕ) (t : ℝ) := inwardRealSlowVelocity a c ℓ H i t (y : Space)
  let L₀ (t : ℝ) := ∑ j ∈ Finset.range (r + 1), ε ^ (j + 2) *
    logCoeff t (fun i ↦ V i t) (j + 2)
  have hG : ContDiffOn ℝ ∞ G (slowSlab a) := smooth_slow_tapered P T hGb r ε K
  have hUs : ContDiffOn ℝ ∞ U (slowSlab a) :=
    slowNormal_contDiffOn (contDiff_fst.contDiffOn.mul (contDiffOn_slow_radial hG) |>.sub
      contDiffOn_const) (fun _ _ _ ↦ rfl)
  have hFs (i : ℕ) : ContDiffOn ℝ ∞ (F i) (slowSlab a) :=
    slowNormal_contDiffOn (contDiffOn_slow_velocity c ℓ (T.slow ()) i) (fun _ _ _ ↦ rfl)
  have hLs : ContDiffOn ℝ ∞ L (slowSlab a) :=
    ContDiffOn.sum fun _ _ ↦ contDiffOn_const.mul (contDiffOn_logCoeff_slow hFs _)
  have hUz (t : ℝ) : U (t, z.2) = t * R t - 1 := slowNormal_eq hn
  have hFz (i : ℕ) (t : ℝ) : F i (t, z.2) = t * V i t := slowNormal_eq hn
  have hLz (t : ℝ) : L (t, z.2) = L₀ t := by
    unfold L L₀
    simp_rw [hFz]
    change (∑ i ∈ Finset.range (r + 2 + 1), ε ^ i * logCoeff (1 : ℝ)
      (fun j ↦ t * V j t) i) = _
    rw [sum_range_shift_two (r := r)]
    · simp only [logCoeff, one_mul]
    · rw [logCoeff_eq_zero_of_lt_two _ _ (by decide : 0 < 2), mul_zero]
    · rw [logCoeff_eq_zero_of_lt_two _ _ (by decide : 1 < 2), mul_zero]
  have hWz : W z = ∑ j ∈ Finset.range (r + 1), ε ^ (j + 2) * (z.1 * V (j + 2) z.1) := by
    change W (z.1, z.2) = _
    unfold W
    simp_rw [hFz]
    apply sum_range_shift_two _ _ r
    · rw [show V 0 z.1 = 0 from inwardRealSlowVelocity_eq_zero_of_lt_two _ _ _ _ (by decide : 0 < 2) _ _, mul_zero, mul_zero]
    · rw [show V 1 z.1 = 0 from inwardRealSlowVelocity_eq_zero_of_lt_two _ _ _ _ (by decide : 1 < 2) _ _, mul_zero, mul_zero]
  have heU : 1 + (z.1 * R z.1 - 1) ≠ 0 := by
    change 1 + U (z.1, z.2) ≠ 0 at hU₀
    rwa [hUz] at hU₀
  have hL₀ : ContDiffOn ℝ ∞ L₀ (Ici a) :=
    (slow_slice hLs z.2).congr fun t _ ↦ (hLz t).symm
  have hRs := slow_slice (contDiffOn_slow_radial hG) (y : Space)
  have hU' : DifferentiableWithinAt ℝ (fun t ↦ t * R t - 1) (Ici a) z.1 :=
    ((contDiffOn_id.mul hRs).sub (contDiffOn_const (c := (1 : ℝ)))).differentiableOn (by simp) z.1 hz.1
  have hD := (((hasDerivAt_stationaryLog_of_ne heU).comp_hasDerivWithinAt
    z.1 hU'.hasDerivWithinAt).sub ((hL₀.differentiableOn (by simp) z.1 hz.1).hasDerivWithinAt))
  have hsub : Icc a b ×ˢ (univ : Set Space) ⊆ slowSlab a := fun _ h ↦ ⟨h.1.1, h.2⟩
  have hz' : z ∈ slowSlab a := ⟨hz.1, mem_univ _⟩
  have hS : DifferentiableWithinAt ℝ (fun x ↦ inwardStationaryLog (U x) - L x)
      (Icc a b ×ˢ univ) z :=
    ((((hasDerivAt_stationaryLog_of_ne hU₀).hasFDerivAt.comp_hasFDerivWithinAt z
      ((hUs z hz').differentiableWithinAt (by simp)).hasFDerivWithinAt).differentiableWithinAt).sub
      ((hLs z hz').differentiableWithinAt (by simp))).mono hsub
  have hd := derivative_of_radial_slice hab hz hS hD.differentiableWithinAt
    (fun t _ ↦ by simp only [hUz, hLz, Pi.sub_apply, Function.comp_apply])
  have ht : z.1 ≠ 0 := (ha.trans_le hz.1).ne'
  have harg : 1 + inwardTaperedSlowArgument P T r ε K Gb z.1 y ≠ 0 := heU
  rw [exteriorSlowModelRhsWithin_eq_log_tail_of_flat P T hc hrec ε K hGb
    ⟨z.1, hz.1⟩ y hcut ht harg, hd]
  change _ = _ - (U (z.1, z.2) - W z) / z.1
  rw [hUz, hWz]
  let ld := derivWithin (fun k ↦ inwardStationaryLog (k * R k - 1) - L₀ k) (Ici a) z.1
  let retained := ∑ j ∈ Finset.range (r + 1), ε ^ (j + 2) * V (j + 2) z.1
  unfold exteriorSlowLogTailWithin
  simp only [inwardRadialCutoff_eq_one hcut, sub_self, zero_mul, add_zero]
  change ld - (R z.1 - z.1⁻¹ - retained) =
    ld - (z.1 * R z.1 - 1 -
      (∑ j ∈ Finset.range (r + 1), ε ^ (j + 2) * (z.1 * V (j + 2) z.1))) / z.1
  have hsum : (∑ j ∈ Finset.range (r + 1), ε ^ (j + 2) * (z.1 * V (j + 2) z.1)) =
      z.1 * retained := by
    unfold retained
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum]
  have he : (z.1 * R z.1 - 1 - z.1 * retained) / z.1 = R z.1 - z.1⁻¹ - retained := by
    field_simp
  rw [he]


/-- At the physical scales a sufficiently long slow expansion bounds all
mixed jets of the scalar model wherever the radial cutoff is locally flat.
The estimate holds on the angular annulus as well as beyond the taper. -/
theorem exists_exteriorSlowModelRhsWithin_flat_mixedJet_le
    {ι : Type*} {a J D ε α : ι → ℝ} {aStar d ℓ : ℝ} {N Λ m : ℕ}
    {c : ℕ → ℝ} (hc : c 0 = 1)
    (hrec : ∀ j : ℕ, 0 < j →
      (j : ℝ) * radialStationaryLogCoeff c j = c j - (if j = 1 then 2 else 0))
    (hℓ : 0 < ℓ) (hm : 1 ≤ m) (n : ℕ) (A : ℝ) (hA : A + 1 ≤ (m : ℝ))
    (P : ∀ u, InwardPacketData N Λ aStar (J u) (D u) d)
    (S : ∀ u, ℕ → InwardSequenceStage (a u) (fun _ : Unit ↦ (P u).count))
    (v : ι → ℝ → ℝ)
    (ha : ∀ u, a u ∈ Icc (1 / 2 : ℝ) 1)
    (hJ : ∀ u, 1 ≤ J u) (hε : ∀ u, 0 < ε u) (hε₁ : ∀ u, ε u ≤ 1)
    (hα : ∀ u, 0 < α u) (hα₁ : ∀ u, α u < 1 / 2)
    (hround : ∀ u, |1 / α u - ε u ^ 2 * ℓ * Real.exp (1 / ε u)| ≤ 1 / 2)
    (hv : ∀ u, ContDiff ℝ ∞ (v u))
    (hode : ∀ u t, 0 < t →
      DifferentiableAt ℝ (v u) t ∧ 0 < v u t ∧ v u t < 1 - α u ∧ 0 < deriv (v u) t ∧
        ((1 - (1 + 2 * α u) * (v u t) ^ 2) / (1 - (v u t) ^ 2)) * deriv (v u) t =
          2 * (1 - α u) - 2 * v u t * (Real.cosh t / Real.sinh t))
    (hcmp : ∀ u t, 0 < t → (1 - α u) * radialReference t ≤ v u t ∧ v u t ≤ radialReference t) :
    let r := 2 * m - 2
    (∀ q b : ℕ, ∃ B ≥ (0 : ℝ), ∀ u j, j ≤ r → ∀ l (w : List (Fin 3 × Fin 3)),
      l + w.length ≤ q → ∀ t ≥ a u, ∀ y : UnitSphere,
        |scaledSphereWord (J u) w (fun x ↦ iteratedDerivWithin l
          (fun k ↦ ((S u r).slow () j).value (k, x)) (Ici (a u)) t) y| ≤
          B * (ε u ^ (-1 / 128 : ℝ)) ^ (8 * j + 2) /
            (1 + t / (ε u ^ (-1 / 128 : ℝ)) ^ 2) ^ b) →
    ∃ C ≥ (0 : ℝ), ∃ δ > (0 : ℝ), ∀ u, ε u < δ →
      ∀ k ≤ n, ∀ t ∈ Icc (a u) (2 * radialCut (ε u)), ∀ y : UnitSphere,
        t / radialCut (ε u) < 1 / 4 →
        let Gb := inwardRadialPotential (α u) (ε u ^ 2 * ℓ) (v u)
        ‖iteratedFDerivWithin ℝ k (fun z : ℝ × Space ↦
          exteriorSlowModelRhsWithin (P u) (S u r) c ℓ r (ε u) (radialCut (ε u)) Gb
            z.1 (sphereNormalize ((J u)⁻¹ • z.2)))
          (Icc (a u) (2 * radialCut (ε u)) ×ˢ univ) (t, J u • (y : Space))‖ ≤ C * ε u ^ A := by
  intro r hb
  have hr : 2 * m = r + 2 := by dsimp only [r]; omega
  have hapos (u : ι) : 0 < a u := (by norm_num : (0 : ℝ) < 1 / 2).trans_le (ha u).1
  obtain ⟨C₀, hC₀, hnorm⟩ := slowNormal_add_jet_bound (n + 1)
  obtain ⟨B₀, hB₀, hb₀⟩ := hb (n + 2) 0
  have hzero (u : ι) (j : ℕ) (hj : j ≤ r) (l : ℕ) (w : List (Fin 3 × Fin 3))
      (hw : l + w.length ≤ n + 2) (t : ℝ) (ht : a u ≤ t) (y : UnitSphere) :
      |scaledSphereWord (J u) w (fun x ↦ iteratedDerivWithin l
        (fun k ↦ ((S u r).slow () j).value (k, x)) (Ici (a u)) t) y| ≤
        B₀ * (ε u ^ (-1 / 128 : ℝ)) ^ (8 * j + 2) := by
    simpa only [pow_zero, div_one] using hb₀ u j hj l w hw t ht y
  obtain ⟨Cw, hCw, hw⟩ := exists_inwardRealSlowVelocity_sum_mixedJet_bound c ℓ r (n + 1) hB₀
  obtain ⟨bu, hu⟩ := exists_eventually_inwardTaperedSlowArgument_mixedJet_bound hc hrec hℓ hr n
  obtain ⟨Bu, hBu, hbu⟩ := hb (2 * (n + 1) + 1) bu
  obtain ⟨Cu, hCu, hu⟩ := hu Bu hBu
  obtain ⟨br, Cr, hCr, htr⟩ := exists_inwardSlow_radial_taper_error_le r (n + 1) (A + 1)
  obtain ⟨Br, hBr, hbr⟩ := hb (2 * (n + 1) + 1) br
  obtain ⟨Cl, hCl, hrad⟩ := eventually_inwardRadialVelocityReplacement_le hc hrec hℓ (n + 1) m hA
  choose Cj hCj hj using fun j : Fin (r + 1) ↦
    exists_inwardRealSlowVelocity_mixedJet_bound c ℓ (j.val + 2) (n + 1) (by omega) hB₀
  have hsum : 0 ≤ ∑ j, Cj j := Finset.sum_nonneg fun j _ ↦ hCj j
  let B := 1 + C₀ * Cu + C₀ * Cw + C₀ * ∑ j, Cj j
  have hB : 1 ≤ B := by
    dsimp only [B]
    have := mul_nonneg hC₀ hsum
    linarith only [mul_nonneg hC₀ hCu, mul_nonneg hC₀ hCw, this]
  obtain ⟨C, hC, hlog⟩ := exists_bound_evaluated_slow_log_remainder (E := ℝ × Space) (r + 2) n B hB
  let E₀ := C₀ * Cl + C₀ * (Cr * Br)
  let E₁ := (2 : ℝ) ^ (n + 1) * 2 * E₀
  obtain ⟨δ, hδ, htail⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (hu.and (hrad.and ((small_at_zero_rpow Cu (by norm_num : (0 : ℝ) < 3 / 2)
      (by norm_num : (0 : ℝ) < 1 / 2)).and
      (small_at_zero_rpow Cw (by norm_num : (0 : ℝ) < 3 / 2) (by norm_num : (0 : ℝ) < 1 / 2)))))
  refine ⟨C * (E₁ + 2) + E₀, by dsimp [E₁, E₀]; positivity,
    δ, hδ, ?_⟩
  intro u hu k hk t ht y hflat Gb
  let e := ε u
  let K := radialCut e
  let a₀ := a u
  let J₀ := J u
  let b := 2 * K
  let s : Set (ℝ × Space) := Icc a₀ b ×ˢ univ
  let x : ℝ × Space := (t, J₀ • (y : Space))
  have he₀ : 0 < e := hε u
  have he : e ∈ Ioo 0 δ := ⟨he₀, hu⟩
  have hK : 1 ≤ K := Real.one_le_rpow_of_pos_of_le_one_of_nonpos (hε u) (hε₁ u) (by norm_num)
  have hab : a₀ < b := by dsimp only [b, a₀]; linarith only [(ha u).2, hK]
  have hs : UniqueDiffOn ℝ s := (uniqueDiffOn_Icc hab).prod uniqueDiffOn_univ
  have hx : x ∈ s := ⟨ht, mem_univ _⟩
  have hsub : s ⊆ slowSlab a₀ := fun _ hz ↦ ⟨hz.1.1, hz.2⟩
  have hGb₀ := contDiffOn_inwardRadialPotential (hα u) (mul_pos (sq_pos_of_pos (hε u)) hℓ) (hv u)
  have hGb : ContDiffOn ℝ ∞ Gb (Ici a₀) := hGb₀.mono (fun _ ht ↦ (hapos u).trans_le ht)
  let H := fun j ↦ ((S u r).slow () j).value
  let F₀ (i : ℕ) (t : ℝ) (y : UnitSphere) :=
    t * inwardRealSlowVelocity a₀ c ℓ H i t (y : Space)
  let F (i : ℕ) := slowNormal J₀ (F₀ i)
  let W₀ (t : ℝ) (y : UnitSphere) :=
    ∑ j ∈ Finset.range (r + 1), e ^ (j + 2) *
      (t * inwardRealSlowVelocity a₀ c ℓ H (j + 2) t (y : Space))
  let W (z : ℝ × Space) := ∑ i ∈ Finset.range (r + 2 + 1), e ^ i * F i z
  let U₀ := inwardTaperedSlowArgument (P u) (S u r) r e K Gb
  let U := slowNormal J₀ U₀
  let G₀ := fun q : ℝ × Space ↦ (S u r).sphereSlow (P u) r e (q.1, q.2, 0)
  let G := inwardTaperedGraph K Gb G₀
  let Taper (q : ℝ × Space) := (inwardRadialCutoff (q.1 / K) - 1) * G₀ q
  let R (t : ℝ) := 2 * deriv Gb t - 2 * deriv (inwardRadialTaylorPotential c ℓ e m) t
  let E (z : ℝ × Space) := slowNormal J₀ (fun t _ ↦ R t) z +
    slowNormal J₀ (fun t y ↦ inwardGraphRadial a₀ Taper (t, (y : Space))) z
  have hG : ContDiffOn ℝ ∞ G (slowSlab a₀) := smooth_slow_tapered (P u) (S u r) hGb r e K
  have hG₀ : ContDiffOn ℝ ∞ G₀ (slowSlab a₀) :=
    ((S u r).contDiffOn_sphereSlow (P u) r e).comp
      (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)).contDiffOn
      (fun _ hz ↦ show _ ∈ Ici (a u) ×ˢ univ from ⟨hz.1, mem_univ _⟩)
  have hχ : ContDiffOn ℝ ∞ (fun z : ℝ × Space ↦ inwardRadialCutoff (z.1 / K) - 1) (slowSlab a₀) :=
    ((contDiff_inwardRadialCutoff.comp (contDiff_fst.div_const K)).sub contDiff_const).contDiffOn
  have hTaper : ContDiffOn ℝ ∞ Taper (slowSlab a₀) := hχ.mul hG₀
  have hUrepr : ContDiffOn ℝ ∞ (fun z : ℝ × Space ↦ z.1 * inwardGraphRadial a₀ G z - 1)
      (slowSlab a₀) := (contDiff_fst.contDiffOn.mul (contDiffOn_slow_radial hG)).sub contDiffOn_const
  have hUs := slowNormal_contDiffOn (J := J₀) hUrepr
    (u := U₀) (fun _ _ _ ↦ rfl)
  have hFs (i : ℕ) : ContDiffOn ℝ ∞ (F i) (slowSlab a₀) :=
    slowNormal_contDiffOn (contDiffOn_slow_velocity c ℓ ((S u r).slow ()) i) (fun _ _ _ ↦ rfl)
  have hWrepr : ContDiffOn ℝ ∞ (fun z : ℝ × Space ↦ ∑ j ∈ Finset.range (r + 1),
      e ^ (j + 2) * (z.1 * inwardRealSlowVelocity a₀ c ℓ H (j + 2) z.1 z.2)) (slowSlab a₀) :=
    ContDiffOn.sum fun j _ ↦ contDiffOn_const.mul (contDiffOn_slow_velocity c ℓ ((S u r).slow ()) (j + 2))
  have hW_eq : W = slowNormal J₀ W₀ := by
    funext z
    unfold W F F₀ slowNormal W₀ sphereJointNormalExtension
    rw [Finset.mul_sum, sum_range_shift_two (r := r)]
    · exact Finset.sum_congr rfl fun j _ ↦ by ring
    · simp only [inwardRealSlowVelocity_eq_zero_of_lt_two _ _ _ _ (by decide : 0 < 2), mul_zero]
    · simp only [inwardRealSlowVelocity_eq_zero_of_lt_two _ _ _ _ (by decide : 1 < 2), mul_zero]
  have hWs : ContDiffOn ℝ ∞ W (slowSlab a₀) := by
    rw [hW_eq]
    exact slowNormal_contDiffOn hWrepr (fun _ _ _ ↦ rfl)
  have hR : ContDiffOn ℝ ∞ R (Ici a₀) := by
    have hpoly : ContDiffOn ℝ ∞ (inwardRadialTaylorPotential c ℓ e m) (Ioi 0) :=
      fun k hk ↦ (contDiffAt_inwardRadialTaylorPotential c ℓ e m hk).contDiffWithinAt
    exact ((contDiffOn_const.mul (hGb₀.deriv_of_isOpen isOpen_Ioi (by simp))).sub
      (contDiffOn_const.mul (hpoly.deriv_of_isOpen isOpen_Ioi (by simp)))).mono
      (fun _ ht ↦ (hapos u).trans_le ht)
  have hEr : ContDiffOn ℝ ∞ (slowNormal J₀ (fun t _ ↦ R t)) (slowSlab a₀) :=
    slowNormal_contDiffOn (hR.comp contDiff_fst.contDiffOn (fun _ hz ↦ hz.1)) (fun _ _ _ ↦ rfl)
  have hEt : ContDiffOn ℝ ∞ (slowNormal J₀ (fun t y ↦ inwardGraphRadial a₀ Taper (t, (y : Space))))
      (slowSlab a₀) :=
    slowNormal_contDiffOn (contDiffOn_slow_radial hTaper) (fun _ _ _ ↦ rfl)
  have hEs : ContDiffOn ℝ ∞ E (slowSlab a₀) := hEr.add hEt
  have hdiff : EqOn (U - W) (fun z ↦ z.1 * E z) (slowSlab a₀) := by
    intro z hz
    let y' := sphereNormalize (J₀⁻¹ • z.2)
    have harg : U₀ z.1 y' = W₀ z.1 y' +
        z.1 * (R z.1 + inwardGraphRadial a₀ Taper (z.1, (y' : Space))) :=
      congrFun (inwardTaperedSlowArgument_eq_retained_add_errors (P u) (S u r)
        hc ℓ e K hr hGb₀ (hapos u) hz.1) y'
    rw [Pi.sub_apply, hW_eq]
    unfold U E slowNormal sphereJointNormalExtension
    simp only []
    rw [harg]
    ring
  have htransfer {X : ℝ × Space → ℝ} (hX : ContDiffOn ℝ ∞ X (slowSlab a₀)) (i : ℕ) :
      iteratedFDerivWithin ℝ i X s x = iteratedFDerivWithin ℝ i X (slowSlab a₀) x :=
    iteratedFDerivWithin_subset hsub hs (uniqueDiffOn_slowSlab a₀) (hX.of_le (by simp)) hx
  have huS (t' : ℝ) (ht' : t' ∈ Icc a₀ b) (y' : UnitSphere) (l : ℕ)
      (w : List (Fin 3 × Fin 3)) (hl : l + w.length ≤ n + 1) :
      |inwardSlowMixedJet a₀ J₀ l w U₀ t' y'| ≤ Cu * e ^ (3 / 2 : ℝ) :=
    (htail he).1 (α u) (hα u) (hα₁ u) (hround u) (v u) (hv u) (hode u) (hcmp u)
      (P u) (S u r) (ha u).1 (hbu u) l w hl t' ht' y'
  have hwS (t' : ℝ) (ht' : t' ∈ Icc a₀ b) (y' : UnitSphere) (l : ℕ)
      (w : List (Fin 3 × Fin 3)) (hl : l + w.length ≤ n + 1) :
      |inwardSlowMixedJet a₀ J₀ l w W₀ t' y'| ≤ Cw * e ^ (3 / 2 : ℝ) :=
    hw (hε u) (hε₁ u) (hapos u).le H (fun j ↦ ((S u r).slow () j).smooth)
      (hzero u) l w hl t' ht' y'
  have huSmall (z : ℝ × Space) (hz : z ∈ s) : |U z| ≤ 1 / 2 := by
    apply slowNormal_abs_le
    intro y'
    have hh : |U₀ z.1 y'| ≤ Cu * e ^ (3 / 2 : ℝ) := by
      simpa [inwardSlowMixedJet, scaledSphereWord] using huS z.1 hz.1 y' 0 [] (by simp)
    exact hh.trans (htail he).2.2.1
  have hwSmall (z : ℝ × Space) (hz : z ∈ s) : |W z| ≤ 1 / 2 := by
    rw [hW_eq]
    apply slowNormal_abs_le
    intro y'
    have hh : |W₀ z.1 y'| ≤ Cw * e ^ (3 / 2 : ℝ) := by
      simpa [inwardSlowMixedJet, scaledSphereWord] using hwS z.1 hz.1 y' 0 [] (by simp)
    exact hh.trans (htail he).2.2.2
  have hEj (i : ℕ) (hi : i ≤ n + 1) :
      ‖iteratedFDerivWithin ℝ i E s x‖ ≤ E₀ * e ^ (A + 1) := by
    rw [htransfer hEs, show E = _ + _ from rfl,
      iteratedFDerivWithin_add_apply ((hEr x (hsub hx)).of_le (by simp))
        ((hEt x (hsub hx)).of_le (by simp)) (uniqueDiffOn_slowSlab a₀) (hsub hx)]
    refine ((norm_add_le _ _).trans (add_le_add
      (hnorm (hJ u) (hR.comp contDiff_fst.contDiffOn (fun _ hz ↦ hz.1)) (fun _ _ _ ↦ rfl)
        ht.1 y (by positivity) (fun l w hl ↦ (radial_slowMixedJet R l w t y).trans
          ((htail he).2.1 (α u) (hα u) (hα₁ u) (hround u) (v u) (hv u) (hode u) (hcmp u)
            a₀ (ha u).1 t ht l (by omega))) i hi)
      (hnorm (hJ u) (contDiffOn_slow_radial hTaper) (fun _ _ _ ↦ rfl)
        ht.1 y (by positivity) (fun l w hl ↦
          (htr (P u) (S u r) (hε u) (hε₁ u) hBr (hapos u).le (hbr u) w l hl t ht.1 y).2) i hi))).trans_eq ?_
    dsimp only [E₀]
    ring
  have hUminusW (i : ℕ) (hi : i ≤ n + 1) :
      ‖iteratedFDerivWithin ℝ i (U - W) s x‖ ≤ E₁ * e ^ A := by
    rw [iteratedFDerivWithin_congr (hdiff.mono hsub) hx]
    refine (norm_slow_jet_mul hs hx contDiff_fst.contDiffOn (hEs.mono hsub)
      (show 0 ≤ b from by dsimp only [b]; linarith only [hK]) (by dsimp [E₀]; positivity)
      (fun j _ ↦ slow_fst_jet_le hs hx (by dsimp only [b]; linarith only [hK])
        (by simpa only [x, abs_of_pos ((hapos u).trans_le ht.1)] using ht.2) j)
      hEj hi).trans ?_
    have hpow : K * e ^ (A + 1) ≤ e ^ A := by
      change e ^ (-1 / 32 : ℝ) * e ^ (A + 1) ≤ e ^ A
      rw [← Real.rpow_add (hε u)]
      exact Real.rpow_le_rpow_of_exponent_ge (hε u) (hε₁ u) (by linarith)
    dsimp only [E₁, b]
    calc
      _ = ((2 : ℝ) ^ (n + 1) * 2 * E₀) * (K * e ^ (A + 1)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by dsimp [E₀]; positivity)
  let τ := e ^ (3 / 2 : ℝ)
  let Q := e ^ (-1 / 4 : ℝ)
  let F' (i : ℕ) : ℝ × Space → ℝ := if i ≤ r + 2 then F i else 0
  have hF's (i : ℕ) : ContDiffOn ℝ ∞ (F' i) s := by
    by_cases hi : i ≤ r + 2
    · simpa only [F', ite_eq_left hi] using (hFs i).mono hsub
    · simp only [F', ite_eq_right hi]
      change ContDiffOn ℝ ∞ (fun _ : ℝ × Space ↦ (0 : ℝ)) s
      exact contDiffOn_const
  have hτ : 0 ≤ τ := Real.rpow_nonneg (hε u).le _
  have hτ₁ : τ ≤ 1 := Real.rpow_le_one (hε u).le (hε₁ u) (by norm_num)
  have hQ : 0 ≤ Q := Real.rpow_nonneg (hε u).le _
  have heQ : e * Q = e ^ (3 / 4 : ℝ) := by
    dsimp only [Q]
    calc
      _ = e ^ (1 : ℝ) * e ^ (-1 / 4 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add he₀]; norm_num
  have hQ₁ : e * Q ≤ 1 := heQ ▸ Real.rpow_le_one (hε u).le (hε₁ u) (by norm_num)
  have hUB : C₀ * Cu ≤ B := by
    have := mul_nonneg hC₀ hsum
    dsimp only [B]
    linarith only [mul_nonneg hC₀ hCw, this]
  have hWB : C₀ * Cw ≤ B := by
    have := mul_nonneg hC₀ hsum
    dsimp only [B]
    linarith only [mul_nonneg hC₀ hCu, this]
  have hFB : C₀ * (∑ j, Cj j) ≤ B := by
    dsimp only [B]
    linarith only [mul_nonneg hC₀ hCu, mul_nonneg hC₀ hCw]
  have huj (i : ℕ) (hi : i ≤ n + 1) : ‖iteratedFDerivWithin ℝ i U s x‖ ≤ B := by
    rw [htransfer hUs]
    refine (hnorm (hJ u) hUrepr (fun _ _ _ ↦ rfl) ht.1 y
      (mul_nonneg hCu hτ) (fun l w hl ↦ huS t ht y l w hl) i hi).trans ?_
    rw [← mul_assoc]
    exact (mul_le_of_le_one_right (mul_nonneg hC₀ hCu) hτ₁).trans hUB
  have hwj (i : ℕ) (hi : i ≤ n + 1) : ‖iteratedFDerivWithin ℝ i W s x‖ ≤ B * τ := by
    rw [htransfer hWs, hW_eq]
    refine (hnorm (hJ u) hWrepr (fun _ _ _ ↦ rfl) ht.1 y
      (mul_nonneg hCw hτ) (fun l w hl ↦ hwS t ht y l w hl) i hi).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hWB hτ
  have hFj (j i : ℕ) (hi : i ≤ n + 1) :
      ‖iteratedFDerivWithin ℝ i (F' j) s x‖ ≤ B * Q ^ j := by
    by_cases hj' : j ≤ r + 2
    · simp only [F', ite_eq_left hj', htransfer (hFs j)]
      by_cases hj₀ : j < 2
      · have heq : F j = 0 := by
          funext z
          simp only [F, F₀, slowNormal, sphereJointNormalExtension,
            inwardRealSlowVelocity_eq_zero_of_lt_two _ _ _ _ hj₀, mul_zero, Pi.zero_apply]
        rw [heq, iteratedFDerivWithin_zero, Pi.zero_apply, norm_zero]
        positivity
      · let j₀ : Fin (r + 1) := ⟨j - 2, by omega⟩
        have hji : j₀.val + 2 = j := by dsimp [j₀]; omega
        have hscale : Q ^ j = e ^ (-(j : ℝ) / 4) := by
          change (e ^ (-1 / 4 : ℝ)) ^ j = _
          rw [← Real.rpow_natCast, ← Real.rpow_mul he₀.le]
          congr 1
          ring
        refine (hnorm (hJ u) (contDiffOn_slow_velocity c ℓ ((S u r).slow ()) j)
          (fun _ _ _ ↦ rfl) ht.1 y (mul_nonneg (hCj j₀) (pow_nonneg hQ j))
          (fun l w hl ↦ ?_) i hi).trans ?_
        · rw [hscale, ← hji]
          exact hj j₀ (hε u) (hε₁ u) (hapos u).le H ((S u r).slow () j₀).smooth
            (fun l w hl ↦ hzero u j₀ (by omega) l w (by omega)) l w hl t ht y
        · rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right
            ((mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun j _ ↦ hCj j)
              (Finset.mem_univ j₀)) hC₀).trans hFB) (pow_nonneg hQ _)
    · simp only [F', ite_eq_right hj', iteratedFDerivWithin_zero, Pi.zero_apply, norm_zero]
      positivity
  let L (z : ℝ × Space) := ∑ i ∈ Finset.range (r + 2 + 1),
    e ^ i * logCoeff (1 : ℝ) (fun j ↦ F j z) i
  let tail (z : ℝ × Space) := ∑ i ∈ Finset.Ico (r + 2 + 1) ((r + 2) * (r + 2) + 1),
    e ^ i * (profileLogPolynomial (r + 2) (profilePolynomial (r + 2 + 1) (fun j ↦ F' j z))).coeff i
  have hLs : ContDiffOn ℝ ∞ L s :=
    ContDiffOn.sum fun i _ ↦ contDiffOn_const.mul (contDiffOn_logCoeff_slow (fun j ↦ (hFs j).mono hsub) i)
  have htailEq : EqOn tail (fun z ↦ inwardStationaryLogTaylor (r + 2 - 1) (W z) - L z) s := by
    intro z _
    have hp : profilePolynomial (r + 2 + 1) (fun j ↦ F' j z) =
        profilePolynomial (r + 2 + 1) (fun j ↦ F j z) := by
      unfold profilePolynomial
      exact Finset.sum_congr rfl fun j hj ↦ by simp only [F', ite_eq_left (Finset.mem_range_succ_iff.mp hj)]
    have hFzero : F 0 z = 0 := by
      simp only [F, F₀, slowNormal, sphereJointNormalExtension,
        inwardRealSlowVelocity_eq_zero_of_lt_two _ _ _ _ (by decide : 0 < 2), mul_zero]
    change tail z = _
    unfold tail
    rw [hp]
    exact (slow_tail_eq_taylor_sub (by omega) e (fun j ↦ F j z) hFzero).symm
  have hη : 0 ≤ E₁ * e ^ A := by dsimp [E₁, E₀]; positivity
  have hdir : ‖((1, 0) : ℝ × Space)‖ ≤ 1 := by simp [Prod.norm_def]
  have hlogj := hlog hs hx (hUs.mono hsub) (hWs.mono hsub) hF's huSmall hwSmall hη hτ hτ₁
    (hε u).le hQ hQ₁ (fun i hi ↦ ⟨huj i hi, hwj i hi, hUminusW i hi⟩)
    (fun j _ i hi ↦ hFj j i hi) hdir k hk
  let f := fun z ↦ fderivWithin ℝ (fun q ↦ inwardStationaryLog (U q) - L q) s z (1, 0)
  have hne (z : ℝ × Space) (hz : z ∈ s) : 1 + U z ≠ 0 :=
    ne_of_gt (by have := (abs_le.mp (huSmall z hz)).1; linarith)
  have hnw (z : ℝ × Space) (hz : z ∈ s) : 1 + W z ≠ 0 :=
    ne_of_gt (by have := (abs_le.mp (hwSmall z hz)).1; linarith)
  have hlogSmooth : ContDiffOn ℝ ∞ (fun q ↦ inwardStationaryLog (U q) - L q) s :=
    (((hUs.mono hsub).sub ((contDiffOn_const.add (hUs.mono hsub)).log hne)).sub hLs)
  have hfj : ‖iteratedFDerivWithin ℝ k f s x‖ ≤ C * (E₁ + 2) * e ^ A := by
    refine (le_of_eq ?_).trans (hlogj.trans ?_)
    · apply congrArg norm
      apply iteratedFDerivWithin_congr _ hx
      intro z hz
      exact evaluated_log_directional_eq hs hz
        (((hUs.mono hsub) z hz).differentiableWithinAt (by simp))
        (((hWs.mono hsub) z hz).differentiableWithinAt (by simp))
        ((hLs z hz).differentiableWithinAt (by simp)) (hne z hz) (hnw z hz) _ htailEq _
    · have hm₁ : A ≤ (3 / 2 : ℝ) * ((r + 2 - 1 + 1 : ℕ) : ℝ) := by
        rw [Nat.sub_add_cancel (by omega : 1 ≤ r + 2), ← hr, Nat.cast_mul]
        norm_num
        linarith only [hA, Nat.cast_nonneg (α := ℝ) m]
      have hm₂ : A ≤ (3 / 4 : ℝ) * ((r + 2 + 1 : ℕ) : ℝ) := by
        rw [Nat.cast_add, ← hr, Nat.cast_mul]
        norm_num
        linarith only [hA, Nat.cast_nonneg (α := ℝ) m]
      have hτp : τ ^ (r + 2 - 1 + 1) ≤ e ^ A := by
        change (e ^ (3 / 2 : ℝ)) ^ (r + 2 - 1 + 1) ≤ e ^ A
        rw [← Real.rpow_natCast, ← Real.rpow_mul he₀.le]
        exact Real.rpow_le_rpow_of_exponent_ge (hε u) (hε₁ u) hm₁
      have hQp : (e * Q) ^ (r + 2 + 1) ≤ e ^ A := by
        rw [heQ, ← Real.rpow_natCast, ← Real.rpow_mul (hε u).le]
        exact Real.rpow_le_rpow_of_exponent_ge (hε u) (hε₁ u) hm₂
      exact (mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl hτp) hQp) hC).trans_eq (by ring)
  have hEn := hEj k (by omega)
  have hEA : ‖iteratedFDerivWithin ℝ k E s x‖ ≤ E₀ * e ^ A :=
    hEn.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge (hε u) (hε₁ u) (by linarith))
      (by dsimp [E₀]; positivity))
  let model (z : ℝ × Space) := exteriorSlowModelRhsWithin (P u) (S u r) c ℓ r e K Gb
    z.1 (sphereNormalize (J₀⁻¹ • z.2))
  have hxang : J₀⁻¹ • x.2 = (y : Space) := by
    dsimp only [x]
    rw [smul_smul, inv_mul_cancel₀ (zero_lt_one.trans_le (hJ u)).ne', one_smul]
  have hypos : ‖J₀⁻¹ • x.2‖ = 1 := by rw [hxang, mem_sphere_zero_iff_norm.mp y.property]
  have hnear : ∀ᶠ z in 𝓝 x, 3 / 4 < ‖J₀⁻¹ • z.2‖ ∧ z.1 / K < 1 / 4 := by
    have hlin : Continuous (fun z : ℝ × Space ↦ J₀⁻¹ • z.2) :=
      (continuous_const (y := J₀⁻¹)).smul continuous_snd
    exact (hlin.norm.continuousAt.eventually (Ioi_mem_nhds (by change 3 / 4 < ‖J₀⁻¹ • x.2‖; rw [hypos]; norm_num))).and
      ((continuous_fst.div_const K).continuousAt.eventually (Iio_mem_nhds hflat))
  have heq (z : ℝ × Space) (hz : z ∈ s) (hnorm' : 3 / 4 ≤ ‖J₀⁻¹ • z.2‖)
      (hflat' : z.1 / K ≤ 1 / 4) : model z = f z - E z := by
    have hmodel := exterior_slow_model_normal_eq_of_flat (ℓ := ℓ) (P u) (S u r) hc hrec e K hGb
      hab (hapos u) hz.1 hnorm' hflat' (hne z hz)
    change model z = f z - (U z - W z) / z.1 at hmodel
    rw [hmodel, ← Pi.sub_apply, hdiff (hsub hz)]
    have htz : z.1 ≠ 0 := ((hapos u).trans_le hz.1.1).ne'
    change f z - z.1 * E z / z.1 = _
    rw [mul_comm z.1, mul_div_cancel_right₀ _ htz]
  have heq' : model =ᶠ[𝓝[s] x] (fun z ↦ f z - E z) := by
    filter_upwards [hnear.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hn hz
    exact heq z hz hn.1.le hn.2.le
  change ‖iteratedFDerivWithin ℝ k model s x‖ ≤ _
  rw [heq'.iteratedFDerivWithin_eq (heq x hx (by rw [hypos]; norm_num) hflat.le) k]
  have hfs := contDiffOn_directional hs hlogSmooth ((1, 0) : ℝ × Space)
  have hEsm := hEs.mono hsub
  rw [fun_iteratedFDerivWithin_sub_apply ((hfs x hx).of_le (by simp))
    ((hEsm x hx).of_le (by simp)) hs hx]
  exact ((norm_sub_le _ _).trans (add_le_add hfj hEA)).trans_eq (by ring)

/-- The annular defect controls mixed Fréchet derivatives in the physical
radial and ambient spatial variables. The normal extension is evaluated at
the physical sphere of radius `J`. -/
theorem exists_acousticModelGraphRhs_sphereSlow_sub_exterior_annulus_physicalJet_le
    {ι : Type*} {a ε D D₁ J d : ι → ℝ} {aStar : ℝ} {N Λ M : ℕ}
    (P : ∀ u, InwardPacketData N Λ aStar (J u) (D u) (d u))
    (hN : 0 < N) (hΛ : 4 ≤ Λ) (c : ℕ → ℝ) (ℓ : ℝ)
    (p : ∀ u k, InitialProfile (a u) (incidentLabels hN hΛ) ((P u).envelope k))
    (S : ∀ u, ℕ → InwardSequenceStage (a u) (fun _ : Unit ↦ (P u).count))
    (ha : ∀ u, 0 ≤ a u) (hε : ∀ u, 0 < ε u) (hε₁ : ∀ u, ε u ≤ 1)
    (hD : ∀ u, D u = ε u ^ (-(1 / 256 : ℝ)))
    (hD₁ : ∀ u, 1 ≤ D₁ u) (hscale : ∀ u, D₁ u ≤ ε u ^ (-(1 / 128 : ℝ)))
    (hJ : ∀ u, 12 * D u ≤ J u)
    (hS : ∀ u k, (tsupport ((P u).envelope k)).Nonempty)
    (hbound : ∀ n q b s : ℕ, ∃ B ≥ (0 : ℝ),
      (∀ r ≤ M, ∀ u k j, j ≤ r + 2 → ∀ l ≤ n, ∀ w ≤ q, ∀ z : profileDomain (a u),
        profileSlowWeight (tsupport ((P u).envelope k)) b s z *
          ((S u r).fast () k j).jetSeminorm l w z ≤ B * D₁ u ^ (8 * j)) ∧
      (∀ r ≤ M, ∀ u j, j ≤ r → ∀ l (w : List (Fin 3 × Fin 3)), l + w.length ≤ n →
        ∀ t ≥ a u, ∀ y : UnitSphere,
          |scaledSphereWord (J u) w (fun x ↦ iteratedDerivWithin l
            (fun s ↦ ((S u r).slow () j).value (s, x)) (Ici (a u)) t) y| ≤
            B * D₁ u ^ (8 * j + 2) / (1 + t / D₁ u ^ 2) ^ b))
    (hist : ∀ u, History (fun _ : Unit ↦ P u) (fun _ ↦ D₁ u) hN hΛ
      (fun _ ↦ p u) c ℓ M (S u))
    (hfirst : ∀ u r, r ≤ M → SolvesInwardSphericalHeat (J u)
      (inwardStepHeatSource (P u) (incidentLabels hN hΛ) c ℓ 2
        ((S u r).fast ()) ((S u r).slow ())) ((S u r).slow () 0))
    (n : ℕ) (q : ℝ) :
    ∃ C ≥ (0 : ℝ), ∀ u r, r ≤ M → ∀ k (κ : Ici (a u)) (y : UnitSphere),
      3 * D u ≤ dist (J u • (y : Space)) (J u • ((P u).centers k : Space)) →
      dist (J u • (y : Space)) (J u • ((P u).centers k : Space)) ≤ 4 * D u →
      ∀ (K L δ : ℝ), (κ : ℝ) / K < 1 / 4 →
      ∀ (Ω : Plane) (Gb : ℝ → ℝ) (t : ℝ),
        ‖iteratedFDerivWithin ℝ n (fun z : ℝ × Space ↦
          let x := sphereNormalize ((J u)⁻¹ • z.2)
          acousticModelGraphRhs (J u) L δ
            (inwardPhysicalTaperedGraph K (ε u) Ω Gb ((S u r).sphereSlow (P u) r (ε u))) t z.1 x -
          exteriorSlowModelRhs (P u) (S u r) c ℓ r (ε u) K L δ Gb z.1 x)
          (Ici (a u) ×ˢ univ) (κ, J u • (y : Space))‖ ≤ C * ε u ^ (q + 2) := by
  classical
  choose C hC hc using fun m : ℕ ↦ exists_acousticModelGraphRhs_sphereSlow_sub_exterior_annulus_mixedJet_le
    P hN hΛ c ℓ p S ha hε hε₁ hD hD₁ hscale hJ hS hbound hist hfirst m n q
  obtain ⟨A, hA, hnorm⟩ := slowNormal_add_jet_bound n
  let C₀ := ∑ m ∈ Finset.range (n + 1), C m
  have hC₀ : 0 ≤ C₀ := Finset.sum_nonneg fun m _ ↦ hC m
  refine ⟨A * C₀, mul_nonneg hA hC₀, ?_⟩
  intro u r hr k κ y hlo hhi K L δ hcut Ω Gb t
  let F := (S u r).fast ()
  let H := (S u r).slow ()
  let Hc := fun j ↦ Complex.ofRealCLM ∘ (H j).value
  let lab := incidentLabels hN hΛ
  let f (j : ℕ) (z : ℝ × Space) :=
    inwardStepHeatSource (P u) lab c ℓ (j + 2) F H z.1 z.2 -
      (inwardSlowHeatSource (a u) c ℓ Hc (j + 2) z.1 z.2).re
  let Df (s : ℝ) (x : UnitSphere) :=
    acousticModelGraphRhs (J u) L δ
      (inwardPhysicalTaperedGraph K (ε u) Ω Gb ((S u r).sphereSlow (P u) r (ε u))) t s x -
    exteriorSlowModelRhs (P u) (S u r) c ℓ r (ε u) K L δ Gb s x
  let G (z : ℝ × Space) := (-2 * inwardRadialCutoff (z.1 / K)) *
    ∑ j ∈ Finset.range (r + 1), ε u ^ (j + 2) * f j z
  have hH (j : ℕ) : ContDiffOn ℝ ∞ (Hc j) (Ici (a u) ×ˢ univ) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn (H j).smooth
  have hf (j : ℕ) : ContDiffOn ℝ ∞ (f j) (Ici (a u) ×ˢ univ) := by
    apply ContDiffOn.sub
    · exact Complex.reCLM.contDiff.comp_contDiffOn
        (contDiffOn_inwardPacketHeatSourceAmbient lab.P lab.d Λ c ℓ Hc hH F (P u).centers
          (P u).taper_pos (P u).taper_lt (P u).chart_pos (P u).chart_lt (P u).chart_inside (j + 2))
    · exact Complex.reCLM.contDiff.comp_contDiffOn (contDiffOn_inwardSlowHeatSource c ℓ hH (j + 2))
  have hG : ContDiffOn ℝ ∞ G (Ici (a u) ×ˢ univ) :=
    (contDiffOn_const.mul (contDiff_inwardRadialCutoff.comp (contDiff_fst.div_const K)).contDiffOn).mul
      (ContDiffOn.sum fun j _ ↦ contDiffOn_const.mul (hf j))
  have hDf (s : ℝ) (hs : a u ≤ s) (z : UnitSphere) : G (s, z) = Df s z :=
    ((hist u).acousticModelGraphRhs_sphereSlow_sub_exterior_eq_heat_defect (P u) hr
      (hfirst u r hr) (ε u) K L δ Ω Gb t ⟨s, hs⟩ z).symm
  have he := hnorm (P u).radius_ge_one hG hDf κ.property y
    (mul_nonneg hC₀ (Real.rpow_nonneg (hε u).le _)) (fun l w hl ↦
      (hc l u r hr k κ y hlo hhi w (by omega) K L δ hcut Ω Gb t).trans
        (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun l _ ↦ hC l)
          (Finset.mem_range_succ_iff.mpr (by omega))) (Real.rpow_nonneg (hε u).le _)))
    n le_rfl
  have hJ₀ := zero_lt_one.trans_le (P u).radius_ge_one
  let z : ℝ × Space := (κ, J u • (y : Space))
  let slab : Set (ℝ × Space) := Ici (a u) ×ˢ univ
  have hz : z ∈ slab := ⟨κ.property, mem_univ _⟩
  have hscale : (J u)⁻¹ • z.2 = (y : Space) := by
    change (J u)⁻¹ • (J u • (y : Space)) = _
    rw [smul_smul, inv_mul_cancel₀ hJ₀.ne', one_smul]
  have hn : ‖(J u)⁻¹ • z.2‖ = 1 := by rw [hscale, mem_sphere_zero_iff_norm.mp y.property]
  have hlin : Continuous (fun p : ℝ × Space ↦ (J u)⁻¹ • p.2) :=
    (continuous_const (y := (J u)⁻¹)).smul continuous_snd
  have hclose : ∀ᶠ p in 𝓝[slab] z, 3 / 4 < ‖(J u)⁻¹ • p.2‖ :=
    nhdsWithin_le_nhds (hlin.norm.continuousAt.eventually (Ioi_mem_nhds (by
      change 3 / 4 < ‖(J u)⁻¹ • z.2‖
      rw [hn]
      norm_num)))
  have hloc : (fun p : ℝ × Space ↦ Df p.1 (sphereNormalize ((J u)⁻¹ • p.2)))
      =ᶠ[𝓝[slab] z] slowNormal (J u) Df := by
    filter_upwards [hclose] with p hp
    exact (slowNormal_eq hp.le).symm
  change ‖iteratedFDerivWithin ℝ n (fun p : ℝ × Space ↦
    Df p.1 (sphereNormalize ((J u)⁻¹ • p.2))) slab z‖ ≤ _
  rw [hloc.iteratedFDerivWithin_eq (hloc.eq_of_nhdsWithin hz) n]
  exact he.trans_eq (mul_assoc _ _ _).symm

end InwardSequenceStage

/-- The normalized slow Laplacian on the constant quadratic graph differs
from the radius-one first heat trace by the heat-trace scale in each
scaled rotation word. The estimate uses the slow coefficient budgets at
orders zero and one in the radial variable. -/
theorem exists_slow_laplacian_quadratic_height_sub_first_trace_word_le
    {ι : Type*} {a J ε : ι → ℝ} (r n : ℕ) (c₀ : ℝ)
    (hε : ∀ i, 0 < ε i) (hε₁ : ∀ i, ε i ≤ 1)
    (h₁ : ∀ i, a i ≤ 1) (hB : ∀ i, a i ≤ 1 + ε i ^ 2 * c₀)
    (H : ι → ℕ → ℝ × Space → ℝ)
    (hH : ∀ i j, ContDiffOn ℝ ∞ (H i j) (Ici (a i) ×ˢ univ))
    (hb : ∃ B ≥ (0 : ℝ), ∀ i j, j ≤ r → ∀ l (w : List (Fin 3 × Fin 3)),
      l + w.length ≤ n + 3 → ∀ t ≥ a i, ∀ y : UnitSphere,
        |inwardSlowMixedJet (a i) (J i) l w (fun s x ↦ H i j (s, x)) t y| ≤
          B * (ε i ^ (-1 / 128 : ℝ)) ^ (8 * j + 2)) :
    ∃ C ≥ (0 : ℝ), ∀ i (w : List (Fin 3 × Fin 3)), w.length ≤ n → ∀ y : UnitSphere,
      let B := 1 + ε i ^ 2 * c₀
      |scaledSphereWord (J i) w (fun x ↦
        ∑ j ∈ Finset.range (r + 1), ε i ^ j * ((J i ^ 2)⁻¹ *
          sphereLaplacian (fun z ↦ H i j (B, z)) x / 2) -
        (J i ^ 2)⁻¹ * sphereLaplacian (fun z ↦ H i 0 (1, z)) x / 2) y| ≤
          C * ε i ^ (1 / 256 : ℝ) := by
  obtain ⟨C, hC, hc⟩ := hb
  let K := (9 / 4 : ℝ) * C
  have hK : 0 ≤ K := mul_nonneg (by norm_num) hC
  refine ⟨K * (|c₀| + ↑(r + 1 : ℕ)), by positivity, ?_⟩
  intro i w hw y B
  let L (j : ℕ) (t : ℝ) (x : UnitSphere) :=
    (J i ^ 2)⁻¹ * sphereLaplacian (fun z ↦ H i j (t, z)) x / 2
  choose F hF hEq using fun j ↦ contDiffOn_half_spherical_laplace (J := J i) (hH i j)
  have hjet (j l : ℕ) (hj : j ≤ r) (hl : l ≤ 1) (t : ℝ) (ht : a i ≤ t) :
      |inwardSlowMixedJet (a i) (J i) l w (L j) t y| ≤
        K * (ε i ^ (-1 / 128 : ℝ)) ^ (8 * j + 2) := by
    refine (abs_iteratedDerivWithin_scaledSphereWord_half_laplacian_le (hH i j) l w ht y
      (fun ij ↦ hc i j hj l (w ++ [ij, ij]) (by simp; omega) t ht y)).trans_eq ?_
    rw [mul_assoc]
  have hfirst :
      |scaledSphereWord (J i) w (L 0 B) y - scaledSphereWord (J i) w (L 0 1) y| ≤
        K * |c₀| * ε i ^ (1 / 256 : ℝ) := by
    let f (t : ℝ) := scaledSphereWord (J i) w (L 0 t) y
    have he : EqOn (fun t ↦ scaledSphereWord (J i) w (fun x ↦ F 0 (t, (x : Space))) y)
        f (Ici (a i)) := fun t ht ↦ congrArg (fun u ↦ scaledSphereWord (J i) w u y)
          (funext fun x ↦ hEq 0 t ht x)
    have hf : ContDiffOn ℝ ∞ f (Ici (a i)) :=
      (contDiffOn_inward_scaledSphereWord (hF 0) w y).congr (fun t ht ↦ (he ht).symm)
    have hh := Convex.norm_image_sub_le_of_norm_derivWithin_le (f := f)
      ((hf.differentiableOn (by simp))) (C := K * (ε i ^ (-1 / 128 : ℝ)) ^ (8 * 0 + 2))
      (fun t ht ↦ by
        simpa only [inwardSlowMixedJet, iteratedDerivWithin_one, Real.norm_eq_abs] using
          (hjet 0 1 (Nat.zero_le _) le_rfl t ht)) (convex_Ici (a i)) (h₁ i) (hB i)
    change ‖f B - f 1‖ ≤ _ at hh
    rw [Real.norm_eq_abs, Real.norm_eq_abs, show B - 1 = ε i ^ 2 * c₀ by dsimp only [B]; ring,
      abs_mul, abs_of_nonneg (sq_nonneg (ε i))] at hh
    refine hh.trans ?_
    calc
      _ = K * |c₀| * ε i ^ (127 / 64 : ℝ) := by
        rw [← Real.rpow_mul_natCast (hε i).le, ← Real.rpow_two,
          show ε i ^ (127 / 64 : ℝ) = ε i ^ (-(1 / 128 : ℝ) * ↑(8 * 0 + 2 : ℕ)) *
            ε i ^ (2 : ℝ) by rw [← Real.rpow_add (hε i)]; norm_num]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge (hε i) (hε₁ i) (by norm_num))
        (mul_nonneg hK (abs_nonneg _))
  have hterm (j : ℕ) (hj : j ∈ Finset.range (r + 1)) (hj₀ : j ≠ 0) :
      |ε i ^ j * scaledSphereWord (J i) w (L j B) y| ≤ K * ε i ^ (1 / 256 : ℝ) := by
    have hh := hjet j 0 (Finset.mem_range_succ_iff.mp hj) (by omega) B (hB i)
    rw [inwardSlowMixedJet, iteratedDerivWithin_zero] at hh
    rw [abs_mul, abs_of_nonneg (pow_nonneg (hε i).le _)]
    refine (mul_le_mul_of_nonneg_left hh (pow_nonneg (hε i).le _)).trans ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul_natCast (hε i).le]
    calc
      _ = K * ε i ^ ((j : ℝ) + (-(1 / 128 : ℝ)) * ↑(8 * j + 2 : ℕ)) := by
        rw [Real.rpow_add (hε i)]
        ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hK
        apply Real.rpow_le_rpow_of_exponent_ge (hε i) (hε₁ i)
        have hj₁ : (1 : ℝ) ≤ j := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hj₀)
        push_cast
        linarith only [hj₁]
  let G (j : ℕ) (z : Space) := ε i ^ j * F j (B, z)
  let G₀ (z : Space) := F 0 (1, z)
  have hslice (j : ℕ) : ContDiff ℝ ∞ (G j) := contDiff_const.mul
    ((hF j).comp_contDiff (contDiff_const.prodMk contDiff_id) (fun _ ↦ ⟨hB i, mem_univ _⟩))
  have hslice₀ : ContDiff ℝ ∞ G₀ :=
    (hF 0).comp_contDiff (contDiff_const.prodMk contDiff_id) (fun _ ↦ ⟨h₁ i, mem_univ _⟩)
  have he : (fun x : UnitSphere ↦ ∑ j ∈ Finset.range (r + 1), ε i ^ j * L j B x - L 0 1 x) =
      fun x : UnitSphere ↦ (∑ j ∈ Finset.range (r + 1), G j x) - G₀ x := by
    funext x
    simp only [G, G₀, hEq _ B (hB i), hEq _ 1 (h₁ i), L]
  change |scaledSphereWord (J i) w (fun x ↦
      ∑ j ∈ Finset.range (r + 1), ε i ^ j * L j B x - L 0 1 x) y| ≤ _
  rw [he, scaledSphereWord_restrict (J i) w ((ContDiff.sum fun j _ ↦ hslice j).sub hslice₀)]
  have hsub : (fun x : Space ↦ (∑ j ∈ Finset.range (r + 1), G j x) - G₀ x) =
      fun x : Space ↦ (∑ j ∈ Finset.range (r + 1), G j x) + (-1 : ℝ) * G₀ x := by
    funext x
    ring
  rw [hsub]
  rw [scaledAngularWord_add_const_mul (J i) (-1) w (ContDiff.sum fun j _ ↦ hslice j) hslice₀,
    scaledAngularWord_finset_sum _ (J i) w (fun j _ ↦ hslice j)]
  have he₁ (j : ℕ) : scaledAngularWord (J i) w (G j) y =
      ε i ^ j * scaledSphereWord (J i) w (L j B) y := by
    rw [← congrFun (scaledSphereWord_restrict (J i) w (hslice j)) y]
    simp only [G, hEq j B (hB i), L, scaledSphereWord_const_mul]
  have he₂ : scaledAngularWord (J i) w G₀ y = scaledSphereWord (J i) w (L 0 1) y := by
    rw [← congrFun (scaledSphereWord_restrict (J i) w hslice₀) y]
    simp only [G₀, hEq 0 1 (h₁ i), L]
  dsimp only
  rw [he₂]
  simp only [he₁]
  let s := Finset.range (r + 1)
  have hmem : 0 ∈ s := Finset.mem_range.mpr (Nat.zero_lt_succ r)
  rw [← Finset.sum_erase_add _ _ hmem, pow_zero, one_mul, add_assoc]
  have he₃ : scaledSphereWord (J i) w (L 0 B) y +
        (-1 : ℝ) * scaledSphereWord (J i) w (L 0 1) y =
      scaledSphereWord (J i) w (L 0 B) y - scaledSphereWord (J i) w (L 0 1) y := by ring
  rw [he₃]
  have hsum : |∑ j ∈ s.erase 0, ε i ^ j * scaledSphereWord (J i) w (L j B) y| ≤
      (r + 1 : ℕ) * (K * ε i ^ (1 / 256 : ℝ)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _ ∈ s.erase 0, K * ε i ^ (1 / 256 : ℝ) :=
        Finset.sum_le_sum fun j hj ↦ hterm j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj)
      _ = ((s.erase 0).card : ℝ) * (K * ε i ^ (1 / 256 : ℝ)) := by
        simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (r + 1 : ℕ) * (K * ε i ^ (1 / 256 : ℝ)) := by
        apply mul_le_mul_of_nonneg_right _ (mul_nonneg hK (Real.rpow_nonneg (hε i).le _))
        exact_mod_cast Finset.card_erase_le.trans_eq (Finset.card_range (n := r + 1))
  exact ((abs_add_le _ _).trans (add_le_add hsum hfirst)).trans_eq (by ring)

private theorem abs_scaled_angular_word_const_le (J b : ℝ)
    (w : List (Fin 3 × Fin 3)) (z : Space) :
    |scaledAngularWord J w (fun _ ↦ b) z| ≤ |b| := by
  cases w with
  | nil => exact le_rfl
  | cons ij w =>
    have hzero (v : List (Fin 3 × Fin 3)) :
        scaledAngularWord J v (fun _ ↦ b) = fun _ ↦ if v.isEmpty then b else 0 := by
      induction v with
      | nil => rfl
      | cons ij v ih =>
        funext x
        simp only [scaledAngularWord, ih, angularDerivative, fderiv_const_apply,
          zero_apply, mul_zero, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    rw [hzero]
    simpa only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, abs_zero] using abs_nonneg b

/-- The radial sign factor at a constant quadratic radius inherits the
smallness of the tapered slow logarithm argument and its first radial jet.
The exact radial reference contributes only the quadratic displacement. -/
theorem abs_scaledSphereWord_radial_derivative_add_one_le
    {a J ε c₀ A : ℝ} {R : ℝ × Space → ℝ} (hR : ContDiffOn ℝ ∞ R (Ici a ×ˢ univ))
    (w : List (Fin 3 × Fin 3)) (y : UnitSphere) :
    let B := 1 + ε ^ 2 * c₀
    let U (z : ℝ × Space) := z.1 * R z - 1
    a ≤ B → 1 / 2 ≤ B → B ≤ 2 →
    |inwardSlowMixedJet a J 0 w (fun t x ↦ U (t, x)) B y| ≤ A →
    |inwardSlowMixedJet a J 1 w (fun t x ↦ U (t, x)) B y| ≤ A →
    |scaledSphereWord J w (fun x ↦ 1 + derivWithin (fun t ↦ R (t, (x : Space))) (Ici a) B) y| ≤
      6 * A + 12 * |c₀| * ε ^ 2 := by
  intro B U hB hB₁ hB₂ hU₀ hU₁
  have hBp : 0 < B := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hB₁
  have hU : ContDiffOn ℝ ∞ U (Ici a ×ˢ univ) :=
    (contDiff_fst.contDiffOn.mul hR).sub contDiffOn_const
  let D (x : Space) := inwardGraphRadial a U (B, x) / 2
  let V (x : Space) := U (B, x)
  have hD : ContDiff ℝ ∞ D :=
    ((contDiffOn_slow_radial hU).comp_contDiff (contDiff_const.prodMk contDiff_id)
      (fun _ ↦ ⟨hB, mem_univ _⟩)).div_const _
  have hV : ContDiff ℝ ∞ V :=
    hU.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun _ ↦ ⟨hB, mem_univ _⟩)
  have hD_eq (x : Space) : D x = derivWithin (fun t ↦ U (t, x)) (Ici a) B := by
    unfold D
    rw [inwardGraphRadial_eq_derivWithin hU hB]
    ring
  have hidentity (x : Space) :
      1 + derivWithin (fun t ↦ R (t, x)) (Ici a) B =
        (1 - (B ^ 2)⁻¹) + B⁻¹ * D x + (-(B ^ 2)⁻¹) * V x := by
    have hRs : ContDiffOn ℝ ∞ (fun t ↦ R (t, x)) (Ici a) :=
      hR.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ ht ↦ ⟨ht, mem_univ _⟩)
    have hrd := ((hRs.differentiableOn (by simp)) B hB).hasDerivWithinAt
    have h := (((hasDerivAt_id' B).hasDerivWithinAt.mul hrd).sub_const 1).derivWithin
      (uniqueDiffOn_Ici a B hB)
    have hh : derivWithin (fun t ↦ U (t, x)) (Ici a) B =
        R (B, x) + B * derivWithin (fun t ↦ R (t, x)) (Ici a) B := by
      simpa only [U, Pi.mul_apply, one_mul] using h
    rw [hD_eq, hh]
    dsimp only [V, U]
    field_simp [hBp.ne']
    ring
  have he : (fun x : UnitSphere ↦
      1 + derivWithin (fun t ↦ R (t, (x : Space))) (Ici a) B) = fun x : UnitSphere ↦
        (1 - (B ^ 2)⁻¹) + B⁻¹ * D x + (-(B ^ 2)⁻¹) * V x :=
    funext fun x ↦ hidentity x
  have hC : ContDiff ℝ ∞ (fun _ : Space ↦ 1 - (B ^ 2)⁻¹) := contDiff_const
  rw [he, scaledSphereWord_restrict J w
      ((hC.add (contDiff_const.mul hD)).add (contDiff_const.mul hV)),
    scaledAngularWord_add_const_mul J _ w (hC.add (contDiff_const.mul hD)) hV,
    scaledAngularWord_add_const_mul J _ w hC hD]
  dsimp only
  have hd : |scaledAngularWord J w D y| ≤ A := by
    rw [← congrFun (scaledSphereWord_restrict J w hD) y]
    unfold inwardSlowMixedJet at hU₁
    rw [← scaledSphereWord_iteratedDerivWithin_comm (J := J) hU
      (fun _ _ _ ↦ rfl) 1 w hB y] at hU₁
    simp_rw [iteratedDerivWithin_one, ← hD_eq] at hU₁
    exact hU₁
  have hv : |scaledAngularWord J w V y| ≤ A := by
    rw [← congrFun (scaledSphereWord_restrict J w hV) y]
    simpa only [inwardSlowMixedJet, iteratedDerivWithin_zero, V] using hU₀
  have hA : 0 ≤ A := (abs_nonneg _).trans hv
  have htwo : B⁻¹ ≤ 2 := by
    simpa only [show (1 / 2 : ℝ)⁻¹ = 2 by norm_num] using
      (inv_le_inv₀ hBp (by norm_num : (0 : ℝ) < 1 / 2)).2 hB₁
  have hfour : (B ^ 2)⁻¹ ≤ 4 := by
    rw [← inv_pow]
    exact (pow_le_pow_left₀ (inv_nonneg.mpr hBp.le) htwo 2).trans_eq (by norm_num)
  have hconst : |1 - (B ^ 2)⁻¹| ≤ 12 * |c₀| * ε ^ 2 := by
    have h : 1 - (B ^ 2)⁻¹ = (B - 1) * (B + 1) * (B ^ 2)⁻¹ := by
      field_simp [hBp.ne']
      ring
    rw [h, abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ B + 1 by positivity),
      abs_of_nonneg (inv_nonneg.mpr (sq_nonneg B)), show B - 1 = ε ^ 2 * c₀ by
        dsimp only [B]; ring, abs_mul, abs_of_nonneg (sq_nonneg _)]
    calc
      _ ≤ ε ^ 2 * |c₀| * 3 * 4 := by
        apply mul_le_mul _ hfour (inv_nonneg.mpr (sq_nonneg _)) (by positivity)
        exact mul_le_mul_of_nonneg_left (by linarith only [hB₂]) (by positivity)
      _ = _ := by ring
  refine (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl) |>.trans ?_
  rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (inv_nonneg.mpr hBp.le),
    abs_of_nonneg (inv_nonneg.mpr (sq_nonneg B))]
  have hb₀ := (abs_scaled_angular_word_const_le J (1 - (B ^ 2)⁻¹) w (y : Space)).trans hconst
  exact (add_le_add (add_le_add hb₀
    (mul_le_mul htwo hd (abs_nonneg _) (by norm_num))) (mul_le_mul hfour hv (abs_nonneg _) (by norm_num))).trans_eq
      (by ring)

end NLW
