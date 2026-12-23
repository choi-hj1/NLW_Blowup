module

public import NLW.Acoustic.OuterSlowSolution
public import NLW.Acoustic.OuterSlowVanish
import NLW.Cauchy.Rotation
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Domains of dependence for the slow leading equation

Lemma 4.7 (Section 4.5). Two solutions of the slow leading equation, possibly obtained on different
disks, with equal data on a closed disk contained in both, agree on the shrinking disks. This is
what makes the solutions of Lemma 4.7 on the separate disks into one function.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

section Local

/-- The rotation derivative is local on the sphere. -/
theorem sphereAngularDerivative_congr_nhds {u v : UnitSphere → ℝ} {y : UnitSphere}
    (h : u =ᶠ[𝓝 y] v) (i j : Fin 3) :
    sphereAngularDerivative i j u =ᶠ[𝓝 y] sphereAngularDerivative i j v := by
  filter_upwards [h.eventually_nhds] with z hz
  by_cases hij : i = j
  · subst j
    simp only [sphereAngularDerivative, ne_eq, not_true_eq_false, dite_false]
  · rw [sphereAngularDerivative, sphereAngularDerivative, dite_eq_left hij, dite_eq_left hij]
    have hc : Continuous fun s : ℝ => sphereMap (rotPlane i j hij s) z :=
      ((continuous_rot_plane i j hij).comp (continuous_id.prodMk continuous_const)).subtype_mk _
    have h₀ : sphereMap (rotPlane i j hij 0) z = z := Subtype.ext (rot_plane_zero_apply i j hij _)
    have hev : ∀ᶠ s in 𝓝 (0 : ℝ), u (sphereMap (rotPlane i j hij s) z) =
        v (sphereMap (rotPlane i j hij s) z) := by
      have := hc.tendsto 0
      rw [h₀] at this
      exact this.eventually hz
    exact Filter.EventuallyEq.deriv_eq hev

/-- The round Laplacian is local on the sphere. -/
theorem sphereLaplacian_congr_nhds {u v : UnitSphere → ℝ} {y : UnitSphere} (h : u =ᶠ[𝓝 y] v) :
    sphereLaplacian u y = sphereLaplacian v y := by
  simp only [sphereLaplacian]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  exact (sphereAngularDerivative_congr_nhds (sphereAngularDerivative_congr_nhds h i j) i j).eq_of_nhds

variable {a b J : ℝ} {F G : ℝ × Space → ℝ}

theorem outerSlowRotate_sub (hab : a < b) (hF : DifferentiableOn ℝ F (outerSlowSlab a b))
    (hG : DifferentiableOn ℝ G (outerSlowSlab a b)) (i : Fin 3) {p : ℝ × Space}
    (hp : p ∈ outerSlowSlab a b) :
    outerSlowRotate a b J i (fun q => F q - G q) p =
      outerSlowRotate a b J i F p - outerSlowRotate a b J i G p := by
  have hd := ((hF p hp).hasFDerivWithinAt.sub (hG p hp).hasFDerivWithinAt).fderivWithin
    ((uniqueDiffOn_outerSlowSlab hab) p hp)
  change J⁻¹ * fderivWithin ℝ (F - G) _ p _ = _
  rw [hd, outerSlowRotate, outerSlowRotate, sub_apply, mul_sub]

theorem outerSlowRotate_congr (h : EqOn F G (outerSlowSlab a b)) (i : Fin 3) {p : ℝ × Space}
    (hp : p ∈ outerSlowSlab a b) : outerSlowRotate a b J i F p = outerSlowRotate a b J i G p := by
  rw [outerSlowRotate, outerSlowRotate, fderivWithin_congr h (h hp)]

/-- The sum of the squares of the rotations of a difference. -/
theorem sum_outerSlowRotate_sub (hab : a < b) (hF : ContDiffOn ℝ 2 F (outerSlowSlab a b))
    (hG : ContDiffOn ℝ 2 G (outerSlowSlab a b)) {p : ℝ × Space} (hp : p ∈ outerSlowSlab a b) :
    ∑ i : Fin 3, outerSlowRotate a b J i (outerSlowRotate a b J i (fun q => F q - G q)) p =
      ∑ i : Fin 3, outerSlowRotate a b J i (outerSlowRotate a b J i F) p -
        ∑ i : Fin 3, outerSlowRotate a b J i (outerSlowRotate a b J i G) p := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hd {H : ℝ × Space → ℝ} (hH : ContDiffOn ℝ 2 H (outerSlowSlab a b)) :
      DifferentiableOn ℝ (outerSlowRotate a b J i H) (outerSlowSlab a b) :=
    (ContDiffOn.outerSlowRotate (n := 1) hab J i (by simpa using hH)).differentiableOn (by simp)
  rw [outerSlowRotate_congr (fun q hq => outerSlowRotate_sub hab
    (hF.differentiableOn (by norm_num)) (hG.differentiableOn (by norm_num)) i hq) i hp,
    outerSlowRotate_sub hab (hd hF) (hd hG) i hp]

/-- A spatial cutoff supported in an open set turns a function which is
regular there into one regular on the whole slab. -/
theorem contDiffOn_outerSlow_cutoff {n : ℕ} {U : Set Space} (hU : IsOpen U) {η : Space → ℝ}
    (hη : ContDiff ℝ ∞ η) (hs : tsupport η ⊆ U) (hF : ContDiffOn ℝ n F (Icc a b ×ˢ U)) :
    ContDiffOn ℝ n (fun p => η p.2 * F p) (outerSlowSlab a b) := by
  intro p hp
  by_cases hx : p.2 ∈ U
  · have hw : ContDiffWithinAt ℝ n F (outerSlowSlab a b) p := by
      refine (hF p ⟨hp.1, hx⟩).mono_of_mem_nhdsWithin ?_
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds ((hU.preimage continuous_snd).mem_nhds hx)] with q hq hqU
      exact ⟨hq.1, hqU⟩
    exact ((hη.of_le (by exact_mod_cast le_top)).comp contDiff_snd).contDiffAt.contDiffWithinAt.mul hw
  · have hz : η =ᶠ[𝓝 p.2] 0 := notMem_tsupport_iff_eventuallyEq.mp fun h => hx (hs h)
    have hz' : (fun q : ℝ × Space => η q.2 * F q) =ᶠ[𝓝[outerSlowSlab a b] p] fun _ => 0 :=
      nhdsWithin_le_nhds ((continuous_snd.tendsto p).eventually hz |>.mono fun q hq => by
        change η q.2 * F q = 0
        rw [hq, Pi.zero_apply, zero_mul])
    exact contDiffWithinAt_const.congr_of_eventuallyEq hz' (by
      rw [hz.eq_of_nhds, Pi.zero_apply, zero_mul])

/-- A cutoff equal to one on a closed set and supported in an open neighborhood. -/
theorem exists_outerSlow_cutoff {K U : Set Space} (hK : IsClosed K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ η : Space → ℝ, ContDiff ℝ ∞ η ∧ tsupport η ⊆ U ∧ ∀ x ∈ K, η x = 1 := by
  obtain ⟨V, hV, hKV, hVU⟩ := normal_exists_closure_subset hK hU hKU
  obtain ⟨η, hη, _, hs, h₁⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤) hV hK hKV
  refine ⟨η, hη, ?_, fun x hx => (h₁ x).mp hx⟩
  rw [tsupport, hs]
  exact hVU

end Local

section Unique

variable {ε c₀ ℓ J a b ρ : ℝ} {k₁ k₂ : ℕ} {D₁ D₂ : Set UnitSphere} {R₁ G₁ R₂ G₂ : Space → ℝ}
  {V₁ P₁ V₂ P₂ : ℝ × Space → ℝ}

/-- The Laplacian of the potential is computed from any slab function equal
to it near the point. -/
private theorem OuterSlowSolution.laplacian_eq {k : ℕ} {D : Set UnitSphere} {Ri Gi : Space → ℝ}
    {V P Q : ℝ × Space → ℝ} (_h : OuterSlowSolution ε c₀ ℓ J a b k D Ri Gi V P) (hab : a < b)
    (hJ : 0 < J) (hQ : ContDiffOn ℝ 2 Q (outerSlowSlab a b)) {t : ℝ} (ht : t ∈ Icc a b)
    {O : Set UnitSphere} (hO : IsOpen O) (hE : ∀ y ∈ O, Q (t, (y : Space)) = P (t, (y : Space)))
    {y : UnitSphere} (hy : y ∈ O) :
    ∑ i : Fin 3, outerSlowRotate a b J i (outerSlowRotate a b J i Q) (t, (y : Space)) =
      (J ^ 2)⁻¹ * sphereLaplacian (fun z => P (t, (z : Space))) y := by
  rw [← sphereLaplacian_outerSlow hab hJ.ne' hQ ht y]
  congr 1
  exact sphereLaplacian_congr_nhds (Filter.eventually_of_mem (hO.mem_nhds hy) hE)

/-- Lemma 4.7, uniqueness. Two solutions of the slow leading equation on sets containing the closed
disk of radius `ρ` about `p`, with equal data there, agree at the time `t` on the disk of radius `ρ
- outerSlowReach a t`. -/
theorem OuterSlowSolution.eq_on_shrunk (h₁ : OuterSlowSolution ε c₀ ℓ J a b k₁ D₁ R₁ G₁ V₁ P₁)
    (h₂ : OuterSlowSolution ε c₀ ℓ J a b k₂ D₂ R₂ G₂ V₂ P₂) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    (hD₁ : IsOpen D₁) (hD₂ : IsOpen D₂) (ha : 0 < a) (hab : a < b) (hJ : 0 < J)
    (hρ : outerSlowReach a b < ρ) (p : UnitSphere)
    (hball : ∀ y : UnitSphere, J * ‖(y : Space) - p‖ ≤ ρ → y ∈ D₁ ∧ y ∈ D₂)
    (hR : ∀ y : UnitSphere, J * ‖(y : Space) - p‖ ≤ ρ → R₁ y = R₂ y)
    (hG : ∀ y : UnitSphere, J * ‖(y : Space) - p‖ ≤ ρ → G₁ y = G₂ y) :
    ∀ t ∈ Icc a b, ∀ y ∈ outerSlowShrunk J a ρ p t,
      V₁ (t, (y : Space)) = V₂ (t, (y : Space)) ∧ P₁ (t, (y : Space)) = P₂ (t, (y : Space)) := by
  let Z : Set Space := {x | ‖x‖ = 1 ∧ J * ‖x - p‖ ≤ ρ}
  have hZc : IsClosed Z := (isClosed_eq continuous_norm continuous_const).inter
    (isClosed_le (continuous_const.mul (continuous_id.sub continuous_const).norm) continuous_const)
  have hZb : Z ⊆ Metric.closedBall 0 1 := fun x hx => by
    rw [mem_closedBall_zero_iff, hx.1]
  have hZ : IsCompact Z := (isCompact_closedBall (0 : Space) 1).of_isClosed_subset hZc hZb
  let U := outerSlowCone D₁ ∩ outerSlowCone D₂
  have hU : IsOpen U := (isOpen_outerSlowCone hD₁).inter (isOpen_outerSlowCone hD₂)
  have hZU : Z ⊆ U := fun x hx => by
    have h := hball ⟨x, mem_sphere_zero_iff_norm.mpr hx.1⟩ hx.2
    exact ⟨coe_mem_outerSlowCone h.1, coe_mem_outerSlowCone h.2⟩
  obtain ⟨η, hη, hηU, hη₁⟩ := exists_outerSlow_cutoff hZc hU hZU
  have hU₁ : Icc a b ×ˢ U ⊆ Icc a b ×ˢ outerSlowCone D₁ := prod_mono le_rfl inter_subset_left
  have hU₂ : Icc a b ×ˢ U ⊆ Icc a b ×ˢ outerSlowCone D₂ := prod_mono le_rfl inter_subset_right
  have hV₁ : ContDiffOn ℝ (1 : ℕ) V₁ (Icc a b ×ˢ U) :=
    (h₁.velocity_smooth.of_le (by exact_mod_cast hk₁)).mono hU₁
  have hV₂ : ContDiffOn ℝ (1 : ℕ) V₂ (Icc a b ×ˢ U) :=
    (h₂.velocity_smooth.of_le (by exact_mod_cast hk₂)).mono hU₂
  have hP₁ : ContDiffOn ℝ (2 : ℕ) P₁ (Icc a b ×ˢ U) :=
    (h₁.potential_smooth.of_le (by exact_mod_cast Nat.succ_le_succ hk₁)).mono hU₁
  have hP₂ : ContDiffOn ℝ (2 : ℕ) P₂ (Icc a b ×ˢ U) :=
    (h₂.potential_smooth.of_le (by exact_mod_cast Nat.succ_le_succ hk₂)).mono hU₂
  have hA₁ : ContDiffOn ℝ (1 : ℕ) (fun q => outgoingSlowA ε c₀ q.1 (V₁ q)) (Icc a b ×ˢ U) := by
    refine (((contDiffOn_const.div hV₁ fun q hq => ?_).sub contDiffOn_const).add
      contDiff_fst.contDiffOn).sub contDiffOn_const
    have h := h₁.velocity_lower q.1 hq.1 _ hq.2.1.2
    rw [h₁.velocity_radial] at h
    exact ((by norm_num : (0 : ℝ) < 1 / 2).trans_le h).ne'
  have sv₁ := contDiffOn_outerSlow_cutoff hU hη hηU hV₁
  have sv₂ := contDiffOn_outerSlow_cutoff hU hη hηU hV₂
  have sp₁ := contDiffOn_outerSlow_cutoff hU hη hηU hP₁
  have sp₂ := contDiffOn_outerSlow_cutoff hU hη hηU hP₂
  have sα := contDiffOn_outerSlow_cutoff hU hη hηU hA₁
  set v₁ : ℝ × Space → ℝ := fun q => η q.2 * V₁ q
  set v₂ : ℝ × Space → ℝ := fun q => η q.2 * V₂ q
  set p₁ : ℝ × Space → ℝ := fun q => η q.2 * P₁ q
  set p₂ : ℝ × Space → ℝ := fun q => η q.2 * P₂ q
  set α : ℝ × Space → ℝ := fun q => η q.2 * outgoingSlowA ε c₀ q.1 (V₁ q)
  have hZmem (t : ℝ) (ht : t ∈ Icc a b) (y : UnitSphere) (hy : y ∈ outerSlowShrunk J a ρ p t) :
      J * ‖(y : Space) - p‖ ≤ ρ ∧ η y = 1 := by
    have h₀ := outerSlowReach_mono a ht.1
    rw [outerSlowReach_self] at h₀
    have h : J * ‖(y : Space) - p‖ ≤ ρ := (le_of_lt hy).trans (sub_le_self _ h₀)
    exact ⟨h, hη₁ _ ⟨mem_sphere_zero_iff_norm.mp y.property, h⟩⟩
  have hT {F Q : ℝ × Space → ℝ} (hF : DifferentiableOn ℝ F (outerSlowSlab a b)) {t : ℝ}
      (ht : t ∈ Ioo a b) {x : Space} (he : ∀ s, F (s, x) = Q (s, x)) {d : ℝ}
      (hd : HasDerivWithinAt (fun s => Q (s, x)) d (Icc a b) t) : outerSlowTime a b F (t, x) = d := by
    have h := hasDerivAt_outerSlowTime hF ht x
    simp only [he] at h
    exact h.unique (hd.hasDerivAt (Icc_mem_nhds ht.1 ht.2))
  have hcont : ContinuousOn (fun q => |outerSlowTime a b α q| + 8 * |outerSlowTime a b v₂ q|)
      (Icc a b ×ˢ Z) :=
    ((ContDiffOn.outerSlowTime (n := 0) hab sα).continuousOn.abs.add (continuousOn_const.mul
      (ContDiffOn.outerSlowTime (n := 0) hab sv₂).continuousOn.abs)).mono
        (prod_mono le_rfl (subset_univ _))
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod hZ).exists_bound_of_continuousOn hcont
  have hM₀ : 0 ≤ |M| := abs_nonneg M
  have hdiff {F : ℝ × Space → ℝ} (hF : ContDiffOn ℝ (1 : ℕ) F (outerSlowSlab a b)) :
      DifferentiableOn ℝ F (outerSlowSlab a b) := hF.differentiableOn (by simp)
  have hdiff₂ {F : ℝ × Space → ℝ} (hF : ContDiffOn ℝ (2 : ℕ) F (outerSlowSlab a b)) :
      DifferentiableOn ℝ F (outerSlowSlab a b) := hF.differentiableOn (by simp)
  have hmain := outerSlow_eq_zero (K := 2 * |M| / a) ha hab hJ (by positivity) hρ p
    (A := α) (w := fun q => v₁ q - v₂ q) (g := fun q => p₁ q - p₂ q)
    (c := fun q => outerSlowTime a b v₂ q / (V₁ q * V₂ q))
    (by simpa using sα) (by simpa using sv₁.sub sv₂) (by simpa using sp₁.sub sp₂)
    (fun t ht y hy => ?_) (fun t ht y hy => ?_) (fun t ht y hy => ?_) (fun t ht y hy => ?_)
    (fun y hy => ?_) (fun y hy => ?_)
  · intro t ht y hy
    have h := hmain t ht y hy
    simp only [v₁, v₂, p₁, p₂, (hZmem t ht y hy).2, one_mul] at h
    exact ⟨sub_eq_zero.mp h.1, sub_eq_zero.mp h.2⟩
  · obtain ⟨hyρ, he⟩ := hZmem t ht y hy
    simp only [α, he, one_mul]
    exact h₁.mass_lower t ht y (hball y hyρ).1
  · have ht' := Ioo_subset_Icc_self ht
    obtain ⟨hyρ, he⟩ := hZmem t ht' y hy
    have hb := hM (t, (y : Space)) ⟨ht', mem_sphere_zero_iff_norm.mp y.property, hyρ⟩
    have hl₁ := h₁.velocity_lower t ht' y (hball y hyρ).1
    have hl₂ := h₂.velocity_lower t ht' y (hball y hyρ).2
    have hc : 2 * (outerSlowTime a b v₂ (t, (y : Space)) /
        (V₁ (t, (y : Space)) * V₂ (t, (y : Space)))) ≤ 8 * |outerSlowTime a b v₂ (t, (y : Space))| := by
      have hprod : 1 / 4 ≤ V₁ (t, (y : Space)) * V₂ (t, (y : Space)) := by
        calc
          (1 / 4 : ℝ) = 1 / 2 * (1 / 2) := by norm_num
          _ ≤ _ := mul_le_mul hl₁ hl₂ (by norm_num) (by linarith only [hl₁])
      have hq := div_le_div_of_nonneg_left (abs_nonneg (outerSlowTime a b v₂ (t, (y : Space))))
        (by norm_num : (0 : ℝ) < 1 / 4) hprod
      have hq' := div_le_div_of_nonneg_right (le_abs_self (outerSlowTime a b v₂ (t, (y : Space))))
        ((by norm_num : (0 : ℝ) ≤ 1 / 4).trans hprod)
      linarith only [hq, hq']
    have hα : a / 2 ≤ α (t, (y : Space)) := by
      simp only [α, he, one_mul]
      linarith only [h₁.mass_lower t ht' y (hball y hyρ).1, ht.1]
    have hK : |M| ≤ 2 * |M| / a * α (t, (y : Space)) := by
      calc
        |M| = 2 * |M| / a * (a / 2) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hα (by positivity)
    have hb' := (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans hb)
    linarith only [hc, hK, hb', le_abs_self M, le_abs_self (outerSlowTime a b α (t, (y : Space)))]
  · have ht' := Ioo_subset_Icc_self ht
    obtain ⟨hyρ, he⟩ := hZmem t ht' y hy
    obtain ⟨d₁, hd₁, e₁⟩ := h₁.equation t ht' y (hball y hyρ).1
    obtain ⟨d₂, hd₂, e₂⟩ := h₂.equation t ht' y (hball y hyρ).2
    have hl₁ : V₁ (t, (y : Space)) ≠ 0 :=
      ((by norm_num : (0 : ℝ) < 1 / 2).trans_le (h₁.velocity_lower t ht' y (hball y hyρ).1)).ne'
    have hl₂ : V₂ (t, (y : Space)) ≠ 0 :=
      ((by norm_num : (0 : ℝ) < 1 / 2).trans_le (h₂.velocity_lower t ht' y (hball y hyρ).2)).ne'
    have hO := isOpen_outerSlowShrunk J a ρ p t
    rw [sum_outerSlowRotate_sub hab (by simpa using sp₁) (by simpa using sp₂) ⟨ht', mem_univ _⟩,
      h₁.laplacian_eq hab hJ (by simpa using sp₁) ht' hO (fun z hz => by
        simp only [p₁, (hZmem t ht' z hz).2, one_mul]) hy,
      h₂.laplacian_eq hab hJ (by simpa using sp₂) ht' hO (fun z hz => by
        simp only [p₂, (hZmem t ht' z hz).2, one_mul]) hy,
      hT (F := fun q => v₁ q - v₂ q) ((hdiff sv₁).sub (hdiff sv₂)) ht (Q := fun q => V₁ q - V₂ q)
        (fun s => by simp only [v₁, v₂, he, one_mul]) (hd₁.sub hd₂),
      hT (hdiff sv₂) ht (Q := V₂) (fun s => by simp only [v₂, he, one_mul]) hd₂]
    simp only [α, v₁, v₂, he, one_mul]
    have hsub : outgoingSlowA ε c₀ t (V₂ (t, (y : Space))) - outgoingSlowA ε c₀ t (V₁ (t, (y : Space))) =
        (V₁ (t, (y : Space)) - V₂ (t, (y : Space))) / (V₁ (t, (y : Space)) * V₂ (t, (y : Space))) := by
      unfold outgoingSlowA
      field_simp
      ring
    rw [show d₂ / (V₁ (t, (y : Space)) * V₂ (t, (y : Space))) *
      (V₁ (t, (y : Space)) - V₂ (t, (y : Space))) = d₂ * ((V₁ (t, (y : Space)) - V₂ (t, (y : Space))) /
        (V₁ (t, (y : Space)) * V₂ (t, (y : Space)))) by ring, ← hsub]
    linear_combination e₁ - e₂
  · have ht' := Ioo_subset_Icc_self ht
    obtain ⟨hyρ, he⟩ := hZmem t ht' y hy
    rw [hT (F := fun q => p₁ q - p₂ q) ((hdiff₂ sp₁).sub (hdiff₂ sp₂)) ht (Q := fun q => P₁ q - P₂ q)
        (fun s => by simp only [p₁, p₂, he, one_mul])
      ((h₁.potential_rate t ht' y (hball y hyρ).1).sub (h₂.potential_rate t ht' y (hball y hyρ).2))]
    simp only [v₁, v₂, he, one_mul]
    ring
  · obtain ⟨hyρ, he⟩ := hZmem a ⟨le_rfl, hab.le⟩ y hy
    simp only [v₁, v₂, he, one_mul]
    rw [h₁.velocity_initial y (hball y hyρ).1, h₂.velocity_initial y (hball y hyρ).2, hR y hyρ,
      sub_self]
  · obtain ⟨hyρ, he⟩ := hZmem a ⟨le_rfl, hab.le⟩ y hy
    simp only [p₁, p₂, he, one_mul]
    rw [h₁.potential_initial y (hball y hyρ).1, h₂.potential_initial y (hball y hyρ).2, hG y hyρ,
      sub_self]

end Unique

end NLW
