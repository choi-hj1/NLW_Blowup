module

public import NLW.Acoustic.OuterSlowUnique
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # One slow solution between the packets

Lemma 4.7 (Section 4.5). The solutions on the disks about the points of a set `O` agree where the
disks of radius `r` overlap, by the domain of dependence. They define one solution, with the same
estimates, on the `r`-neighborhood of `O`. No comparison between different disks is assumed.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Word" => List (Fin 3 × Fin 3)

/-- Rotation words are local on the sphere. -/
theorem scaledSphereWord_congr_nhds {u v : UnitSphere → ℝ} {y : UnitSphere} (h : u =ᶠ[𝓝 y] v)
    (J : ℝ) (w : Word) : scaledSphereWord J w u =ᶠ[𝓝 y] scaledSphereWord J w v := by
  induction w with
  | nil => exact h
  | cons ij w ih =>
    exact (sphereAngularDerivative_congr_nhds ih ij.1 ij.2).mono fun z hz =>
      congrArg (J⁻¹ * ·) hz

/-- The `r`-neighborhood of a set in the chord distance of the sphere of radius `J`. -/
@[expose] def outerSlowNear (J r : ℝ) (O : Set UnitSphere) : Set UnitSphere :=
  {y | ∃ p ∈ O, J * ‖(y : Space) - p‖ < r}

theorem isOpen_outerSlowNear (J r : ℝ) (O : Set UnitSphere) : IsOpen (outerSlowNear J r O) := by
  have h : outerSlowNear J r O = ⋃ p ∈ O, {y : UnitSphere | J * ‖(y : Space) - p‖ < r} := by
    ext y
    simp only [outerSlowNear, mem_ofPred_eq, mem_iUnion, exists_prop]
  rw [h]
  exact isOpen_biUnion fun p _ => isOpen_lt
    (continuous_const.mul (continuous_subtypeVal.sub continuous_const).norm) continuous_const

variable {ε c₀ ℓ Γ C R₀ J a b : ℝ} {k n : ℕ} {D D' : Set UnitSphere} {Ri Gi : Space → ℝ}
  {V P V' P' : ℝ × Space → ℝ}

/-- Restriction of a solution to a smaller part of the sphere. -/
theorem OuterSlowSolution.mono (h : OuterSlowSolution ε c₀ ℓ J a b k D Ri Gi V P) (hD : D' ⊆ D) :
    OuterSlowSolution ε c₀ ℓ J a b k D' Ri Gi V P := by
  have hc : Icc a b ×ˢ outerSlowCone D' ⊆ Icc a b ×ˢ outerSlowCone D :=
    prod_mono le_rfl fun x hx => ⟨hx.1, hD hx.2⟩
  exact ⟨h.velocity_radial, h.potential_radial, h.velocity_smooth.mono hc,
    h.potential_smooth.mono hc, fun y hy => h.velocity_initial y (hD hy),
    fun y hy => h.potential_initial y (hD hy), fun t ht y hy => h.velocity_lower t ht y (hD hy),
    fun t ht y hy => h.mass_lower t ht y (hD hy), fun t ht y hy => h.mass_upper t ht y (hD hy),
    fun t ht y hy => h.potential_rate t ht y (hD hy), fun t ht y hy => h.equation t ht y (hD hy)⟩

/-- Restriction of the estimates to a smaller part of the sphere. -/
theorem OuterSlowBounds.mono (h : OuterSlowBounds ε Γ c₀ C R₀ J a b n D V P) (hD : D' ⊆ D) :
    OuterSlowBounds ε Γ c₀ C R₀ J a b n D' V P :=
  ⟨fun t ht y hy => h.velocity_sub_one_le t ht y (hD hy), fun t ht y hy => h.rate t ht y (hD hy),
    fun w hw hwn t ht y hy => h.velocity_word_le w hw hwn t ht y (hD hy),
    fun w hw hwn t ht y hy => h.potential_word_le w hw hwn t ht y (hD hy),
    fun j w hj hw t ht y hy => h.mixed_le j w hj hw t ht y (hD hy),
    fun j w hj hw t ht y hy => h.mass_mixed_le j w hj hw t ht y (hD hy)⟩

/-- A solution which agrees near a point with solutions on other sets is a
solution there. -/
theorem OuterSlowSolution.of_local
    (hVr : ∀ t x, V (t, (sphereNormalize x : Space)) = V (t, x))
    (hPr : ∀ t x, P (t, (sphereNormalize x : Space)) = P (t, x)) (ha : a ∈ Icc a b)
    (hloc : ∀ y ∈ D, ∃ (E : Set UnitSphere) (V' P' : ℝ × Space → ℝ), IsOpen E ∧ y ∈ E ∧
      OuterSlowSolution ε c₀ ℓ J a b k E Ri Gi V' P' ∧
      ∀ t ∈ Icc a b, ∀ z ∈ E, V (t, (z : Space)) = V' (t, (z : Space)) ∧
        P (t, (z : Space)) = P' (t, (z : Space))) :
    OuterSlowSolution ε c₀ ℓ J a b k D Ri Gi V P := by
  have hsm {m : ℕ} {F : ℝ × Space → ℝ} (hF : ∀ t x, F (t, (sphereNormalize x : Space)) = F (t, x))
      (h : ∀ y ∈ D, ∃ (E : Set UnitSphere) (F' : ℝ × Space → ℝ), IsOpen E ∧ y ∈ E ∧
        ContDiffOn ℝ m F' (Icc a b ×ˢ outerSlowCone E) ∧
        (∀ t x, F' (t, (sphereNormalize x : Space)) = F' (t, x)) ∧
        ∀ t ∈ Icc a b, ∀ z ∈ E, F (t, (z : Space)) = F' (t, (z : Space))) :
      ContDiffOn ℝ m F (Icc a b ×ˢ outerSlowCone D) := by
    intro q hq
    obtain ⟨E, F', hE, hy, hF', hr', he⟩ := h _ hq.2.2
    have hset : Icc a b ×ˢ outerSlowCone E ∈ 𝓝[Icc a b ×ˢ outerSlowCone D] q := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
        (((isOpen_outerSlowCone hE).preimage continuous_snd).mem_nhds
          (show q.2 ∈ outerSlowCone E from ⟨hq.2.1, hy⟩))] with z hz hzE
      exact ⟨hz.1, hzE⟩
    have hq' : q ∈ Icc a b ×ˢ outerSlowCone E := ⟨hq.1, hq.2.1, hy⟩
    refine ((hF' q hq').congr (fun z hz => ?_) ?_).mono_of_mem_nhdsWithin hset
    · rw [← hF z.1 z.2, ← hr' z.1 z.2]
      exact he z.1 hz.1 _ hz.2.2
    · rw [← hF q.1 q.2, ← hr' q.1 q.2]
      exact he q.1 hq.1 _ hy
  refine ⟨hVr, hPr, hsm hVr fun y hy => ?_, hsm hPr fun y hy => ?_, fun y hy => ?_, fun y hy => ?_,
    fun t ht y hy => ?_, fun t ht y hy => ?_, fun t ht y hy => ?_, fun t ht y hy => ?_,
    fun t ht y hy => ?_⟩ <;> obtain ⟨E, V', P', hE, hyE, h, he⟩ := hloc y hy
  · exact ⟨E, V', hE, hyE, h.velocity_smooth, h.velocity_radial, fun t ht z hz => (he t ht z hz).1⟩
  · exact ⟨E, P', hE, hyE, h.potential_smooth, h.potential_radial, fun t ht z hz => (he t ht z hz).2⟩
  · rw [(he a ha y hyE).1, h.velocity_initial y hyE]
  · rw [(he a ha y hyE).2, h.potential_initial y hyE]
  · rw [(he t ht y hyE).1]
    exact h.velocity_lower t ht y hyE
  · rw [(he t ht y hyE).1]
    exact h.mass_lower t ht y hyE
  · rw [(he t ht y hyE).1]
    exact h.mass_upper t ht y hyE
  · rw [(he t ht y hyE).1]
    exact (h.potential_rate t ht y hyE).congr_of_mem (fun s hs => (he s hs y hyE).2) ht
  · obtain ⟨q, hq, heq⟩ := h.equation t ht y hyE
    refine ⟨q, hq.congr_of_mem (fun s hs => (he s hs y hyE).1) ht, ?_⟩
    rw [(he t ht y hyE).1, sphereLaplacian_congr_nhds
      (Filter.eventually_of_mem (hE.mem_nhds hyE) fun z hz => (he t ht z hz).2)]
    exact heq

/-- The estimates are local. -/
theorem OuterSlowBounds.of_local
    (hloc : ∀ y ∈ D, ∃ (E : Set UnitSphere) (V' P' : ℝ × Space → ℝ), IsOpen E ∧ y ∈ E ∧
      OuterSlowBounds ε Γ c₀ C R₀ J a b n E V' P' ∧
      ∀ t ∈ Icc a b, ∀ z ∈ E, V (t, (z : Space)) = V' (t, (z : Space)) ∧
        P (t, (z : Space)) = P' (t, (z : Space))) :
    OuterSlowBounds ε Γ c₀ C R₀ J a b n D V P := by
  refine ⟨fun t ht y hy => ?_, fun t ht y hy q hq => ?_, fun w hw hwn t ht y hy => ?_,
    fun w hw hwn t ht y hy => ?_, fun j w hj hw t ht y hy => ?_,
    fun j w hj hw t ht y hy => ?_⟩ <;>
    obtain ⟨E, V', P', hE, hyE, h, he⟩ := hloc y hy
  · rw [(he t ht y hyE).1]
    exact h.velocity_sub_one_le t ht y hyE
  · exact h.rate t ht y hyE q (hq.congr_of_mem (fun s hs => ((he s hs y hyE).1).symm) ht)
  · rw [(scaledSphereWord_congr_nhds (Filter.eventually_of_mem (hE.mem_nhds hyE)
      fun z hz => (he t ht z hz).1) J w).eq_of_nhds]
    exact h.velocity_word_le w hw hwn t ht y hyE
  · rw [(scaledSphereWord_congr_nhds (Filter.eventually_of_mem (hE.mem_nhds hyE)
      fun z hz => (he t ht z hz).2) J w).eq_of_nhds]
    exact h.potential_word_le w hw hwn t ht y hyE
  · rw [iteratedDerivWithin_congr (fun s hs => (scaledSphereWord_congr_nhds
      (Filter.eventually_of_mem (hE.mem_nhds hyE) fun z hz => (he s hs z hz).1) J w).eq_of_nhds) ht]
    exact h.mixed_le j w hj hw t ht y hyE
  · rw [iteratedDerivWithin_congr (fun s hs => (scaledSphereWord_congr_nhds
      (Filter.eventually_of_mem (hE.mem_nhds hyE) fun z hz =>
        congrArg (outgoingSlowA ε c₀ s) (he s hs z hz).1) J w).eq_of_nhds) ht]
    exact h.mass_mixed_le j w hj hw t ht y hyE

/-- The total decrease of the radius through the time `31 / 20` is a numerical constant. -/
private theorem reach_lt {s : ℝ} (hs : s ≤ 31 / 20) : outerSlowReach a s < 5 / 2 := by
  have h : √s < 5 / 4 := by
    rw [Real.sqrt_lt' (by norm_num)]
    exact hs.trans_lt (by norm_num)
  have := Real.sqrt_nonneg a
  rw [outerSlowReach]
  linarith only [h, this]

/-- Lemma 4.7 on one neighborhood of a set `O`, for `b ≤ 31 / 20`: solutions on the disks of arc
radius `Rcap` about the points of `O`, with the same traces, define one solution on the
`r`-neighborhood of `O` if `2 (r + 5 / 2) ≤ Rcap`. The number `5 / 2` is larger than the total
reach. -/
theorem exists_outerSlow_glue {O : Set UnitSphere} {Rcap r : ℝ} (hk : 1 ≤ k) (ha : 0 < a)
    (hab : a < b) (hb : b ≤ 31 / 20) (hJ : 0 < J) (hcap : 2 * (r + 5 / 2) ≤ Rcap)
    (h : ∀ p ∈ O, ∃ V P : ℝ × Space → ℝ,
      OuterSlowSolution ε c₀ ℓ J a b k {x | J * sphericalArc x p < Rcap} Ri Gi V P ∧
      OuterSlowBounds ε Γ c₀ C R₀ J a b n {x | J * sphericalArc x p < Rcap} V P) :
    ∃ V P : ℝ × Space → ℝ,
      OuterSlowSolution ε c₀ ℓ J a b k (outerSlowNear J r O) Ri Gi V P ∧
      OuterSlowBounds ε Γ c₀ C R₀ J a b n (outerSlowNear J r O) V P := by
  classical
  let Dk (p : UnitSphere) : Set UnitSphere := {x | J * sphericalArc x p < Rcap}
  have hDk (p : UnitSphere) : IsOpen (Dk p) := isOpen_lt (continuous_const.mul
    (Real.continuous_arccos.comp (continuous_subtypeVal.inner continuous_const))) continuous_const
  have hmem {p z : UnitSphere} (hz : J * ‖(z : Space) - p‖ < r + 5 / 2) : z ∈ Dk p := by
    have h₁ := mul_le_mul_of_nonneg_left (sphericalArc_le_pi_div_two_mul_dist z p) hJ.le
    have h₂ : dist z p = ‖(z : Space) - p‖ := by rw [Subtype.dist_eq, dist_eq_norm]
    have h₃ : 0 ≤ J * ‖(z : Space) - p‖ := mul_nonneg hJ.le (norm_nonneg _)
    have h₄ := mul_le_mul_of_nonneg_right (show Real.pi / 2 ≤ 2 by
      linarith only [Real.pi_le_four]) h₃
    rw [h₂] at h₁
    change J * sphericalArc z p < Rcap
    linarith only [h₁, h₄, hz, hcap]
  choose! Vf Pf hf hfb using h
  have hagree {p q : UnitSphere} (hp : p ∈ O) (hq : q ∈ O) {y : UnitSphere}
      (hyp : J * ‖(y : Space) - p‖ < r) (hyq : J * ‖(y : Space) - q‖ < r) {t : ℝ}
      (ht : t ∈ Icc a b) : Vf p (t, (y : Space)) = Vf q (t, (y : Space)) ∧
        Pf p (t, (y : Space)) = Pf q (t, (y : Space)) := by
    have hin {p' z : UnitSphere} (hyp' : J * ‖(y : Space) - p'‖ < r)
        (hz : J * ‖(z : Space) - y‖ ≤ 5 / 2) : z ∈ Dk p' := by
      apply hmem
      have htri := mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub (z : Space) y p') hJ.le
      linarith only [htri, hyp', hz]
    refine (hf p hp).eq_on_shrunk (hf q hq) hk hk (hDk p) (hDk q) ha hab hJ
      (reach_lt hb) y (fun z hz => ⟨hin hyp hz, hin hyq hz⟩) (fun _ _ => rfl)
      (fun _ _ => rfl) t ht y ?_
    change J * ‖(y : Space) - y‖ < 5 / 2 - outerSlowReach a t
    rw [sub_self, norm_zero, mul_zero]
    linarith only [reach_lt (a := a) (ht.2.trans hb)]
  let F (f : UnitSphere → ℝ × Space → ℝ) (q : ℝ × Space) : ℝ :=
    if h : ∃ p ∈ O, J * ‖(sphereNormalize q.2 : Space) - p‖ < r then
      f h.choose (q.1, (sphereNormalize q.2 : Space)) else 0
  have hFr (f : UnitSphere → ℝ × Space → ℝ) (t : ℝ) (x : Space) :
      F f (t, (sphereNormalize x : Space)) = F f (t, x) := by
    simp only [F, sphereNormalize_coe]
  have hFe {q : UnitSphere} (hq : q ∈ O) {t : ℝ} (ht : t ∈ Icc a b) {z : UnitSphere}
      (hz : J * ‖(z : Space) - q‖ < r) : F Vf (t, (z : Space)) = Vf q (t, (z : Space)) ∧
        F Pf (t, (z : Space)) = Pf q (t, (z : Space)) := by
    have hex : ∃ p ∈ O, J * ‖(z : Space) - p‖ < r := ⟨q, hq, hz⟩
    simp only [F, sphereNormalize_coe, dite_eq_left hex]
    exact hagree hex.choose_spec.1 hq hex.choose_spec.2 hz ht
  have hopen (q : UnitSphere) : IsOpen {z : UnitSphere | J * ‖(z : Space) - q‖ < r} := isOpen_lt
    (continuous_const.mul (continuous_subtypeVal.sub continuous_const).norm) continuous_const
  have hsub (q : UnitSphere) : {z : UnitSphere | J * ‖(z : Space) - q‖ < r} ⊆ Dk q := fun z hz =>
    hmem (lt_trans hz (by linarith only))
  refine ⟨F Vf, F Pf, OuterSlowSolution.of_local (hFr Vf) (hFr Pf) ⟨le_rfl, hab.le⟩ ?_,
    OuterSlowBounds.of_local ?_⟩ <;> rintro y ⟨q, hq, hyq⟩
  · exact ⟨_, Vf q, Pf q, hopen q, hyq, (hf q hq).mono (hsub q), fun t ht z hz => hFe hq ht hz⟩
  · exact ⟨_, Vf q, Pf q, hopen q, hyq, (hfb q hq).mono (hsub q), fun t ht z hz => hFe hq ht hz⟩

end NLW
