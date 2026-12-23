module

public import NLW.Acoustic.OuterExactSlowPoint
public import NLW.Acoustic.OuterExactSmoothing
public import NLW.Acoustic.OuterExactCharts
public import NLW.Acoustic.OuterExactJetBound
import all NLW.Acoustic.OuterExactModelClose
import all NLW.Acoustic.OuterExactUnlift
import all NLW.Acoustic.FinitePhysicalTensorSolution
import all NLW.Acoustic.OuterExactSlowWord
import all NLW.Acoustic.OuterExactSlowRead
import all NLW.Acoustic.OuterExactTwoJet
import all NLW.Acoustic.OuterExactCaps
import all NLW.Acoustic.OuterExactOutgoing
import all NLW.Acoustic.OuterDampingAmbient
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The smooth reference on the slow region: preparations

Section 6.3, (6.9) on the slow disks. For a potential of finite regularity equal to the slow
potential of Lemma 4.7, the residual of the leading equation vanishes on the sphere. For a smooth
function the words of the residual entry of the background are bounded by those of the residual
multiplied by the velocity, where the velocity is at least `1 / 2`. The geometry of the graph enters
through `OuterExactFlatGraph` only.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "E" => (ℝ × ℝ) × Space
local notation "Angles" => ℝ × ℝ
local notation "Phys" => AcousticPhysicalSectionPoint
local notation "MixedLetter" => AcousticMixedLetter

/-- The graph `κ = height (t, θ, y)` is the simple graph `κ = 1 + ε² c₀ - t` up to `ε ^ N` at a point
`(t, θ, y)` of the slab, in the cap of a retraction `ρ`. The background is that of the zero
reference, so that the condition concerns the graph only: its words through order `M` are at most
`ε ^ (-q)`, they agree with those of the flat geometry up to `ε ^ N`, and the words of the difference of
the heights are at most `ε ^ N`. -/
structure OuterExactFlatGraph (ε J c₀ : ℝ) (Ω : Angles) (height : Phys → ℝ) (M N q : ℕ)
    (pole : UnitSphere) (ρ : Space → UnitSphere) (t : ℝ) (θ : Angles) (y : UnitSphere) : Prop where
  word_le : ∀ w : List MixedLetter, w.length ≤ M →
    ‖outerExactCapWord .outgoing ε J Ω height (fun _ ↦ 0) pole ρ (t, (θ, (y : Space))) w‖ ≤ (ε ^ q)⁻¹
  flat : ∀ w : List MixedLetter, w.length ≤ M →
    ‖outerExactCapWord .outgoing ε J Ω height (fun _ ↦ 0) pole ρ (t, (θ, (y : Space))) w -
      outerSlowFlatWord (outerExactCapWord .outgoing ε J Ω height (fun _ ↦ 0) pole ρ
        (t, (θ, (y : Space)))) w‖ ≤ ε ^ N
  height_word : ∀ v : List MixedLetter, 0 < v.length → v.length ≤ M →
    ‖dampingAmbientWord J height v (t, (θ, (ρ (y : Space) : Space)))‖ ≤ (ε ^ q)⁻¹
  height_sub : ∀ w : List MixedLetter, w.length ≤ M →
    |dampingAmbientWord J (fun z : ℝ × E ↦ 1 + ε ^ 2 * c₀ - z.1 - height (z.1, z.2.1, (ρ z.2.2 : Space))) w
      (t, (θ, (y : Space)))| ≤ ε ^ N

/-- The residual of the slow potential at a point of the sphere. -/
private theorem slow_poly_eq_zero {ε c₀ ℓ J a b : ℝ} {k : ℕ} {D : Set UnitSphere} {Ri Gi : Space → ℝ}
    {V P : ℝ × Space → ℝ} (h : OuterSlowSolution ε c₀ ℓ (ε * J) a b k D Ri Gi V P) (hk : 1 ≤ k)
    (hD : IsOpen D) (Ω : Angles) {G : Phys → ℝ} (hG : ContDiff ℝ 2 G) {κ : ℝ} {θ : Angles} {y : UnitSphere}
    (hy : y ∈ D) (hκ : roundSlowPacketTime ε c₀ κ ∈ Ioo a b)
    (he : ∀ᶠ q : Phys in 𝓝 (κ, (θ, (y : Space))), ‖q.2.2‖ = 1 →
      G q = P (roundSlowPacketTime ε c₀ q.1, q.2.2)) :
    outerExactModelPoly (ε * J) (ε ^ 2 * ℓ) (ε⁻¹ • Ω) G (κ, (θ, (y : Space))) = 0 := by
  have hcap : (y : Space) ∈ acousticSphericalCap y (1 / 2) := pole_mem_acousticSphericalCap y (by norm_num)
  let height : Phys → ℝ := fun z ↦ z.1
  obtain ⟨h₁, h₂, h₃⟩ := h.capBackground_modelRhs hk hD rfl .outgoing Ω (height := height) (G := G) (t := κ)
    (θ := θ) (pole := y) hcap hy hκ hG.contDiffAt he
  have h₄ := outerSlowModelEntry_eq_outerExactModel (ε := ε) (J := J) (ε ^ 2 * ℓ) Ω θ y y hcap .outgoing
    (height := height) (G := G) (t := κ) hG.contDiffAt
  set B := acousticCapBackground y (y : Space)
    (acousticPhysicalTensorBackground .outgoing ε J Ω height G (κ, θ, (y : Space)))
  have h₅ : outerSlowModelEntry (ε ^ 2 * ℓ) B = 0 := by
    rw [ScaledAcousticJet.modelRhs] at h₁
    rw [outerSlowModelEntry, outerSlowTimeEntry]
    refine Eq.trans ?_ h₁
    simp only [acousticOuterJet, ScaledAcousticJet.lapG, zero_mul, add_zero]
    change _ = B.2.1.2 1 + (B.1.1.1.2 - 1 / B.2.1.1.1) * B.2.1.2 0 +
      (B.2.1.2 7 + B.2.1.2 9) / 2 + 2 * (ε ^ 2 * ℓ)
    ring
  have hm : outerExactModel (ε * J) (ε ^ 2 * ℓ) (ε⁻¹ • Ω) G (κ, (θ, (y : Space))) = 0 := h₄.symm.trans h₅
  by_cases hR : 2 * dampingAmbientWord (ε * J) G [none] (κ, (θ, (y : Space))) = 0
  · -- The velocity does not vanish at a point of the solution.
    exfalso
    have hRe : B.2.1.1.1 = 2 * dampingAmbientWord (ε * J) G [none] (κ, (θ, (y : Space))) := by
      change 2 * acousticPhysicalProfileDifferential ε J Ω G (κ, (θ, (y : Space))) ((1, 0), 0) = _
      simp [acousticPhysicalProfileDifferential, acousticPhysicalAngularProjection,
        acousticPhysicalProfileDirections]
      rfl
    rw [hRe, hR] at h₃
    linarith only [h₃]
  · rw [outerExactModelPoly_eq hR, hm, mul_zero]

/-- A positive smooth function equal to the identity for arguments above `2 / 5`. -/
private theorem exists_smooth_positive : ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ r, φ r ≠ 0) ∧ ∀ r > 2 / 5, φ r = r := by
  let χ : ℝ → ℝ := fun r ↦ Real.smoothTransition (10 * r - 3)
  have hχ : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  refine ⟨fun r ↦ r * χ r + (1 - χ r), (contDiff_id.mul hχ).add (contDiff_const.sub hχ), fun r ↦ ?_, fun r hr ↦ ?_⟩
  · by_cases hr : r ≤ 3 / 10
    · have h : χ r = 0 := Real.smoothTransition.zero_of_nonpos (by linarith only [hr])
      simp only [h, mul_zero, sub_zero, zero_add]
      exact one_ne_zero
    · have h₀ : 0 ≤ χ r := Real.smoothTransition.nonneg _
      have h₁ : χ r ≤ 1 := Real.smoothTransition.le_one _
      have hr' : 3 / 10 < r := not_le.mp hr
      have : 0 < r * χ r + (1 - χ r) := by nlinarith only [h₀, h₁, hr']
      exact this.ne'
  · have h : χ r = 1 := Real.smoothTransition.one_of_one_le (by linarith only [hr])
    simp only [h, mul_one, sub_self, add_zero]

private theorem contDiff_poly {Q L : ℝ} {ν : Angles} {f : Phys → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (outerExactModelPoly Q L ν f) := by
  have w (v : List MixedLetter) : ContDiff ℝ ∞ (dampingAmbientWord Q f v) := contDiff_outerExactWord hf v
  have hl : ContDiff ℝ ∞ (outerExactModelLinear Q ν f) :=
    ((contDiff_const.mul ((contDiff_const.mul (w _)).add (contDiff_const.mul (w _)))).add
      (contDiff_fst.mul (contDiff_const.mul (w _)))).add ((ContDiff.sum fun i _ ↦ w _).div_const 2)
  exact ((contDiff_const.mul (w _)).mul (hl.add contDiff_const)).sub (contDiff_const.mul (w _))

/-- The words of the residual entry of the background of a smooth function `f`, at a point where its
velocity is at least `1 / 2`, are bounded by the words at fixed height of the residual multiplied
by the velocity, at the foot of the point. The cost is a power of the bound `Λ` of the words
of the background and of the bound `H` of the words of the height. -/
private theorem exists_entry_word_le {pole : UnitSphere} {ρ : Space → UnitSphere}
    (hρ : ContDiff ℝ ∞ (fun y ↦ (ρ y : Space))) {r : ℝ}
    (hcap : ∀ y, (ρ y : Space) ∈ acousticSphericalCap pole r) (M : ℕ) :
    ∃ (K : ℝ) (P : ℕ), 0 ≤ K ∧ ∀ {ε J L Λ H B t : ℝ} {Ω : Angles} {height f : Phys → ℝ} {θ : Angles}
      {y : UnitSphere}, ε ≠ 0 → 1 ≤ J → 1 ≤ Λ → 1 ≤ H → ContDiff ℝ ∞ height →
      (∀ x, fderiv ℝ height x (1, (0, 0), 0) ≠ 0) → ContDiff ℝ ∞ f →
      let F := outerExactCapBackground .outgoing ε J Ω height f pole ρ
      let e : ℝ × E := (t, (θ, (y : Space)))
      1 / 2 ≤ (F e).2.1.1.1 →
      (∀ w, w.length ≤ M → ‖dampingAmbientWord J F w e‖ ≤ Λ) →
      (∀ v : List MixedLetter, 0 < v.length → v.length ≤ M →
        ‖dampingAmbientWord J height v (t, (θ, (ρ (y : Space) : Space)))‖ ≤ H) →
      (∀ w : List MixedLetter, w.length ≤ M → ‖dampingAmbientWord J
        (outerExactModelPoly (ε * J) L (ε⁻¹ • Ω) f) w (outerExactFoot height ρ e)‖ ≤ B) →
      ∀ w, w.length ≤ M →
        ‖dampingAmbientWord J (fun z ↦ outerSlowModelEntry L (F z)) w e‖ ≤ K * Λ ^ P * H ^ M * B := by
  obtain ⟨K₁, P, hK₁, hinv⟩ := exists_inv_word_le M
  obtain ⟨K₂, hK₂, hfoot⟩ := exists_outerExactFoot_word_le hρ M
  obtain ⟨φ, hφ, hφ₀, hφ₁⟩ := exists_smooth_positive
  have hK₁₀ := zero_le_one.trans hK₁
  have hK₂₀ := zero_le_one.trans hK₂
  refine ⟨2 ^ M * (K₁ * K₂), P, by positivity, ?_⟩
  intro ε J L Λ H B t Ω height f θ y hε hJ hΛ hH hh hrate hf F e hRe hFw hheight hB w hw
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB [] (Nat.zero_le _))
  have hF : ContDiff ℝ ∞ F := contDiff_outerExactCapBackground hε hh hf hrate hρ hcap
  let R : ℝ × E → ℝ := fun z ↦ (F z).2.1.1.1
  have hRs : ContDiff ℝ ∞ R := hF.snd.fst.fst.fst
  have hRf (z : ℝ × E) : R z = 2 * dampingAmbientWord (ε * J) f [none] (outerExactFoot height ρ z) := by
    change 2 * acousticPhysicalProfileDifferential ε J Ω f (outerExactFoot height ρ z) ((1, 0), 0) = _
    simp [acousticPhysicalProfileDifferential, acousticPhysicalAngularProjection,
      acousticPhysicalProfileDirections]
    rfl
  let R' : ℝ × E → ℝ := fun z ↦ φ (R z)
  have hR's : ContDiff ℝ ∞ R' := hφ.comp hRs
  have hnear : ∀ᶠ z in 𝓝 e, 2 / 5 < R z :=
    hRs.continuous.continuousAt.eventually (lt_mem_nhds (lt_of_lt_of_le (by norm_num) hRe))
  have hRR : R' =ᶠ[𝓝 e] R := hnear.mono fun z hz ↦ hφ₁ _ hz
  let T : FiniteAcousticBackground →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)).comp
    ((ContinuousLinearMap.fst ℝ AcousticOuterFirstJet AcousticOuterSecondJet).comp
      ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))
  have hR'w (v : List MixedLetter) (hv : v.length ≤ M) : ‖dampingAmbientWord J R' v e‖ ≤ Λ := by
    rw [(outerExactWord_congr hRR v).self_of_nhds]
    have h₁ : dampingAmbientWord J R v e = T (dampingAmbientWord J F v e) :=
      congrFun (outerExactWord_clm (J := J) T hF v) e
    rw [h₁]
    refine le_trans ?_ (hFw v hv)
    exact (norm_fst_le _).trans ((norm_fst_le _).trans ((norm_fst_le _).trans (norm_snd_le _)))
  have hhalf : 1 / 2 ≤ |R' e| := by
    rw [hRR.self_of_nhds]
    exact hRe.trans (le_abs_self _)
  have hiw := hinv hΛ hR's (fun z ↦ hφ₀ _) hhalf hR'w
  have hpw := hfoot hJ hH hh (contDiff_poly (Q := ε * J) (L := L) (ν := ε⁻¹ • Ω) hf) t θ y hheight hB
  have hentry : (fun z ↦ outerSlowModelEntry L (F z)) =ᶠ[𝓝 e] fun z ↦
      (R' z)⁻¹ * outerExactModelPoly (ε * J) L (ε⁻¹ • Ω) f (outerExactFoot height ρ z) := by
    filter_upwards [hnear, hRR] with z hz hz'
    have hz₀ : R z ≠ 0 := (lt_trans (by norm_num) hz).ne'
    have h₁ : outerSlowModelEntry L (F z) = outerExactModel (ε * J) L (ε⁻¹ • Ω) f (outerExactFoot height ρ z) :=
      outerSlowModelEntry_eq_outerExactModel L Ω z.2.1 (ρ z.2.2) pole (hcap z.2.2) .outgoing
        (height := height) (t := z.1) (hf.contDiffAt.of_le (by simp))
    rw [h₁, hz', outerExactModelPoly_eq (by rw [← hRf]; exact hz₀), ← hRf, inv_mul_cancel_left₀ hz₀]
  rw [(outerExactWord_congr hentry w).self_of_nhds]
  have hc {g : ℝ × E → ℝ} (hg : ContDiff ℝ ∞ g) : ContDiffAt ℝ M g e :=
    (hg.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
  refine (norm_word_mul_germ_le (hc (hR's.inv fun z ↦ hφ₀ _))
    (hc ((contDiff_poly hf).comp (contDiff_outerExactFoot hh hρ))) (by positivity) (by positivity) hiw hpw w hw).trans_eq ?_
  ring

end NLW
