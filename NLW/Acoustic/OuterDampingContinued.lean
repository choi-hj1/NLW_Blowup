module

public import NLW.Acoustic.OuterDampingJoin
import all NLW.Acoustic.OuterDampingTrace
import NLW.Acoustic.OuterPhysicalPhaseBounds
import all NLW.Acoustic.FinitePhysicalTensorSolution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The continued seeds as profiles on the torus

Section 6.3 and the limit `δ → 0` in Corollary 6.4. The continued seeds are periodic in the angles
with period one. Read on the torus they have the properties of `OuterDampingContinuation`, in
particular the convergence in `C⁴⁸` of the outer graphs in the similarity coordinates.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "ST" => ℝ × Space
local notation "Chart" => ℝ × ℝ × Space
local notation "Cover" => Angles × ℝ × Space
local notation "P" => AcousticPhysicalSectionPoint
local notation "Torus" => (AddCircle (1 : ℝ) × AddCircle (1 : ℝ))

/-- A function on the cover with period one in both angles comes from a
function on the torus. -/
theorem exists_graphTrialSeedLift_eq {F : Cover → ℝ}
    (h₁ : ∀ s w, Function.Periodic (fun r ↦ F ((r, s), w)) 1)
    (h₂ : ∀ r w, Function.Periodic (fun s ↦ F ((r, s), w)) 1) :
    ∃ g : Torus × ℝ × Space → ℝ, graphTrialSeedLift g = F := by
  have h₃ (z : AddCircle (1 : ℝ)) (w : ℝ × Space) :
      Function.Periodic (fun s ↦ (h₁ s w).lift z) 1 := by
    obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective z
    intro s
    change (h₁ (s + 1) w).lift (r : AddCircle (1 : ℝ)) = (h₁ s w).lift (r : AddCircle (1 : ℝ))
    rw [Function.Periodic.lift_coe, Function.Periodic.lift_coe]
    exact h₂ r w s
  refine ⟨fun q ↦ (h₃ q.1.1 q.2).lift q.1.2, ?_⟩
  funext q
  change (h₃ (q.1.1 : AddCircle (1 : ℝ)) q.2).lift (q.1.2 : AddCircle (1 : ℝ)) = F q
  rw [Function.Periodic.lift_coe, Function.Periodic.lift_coe]

variable {α L K ε low₀ low cap : ℝ} {k N : ℕ} {Ω : Angles} {J a D : ℝ}
  {v : OuterDampingUndamped k ε α L J a D Ω} {c₀ C₀ A : ℝ} {S : ℝ → Cover → ℝ} {U : ℝ → P → ℝ}

/-- Section 6.3 and the limit `δ → 0` in Corollary 6.4: the continued seeds give the profiles of the
glued base family, and the profiles are the continued seeds. The interior seeds are given by any
family `base` which agrees with them for `low < κ < 2K`. -/
theorem DampingContinuedSeed.exists_continuation {r : ℝ} {base : ℝ → Cover → ℝ}
    (hU : DampingContinuedSeed v K low₀ low c₀ C₀ A N cap S U) (hα : 0 < α) (hL : 0 < L)
    (hαL : α * L < 1) (hK : 0 < K) (hscale : α * L * K ≤ 1 / 2) (hcap : 0 < cap)
    (hr : r < fullConeSimilarityRadius α L) (hN : trialWaveBallOrder 2 + 3 ≤ N)
    (hbase : ∀ δ ∈ Icc 0 cap, ∀ q : Cover, q.2.1 ∈ Ioo low (2 * K) → base δ q = S δ q) :
    ∃ o : OuterDampingContinuation α L K ε cap low low₀ c₀ C₀ A 1 1 r Ω base,
      ∀ δ ∈ Icc 0 cap, graphTrialSeedLift (o.profile δ) = fun q ↦ U δ (q.2.1, q.1, q.2.2) := by
  have h0 : (0 : ℝ) ∈ Icc 0 cap := ⟨le_rfl, hcap.le⟩
  have h49 : 49 ≤ N := le_trans (by unfold trialWaveBallOrder; omega) hN
  let W (δ : ℝ) : Cover → ℝ := fun q ↦ U δ (q.2.1, q.1, q.2.2)
  let sw : Cover → P := fun q ↦ (q.2.1, q.1, q.2.2)
  have hsw : ContDiff ℝ ∞ sw :=
    contDiff_snd.fst.prodMk (contDiff_fst.prodMk contDiff_snd.snd)
  have hex (δ : ℝ) : ∃ g : Torus × ℝ × Space → ℝ, δ ∈ Icc 0 cap → graphTrialSeedLift g = W δ := by
    by_cases hδ : δ ∈ Icc 0 cap
    · obtain ⟨g, hg⟩ := exists_graphTrialSeedLift_eq (F := W δ)
        (fun s w ↦ acousticPhysicalPeriodic_firstAngle (hU.periodic δ hδ) w.1 s w.2)
        (fun s w ↦ acousticPhysicalPeriodic_secondAngle (hU.periodic δ hδ) w.1 s w.2)
      exact ⟨g, fun _ ↦ hg⟩
    · exact ⟨0, fun h ↦ (hδ h).elim⟩
  choose profile hprofile using hex
  have hWreg : ∀ δ ∈ Icc 0 cap, ∀ q : Cover, q.2.2 ≠ 0 → ContDiffAt ℝ N (W δ) q :=
    fun δ hδ q hq ↦ ContDiffAt.comp (g := U δ) q (hU.regular δ hδ (sw q) hq)
      (hsw.contDiffAt.of_le (by simp))
  have hy0 (y : UnitSphere) : (y : Space) ≠ 0 := norm_ne_zero_iff.mp (by
    rw [mem_sphere_zero_iff_norm.mp y.property]
    exact one_ne_zero)
  refine ⟨{
    profile := profile
    profile_regular := fun δ hδ q hq ↦ ?_
    profile_interior := fun δ hδ θ κ hκ y ↦ ?_
    continued := fun δ hδ θ κ hκ y ↦ ?_
    budget := fun δ hδ θ κ hκ y ↦ ?_
    outer_continuous := ?_
    tilted := ?_ }, hprofile⟩
  · rw [hprofile δ hδ]
    exact (hWreg δ hδ q hq).of_le (by exact_mod_cast hN)
  · rw [hprofile δ hδ]
    have hc : ∀ᶠ q : Cover in 𝓝 (θ, κ, (y : Space)), q.2.1 ∈ Ioo low (2 * K) :=
      continuousAt_snd.fst.eventually (isOpen_Ioo.mem_nhds hκ)
    have hto : Tendsto sw (𝓝 (θ, κ, (y : Space))) (𝓝 (κ, θ, (y : Space))) :=
      hsw.continuous.tendsto _
    filter_upwards [hto.eventually (hU.high δ hδ (κ, θ, (y : Space)) hκ.1), hc] with q hq hqκ
    rw [hbase δ hδ q hqκ]
    exact hq
  · intro G
    have hG : G = fun s ↦ U δ (dampingOrbit ε Ω θ s) := by
      simp only [G, hprofile δ hδ]
      rfl
    rw [hG]
    refine ⟨contDiffAt_dampingOrbit_comp ((hU.regular δ hδ _ (hy0 y)).of_le ?_) (by simp),
      hU.equation δ hδ θ κ hκ y⟩
    exact_mod_cast (by omega : 2 ≤ N)
  · intro G
    have hδ' : δ ∈ Icc 0 cap := ⟨hδ.1.le, hδ.2⟩
    have hG : G = fun s ↦ U δ (dampingOrbit ε Ω θ s) := by
      simp only [G, hprofile δ hδ']
      rfl
    rw [hG]
    obtain ⟨b₁, b₂, b₃, b₄⟩ := hU.budget δ hδ' θ κ hκ y
    rw [add_zero] at b₁ b₂ b₃ b₄
    refine ⟨(contDiffAt_dampingOrbit_comp (n := 1) ((hU.regular δ hδ' _ (hy0 y)).of_le ?_)
      (by simp)).differentiableAt (by simp), b₁, b₂, b₃, b₄⟩
    exact_mod_cast (by omega : 1 ≤ N)
  · obtain ⟨B, hB, hb⟩ := hU.bounded
    obtain ⟨E, hE, htrace⟩ := exists_dampingTrace_bound (ε := ε) hα hL hK hscale Ω 49
    refine exists_outer_c48_limit (M := E * (B + 1)) hα hL hαL hK hscale hcap hr
      (fun δ hδ q hq ↦ ?_) (fun δ hδ j hj w hw₁ hw₂ ↦ ?_) (fun τ hτ ↦ ?_)
    · rw [hprofile δ hδ]
      exact (hWreg δ hδ q hq).of_le (by exact_mod_cast h49)
    · rw [hprofile δ hδ]
      have hl : 0 < α * L := mul_pos hα hL
      have hκ := nullPlaneCoords_mem_of_radius hl (by linarith only [hαL])
        (by positivity : 0 ≤ 3 / 2 * K) (norm_nonneg w.2) hw₁ hw₂
      have hrad : 0 < interiorSimilarityRadius α L (3 / 2 * K) :=
        div_pos (by linarith only [hscale]) (by positivity)
      have hw0 : w.2 ≠ 0 := norm_pos_iff.mp (hrad.trans hw₁)
      obtain ⟨F, hF, hFU, hFb⟩ := hb δ hδ (w.1 • (ε⁻¹ • Ω)) _ hκ (sphereNormalize w.2)
      rw [((eventually_baseFamilyOuterTrace_eq (ε := ε) hl Ω (U := W δ) (F := F) hw0
        hFU).iteratedFDeriv ℝ j).eq_of_nhds]
      exact htrace w hw₁ hw₂ F hF B hB hFb j hj
    · obtain ⟨δ₀, hδ₀, hlim⟩ := hU.limit τ hτ
      refine ⟨min δ₀ cap, lt_min hδ₀ hcap, fun δ hδ θ κ hκ y ↦ ?_⟩
      rw [hprofile δ ⟨hδ.1.le, hδ.2.trans (min_le_right _ _)⟩, hprofile 0 h0]
      exact hlim δ hδ θ κ hκ y
  · rw [hprofile 0 h0]
    exact hU.tilted

end NLW
