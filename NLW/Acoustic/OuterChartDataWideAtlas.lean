module

public import NLW.Acoustic.SeedTaperParts
import NLW.Angular.EnvelopeWords
import NLW.Angular.InwardResidualHeat
import NLW.Angular.TaperJets
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Charts of radius `5 D` about all points of the sphere

Section 3.3, (3.24). Every point of the sphere is the center of a chart of radius `5 D`, with the
scales of a family of packets. If `12 D ≤ J`, smooth functions of the null height and of the point
of the sphere with bounded radial derivatives and scaled rotation words belong to the class on these
charts. They are used here for functions without the fast angles.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)

namespace SeedTaperPacketFamily

variable {ι : Type*} {N Λ : ℕ} {aStar : ℝ} (P : SeedTaperPacketFamily ι N Λ aStar)

/-- The atlas of the disks of radius `5 D` about all points of the sphere. -/
@[expose] def outerChartWide : SeedTaperAtlas ι (ι × UnitSphere) where
  lo _ := -2
  hi := 2
  disk k := {y | frameChartPlanarNorm y < 5 * P.D k.1}
  lo_lt _ := by norm_num
  hi_pos := two_pos
  disk_open k := isOpen_lt continuous_planarNorm continuous_const
  disk_convex k := convex_planarDisk _
  base k := k.1
  center k := k.2
  eps := P.eps
  radius := P.J
  shear := (Λ : ℝ) / (10 * (N : ℝ))
  time := 10 * N
  left _ := -2
  time_pos := Nat.mul_pos (by norm_num) P.N_pos
  eps_pos := P.eps_pos
  eps_le_one := P.eps_le_one
  one_le_radius i := (P.packet i).radius_ge_one
  lo_eq _ := rfl
  disk_small k y hy := by
    have h₁ : frameChartPlanarNorm y < P.J k.1 / 2 := by
      have h₂ : frameChartPlanarNorm y < 5 * P.D k.1 := hy
      linarith only [h₂, P.J_ge k.1]
    have h₂ := pow_le_pow_left₀ (norm_nonneg _) h₁.le 2
    rw [frameChart_pair_norm_sq] at h₂
    refine h₂.trans_eq ?_
    ring
  cover i v := by
    have hJ := P.J_pos i
    refine ⟨(i, v), rfl, ?_, ?_⟩
    · refine mem_frameChartHemisphere_iff.mpr ⟨?_, ?_⟩
      · rw [norm_smul, Real.norm_of_nonneg hJ.le, mem_sphere_zero_iff_norm.mp v.property, mul_one]
      · change 0 < inner ℝ (P.J i • (v : Space)) (v : Space)
        rw [inner_smul_left, real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp v.property]
        simpa using hJ
    · change frameChartPlanarNorm (frameProjection v (P.J i • (v : Space))) < 5 * P.D i
      rw [← frameChart_zero v hJ.le, frameProjection_frameChart]
      have h₁ : frameChartPlanarNorm (0 : ℝ × ℝ) ^ 2 = 0 := by
        rw [frameChart_pair_norm_sq]
        change (0 : ℝ) ^ 2 + (0 : ℝ) ^ 2 = 0
        norm_num
      rw [pow_eq_zero_iff two_ne_zero |>.mp h₁]
      linarith only [P.D_ge i]

private def wideCLM (e : ℝ) : Lift →L[ℝ] ProfilePoint :=
  ((e • (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))).prod (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).comp
    (ContinuousLinearMap.fst ℝ (ℝ × (ℝ × ℝ)) (ℝ × ℝ))

private theorem norm_wideCLM_le {e : ℝ} (he : 0 ≤ e) (he₁ : e ≤ 1) : ‖wideCLM e‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q ↦ ?_
  rw [one_mul]
  refine max_le ?_ ((norm_snd_le q.1).trans (norm_fst_le q))
  change ‖e * q.1.1‖ ≤ _
  rw [norm_mul, Real.norm_of_nonneg he]
  exact (mul_le_of_le_one_left (norm_nonneg _) he₁).trans ((norm_fst_le q.1).trans (norm_fst_le q))

/-- Functions of the null height and of the point of the sphere with bounded radial derivatives
and scaled rotation words belong to the class on the charts about all points of the sphere, in the
scaled variable `x = (κ - 1)/ε`. It is assumed that `12 D ≤ J` and that the functions are smooth on a
half line which contains `|κ - 1| ≤ 2 ε`. The proof is the one of
`SeedTaperPacketFamily.slow_class`. -/
theorem outerChartWide_slow_class (h12 : ∀ i, 12 * P.D i ≤ P.J i) {a : ι → ℝ}
    (ha : ∀ i, a i ≤ 1 - 2 * P.eps i) {G : ι → ℝ × Space → ℝ}
    (hG : ∀ i, ContDiffOn ℝ ∞ (G i) (Ici (a i) ×ˢ (univ : Set Space))) {W : ℕ → ℝ}
    (hW : ∀ n, 0 ≤ W n) (hword : ∀ n i m (w : List (Fin 3 × Fin 3)), m + w.length ≤ n →
      ∀ t ≥ a i, ∀ y : UnitSphere, |scaledSphereWord (P.J i) w (fun x ↦ iteratedDerivWithin m
        (fun s ↦ G i (s, (x : Space))) (Ici (a i)) t) y| ≤ W n) :
    SeedTaperClass P.outerChartWide.toSeedTaperWindow
      fun k q ↦ G k.1 (1 + P.eps k.1 * q.1.1, (P.outerChartWide.point k q.1.2 : Space)) := by
  obtain ⟨A, hA, hchart⟩ := exists_jetSeminorm_inwardChartSlowPotential_le
  have hD (i : ι) : 1 ≤ P.D i := le_trans (by norm_num) (P.D_ge i)
  have hD0 (i : ι) : 0 < P.D i := zero_lt_one.trans_le (hD i)
  have hB5 (i : ι) : (0 : ℝ) < 5 * P.D i := mul_pos (by norm_num) (hD0 i)
  have hBC (i : ι) : 5 * P.D i < 6 * P.D i := by linarith only [hD0 i]
  have hCJ (i : ι) : 6 * P.D i < P.J i := by linarith only [hD0 i, h12 i]
  let f (k : ι × UnitSphere) : ProfilePoint → ℂ := inwardChartSlowPotential k.2
    (P.J k.1) (hB5 k.1) (hBC k.1) (Complex.ofRealCLM ∘ G k.1)
  have hf (k : ι × UnitSphere) : ContDiffOn ℝ ∞ (f k) (profileDomain (a k.1)) :=
    contDiffOn_inwardChartSlowPotential _ (hB5 k.1) (hBC k.1) (hCJ k.1)
      (Complex.ofRealCLM.contDiff.comp_contDiffOn (hG k.1))
  let c : ProfilePoint := (1, 0)
  have hLc (k : ι × UnitSphere) (q : Lift) :
      wideCLM (P.eps k.1) q + c = (1 + P.eps k.1 * q.1.1, q.1.2) :=
    Prod.ext (add_comm _ _) (add_zero _)
  have hmem {k : ι × UnitSphere} {q : Lift} (hq : q ∈ P.outerChartWide.dom k) :
      a k.1 < 1 + P.eps k.1 * q.1.1 := by
    have h1 : -2 < q.1.1 := hq.1.1.1
    have h2 := mul_lt_mul_of_pos_left h1 (P.eps_pos k.1)
    linarith only [h2, ha k.1]
  have hnhds {k : ι × UnitSphere} {q : Lift} (hq : q ∈ P.outerChartWide.dom k) :
      profileDomain (a k.1) ∈ 𝓝 (wideCLM (P.eps k.1) q + c) := by
    rw [hLc]
    exact prod_mem_nhds (Ici_mem_nhds (hmem hq)) univ_mem
  have hsm {k : ι × UnitSphere} {q : Lift} (hq : q ∈ P.outerChartWide.dom k) :
      ContDiffAt ℝ ∞ (f k) (wideCLM (P.eps k.1) q + c) := (hf k).contDiffAt (hnhds hq)
  have hval {k : ι × UnitSphere} {q : Lift} (hq : q ∈ P.outerChartWide.dom k) :
      G k.1 (1 + P.eps k.1 * q.1.1, (P.outerChartWide.point k q.1.2 : Space)) =
        (f k (wideCLM (P.eps k.1) q + c)).re := by
    have h1 : frameChartPlanarNorm q.1.2 ≤ 5 * P.D k.1 :=
      (show frameChartPlanarNorm q.1.2 < 5 * P.D k.1 from hq.1.2).le
    have h2 : (inwardPlanarBump (hB5 k.1) (hBC k.1) !₂[q.1.2.1, q.1.2.2] : ℝ) = 1 := by
      apply ContDiffBump.one_of_mem_closedBall
      rw [mem_closedBall_zero_iff]
      exact h1
    have h3 : (P.outerChartWide.point k q.1.2 : Space) =
        (P.J k.1)⁻¹ • frameChart k.2 (P.J k.1) q.1.2 := P.outerChartWide.coe_point hq.1.2
    rw [hLc]
    simp only [f, inwardChartSlowPotential, h2, Complex.ofReal_one, one_mul, Function.comp_apply]
    rw [h3]
    rfl
  have hre (k : ι × UnitSphere) (q : Lift) (hq : q ∈ P.outerChartWide.dom k) :
      ContDiffAt ℝ ∞ (fun z ↦ (f k z).re) (wideCLM (P.eps k.1) q + c) :=
    Complex.reCLM.contDiff.contDiffAt.comp _ (hsm hq)
  refine SeedTaperClass.congr (seedTaperClass_of_affine (W := P.outerChartWide.toSeedTaperWindow)
    (fun k ↦ wideCLM (P.eps k.1)) (fun k ↦ norm_wideCLM_le (P.eps_pos k.1).le (P.eps_le_one k.1))
    (fun _ ↦ c) (f := fun k z ↦ (f k z).re) hre (B := fun n ↦ A n * W n)
    (fun n ↦ mul_nonneg (hA n) (hW n)) (fun k q hq n ↦ ?_) (fun _ _ _ _ _ ↦ rfl)
    fun _ _ _ _ _ ↦ rfl) fun k q hq ↦ hval hq
  have h1 := Complex.reCLM.norm_iteratedFDeriv_comp_left (n := n) (hsm hq) (by simp)
  have h2 : ‖Complex.reCLM‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
    rw [one_mul]
    exact Complex.abs_re_le_norm z
  refine h1.trans ((mul_le_of_le_one_left (norm_nonneg _) h2).trans ?_)
  have h3 := hchart (hD k.1) (h12 k.1) k.2 (u := fun t y ↦ G k.1 (t, (y : Space)))
    (hG k.1) (fun _ _ _ ↦ rfl) (fun _ ↦ W n) (fun _ _ ↦ hW n) n 0
    (fun m w hw t ht y ↦ hword n k.1 m w hw t ht y)
    ⟨wideCLM (P.eps k.1) q + c, mem_of_mem_nhds (hnhds hq)⟩
  rw [jetSeminorm_zeroMode_eq_norm_iteratedFDerivWithin] at h3
  rwa [iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_profile_domain (a k.1))
    ((hsm hq).of_le (by simp)) (mem_of_mem_nhds (hnhds hq))] at h3

end SeedTaperPacketFamily

end NLW
