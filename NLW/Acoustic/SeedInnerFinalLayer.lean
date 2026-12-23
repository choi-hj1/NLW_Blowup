module

public import NLW.Acoustic.SeedSourceActualPotential
public import NLW.Acoustic.SeedSourceActualBase
public import NLW.Acoustic.SeedSourceActualShell
public import NLW.Acoustic.OuterDampingAmbient
import NLW.Acoustic.SeedTaperSecond
import NLW.Acoustic.RaySeedJetsWords
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The layer potential above its interior taper is small

Corollary 4.4 and Section 6.1. The layer potential `seedSourceLayer` of the seed is tapered at the
radius `-M₁ log (1/ε)`, where the root of the layer equation is at most a power of `ε`. Hence its
derivatives through order two are smaller than any fixed power of `ε` if `M₁` is large, under the
hypotheses of `exists_seedInnerFinal_layer_jets`. The theorem `exists_seedInnerFinal_layer_word_le`
states this for the mixed words of Section 6.2, over the sphere. -/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)
local notation "Phys" => AcousticPhysicalSectionPoint
local notation "Cover" => Angles × ℝ × Space
local notation "MixedLetter" => AcousticMixedLetter

namespace SeedTaperTraces

variable {ι K : Type*} {S : SeedTaperAtlas ι K} {T : SeedTaperTraces S} {M hi ε₀ : ℝ} {hM : 0 < M}
  {hhi : 0 < hi} {hε₀ : ε₀ < 1}

local notation "𝔸" => S.layer M hi ε₀ hM hhi hε₀

/-- Corollary 4.4: the derivatives through order two of the layer potential in the scaled variables
are at most `C ε^(l + 4)` for small `ε`. Here the gap is at most `D`, `hi > 3`, `ε₀ > 0` and `l + 3
< M₁ / D`. The constant `C` and the threshold for `ε` depend on the traces, on the interval, on `w`,
on `D`, `M₁` and `l`. -/
theorem Small.exists_seedInnerFinal_layer_jets (hs : T.Small M hi ε₀ hM hhi hε₀)
    {w : {k // S.eps (S.base k) ≤ ε₀} → Lift → ℝ} (hw : (𝔸).Good w) {D M₁ : ℝ} (hD : 0 < D)
    (hM₁ : 0 < M₁) (hΓ : ∀ k, ∀ q ∈ S.dom k, T.gap k q ≤ D) (hhi₃ : 3 < hi) (hpos : 0 < ε₀) {l : ℕ}
    (hl : (l : ℝ) + 3 < M₁ / D) :
    ∃ C ≥ (0 : ℝ), ∃ η > (0 : ℝ), ∀ i, S.eps i < η → ∀ {R K' : ℝ}, 1 ≤ R → R * S.eps i = S.radius i →
      WaveActualLayer 2 (C * S.eps i ^ l) (S.eps i) R K' (hs.seedSourceLayer hw M₁ i) := by
  have hgap : ∀ k, ∀ q ∈ (𝔸).dom k, hs.coeff.gap k q ≤ D := fun k q hq ↦
    hΓ k.1 _ (trace_mem_dom T hq)
  obtain ⟨c, hc, hjet⟩ := SeedTaperGraph.exists_seedPot_jet_le (g := hs.graph) hs.speed_le hw hD hM₁
    (Nat.cast_nonneg l) hgap (fun _ ↦ rfl) hhi₃ 2 (by push_cast; linarith only [hl])
  obtain ⟨C, hC, h⟩ := exists_waveActualLayer_of_charts 2 S.shear
  obtain ⟨η, hη, hper⟩ := hs.exists_seedSourceLayer_jets hw hD hM₁ hΓ hhi₃ hpos (n := 2)
    (by push_cast; linarith only [hl, Nat.cast_nonneg (α := ℝ) l])
  refine ⟨C * c, mul_nonneg hC hc, min η ε₀, lt_min hη hpos, fun i hi' R K' hR hRi ↦ ?_⟩
  have hi₀ : S.eps i ≤ ε₀ := hi'.le.trans (min_le_right _ _)
  have hp := hper i (hi'.trans_le (min_le_left _ _)) (K' := K') hR hRi
  have he : 0 < S.eps i := S.eps_pos i
  -- The potential divided by `ε^l`.
  let F : {k // S.eps (S.base k) ≤ ε₀} → Lift → ℝ := fun k p ↦
    (S.eps (S.base k.1) ^ l)⁻¹ * (𝔸).scaledLift hs.graph.height (hs.seedSourceTrace w M₁) k p
  let Q : {i // S.eps i ≤ ε₀} → Cover → ℝ := fun i z ↦
    (S.eps i.1 ^ l)⁻¹ * hs.seedSourceLayer hw M₁ i.1 z
  have h₁ := h (𝔸) rfl (F := F) hc (fun k p hp ↦ ?_) (Q := Q) (fun k θ κ v hv hvd ↦ ?_) ⟨i, hi₀⟩
    (K' := K') hR hRi (fun θ κ y ↦ congrArg ((S.eps i ^ l)⁻¹ * ·) (hp.periodic₁ θ κ y))
    (fun θ κ y ↦ congrArg ((S.eps i ^ l)⁻¹ * ·) (hp.periodic₂ θ κ y))
  · refine ⟨hp.periodic₁, hp.periodic₂, fun z hz h₂ h₃ ↦ ?_⟩
    have h₄ := ((h₁.jets z hz h₂ h₃).const_mul (S.eps i ^ l)).congr
      (g := fun z ↦ hs.seedSourceLayer hw M₁ i (waveActualCover (S.eps i) R z))
      (Eventually.of_forall fun z ↦ (mul_inv_cancel_left₀ (pow_pos he l).ne' _).symm)
    refine h₄.mono (le_of_eq ?_)
    rw [abs_of_pos (pow_pos he l)]
    change S.eps i ^ l * (C * c * S.eps i ^ 4) = _
    ring
  · have he' : 0 < S.eps (S.base k.1) := S.eps_pos _
    obtain ⟨h₂, h₃⟩ := hjet k p hp
    refine ⟨contDiffAt_const.mul h₂, fun j hj ↦ ?_⟩
    have h₄ : iteratedFDeriv ℝ j (F k) p = (S.eps (S.base k.1) ^ l)⁻¹ •
        iteratedFDeriv ℝ j ((𝔸).scaledLift hs.graph.height (hs.seedSourceTrace w M₁) k) p :=
      iteratedFDeriv_const_smul_apply (a := (S.eps (S.base k.1) ^ l)⁻¹)
        (h₂.of_le (by exact_mod_cast le_top))
    rw [h₄, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (pow_pos he' l).le)]
    refine (mul_le_mul_of_nonneg_left (h₃ j hj) (inv_nonneg.mpr (pow_pos he' l).le)).trans
      (le_of_eq ?_)
    change (S.eps (S.base k.1) ^ l)⁻¹ * (c * S.eps (S.base k.1) ^ ((4 : ℝ) + l)) =
      c * S.eps (S.base k.1) ^ 4
    rw [Real.rpow_add he', Real.rpow_natCast, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
    field_simp
  · exact (hs.seedSourceLayer_eventuallyEq hw M₁ k θ κ v hv hvd).fun_comp ((S.eps (S.base k.1) ^ l)⁻¹ * ·)

end SeedTaperTraces

/-- The mixed words through order two at a point over the sphere of a function which is read from a
function `G` of the height, of the position on the sphere of radius `ε J` and of the angles of
period `2 π`: they are at most a numerical multiple of the bound of the derivatives of `G` through
order two. Here `0 < ε ≤ 1` and `J ≥ 1`. -/
theorem exists_seedInnerFinal_word_le : ∃ C ≥ (0 : ℝ), ∀ {ε J : ℝ}, 0 < ε → ε ≤ 1 → 1 ≤ J →
    ∀ {G : InwardSpherePoint → ℝ} {κ B : ℝ} {θ : Angles} {y : UnitSphere},
      WaveActualJet 2 G (κ, (ε * J) • (y : Space), (2 * Real.pi) • θ) B →
      ContDiffAt ℝ ∞ (fun z : Phys ↦ G (z.1, (ε * J) • z.2.2, (2 * Real.pi) • z.2.1))
          (κ, (θ, (y : Space))) ∧
        ∀ v : List MixedLetter, v.length ≤ 2 → |dampingAmbientWord J
          (fun z : Phys ↦ G (z.1, (ε * J) • z.2.2, (2 * Real.pi) • z.2.1)) v (κ, (θ, (y : Space)))| ≤
            C * B := by
  obtain ⟨C, hC, h⟩ := exists_raySeedJets_word_le 2
  have hπ : (1 : ℝ) ≤ 2 * Real.pi := by linarith only [Real.pi_gt_three]
  refine ⟨C * (2 * Real.pi) ^ 2, by positivity, fun {ε J} hε hε₁ hJ {G κ B θ y} hG ↦ ?_⟩
  have hJ₀ : 0 < J := one_pos.trans_le hJ
  have hs : ContDiff ℝ ∞ fun z : Phys ↦ ((z.1, (ε * J) • z.2.2, (2 * Real.pi) • z.2.1) : InwardSpherePoint) :=
    contDiff_fst.prodMk ((contDiff_snd.snd.const_smul _).prodMk (contDiff_snd.fst.const_smul _))
  have hF : ContDiffAt ℝ ∞ (fun z : Phys ↦ G (z.1, (ε * J) • z.2.2, (2 * Real.pi) • z.2.1))
      (κ, (θ, (y : Space))) := ContDiffAt.comp (g := G)
    (f := fun z : Phys ↦ ((z.1, (ε * J) • z.2.2, (2 * Real.pi) • z.2.1) : InwardSpherePoint)) _ hG.contDiffAt
      hs.contDiffAt
  refine ⟨hF, fun v hv ↦ ?_⟩
  -- The linear part of the change to the chart of the sphere of radius `J`.
  let L : Phys →L[ℝ] InwardSpherePoint := (ContinuousLinearMap.fst ℝ ℝ (Angles × Space)).prod
    ((ε • ((ContinuousLinearMap.snd ℝ Angles Space).comp (ContinuousLinearMap.snd ℝ ℝ (Angles × Space)))).prod
      ((2 * Real.pi) • ((ContinuousLinearMap.fst ℝ Angles Space).comp
        (ContinuousLinearMap.snd ℝ ℝ (Angles × Space)))))
  have hL : ‖L‖ ≤ 2 * Real.pi := by
    refine L.opNorm_le_bound (by positivity) fun z ↦ ?_
    have h₁ : ‖z.1‖ ≤ ‖z‖ := norm_fst_le z
    have h₂ : ‖z.2.2‖ ≤ ‖z‖ := (norm_snd_le z.2).trans (norm_snd_le z)
    have h₃ : ‖z.2.1‖ ≤ ‖z‖ := (norm_fst_le z.2).trans (norm_snd_le z)
    have h₀ := norm_nonneg z
    refine max_le (h₁.trans (le_mul_of_one_le_left h₀ hπ)) (max_le ?_ ?_)
    · change ‖ε • z.2.2‖ ≤ _
      rw [norm_smul, Real.norm_of_nonneg hε.le]
      exact mul_le_mul (hε₁.trans hπ) h₂ (norm_nonneg _) (by positivity)
    · change ‖(2 * Real.pi) • z.2.1‖ ≤ _
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left h₃ (by positivity)
  have hz : L 0 + ((κ, (ε * J) • (y : Space), (2 * Real.pi) • θ) : InwardSpherePoint) =
      (κ, (ε * J) • (y : Space), (2 * Real.pi) • θ) := by rw [map_zero, zero_add]
  rw [← hz] at hG
  have h₁ := hG.comp_affine (g := fun z : Phys ↦ G (κ + z.1, (ε * J) • ((y : Space) + J⁻¹ • z.2.2),
    (2 * Real.pi) • (θ + z.2.1))) hπ hL (Eventually.of_forall fun z ↦ congrArg G
      (Prod.ext (add_comm _ _) (Prod.ext ?_ ?_)))
  · have h₂ := h hJ (hF.of_le (by simp)) h₁.nonneg h₁.2 v hv
    exact h₂.trans_eq (by ring)
  · change (ε * J) • ((y : Space) + J⁻¹ • z.2.2) = ε • z.2.2 + (ε * J) • (y : Space)
    rw [smul_add, smul_smul, mul_assoc, mul_inv_cancel₀ hJ₀.ne', mul_one, add_comm]
  · change (2 * Real.pi) • (θ + z.2.1) = (2 * Real.pi) • z.2.1 + (2 * Real.pi) • θ
    rw [smul_add, add_comm]

namespace SeedTaperHistory

variable {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d : ℝ} {r : ℕ} (H : SeedTaperHistory hN hΛ aStar d r)
  {T : SeedTaperTraces H.family.atlas} {M hi ε₀ : ℝ} {hM : 0 < M} {hhi : 0 < hi} {hε₀ : ε₀ < 1}

/-- Corollary 4.4, and Section 6.1: over the sphere and for `start < κ ≤ K` the mixed words through
order two of the layer potential of the seed, in the height, in the angles of period one and along
the rotations divided by `J`, are at most `ε^l` for small `ε`. Here `J ≥ 1` and `c J` is the radius
of the sphere for some `0 < c ≤ 1`, the gap of the traces is at most `D`, `hi > 3`, `ε₀ > 0` and `l
+ 3 < M₁ / D`. The function is extended to be constant along the rays. -/
theorem exists_seedInnerFinal_layer_word_le (hs : T.Small M hi ε₀ hM hhi hε₀)
    {w : {k // H.family.atlas.eps (H.family.atlas.base k) ≤ ε₀} → Lift → ℝ}
    (hw : (H.family.atlas.layer M hi ε₀ hM hhi hε₀).Good w) {D M₁ : ℝ} (hD : 0 < D) (hM₁ : 0 < M₁)
    (hΓ : ∀ k, ∀ q ∈ H.family.atlas.dom k, T.gap k q ≤ D) (hhi₃ : 3 < hi) (hpos : 0 < ε₀) {l : ℕ}
    (hl : (l : ℝ) + 3 < M₁ / D) :
    ∃ η > (0 : ℝ), ∀ u : H.Index, u.eps < η → ∀ {c J : ℝ}, 0 < c → c ≤ 1 → 1 ≤ J → c * J = u.radius →
      ∀ {κ : ℝ}, u.start < κ → κ ≤ radialCut u.eps → ∀ (θ : Angles) (y : UnitSphere),
        ∀ v : List MixedLetter, v.length ≤ 2 → |dampingAmbientWord J (fun z : Phys ↦
          seedSourceCover (hs.seedSourceLayer hw M₁ u) (z.2.1, z.1, z.2.2)) v (κ, (θ, (y : Space)))| ≤
            u.eps ^ l := by
  obtain ⟨C, hC, η, hη, h⟩ := hs.exists_seedInnerFinal_layer_jets hw hD hM₁ hΓ hhi₃ hpos hl
  obtain ⟨C', hC', h'⟩ := exists_seedInnerFinal_word_le
  refine ⟨min η (1 / (C' * C + 1)), lt_min hη (by positivity), fun u hu c J hc₀ hc₁ hJ hJu κ hκ hκK θ y v hv ↦ ?_⟩
  have hε : 0 < u.eps := u.eps_pos
  have hε₁ : u.eps ≤ 1 := (H.scales u).eps_le_one
  have hJ₀ : 0 < J := one_pos.trans_le hJ
  have hR : 1 ≤ u.radius / u.eps := by
    rw [le_div_iff₀ hε, one_mul]
    exact hε₁.trans (H.packet u).radius_ge_one
  have h₁ := h u (hu.trans_le (min_le_left _ _)) (R := u.radius / u.eps) (K' := radialCut u.eps)
    hR (div_mul_cancel₀ _ hε.ne')
  have h₂ := H.seedSource_layer_jet h₁ hκ hκK y ((2 * Real.pi) • θ)
  rw [← hJu] at h₂
  obtain ⟨hF, hword⟩ := h' hc₀ hc₁ hJ h₂
  -- The function depends on the direction of the position only.
  have h₃ := raySeedJets_word_unit (hF.of_le (by simp) : ContDiffAt ℝ (2 : ℕ) _ _) J hv
  have h₄ : (fun z : Phys ↦ seedSourceCover (hs.seedSourceLayer hw M₁ u) (z.2.1, z.1, z.2.2)) =
      fun z : Phys ↦ (fun z : Phys ↦ hs.seedSourceLayer hw M₁ u ((2 * Real.pi) • z.2.1, z.1,
        (c * J)⁻¹ • (c * J) • z.2.2)) (z.1, (z.2.1, (sphereNormalize z.2.2 : Space))) := by
    funext z
    beta_reduce
    rw [smul_smul, inv_mul_cancel₀ (mul_pos hc₀ hJ₀).ne', one_smul]
    rfl
  rw [h₄]
  refine (congrArg abs h₃).trans_le ((hword v hv).trans ?_)
  have h₅ : u.eps * (C' * C + 1) ≤ 1 :=
    (le_div_iff₀ (by positivity)).mp (hu.le.trans (min_le_right _ _))
  have h₆ : C' * C * u.eps ≤ 1 := by linarith only [h₅, hε]
  calc C' * (C * u.eps ^ l * u.eps ^ 2) = C' * C * u.eps * u.eps * u.eps ^ l := by ring
    _ ≤ 1 * 1 * u.eps ^ l := by gcongr
    _ = _ := by ring

end SeedTaperHistory

end NLW
