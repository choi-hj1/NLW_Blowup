module

public import NLW.Acoustic.SeedTaperSecond
public import NLW.Acoustic.SeedCutResidual
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The cut source of the interior approximation

Corollary 4.4 and the source in Section 6.1. The source cutoff is one here through `r₁ + 1/4` and
zero from `r₁ + 1` outward. Its product with the change of the residual by the layer is at most a
constant times `ε^a`, for any prescribed `a ≥ 0`, with all derivatives through order `m`, for a
suitable expansion and small `ε`, if the left end `-M' log(1/ε) - 1` of the interval satisfies `m +
a < M'/sup Γ` and `1 + ε speed`, `1 + ε velocity` are at least `1/2`. The region of the second taper
does not matter, because the cutoff vanishes there.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)

theorem seedTaper_sourceCutoff_translate (r₁ r : ℝ) :
    seedSourceCutoff r₁ r = seedSourceCutoff 0 (r - r₁) := by
  unfold seedSourceCutoff
  exact congrArg Real.smoothTransition (by ring)

theorem seedTaperLift_add {lo hi : ℝ} (B h h' : ℝ → ℝ) (κ : ℝ) :
    seedTaperLift lo hi B (fun r ↦ h r + h' r) κ =
      seedTaperLift lo hi B h κ + seedTaperLift lo hi B h' κ := by
  unfold seedTaperLift
  split_ifs
  · rfl
  · exact (add_zero 0).symm

variable {ι K : Type*} {A : SeedTaperAtlas ι K} {C : SeedTaperCoeff A} {g : SeedTaperGraph C}

/-- The source cutoffs at radii depending on the parameters. -/
theorem SeedTaperAtlas.sourceCutoff_good (A : SeedTaperAtlas ι K) (r₁ : ι → ℝ) :
    A.Good fun k q ↦ seedSourceCutoff (r₁ (A.base k)) q.1.1 := by
  refine (Good.translate A (contDiff_seedSourceCutoff 0) (fun n ↦ ?_) r₁).congr
    fun k q _ ↦ seedTaper_sourceCutoff_translate _ _
  obtain ⟨c, -, hc⟩ := exists_bound_seed_source_cutoff n
  exact ⟨c, fun r ↦ hc 0 r n le_rfl⟩

/-- The source cutoff times the change of the residual by the layer. -/
@[expose] def SeedTaperCoeff.cutErr (C : SeedTaperCoeff A) (w : K → Lift → ℝ) (r₁ : ι → ℝ) (k : K)
    (q : Lift) : ℝ := seedSourceCutoff (r₁ (A.base k)) q.1.1 * C.err w k q

/-- Section 4.2: the cut source of the layer. For every order `m` of derivatives and every accuracy
`a` there is an expansion for which the source cutoff times the change of the residual is, for small
`ε`, at most a constant times `ε^a` with all derivatives through order `m` in the scaled null
coordinate, the chart position and the angles, at every point of every chart. The left end of the
atlas is `-M log(1/ε) - 1` with `m + a < M/D`, where `D` bounds `gap`. The position `r₁` of the
cutoffs is arbitrary with `r₁ + 1 < hi`. -/
theorem SeedTaperGraph.exists_cutErr_jet_le {M D a : ℝ} (hD : 0 < D) (hM : 0 < M)
    (hd : ∀ k, ∀ q ∈ A.dom k, 1 / 2 ≤ 1 + A.eps (A.base k) * C.speed k q)
    (hV : ∀ k, ∀ q ∈ A.dom k, 1 / 2 ≤ 1 + A.eps (A.base k) * C.velocity k q)
    (hleft : ∀ i, A.left i = -M * Real.log (A.eps i)⁻¹ - 1)
    (hΓ : ∀ k, ∀ q ∈ A.dom k, C.gap k q ≤ D) (ha : 0 ≤ a) (m : ℕ) (hm : m + a < M / D) :
    ∃ w, A.Good w ∧ ∃ ε₀ > 0,
      (∀ k, A.eps (A.base k) ≤ ε₀ → ∀ q ∈ A.dom k, 1 / 4 ≤ 1 + A.eps (A.base k) * C.velocity k q -
        A.eps (A.base k) ^ 2 * (C.root k q * C.vel (C.leftPot w) k q)) ∧
      ∀ r₁ : ι → ℝ, (∀ i, r₁ i + 1 < A.hi) → ∃ c ≥ (0 : ℝ), ∀ k, A.eps (A.base k) ≤ ε₀ →
        ∀ z : Lift, z.1.2 ∈ A.disk k →
          ContDiffAt ℝ ∞ (A.scaledLift g.height (C.cutErr w r₁) k) z ∧
            LayerMovingJetLE m z (A.scaledLift g.height (C.cutErr w r₁) k)
              (c * A.eps (A.base k) ^ a) := by
  classical
  obtain ⟨w, hw, ε₀, hε₀, hdens, G₁, G₂, hG₁, hG₂, hr₂, hr₀, hsplit⟩ :=
    SeedTaperCoeff.exists_err_split (C := C) hd hV (m + ⌈a⌉₊)
  refine ⟨w, hw, ε₀, hε₀, hdens, fun r₁ hr₁ ↦ ?_⟩
  have hχ := A.sourceCutoff_good r₁
  have hH₁ := hχ.mul hG₁
  have hH₂ := hχ.mul hG₂
  -- The two parts with their supports.
  have hhi (i : ι) : min (A.left i + 3) (r₁ i + 1) < A.hi := (min_le_right _ _).trans_lt (hr₁ i)
  have hz₁ : ∀ k, ∀ q ∈ A.dom k,
      q.1.1 ∉ Icc (A.start k) (min (A.left (A.base k) + 3) (r₁ (A.base k) + 1)) →
        seedSourceCutoff (r₁ (A.base k)) q.1.1 * G₁ k q = 0 := by
    intro k q hq hq'
    rcases lt_or_ge q.1.1 (A.start k) with h | h
    · rw [(hr₀ k q hq h).1, mul_zero]
    · rcases lt_or_ge q.1.1 (A.left (A.base k) + 3) with h1 | h1
      · have h2 : r₁ (A.base k) + 1 ≤ q.1.1 := by
          by_contra! h2
          exact hq' ⟨h, le_min h1.le h2.le⟩
        rw [seed_source_cutoff_eq_zero h2, zero_mul]
      · rw [hr₂ k q hq (by rw [A.start_eq]; linarith only [h1]), mul_zero]
  have hz₂ : ∀ k, ∀ q ∈ A.dom k, q.1.1 ∉ Icc (A.start k) (r₁ (A.base k) + 1) →
      seedSourceCutoff (r₁ (A.base k)) q.1.1 * G₂ k q = 0 := by
    intro k q hq hq'
    rcases lt_or_ge q.1.1 (A.start k) with h | h
    · rw [(hr₀ k q hq h).2, mul_zero]
    · have h2 : r₁ (A.base k) + 1 ≤ q.1.1 := by
        by_contra! h2
        exact hq' ⟨h, h2.le⟩
      rw [seed_source_cutoff_eq_zero h2, zero_mul]
  obtain ⟨c₁, hc₁, h₁⟩ := SeedTaperGraph.exists_trace_jet_le (g := g) hd hH₁
    (r₂ := fun i ↦ min (A.left i + 3) (r₁ i + 1)) hhi hz₁ (p := m + a) (fun b ↦ by
      obtain ⟨c, hc, hsmall⟩ := C.gap_prop.exists_root_mul_wt_le_rpow hD hΓ hM
        (p := m + a) (add_nonneg (Nat.cast_nonneg m) ha) hm (c := 2) zero_le_two b
      refine ⟨c, hc, fun k q hq hqr ↦ hsmall (A.eps_pos _) (A.eps_le_one _) k q hq ?_⟩
      have h3 := hqr.trans (min_le_left _ _)
      rw [hleft] at h3
      linarith only [h3]) m
  obtain ⟨c₂, hc₂, h₂⟩ := SeedTaperGraph.exists_trace_jet_le (g := g) hd hH₂
    (r₂ := fun i ↦ r₁ i + 1) hr₁ hz₂ (p := 0) (fun b ↦ by
      obtain ⟨c, hc, hsmall⟩ := C.gap_prop.exists_root_mul_wt_le b
      refine ⟨c, hc, fun k q hq _ ↦ ?_⟩
      rw [Real.rpow_zero, mul_one]
      exact hsmall k q hq) m
  refine ⟨c₁ + c₂, add_nonneg hc₁ hc₂, fun k hk z hz ↦ ?_⟩
  have he := A.eps_pos (A.base k)
  have he₁ := A.eps_le_one (A.base k)
  have hea : 0 ≤ A.eps (A.base k) ^ a := Real.rpow_nonneg he.le _
  obtain ⟨s₁, j₁⟩ := h₁ 1 k z hz
  obtain ⟨s₂, j₂⟩ := h₂ (m + ⌈a⌉₊ + 2) k z hz
  have hdisk : ∀ᶠ p : Lift in 𝓝 z, p.1.2 ∈ A.disk k :=
    (continuous_fst.snd).continuousAt.eventually ((A.disk_open k).mem_nhds hz)
  have hnear : A.scaledLift g.height (C.cutErr w r₁) k =ᶠ[𝓝 z] fun p ↦
      A.scaledLift g.height (trace (C := C) 1
          fun k q ↦ seedSourceCutoff (r₁ (A.base k)) q.1.1 * G₁ k q) k p +
        A.scaledLift g.height (trace (C := C) (m + ⌈a⌉₊ + 2)
          fun k q ↦ seedSourceCutoff (r₁ (A.base k)) q.1.1 * G₂ k q) k p := by
    filter_upwards [hdisk] with p hp
    have hinj := (SeedTaperAtlas.strictAntiOn_line g.height_good.reg (height_neg (g := g) hd)
      (p := p) hp).injOn
    simp only [SeedTaperAtlas.scaledLift, SeedTaperAtlas.chartLift]
    rw [← seedTaperLift_add]
    refine seedTaperLift_congr (fun _ _ ↦ rfl) (fun r hr ↦ ?_) hinj _
    have hq := SeedTaperAtlas.line_mem (p := p) hp hr
    change seedSourceCutoff _ _ * C.err w k _ = _
    rw [hsplit k hk _ hq]
    simp only [trace, pow_one]
    ring
  refine ⟨(s₁.add s₂).congr_of_eventuallyEq hnear, ?_⟩
  refine ((j₁.seedTaper_add_near s₁ s₂ j₂).seedTaper_congr_near hnear).seedTaper_mono_right ?_
  rw [add_mul]
  have hinv : A.eps (A.base k) ^ m * (A.eps (A.base k))⁻¹ ^ m = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ he.ne', one_pow]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ hc₁) (mul_le_mul_of_nonneg_left ?_ hc₂)
  · rw [Real.rpow_add he, Real.rpow_natCast, pow_one]
    calc
      _ = A.eps (A.base k) * (A.eps (A.base k) ^ m * (A.eps (A.base k))⁻¹ ^ m) *
          A.eps (A.base k) ^ a := by ring
      _ ≤ _ := by
        rw [hinv, mul_one]
        exact mul_le_of_le_one_left hea he₁
  · rw [Real.rpow_zero, mul_one, pow_add, pow_add]
    calc
      _ = A.eps (A.base k) ^ ⌈a⌉₊ * A.eps (A.base k) ^ 2 *
          (A.eps (A.base k) ^ m * (A.eps (A.base k))⁻¹ ^ m) := by ring
      _ ≤ A.eps (A.base k) ^ ⌈a⌉₊ := by
        rw [hinv, mul_one]
        exact mul_le_of_le_one_right (pow_nonneg he.le _) (pow_le_one₀ he.le he₁)
      _ ≤ _ := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_ge he he₁ (Nat.le_ceil a)

/-- Corollary 4.4: on the support of the source cutoff the interior approximation has the residual
of the approximation in the whole layer. So the cut residual of the approximation is the cut
residual of the inward potential minus the cut source of the layer, on every graph of the interval.
This assumes `r₁ + 3 < hi` and that the two velocities are not zero. -/
theorem SeedTaperGraph.cut_model_eq
    (hd : ∀ k, ∀ q ∈ A.dom k, 1 / 2 ≤ 1 + A.eps (A.base k) * C.speed k q) {w : K → Lift → ℝ}
    (hw : A.Good w) {r₁ : ι → ℝ} (hhi : ∀ i, r₁ i + 3 < A.hi) (L : ι → ℝ) {k : K} {q : Lift}
    (hq : q ∈ A.dom k) (hV : 1 + A.eps (A.base k) * C.velocity k q ≠ 0)
    (hu : 1 + A.eps (A.base k) * C.velocity k q -
      A.eps (A.base k) ^ 2 * (C.root k q * C.vel (C.leftPot w) k q) ≠ 0) :
    seedSourceCutoff (r₁ (A.base k)) q.1.1 * A.model L (fun k p ↦ g.inward k p +
        A.chartLift g.height (trace (C := C) 4 (C.seedPot w r₁)) k p) k (g.map k q) =
      seedSourceCutoff (r₁ (A.base k)) q.1.1 * A.model L g.inward k (g.map k q) -
        C.cutErr w r₁ k q := by
  rcases le_or_gt (r₁ (A.base k) + 1) q.1.1 with h | h
  · simp only [SeedTaperCoeff.cutErr, seed_source_cutoff_eq_zero h, zero_mul, sub_zero]
  · have hH := SeedTaperCoeff.seedPot_good (C := C) hw r₁
    obtain ⟨h1, -⟩ := extends_chartLift (g := g) hd hH (r₂ := fun i ↦ r₁ i + 3) hhi
      (fun k q _ hq' ↦ SeedTaperCoeff.seedPot_eq_zero hq') 4
    have hext : g.Extends (C.seedPot w r₁)
        (A.chartLift g.height (trace (C := C) 4 (C.seedPot w r₁))) :=
      ⟨fun k q hq ↦ (h1 k q hq).1, fun k q hq ↦ (h1 k q hq).2⟩
    have hP : C.seedPot w r₁ k =ᶠ[𝓝 q] C.leftPot w k := by
      filter_upwards [(continuous_fst.fst).continuousAt.eventually (gt_mem_nhds h)] with p hp
      rw [SeedTaperCoeff.seedPot, layerTaper_eq_one (le_of_lt hp), one_mul]
    have hv : C.vel (C.seedPot w r₁) k =ᶠ[𝓝 q] C.vel (C.leftPot w) k := by
      filter_upwards [hP, hP.eventuallyEq_nhds] with p hp hp'
      have h4 : seedTaperDir seedTaperNull (C.seedPot w r₁) k p =
          seedTaperDir seedTaperNull (C.leftPot w) k p := DFunLike.congr_fun hp'.fderiv_eq _
      simp only [SeedTaperCoeff.vel, h4, hp]
    have h2 := hext.model_eq hd hH L hq hV (by rwa [hv.self_of_nhds])
    rw [h2, SeedTaperCoeff.raw_congr hv hP, SeedTaperCoeff.cutErr, SeedTaperCoeff.err,
      SeedTaperCoeff.dens, SeedTaperCoeff.dens, hv.self_of_nhds]
    ring

end NLW
