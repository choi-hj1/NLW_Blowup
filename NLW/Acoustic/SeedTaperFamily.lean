module

public import NLW.Acoustic.SeedTaperHistory
public import NLW.Acoustic.SeedTaperPatch
public import NLW.Angular.InwardActualTrace
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The packets of a history and its fast coefficients

Section 3.4, (3.30). The packets of an inward history form a packet family in the sense of the layer
construction. The fast coefficients, in the scaled variable `x = (κ - 1)/ε`, belong to the class of
the slices `|x| < 2`, the coefficients of order at least two after multiplication by a power of `ε`.
The orders are at most `r + 2`.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

open SlowProfile InwardSequenceStage

local notation "Angles" => ℝ × ℝ
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)

namespace SeedTaperIndex

variable {ℓ ε₀ d : ℝ} {u : SeedTaperIndex ℓ ε₀}

theorem Scales.eps_small (h : u.Scales d) : 20 * u.eps ≤ u.eps ^ (1 / 8 : ℝ) := by
  have he := u.eps_pos
  have h1 : u.eps ^ (1 / 256 : ℝ) ≤ 1 / 20 := by
    have h2 : (u.eps ^ (1 / 256 : ℝ))⁻¹ = u.packetScale := by
      rw [← Real.rpow_neg he.le, packetScale]
      norm_num
    have h3 := h.twenty_le
    rw [← h2] at h3
    have h4 := inv_anti₀ (by norm_num : (0 : ℝ) < 20) h3
    rwa [inv_inv, inv_eq_one_div] at h4
  have h2 : u.eps ^ (7 / 8 : ℝ) ≤ u.eps ^ (1 / 256 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge he h.eps_le_one (by norm_num)
  have h3 : u.eps = u.eps ^ (1 / 8 : ℝ) * u.eps ^ (7 / 8 : ℝ) := by
    rw [← Real.rpow_add he]
    norm_num
  have h4 : 0 < u.eps ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos he _
  have h5 := mul_le_mul_of_nonneg_left (h2.trans h1) h4.le
  rw [← h3] at h5
  linarith only [h5]

theorem Scales.start_le (h : u.Scales d) : u.start ≤ 1 - 20 * u.eps := by
  have h1 := h.eps_small
  unfold start
  linarith only [h1]

theorem Scales.eps_le (h : u.Scales d) : u.eps ≤ 1 / 20 := by
  have h1 := h.eps_small
  have h2 : u.eps ^ (1 / 8 : ℝ) ≤ 1 := Real.rpow_le_one u.eps_pos.le h.eps_le_one (by norm_num)
  linarith only [h1, h2]

theorem Scales.radius_pos (h : u.Scales d) : 0 < u.radius := by
  have h1 := h.packet_le
  have h2 := h.loss_le
  have h3 := h.twenty_le
  linarith only [h1, h2, h3]

theorem Scales.packet_mul_le (h : u.Scales d) : 120 * u.packetScale ≤ u.radius :=
  h.packet_le.trans h.loss_le

theorem Scales.packet_sq_le (h : u.Scales d) : u.packetScale ^ 2 ≤ u.eps * u.radius ^ 2 := by
  have he := u.eps_pos
  have hJ := h.radius_pos
  have h1 : u.packetScale ^ 2 ≤ u.eps⁻¹ := by
    rw [packetScale, ← Real.rpow_natCast, ← Real.rpow_mul he.le, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_ge he h.eps_le_one (by norm_num)
  have h2 := h.radius_large
  rw [div_le_iff₀ (by positivity)] at h2
  have h3 : u.eps ^ 2 ≤ 1 / 4 := by
    have h4 := pow_le_pow_left₀ he.le h.eps_le 2
    norm_num at h4 ⊢
    linarith only [h4]
  have h5 : 1 ≤ u.eps ^ 2 * u.radius ^ 2 := by
    have h6 : u.eps ^ 4 * (4 * u.radius ^ 2) = 4 * u.eps ^ 2 * (u.eps ^ 2 * u.radius ^ 2) := by
      ring
    rw [h6] at h2
    have h7 : 4 * u.eps ^ 2 * (u.eps ^ 2 * u.radius ^ 2) ≤ 1 * (u.eps ^ 2 * u.radius ^ 2) :=
      mul_le_mul_of_nonneg_right (by linarith only [h3]) (by positivity)
    linarith only [h2, h7]
  refine h1.trans ?_
  rw [inv_le_iff_one_le_mul₀ he]
  calc (1 : ℝ) ≤ u.eps ^ 2 * u.radius ^ 2 := h5
    _ = u.eps * u.radius ^ 2 * u.eps := by ring

/-- The loss of a coefficient of order `m ≥ 2` is paid for by `ε^(m-1)`. -/
theorem Scales.pow_mul_loss_le (h : u.Scales d) {m : ℕ} (hm : 2 ≤ m) :
    u.eps ^ (m - 1) * u.lossScale ^ (8 * m) ≤ 1 := by
  have he := u.eps_pos
  rw [lossScale, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul he.le,
    ← Real.rpow_add he]
  refine Real.rpow_le_one he.le h.eps_le_one ?_
  have h1 : (2 : ℝ) ≤ m := Nat.ofNat_le_cast.mpr hm
  rw [Nat.cast_sub (by omega), Nat.cast_mul]
  push_cast
  linarith only [h1]

end SeedTaperIndex

namespace SeedTaperHistory

variable {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d : ℝ} {r : ℕ}
  (H : SeedTaperHistory hN hΛ aStar d r)

/-- The packets of a history. -/
@[expose] def family : SeedTaperPacketFamily H.Index N Λ aStar where
  J u := u.radius
  D u := u.packetScale
  d _ := d
  eps u := u.eps
  packet := H.packet
  D_ge u := (H.scales u).twenty_le
  J_ge u := by
    have h1 := (H.scales u).packet_mul_le
    have h2 := (H.scales u).twenty_le
    linarith only [h1, h2]
  D_sq_le u := (H.scales u).packet_sq_le
  eps_pos u := u.eps_pos
  eps_le_one u := (H.scales u).eps_le_one
  N_pos := hN

theorem family_wide (u : H.Index) : 12 * H.family.D u ≤ H.family.J u := by
  have h1 := (H.scales u).packet_mul_le
  have h2 := (H.scales u).twenty_le
  change 12 * u.packetScale ≤ u.radius
  linarith only [h1, h2]

/-- The null heights `1 + ε x` with `|x| < 2` are inside the inward slab. -/
theorem slab_mem {k : H.family.ChartIndex} {q : Lift} (hq : q ∈ H.family.atlas.dom k) :
    k.1.start < 1 + k.1.eps * q.1.1 ∧ 1 + k.1.eps * q.1.1 ≤ 2 ∧
      1 / 2 ≤ 1 + k.1.eps * q.1.1 := by
  have h1 : -2 < q.1.1 := hq.1.1.1
  have h2 : q.1.1 < 2 := hq.1.1.2
  have he := k.1.eps_pos
  have h3 := (H.scales k.1).start_le
  have h4 := (H.scales k.1).eps_le
  have h5 := mul_lt_mul_of_pos_left h1 he
  have h6 := mul_lt_mul_of_pos_left h2 he
  exact ⟨by linarith only [h3, h5, he], by linarith only [h4, h6], by linarith only [h4, h5]⟩

/-- The fast coefficient of order `m` of the last stage in a packet chart, in the
scaled variable `x = (κ - 1)/ε`. -/
@[expose] def fastPart (m : ℕ) (u : H.Index) (k : Fin (H.packet u).count) (q : Lift) : ℝ :=
  fastTrace H.packet (incidentLabels hN hΛ).d (u := u) (H.stage u r) k m
    ((1 + u.eps * q.1.1, q.1.1), (q.1.2, q.2))

private theorem latticeReconstruct_add_period (d₀ : ℕ) (f : WaveLattice → ℂ) (θ : Angles) (x : ℝ)
    (m : ℤ × ℤ) : latticeReconstruct d₀ f
      (θ.1 + m.1 * (2 * Real.pi), θ.2 + m.2 * (2 * Real.pi)) x = latticeReconstruct d₀ f θ x := by
  unfold latticeReconstruct
  refine congrArg (latticeSeries f) (funext fun q ↦ ?_)
  unfold latticeChar
  have h1 : (((q.1.1 : ℝ) * (θ.1 + m.1 * (2 * Real.pi)) + (q.1.2 : ℝ) *
      (θ.2 + m.2 * (2 * Real.pi)) - quadValue q.2 / (d₀ : ℝ) * x : ℝ) : ℂ) * Complex.I =
      (((q.1.1 : ℝ) * θ.1 + (q.1.2 : ℝ) * θ.2 - quadValue q.2 / (d₀ : ℝ) * x : ℝ) : ℂ) *
        Complex.I + ((q.1.1 * m.1 + q.1.2 * m.2 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  exact (congrArg Complex.exp h1).trans (Complex.exp_periodic.int_mul _ _)

private def fastCLM (e : ℝ) : Lift →L[ℝ] InwardTracePoint :=
  let X := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp
    (ContinuousLinearMap.fst ℝ (ℝ × (ℝ × ℝ)) (ℝ × ℝ))
  ((e • X).prod X).prod (((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
    (ContinuousLinearMap.fst ℝ (ℝ × (ℝ × ℝ)) (ℝ × ℝ))).prod
      (ContinuousLinearMap.snd ℝ (ℝ × (ℝ × ℝ)) (ℝ × ℝ)))

private theorem norm_fastCLM_le {e : ℝ} (he : 0 ≤ e) (he₁ : e ≤ 1) : ‖fastCLM e‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q ↦ ?_
  rw [one_mul]
  have h1 : ‖q.1.1‖ ≤ ‖q‖ := (norm_fst_le q.1).trans (norm_fst_le q)
  refine max_le (max_le ?_ h1) (max_le ((norm_snd_le q.1).trans (norm_fst_le q)) (norm_snd_le q))
  change ‖e * q.1.1‖ ≤ _
  rw [norm_mul, Real.norm_of_nonneg he]
  exact (mul_le_of_le_one_left (norm_nonneg _) he₁).trans h1

private def fastFun (m : ℕ) : H.family.ChartIndex → InwardTracePoint → ℝ
  | ⟨u, .inl k⟩ => fun z ↦ u.eps ^ (m - 1) *
      fastTrace H.packet (incidentLabels hN hΛ).d (u := u) (H.stage u r) k m z
  | ⟨_, .inr _⟩ => fun _ ↦ 0

private theorem fastCLM_add (e : ℝ) (q : Lift) :
    fastCLM e q + ((1, 0), 0) = ((1 + e * q.1.1, q.1.1), (q.1.2, q.2)) :=
  Prod.ext (Prod.ext (add_comm _ _) (add_zero _)) (add_zero _)

private theorem fast_mem {k : H.family.ChartIndex} {q : Lift} (hq : q ∈ H.family.atlas.dom k) :
    ((Ici k.1.start ×ˢ (univ : Set ℝ)) ×ˢ (univ : Set InwardTraceParameters)) ∈
      𝓝 (fastCLM k.1.eps q + ((1, 0), 0)) := by
  rw [fastCLM_add]
  exact prod_mem_nhds (prod_mem_nhds (Ici_mem_nhds (H.slab_mem hq).1) univ_mem) univ_mem

private theorem uniqueDiffOn_axial (a : ℝ) : UniqueDiffOn ℝ
    ((Ici a ×ˢ (univ : Set ℝ)) ×ˢ (univ : Set InwardTraceParameters)) :=
  ((uniqueDiffOn_Ici a).prod uniqueDiffOn_univ).prod uniqueDiffOn_univ

/-- The bounds of the independent fast functions. -/
private theorem exists_fastFun_bound {m : ℕ} (hm : m ≤ r + 2) :
    ∃ C : ℕ → ℝ, (∀ n, 0 ≤ C n) ∧ ∀ k, ∀ q ∈ H.family.atlas.dom k,
      ContDiffAt ℝ ∞ (H.fastFun m k) (fastCLM k.1.eps q + ((1, 0), 0)) ∧ ∀ n,
        ‖iteratedFDeriv ℝ n (H.fastFun m k) (fastCLM k.1.eps q + ((1, 0), 0))‖ ≤ C n := by
  obtain ⟨hsm, hjet⟩ := exists_uniform_fastTrace_sharp_jet_bound (P := H.packet) (S := H.stage)
    (ε := fun u : H.Index ↦ u.eps) (M := r)
    (fun n j b s ↦ (H.weighted n j b s).imp fun _ h ↦ ⟨h.1, h.2.1⟩) H.sharp_fast
    (fun u ↦ u.eps_pos) (incidentLabels hN hΛ)
  choose C hC hb using hjet
  refine ⟨C, hC, fun k q hq ↦ ?_⟩
  have hmem := H.fast_mem hq
  obtain ⟨u, k | e⟩ := k
  · have h2 := (hsm r le_rfl u k m hm).contDiffAt hmem
    refine ⟨contDiffAt_const.mul h2, fun n ↦ ?_⟩
    have h1 := hb n r le_rfl u k m hm _ (mem_of_mem_nhds hmem) (by
      rw [fastCLM_add]
      exact (H.slab_mem hq).2.1)
    rw [iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_axial _) (h2.of_le (by simp))
      (mem_of_mem_nhds hmem)] at h1
    have he : 0 ≤ u.eps ^ (m - 1) := pow_nonneg u.eps_pos.le _
    let F := fastTrace H.packet (incidentLabels hN hΛ).d (u := u) (H.stage u r) k m
    have h3 : iteratedFDeriv ℝ n (u.eps ^ (m - 1) • F) (fastCLM u.eps q + ((1, 0), 0)) =
        u.eps ^ (m - 1) • iteratedFDeriv ℝ n F (fastCLM u.eps q + ((1, 0), 0)) :=
      iteratedFDeriv_const_smul_apply (h2.of_le (by simp))
    change ‖iteratedFDeriv ℝ n (u.eps ^ (m - 1) • F) (fastCLM u.eps q + ((1, 0), 0))‖ ≤ C n
    rw [h3, norm_smul, Real.norm_of_nonneg he]
    refine (mul_le_mul_of_nonneg_left h1 he).trans ?_
    rw [mul_left_comm]
    refine mul_le_of_le_one_right (hC n) ?_
    split_ifs with hm1
    · rw [mul_one]
      exact pow_le_one₀ u.eps_pos.le (H.scales u).eps_le_one
    · exact (H.scales u).pow_mul_loss_le (by omega)
  · refine ⟨contDiffAt_const, fun n ↦ ?_⟩
    change ‖iteratedFDeriv ℝ n (fun _ : InwardTracePoint ↦ (0 : ℝ)) _‖ ≤ C n
    rw [iteratedFDeriv_fun_zero]
    exact norm_zero.trans_le (hC n)

private theorem fastFun_period (m : ℕ) (k : H.family.ChartIndex) (z : ℝ × (ℝ × ℝ)) (s t : ℝ)
    (j : ℤ × ℤ) : H.fastFun m k (fastCLM k.1.eps (z, (s + j.1 * (2 * Real.pi),
      t + j.2 * (2 * Real.pi))) + ((1, 0), 0)) =
        H.fastFun m k (fastCLM k.1.eps (z, (s, t)) + ((1, 0), 0)) := by
  rw [fastCLM_add, fastCLM_add]
  obtain ⟨u, k | e⟩ := k
  · exact congrArg (fun w : ℂ ↦ u.eps ^ (m - 1) * w.re)
      (latticeReconstruct_add_period (incidentLabels hN hΛ).d
        (((H.stage u r).fast () k m).representative (1 + u.eps * z.1, z.2)) (s, t) z.1 j)
  · rfl

/-- (3.30) for the fast part near `κ = 1`: the fast coefficient of order `m ≤ r + 2`, multiplied by
`ε^(m-1)` when `m ≥ 2`, belongs to the class of the slices `|x| < 2`. -/
theorem fastPart_class {m : ℕ} (hm : m ≤ r + 2) :
    SeedTaperClass H.family.atlas.toSeedTaperWindow
      (H.family.onPackets fun u k q ↦ u.eps ^ (m - 1) * H.fastPart m u k q) := by
  obtain ⟨C, hC, hb⟩ := H.exists_fastFun_bound hm
  have hp₁ : ∀ k, ∀ z ∈ H.family.atlas.slab k, ∀ t, Function.Periodic
      (fun s ↦ H.fastFun m k (fastCLM k.1.eps (z, (s, t)) + ((1, 0), 0))) (2 * Real.pi) := by
    intro k z _ t s
    have h1 := H.fastFun_period m k z s t (1, 0)
    simp only [Int.cast_one, one_mul, Int.cast_zero, zero_mul, add_zero] at h1
    exact h1
  have hp₂ : ∀ k, ∀ z ∈ H.family.atlas.slab k, ∀ s, Function.Periodic
      (fun t ↦ H.fastFun m k (fastCLM k.1.eps (z, (s, t)) + ((1, 0), 0))) (2 * Real.pi) := by
    intro k z _ s t
    have h1 := H.fastFun_period m k z s t (0, 1)
    simp only [Int.cast_one, one_mul, Int.cast_zero, zero_mul, add_zero] at h1
    exact h1
  have h := seedTaperClass_of_affine (W := H.family.atlas.toSeedTaperWindow)
    (fun k : H.family.ChartIndex ↦ fastCLM k.1.eps)
    (fun k ↦ norm_fastCLM_le k.1.eps_pos.le (H.scales k.1).eps_le_one)
    (fun _ ↦ ((1, 0), 0)) (f := H.fastFun m) (fun k q hq ↦ (hb k q hq).1) hC
    (fun k q hq ↦ (hb k q hq).2) hp₁ hp₂
  refine h.congr fun k q _ ↦ ?_
  beta_reduce
  rw [fastCLM_add]
  obtain ⟨u, k | e⟩ := k
  · rfl
  · rfl

end SeedTaperHistory

end NLW
