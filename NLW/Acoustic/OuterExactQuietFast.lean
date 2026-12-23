module

public import NLW.Acoustic.OuterExactQuietWindow
public import NLW.Acoustic.SeedTaperInwardWave
import all NLW.Acoustic.SeedTaperFamily
import NLW.Angular.InwardPacketExteriorSign
import NLW.Angular.InwardVaryTrace
import NLW.Angular.InwardHistoryStart
import NLW.Acoustic.SeedTaperParts
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The fast coefficients of the inward potential away from the packets

Proposition 3.9(iii) and its proof in Section 3.5. Near `κ = 1` the fast coefficients of an inward
history are smaller than all powers of `ε`, with all derivatives, at the chart positions away from
the support of the envelope.
-/

public section

noncomputable section

open Filter Set Metric
open scoped ContDiff Topology

namespace NLW

open SlowProfile InwardSequenceStage

local notation "Angles" => ℝ × ℝ
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)

namespace SeedTaperHistory

variable {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d : ℝ} {r : ℕ}
  (H : SeedTaperHistory hN hΛ aStar d r)

/-- The rapid decay of the seminorms of the fast coefficients at distance one from the envelope. -/
private theorem exists_jetSeminorm_le : ∃ δ > (0 : ℝ), ∀ (n j : ℕ) (A : ℝ), ∃ C ≥ (0 : ℝ), ∀ u : H.Index,
    u.eps ≤ δ → ∀ k m, ∀ z : profileDomain u.start, |z.val.1 - 1| ≤ u.eps ^ (1 / 8 : ℝ) →
      (1 : ℝ) ≤ infDist z.val.2 (tsupport ((H.packet u).envelope k)) →
        ((H.stage u r).fast () k m).jetSeminorm n j z ≤ C * u.eps ^ A := by
  have hgb (u : H.Index) := inward_packet_history_scale_bounds (by norm_num : (1 : ℝ) ≤ 20)
    (H.scales u).twenty_le (H.scales u).packet_le (H.scales u).loss_le
  obtain ⟨δ, hδ, _, hrapid⟩ := History.exists_uniform_exterior_fast_jets_le_rpow_of_half_lt
    (ν := H.Index) (ι := Unit) (ε := SeedTaperIndex.eps) (M := r) (σ := 1) (by norm_num)
    hN hΛ (fun u (_ : Unit) ↦ H.packet u) H.history (fun u ↦ u.eps_pos) (fun u ↦ (H.scales u).eps_le_one)
    (fun _ ↦ H.coeff_zero) (fun _ ↦ H.coeff_rec)
    (fun u _ ↦ H.forcing u) (fun u _ ↦ H.quarter u) (fun u _ ↦ (hgb u).1) (fun u _ ↦ (hgb u).2.1)
    (fun u _ ↦ H.heat u) (fun u ha ↦ by
      obtain ⟨hR, he⟩ := H.initial_stage u
      exact ⟨fun _ k ↦ hR k, he⟩)
    (fun u _ ↦ (hgb u).2.2) (fun u _ ↦ le_rfl) (fun n j s ↦ by
      obtain ⟨B, hB, hb, -⟩ := H.weighted n j 0 s
      exact ⟨B, hB, fun u r hr _ k m hm z _ _ ↦ hb r hr u k m hm n le_rfl j le_rfl z⟩)
  refine ⟨δ, hδ, fun n j A ↦ ?_⟩
  obtain ⟨C, hC, hb⟩ := hrapid n j 0 0 A
  refine ⟨C, hC, fun u hu k m z ht hz ↦ ?_⟩
  have h := hb u hu r le_rfl () k m z ht hz
  have h₀ : profileSlowWeight (tsupport ((H.packet u).envelope k)) 0 0 z.val = 1 := by
    rw [profileSlowWeight, pow_zero, pow_zero, one_mul]
  exact (one_mul _).symm.trans_le ((congrArg (· * _) h₀).symm.trans_le h)

/-- The jets of the independent fast functions at the points of the quiet window. -/
private theorem exists_fastFun_quiet_bound (hd : 0 < d) : ∃ δ > (0 : ℝ), ∀ m ≤ r + 2, ∀ A n : ℕ,
    ∃ C ≥ (0 : ℝ), ∀ k : H.family.OuterExactQuietIndex δ,
      ∀ q ∈ (H.family.outerExactQuietWindow δ).dom k,
        ‖iteratedFDeriv ℝ n (H.fastFun m k.1.1) (fastCLM k.1.1.1.eps q + ((1, 0), 0))‖ ≤
          C * k.1.1.1.eps ^ A := by
  obtain ⟨δ, hδ, hrapid⟩ := H.exists_jetSeminorm_le
  refine ⟨δ, hδ, fun m hm A n ↦ ?_⟩
  choose C hC hb using fun i : ℕ ↦ hrapid i (n - i) A
  let W := ∑ i ∈ Finset.range (n + 1), ((n.choose i : ℝ) * 3 ^ (n - i)) * C i
  have hW : 0 ≤ W := Finset.sum_nonneg fun i _ ↦ mul_nonneg (by positivity) (hC i)
  refine ⟨W, hW, fun k q hq ↦ ?_⟩
  have hmem := H.fast_mem (SeedTaperPacketFamily.outerExactQuiet_dom hq)
  have hslab := H.slab_mem (SeedTaperPacketFamily.outerExactQuiet_dom hq)
  have hpos := SeedTaperPacketFamily.outerExactQuiet_pos hq
  have hε := k.2.1
  obtain ⟨⟨⟨u, k | e⟩, c⟩, hc⟩ := k
  · have he : 0 < u.eps := u.eps_pos
    let F := fastTrace H.packet (incidentLabels hN hΛ).d (u := u) (H.stage u r) k m
    have hrap : RapidProfile u.start univ ((H.stage u r).fast () k m).representative :=
      ((H.history u).bounds r le_rfl).rapid_sphere_fast (H.packet u) (H.stage u r)
        ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans (H.start_mem u).1) k hm
    obtain ⟨hsm, hjet⟩ :=
      hrap.contDiffOn_and_norm_iteratedFDerivWithin_inward_reconstruct (incidentLabels hN hΛ).d
    have h₁ : ContDiffAt ℝ ∞ F (fastCLM u.eps q + ((1, 0), 0)) := hsm.contDiffAt hmem
    have hs : (Ici u.start ×ˢ (univ : Set ℝ)) ×ˢ (univ : Set InwardTraceParameters) ∈
        𝓝 (fastCLM u.eps q + ((1, 0), 0)) := hmem
    have h₂ := hjet n (fastCLM u.eps q + ((1, 0), 0)) (mem_of_mem_nhds hs)
    change ‖iteratedFDerivWithin ℝ n F ((Ici u.start ×ˢ (univ : Set ℝ)) ×ˢ
      (univ : Set InwardTraceParameters)) (fastCLM u.eps q + ((1, 0), 0))‖ ≤ _ at h₂
    rw [iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_axial _) (h₁.of_le (by simp))
      (mem_of_mem_nhds hs)] at h₂
    have hx : |(1 + u.eps * q.1.1) - 1| ≤ u.eps ^ (1 / 8 : ℝ) := by
      have h₃ : -2 < q.1.1 := hq.1.1.1
      have h₄ : q.1.1 < 2 := hq.1.1.2
      have h₅ := (H.scales u).start_le
      have h₆ : u.start = 1 - u.eps ^ (1 / 8 : ℝ) := rfl
      have h₇ := mul_lt_mul_of_pos_left h₃ he
      have h₈ := mul_lt_mul_of_pos_left h₄ he
      rw [add_sub_cancel_left, abs_le]
      constructor <;> linarith only [h₅, h₆, h₇, h₈, he]
    have hdist : 1 ≤ infDist q.1.2 (tsupport ((H.packet u).envelope k)) :=
      OuterExactQuietAt.one_le_infDist hpos
        ((H.packet u).outerExactQuiet_tsupport_nonempty hd (H.scales u).d_le k)
    let z : profileDomain u.start := ⟨(1 + u.eps * q.1.1, q.1.2), hslab.1.le, mem_univ _⟩
    have h₉ : ‖iteratedFDeriv ℝ n F (fastCLM u.eps q + ((1, 0), 0))‖ ≤ W * u.eps ^ A := by
      refine h₂.trans ?_
      rw [fastCLM_add]
      change _ ≤ (∑ i ∈ Finset.range (n + 1), ((n.choose i : ℝ) * 3 ^ (n - i)) * C i) * u.eps ^ A
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have h := hb i u hε k m z hx hdist
      rw [Real.rpow_natCast] at h
      exact (mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ (n.choose i : ℝ) * 3 ^ (n - i))).trans_eq
        (mul_assoc _ _ _).symm
    have h₀ : 0 ≤ u.eps ^ (m - 1) := pow_nonneg he.le _
    have h₃ : iteratedFDeriv ℝ n (u.eps ^ (m - 1) • F) (fastCLM u.eps q + ((1, 0), 0)) =
        u.eps ^ (m - 1) • iteratedFDeriv ℝ n F (fastCLM u.eps q + ((1, 0), 0)) :=
      iteratedFDeriv_const_smul_apply (h₁.of_le (by simp))
    change ‖iteratedFDeriv ℝ n (u.eps ^ (m - 1) • F) (fastCLM u.eps q + ((1, 0), 0))‖ ≤ W * u.eps ^ A
    rw [h₃, norm_smul, Real.norm_of_nonneg h₀]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (pow_le_one₀ he.le (H.scales u).eps_le_one)).trans h₉
  · change ‖iteratedFDeriv ℝ n (fun _ : InwardTracePoint ↦ (0 : ℝ)) _‖ ≤ W * u.eps ^ A
    rw [iteratedFDeriv_fun_zero]
    exact norm_zero.trans_le (mul_nonneg hW (pow_nonneg u.eps_pos.le _))

/-- Proposition 3.9(iii), away from the packets: on the quiet window the fast coefficients of the
last stage, of order at most `r + 2`, are smaller than all powers of `ε` with all derivatives. -/
theorem exists_outerExactQuiet_fastPart (hd : 0 < d) : ∃ δ > (0 : ℝ), ∀ m ≤ r + 2,
    H.family.OuterExactQuiet δ fun k ↦ H.family.onPackets (H.fastPart m) k.1.1 := by
  obtain ⟨δ, hδ, hq⟩ := H.exists_fastFun_quiet_bound hd
  refine ⟨δ, hδ, fun m hm A ↦ ?_⟩
  choose C hC hb using hq m hm (A + (m - 1))
  obtain ⟨_, _, hs⟩ := H.exists_fastFun_bound hm
  let c (k : H.family.OuterExactQuietIndex δ) : ℝ := (k.1.1.1.eps ^ (A + (m - 1)))⁻¹
  have h := seedTaperClass_of_affine (W := H.family.outerExactQuietWindow δ)
    (fun k ↦ fastCLM k.1.1.1.eps)
    (fun k ↦ norm_fastCLM_le k.1.1.1.eps_pos.le (H.scales k.1.1.1).eps_le_one)
    (fun _ ↦ ((1, 0), 0)) (f := fun k ↦ c k • H.fastFun m k.1.1)
    (fun k q hq ↦ show ContDiffAt ℝ ∞ (fun y ↦ c k • H.fastFun m k.1.1 y) _ from
      ((hs k.1.1 q (SeedTaperPacketFamily.outerExactQuiet_dom hq)).1).const_smul _) hC
    (fun k q hq n ↦ by
      have he := pow_pos k.1.1.1.eps_pos (A + (m - 1))
      rw [iteratedFDeriv_const_smul_apply
        ((hs k.1.1 q (SeedTaperPacketFamily.outerExactQuiet_dom hq)).1.of_le (by simp)), norm_smul,
        norm_inv, Real.norm_of_nonneg he.le, inv_mul_le_iff₀ he, mul_comm]
      exact hb n k q hq)
    (fun k z _ t s ↦ congrArg (c k * ·) (by
      have h1 := H.fastFun_period m k.1.1 z s t (1, 0)
      simp only [Int.cast_one, one_mul, Int.cast_zero, zero_mul, add_zero] at h1
      exact h1))
    (fun k z _ s t ↦ congrArg (c k * ·) (by
      have h1 := H.fastFun_period m k.1.1 z s t (0, 1)
      simp only [Int.cast_one, one_mul, Int.cast_zero, zero_mul, add_zero] at h1
      exact h1))
  refine h.congr fun k q _ ↦ ?_
  beta_reduce
  rw [fastCLM_add]
  obtain ⟨⟨⟨u, k | e⟩, c'⟩, hc⟩ := k
  · have he := pow_pos u.eps_pos (m - 1)
    change (u.eps ^ A)⁻¹ * H.fastPart m u k q =
      (u.eps ^ (A + (m - 1)))⁻¹ * (u.eps ^ (m - 1) * H.fastPart m u k q)
    rw [pow_add, mul_inv, mul_assoc, inv_mul_cancel_left₀ he.ne']
  · change (u.eps ^ A)⁻¹ * 0 = (u.eps ^ (A + (m - 1)))⁻¹ * 0
    rw [mul_zero, mul_zero]

end SeedTaperHistory

end NLW
