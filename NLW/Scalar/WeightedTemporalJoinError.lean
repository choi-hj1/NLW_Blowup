module

public import NLW.Scalar.TemporalBranchLinearity
public import NLW.Scalar.WeightedTemporalEstimate
public import NLW.Scalar.JoinUniformTemporal

import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! # The weighted temporal branch and the low joining error -/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ComplexConjugate ContDiff ENNReal FourierTransform SchwartzMap Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "ν[" a "]" => (volume.restrict (Ioi a) : Measure ℝ)
local notation "E[" a "]" => Lp ℂ 2 (sourceTailMeasure a)
local notation "dx" => (volume : Measure Space)
local notation "L²" => Lp ℂ 2 dx
local notation "J[" a "]" => jointConjReflection (ν[a])
local notation "I₁" => Option (Fin 3)
local notation "I₂" => Option (Fin 3 ⊕ (Fin 3 × Fin 3))
local notation "lam" => japaneseBracket
local notation "H[" h "," δ "]" => sourceScheduleScale h δ
local notation "castB(" b ")" => (fun i a ↦ ((b i a : ℝ) : ℂ))

/-- The range condition of the exact weighted inverse excludes the negative
reflection eigenspace when the tests are the real physical wave adjoints. -/
theorem weighted_level_wave_inverse_eq_zero_of_reflection_neg
    {A t K : ℕ → ℝ} {h δ C_b a : ℝ}
    (hSchedule : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
    (ht : ∀ i, 0 < t i) (hδ : 0 ≤ δ) (ha : 0 ≤ a)
    {Ω : Set Space} {B : ST → Space} {c V : ST → ℝ} {d : Fin 3 → Fin 3 → ST → ℝ}
    (hB : ContDiff ℝ ∞ B) (hc : ContDiff ℝ ∞ c) (hd : ∀ i j, ContDiff ℝ ∞ (d i j))
    (hV : ContDiff ℝ ∞ V) :
    let adjoint := weightedLevelWaveAdjoint (Ioi a ×ˢ Ω) (V := V) hB hc hd
    let m := fun z ↦ (weightedLevelFrequencyWeight hSchedule t K (100 * δ) h δ C_b z)⁻¹
    let hInt := fun p ↦ (weightedLevelWaveAdjoint_integrable hB hc hd hV hSchedule ht
      (h := h) (K := K) (γ := 100 * δ) (mul_nonneg (by norm_num) hδ) hδ ha (Cb := C_b) p).1
    let hLp := fun p ↦ (weightedLevelWaveAdjoint_integrable hB hc hd hV hSchedule ht
      (h := h) (K := K) (γ := 100 * δ) (mul_nonneg (by norm_num) hδ) hδ ha (Cb := C_b) p).2
    ∀ (G : E[a] →L[ℝ] E[a]),
      (∀ F, G (J[a] F) = J[a] (G F)) →
      (∀ F, G F ∈ (LinearMap.range (weightedLevelTestCoordinate adjoint m hInt hLp)).topologicalClosure) →
      ∀ F : E[a], J[a] F = -F → G F = 0 := by
  intro adjoint m hInt hLp G hG hRange F hF
  exact weighted_level_inverse_eq_zero_of_reflection_neg adjoint m
    (fun z ↦ congrArg Inv.inv (weightedLevelFrequencyWeight_even hSchedule t K (100 * δ) h δ C_b z))
    hInt hLp G hG hRange hF

/-- Construct the exact level inverse for the physical adjoint, retaining
its range, real compact-test identity, and vanishing on the negative eigenspace. -/
theorem exists_weighted_level_wave_inverse
    {A t K D S C hShift : ℕ → ℝ} {h δ Cb a₀ : ℝ}
    (hB : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
    (ha₀ : 0 ≤ a₀)
    (hh : 0 < h) (hh₁ : h < 1) (hδ : 0 < δ)
    (ht : ∀ i, 0 < t i) (hD : ∀ i, 1 ≤ D i) (hK : ∀ i, 0 ≤ K i)
    (hS : ∀ i, 1 ≤ S i) (hShift_pos : ∀ i, 0 < hShift i)
    (hR : ∀ i : ℕ, 4 * (((i + 1 : ℕ) : ℝ) + 1) ^ 2 * C (i + 1) ^ 2 ≤ S i)
    (hA : ∀ i, 4 < A i) (hhalf : ∀ i, A i / 2 ≤ A i - Real.sqrt (A i))
    (hgap : ∀ i, A i + t i + 10 ≤ A (i + 1) - Real.sqrt (A (i + 1)))
    (hzero : (levelReconstructionSum D 0) ^ 2 ≤ levelDelayLog h δ 0)
    (hlog : ∀ i, max (max (K i ^ 16) ((levelReconstructionSum D (i + 1)) ^ 2))
      (max (Real.log (1 / hShift i)) (4 * Real.log (10 ^ 6 * S i))) < levelDelayLog h δ (A i / 2))
    (hcost : ∀ i, S i * Real.sqrt (levelDelayLog h δ (A i)) / A i < (10 ^ 6 : ℝ)⁻¹)
    (Ω : Set Space)
    {B : ST → Space} {c V : ST → ℝ} {d : Fin 3 → Fin 3 → ST → ℝ}
    (hBs : ContDiff ℝ ∞ B) (hc : ContDiff ℝ ∞ c) (hd : ∀ i j, ContDiff ℝ ∞ (d i j))
    (hV : ContDiff ℝ ∞ V) :
    let adjoint := weightedLevelWaveAdjoint (Ioi a₀ ×ˢ Ω) (V := V) hBs hc hd
    let γ := 100 * δ
    let Wplus := weightedLevelFrequencyWeight hB t K γ h δ Cb⁻¹
    let Wminus := weightedLevelFrequencyWeight hB t K γ h δ Cb
    let X := fun (q : ℝ → Space → WithLp 2 (ℂ × ℂ)) (z : ST) ↦
      levelWeightedOutput (levelDelayLog h δ z.1) (fun ξ ↦ Real.log (Wplus (z.1, ξ))) (q z.1) z.2
    let Y := fun (U : ST → ℂ) z ↦ (Wminus z)⁻¹ • U z
    let Vlevel := fun (q : ℕ → ℝ → Space → WithLp 2 (ℂ × ℂ)) j (z : ST) ↦
      Real.exp (-smoothLevel γ (δ / 32) A t j z.1) • (q j z.1 z.2 - q (j + 1) z.1 z.2)
    let hg := fun p ↦ (weightedLevelWaveAdjoint_integrable hBs hc hd hV hB ht
      (h := h) (K := K) (γ := γ) (mul_nonneg (by norm_num) hδ.le) hδ.le ha₀ (Cb := Cb) p).2
    (∀ v : weightedLevelCompactTests (Ioi a₀ ×ˢ Ω),
      let U := weightedLevelTestFourier (adjoint v)
      ∃ (T : ℝ) (q : ℕ → ℝ → Space → WithLp 2 (ℂ × ℂ)),
      0 ≤ T ∧
      (∀ z : ST, (q 0 z.1 z.2).fst =
        japaneseBracket z.2 • weightedLevelTestFourier (v : ST → ℝ) z) ∧
      (∀ a ∉ Icc 0 T, ∀ i, q i a = 0) ∧
      (∀ z : ST, z.1 ∉ Icc 0 T → U z = 0) ∧
      (∀ a i, a < A i - Real.sqrt (A i) → q (i + 1) a = 0) ∧
      (∀ a j, MemLp (q j a) 2 volume) ∧
      (MemLp (X (q 0)) 2 (sourceTailMeasure a₀)) ∧
      (∀ j ≤ delayedLevelCount A hB T, MemLp (Vlevel q j) 2 (sourceTailMeasure a₀)) ∧
      (∀ a j, a ∈ Icc 0 T → j ≤ delayedLevelCount A hB a → 0 < delayedLevelCount A hB a →
        lpNorm (levelBadOutput (levelDelayLog h δ a) (smoothLevel γ (δ / 32) A t j a) (fun ξ ↦ Real.log (Wplus (a, ξ))) (q j a)) 2 volume +
        lpNorm (levelBadOutput (levelDelayLog h δ a) (smoothLevel γ (δ / 32) A t j a) (fun ξ ↦ Real.log (Wplus (a, ξ))) (q (j + 1) a)) 2 volume ≤
        C (delayedLevelCount A hB a) * sourceScheduleScale h δ a ^ 3 *
          (lpNorm (fun ξ ↦ (X (q 0)) (a, ξ)) 2 volume + lpNorm (fun ξ ↦ (Y U) (a, ξ)) 2 volume)) ∧
      (∀ j ≤ delayedLevelCount A hB T,
        (lpNorm (fun z ↦ ((Vlevel q j) z).fst) 2 (sourceTailMeasure a₀) +
        lpNorm (fun z ↦ ((Vlevel q j) z).snd) 2 (sourceTailMeasure a₀)) ^ 2 ≤
        D j ^ 2 * ‖(hg v).toLp (Y U)‖ ^ 2 +
          ∫ a in {a | max j 1 ≤ delayedLevelCount A hB a}, delayedLevelError A S h δ (delayedLevelCount A hB a) a *
            (lpNorm (fun ξ ↦ (X (q 0)) (a, ξ)) 2 volume ^ 2 +
              lpNorm (fun ξ ↦ (Y U) (a, ξ)) 2 volume ^ 2) ∂ν[a₀])) →
    let hAdjoint := fun p ↦ (weightedLevelWaveAdjoint_integrable hBs hc hd hV hB ht
      (h := h) (K := K) (γ := γ) (mul_nonneg (by norm_num) hδ.le) hδ.le ha₀ (Cb := Cb) p).1
    let A₀ := weightedLevelTestCoordinate adjoint (fun z ↦ (Wminus z)⁻¹) hAdjoint hg
    ∃ G : E[a₀] →L[ℝ] E[a₀],
      ‖G‖ ≤ 1 ∧
      (∀ f : E[a₀], J[a₀] f = -f → G f = 0) ∧
      (∀ f, G f ∈ (LinearMap.range A₀).topologicalClosure) ∧
      (∀ f, G (J[a₀] f) = J[a₀] (G f)) ∧
      (∀ f, AEStronglyMeasurable (fun z ↦ (Wminus z)⁻¹ • G f z) (sourceTailMeasure a₀) ∧
        AEStronglyMeasurable (fun z ↦ weightedFourierSourceReciprocal (levelDelayLog h δ) Wplus z • f z)
          (sourceTailMeasure a₀)) ∧
      ∀ (v : weightedLevelCompactTests (Ioi a₀ ×ˢ Ω)) f,
        let lhs := fun z ↦ ((Wminus z)⁻¹ • G f z) *
          conj (weightedLevelTestFourier (adjoint v) z)
        let rhs := fun z ↦ (weightedFourierSourceReciprocal (levelDelayLog h δ) Wplus z • f z) *
          conj (weightedLevelTestFourier (v : ST → ℝ) z)
        Integrable lhs (sourceTailMeasure a₀) ∧ Integrable rhs (sourceTailMeasure a₀) ∧
          (∫ z, (lhs z).re ∂sourceTailMeasure a₀) = ∫ z, (rhs z).re ∂sourceTailMeasure a₀ := by
  intro adjoint γ Wplus Wminus X Y Vlevel hg hLocal hAdjoint A₀
  obtain ⟨G, hn, _, hRange, hComm, hMeas, hPair⟩ :=
    exists_weightedLevelInverse (hB := hB) (γ := γ) ha₀ hh hh₁ hδ ht hD hK hS hShift_pos
      hR hA hhalf hgap hzero hlog hcost Ω adjoint hAdjoint hg hLocal
  exact ⟨G, hn, weighted_level_wave_inverse_eq_zero_of_reflection_neg
    hB ht hδ.le ha₀ hBs hc hd hV G hComm hRange, hRange, hComm, hMeas, hPair⟩

/-- The full source exponent of the joining schedule is measurable. -/
theorem measurable_weighted_join_exponent {A t : ℕ → ℝ} {δ : ℝ}
    (hSchedule : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop) (ht : ∀ i, 0 < t i) :
    Measurable (sourceFullExponent (sourceActiveLevels _ hSchedule)
      (smoothStageIncrement A t δ) (fun x ↦ (100 * δ) * x)) := by
  rw [funext (sourceFullExponent_eq_smoothLevelLimit ht hSchedule (100 * δ) δ)]
  exact (contDiff_smoothLevelLimit (100 * δ) (δ / 32) ht
    (tendsto_atTop_mono (fun i ↦ sub_le_self _ (Real.sqrt_nonneg (A i))) hSchedule)).continuous.measurable

/-- On a nonnegative time tail, the scale is strictly between zero and one
and the source frequency weight is positive. -/
theorem ae_weighted_join_source_pos {A t K : ℕ → ℝ} {h δ C_b a : ℝ}
    (hSchedule : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
    (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 < δ) (ha : 0 ≤ a) :
    ∀ᵐ z ∂sourceTailMeasure a, 0 < sourceScheduleScale h δ z.1 ∧
      sourceScheduleScale h δ z.1 < 1 ∧
      0 < weightedLevelFrequencyWeight hSchedule t K (100 * δ) h δ C_b⁻¹ z := by
  filter_upwards [ae_time_gt_on_late_product volume volume a] with z hz
  have hn : -δ * z.1 < 0 := mul_neg_of_neg_of_pos (neg_neg_of_pos hδ) (ha.trans_lt hz)
  exact ⟨mul_pos hh (Real.exp_pos _),
    (mul_lt_of_lt_one_right hh (Real.exp_lt_one_iff.mpr hn)).trans_le hh₁,
    weightedLevelFrequencyWeight_pos hSchedule t K (100 * δ) h δ C_b⁻¹ z⟩

/-- Encode the full source in the level inverse's weighted source coordinates. -/
@[expose] def weightedTemporalJoinSourceEncode {A t K : ℕ → ℝ} {h δ C_b a : ℝ}
    (hSchedule : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
    (ht : ∀ i, 0 < t i) (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 < δ) (ha : 0 ≤ a)
    (u : E[a]) : E[a] :=
  let H := sourceScheduleScale h δ
  let f := sourceFullExponent (sourceActiveLevels _ hSchedule)
    (smoothStageIncrement A t δ) (fun x ↦ (100 * δ) * x)
  let W := weightedLevelFrequencyWeight hSchedule t K (100 * δ) h δ C_b⁻¹
  let hH : Measurable H := (show Continuous H by unfold H sourceScheduleScale; fun_prop).measurable
  let hf : Measurable f := measurable_weighted_join_exponent hSchedule ht
  let hW : Measurable W := measurable_weightedLevelFrequencyWeight ht hSchedule K (100 * δ) h δ C_b⁻¹
  let hpos := ae_weighted_join_source_pos (t := t) (K := K) (C_b := C_b) hSchedule hh hh₁ hδ ha
  (sourceDecode_lp_rep hH hf hW hpos u).1.1.toLp (sourceX0Profile H W (sourceDecode H f W u))

/-- Transfer the temporal branch from weighted level coordinates to the full
source coordinates, then construct the low error on the common measured tail.
The commutator constant and delay are fixed before the schedule. -/
theorem exists_weighted_temporal_join_error_uniform {h δ C_b M N a₀ : ℝ}
    {Ctemporal : ℝ} (hCtemporal : 0 ≤ Ctemporal) (Ttemporal : ℝ)
    (χ ρ : 𝓢(Space, ℂ)) (hρ : (ρ : Space → ℂ) =ᶠ[𝓝 (0 : Space)] fun _ ↦ 1)
    (hχreal : ∀ x, (χ x).im = 0) (hρeven : Function.Even ρ) (hρreal : ∀ x, (ρ x).im = 0)
    (b₀ : ℕ → ℝ)
    (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 < δ) (hCb : 1 ≤ C_b) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (U₁ : I₁ → ST → ℝ) (U₂ : I₂ → ST → ℝ) (b₁r : I₁ → ℝ → ℝ) (b₂ : I₂ → ℝ → ℝ)
    (hU₁ : ∀ i, Measurable (U₁ i)) (hU₂ : ∀ i, Measurable (U₂ i))
    (hb₁r : ∀ i, Measurable (b₁r i)) (hb₂ : ∀ i, Measurable (b₂ i)) :
    let c₁ := fun (i : I₁) ↦ joinRealCycleDensity (i.elim 0 (fun _ ↦ 1)) (U₁ i) (b₁r i)
    let c₂ := fun (i : I₂) ↦ joinRealCycleDensity
      (i.elim 0 (fun j ↦ j.elim (fun _ ↦ 1) (fun _ ↦ 2))) (U₂ i) (b₂ i)
    let b₁ := fun (i : I₁) a ↦ joinTransportCoefficientScale i * b₁r i a
    ∀ (C : ℕ → ℝ), (∀ n, 0 ≤ C n) →
    (∀ i, ∀ᵐ a ∂ν[a₀],
      Integrable (fun z ↦ ‖z‖ * ‖c₁ i (a, z)‖) ∧ (∫ z, ‖z‖ * ‖c₁ i (a, z)‖) ≤ M) →
    (∀ i, ∀ᵐ a ∂ν[a₀],
      Integrable (fun z ↦ ‖z‖ * ‖c₂ i (a, z)‖) ∧ (∫ z, ‖z‖ * ‖c₂ i (a, z)‖) ≤ M) →
    (∀ i n, ∀ᵐ a ∂ν[a₀], Integrable (fun z ↦ lam z ^ n * ‖c₁ i (a, z)‖) ∧
      (∫ z, lam z ^ n * ‖c₁ i (a, z)‖) ≤ C n * H[h, δ] a ^ (-(((n + 5 : ℕ) : ℝ) / 2))) →
    (∀ i n, ∀ᵐ a ∂ν[a₀], Integrable (fun z ↦ lam z ^ n * ‖c₂ i (a, z)‖) ∧
      (∫ z, lam z ^ n * ‖c₂ i (a, z)‖) ≤ C n * H[h, δ] a ^ (-(((n + 5 : ℕ) : ℝ) / 2))) →
    ∀ (B : Space → ℝ),
    (∀ᵐ a ∂ν[a₀], ∀ᵐ z ∂joinMainShiftMeasure,
      ‖joinMainShiftCoefficient c₁ castB(b₁) none (a, z)‖ + (1 + lam z / 2) *
        ‖joinMainTransportLinear (joinMainShiftCoefficient c₁ castB(b₁)) (a, z)‖ ≤ B z) →
    (∀ n ∈ ({2, 4} : Set ℕ), Integrable (fun z ↦ B z * (2 * lam z) ^ n) joinMainShiftMeasure) →
    (∀ n ∈ ({2, 4} : Set ℕ), (∫ z, B z * (2 * lam z) ^ n ∂joinMainShiftMeasure) ≤ N) →
    ∃ (b : ℕ → ℝ) (T D : ℝ) (hT : 0 ≤ T), (∀ i, b₀ i ≤ b i) ∧ a₀ ≤ T ∧
      1 ≤ Real.log (H[h, δ] T)⁻¹ ∧ 0 ≤ D ∧
      let Ccomm := joinUniformCommConstant χ D Ctemporal
      0 ≤ Ccomm ∧
      ∀ (A t K : ℕ → ℝ) (ht : ∀ i, 0 < t i) (hA : ∀ i, 0 ≤ A i)
        (hB : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop),
      Monotone (fun i ↦ A i - Real.sqrt (A i)) →
      (∀ i, b i ≤ A i - Real.sqrt (A i)) →
      (∀ i, (K i ^ 16 - Real.log h⁻¹) / δ ≤ A i - Real.sqrt (A i)) →
      ∀ a (ha : max T Ttemporal ≤ a),
        let H := H[h, δ]
        let levels := sourceActiveLevels _ hB
        let f := sourceFullExponent levels (smoothStageIncrement A t δ) (fun s ↦ (100 * δ) * s)
        let plus := weightedLevelFrequencyWeight hB t K (100 * δ) h δ C_b⁻¹
        let W := sourceTemporalWeightedProfile hB t K (100 * δ) h δ (2 * C_b)
        let decode := fun u : E[a] ↦ sourceDecode H f plus u
        let enc : E[a] → E[a] := weightedTemporalJoinSourceEncode (K := K) (C_b := C_b)
          hB ht hh hh₁ hδ (hT.trans ((le_max_left _ _).trans ha))
        ∀ (g v : E[a] → ST → ℂ),
        (∀ (r s : ℝ) u w, g (r • u + s • w) =ᵐ[sourceTailMeasure a] r • g u + s • g w) →
        (∀ (r s : ℝ) u w, v (r • u + s • w) =ᵐ[sourceTailMeasure a] r • v u + s • v w) →
        (∀ u : E[a], g (J[a] u) =ᵐ[sourceTailMeasure a] temporalReflect (g u)) →
        (∀ u : E[a], v (J[a] u) =ᵐ[sourceTailMeasure a] temporalReflect (v u)) →
        (∀ u, MemLp (W 0 (g u)) 2 (sourceTailMeasure a) ∧
          MemLp (W 1 (v u)) 2 (sourceTailMeasure a) ∧
          lpNorm (W 0 (g u)) 2 (sourceTailMeasure a) + lpNorm (W 1 (v u)) 2 (sourceTailMeasure a) ≤
            Ctemporal * ‖u‖) →
        ∃ E₁ : E[a] → ST → ℂ,
          (∀ u, Measurable (E₁ u) ∧ E₁ u =ᵐ[sourceTailMeasure a]
            joinLowError χ ρ h δ U₁ U₂ b₁r b₂ (g (enc u)) (v (enc u))) ∧
          (∀ u w, E₁ (u + w) =ᵐ[sourceTailMeasure a] E₁ u + E₁ w) ∧
          (∀ (r : ℝ) u, E₁ (r • u) =ᵐ[sourceTailMeasure a] r • E₁ u) ∧
          (∀ u, MemLp (joinedErrorProfile H f (E₁ u)) 2 (sourceTailMeasure a)) ∧
          (∀ u, lpNorm (joinedErrorProfile H f (E₁ u)) 2 (sourceTailMeasure a) ≤
            (Ccomm * Real.log (H a)⁻¹ ^ (-(3 / 4) : ℝ)) *
              sourceX0 (sourceTailMeasure a) H plus (decode u)) ∧
          (∀ u, joint_hermitian_ae (sourceTailMeasure a) (decode u) →
            joint_hermitian_ae (sourceTailMeasure a) (E₁ u)) := by
  intro c₁ c₂ b₁ C hC hm₁ hm₂ hfull₁ hfull₂ B hcoeff hmoment hbound
  -- Only the value of the temporal constant enters the commutator theorem.
  let terms : Empty → TemporalFourierTerm := Empty.elim
  let B' := Ctemporal / ((1 + Real.sqrt 117936) * 2)
  have hB' : 0 ≤ B' := div_nonneg hCtemporal (by positivity)
  have hConst : joinTemporalConstant ∅ ∅ ∅ terms terms terms B' 0 0 0 = Ctemporal := by
    have hp : (0 : ℝ) < 1 + Real.sqrt 117936 := by positivity
    simp only [joinTemporalConstant, temporalEquationProductsConstant, add_zero,
      mul_zero, Finset.sum_empty, mul_one, B']
    field_simp
  obtain ⟨b, T, D, hb, hT, ha₀, hlog, hD, hcomm, hError⟩ :=
    exists_joinLowError_operator_uniform ∅ ∅ ∅ terms terms terms hB' le_rfl le_rfl le_rfl
      Ttemporal χ ρ hρ hχreal hρeven hρreal b₀ hh hh₁ hδ hCb hM hN
      U₁ U₂ b₁r b₂ hU₁ hU₂ hb₁r hb₂ C hC hm₁ hm₂ hfull₁ hfull₂ B hcoeff hmoment hbound
  simp only [hConst] at hcomm hError
  refine ⟨b, T, D, hT, hb, ha₀, hlog, hD, hcomm, ?_⟩
  intro A t K ht hA hB hmono hb' hdelay a ha H levels f plus W decode enc
    g v hg hv hgr hvr hbound'
  have hH : Measurable H := (show Continuous H by unfold H sourceScheduleScale; fun_prop).measurable
  have hf : Measurable f := measurable_weighted_join_exponent hB ht
  have hplus : Measurable plus := measurable_weightedLevelFrequencyWeight ht hB K (100 * δ) h δ C_b⁻¹
  have hpos := ae_weighted_join_source_pos (t := t) (K := K) (C_b := C_b) hB hh hh₁ hδ
    (hT.trans ((le_max_left _ _).trans ha))
  obtain ⟨hg', hv', hreal, _, _, _, hweighted⟩ :=
    temporal_branch_join_inputs hH hf hplus
      (fun z ↦ weightedLevelFrequencyWeight_even hB t K (100 * δ) h δ C_b⁻¹ z)
      hpos W g v hg hv hgr hvr hbound'
  have hLow := hError A t K ht hA hB hmono hb' hdelay a ha
  rw [backwardSourceMeasure_eq_sourceTailMeasure a,
    ← funext (sourceFullExponent_eq_smoothLevelLimit ht hB (100 * δ) δ)] at hLow
  exact hLow (g ∘ enc) (v ∘ enc) hg' hv' hreal hweighted

/-- Select the actual localized field and weak velocity of the exact level
inverse with a temporal constant fixed before the schedule. -/
theorem exists_weighted_level_temporal_branch_uniform
    {h δ C_b b a₀ B₀ : ℝ} (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 < δ)
    (hCb : 1 ≤ C_b) (ha₀ : 0 ≤ a₀)
    {Ksp Ω : Set Space} (hKsp : IsCompact Ksp)
    {B : ST → Space} {c W₀ : ST → ℝ} {d : Fin 3 → Fin 3 → ST → ℝ}
    (v : Fin 3 → BackwardBesselCoefficientFamily)
    (m : Fin 3 → Fin 3 → BackwardBesselCoefficientFamily)
    {Wconst : ℝ → ℂ} {Vprofile : ℝ → 𝓢(Space, ℂ)} (V₀ : ℝ → ℝ)
    (hWconst : Continuous Wconst) (hVprofile : Continuous Vprofile)
    (hV₀ : Continuous V₀) (hB₀ : 0 ≤ B₀) (hVbound : ∀ x, |V₀ x| ≤ B₀)
    (hB : ContDiff ℝ ∞ B) (hc : ContDiff ℝ ∞ c) (hd : ∀ i j, ContDiff ℝ ∞ (d i j))
    (hW₀ : Measurable W₀)
    (hV : ContDiff ℝ ∞ (fun z : ST ↦ W₀ z +
      (sourceScheduleScale h δ z.1 ^ (2 : ℕ))⁻¹ * V₀ z.1))
    (hmatch : ∀ t i x,
      backwardBesselPhysicalCoefficient ((v i).constant t) ((v i).profile t) x = (B (t, x) i : ℂ))
    (hmatchDeriv : ∀ t i x,
      backwardBesselPhysicalCoefficient ((v i).constantDeriv t) ((v i).profileDeriv t) x =
        ((fderiv ℝ B (t, x) (1, 0)) i : ℂ))
    (hhalf : ∀ t x, c (t, x) =
      (∑ i : Fin 3, fderiv ℝ (fun y ↦ B (t, y) i) x (EuclideanSpace.basisFun (Fin 3) ℝ i)) / 2 - b)
    (hhalfDeriv : ∀ t x, fderiv ℝ c (t, x) (1, 0) =
      (∑ i : Fin 3, fderiv ℝ (fun y ↦ (fderiv ℝ B (t, y) (1, 0)) i) x (EuclideanSpace.basisFun (Fin 3) ℝ i)) / 2)
    (hmetric : ∀ t i j x,
      backwardBesselPhysicalCoefficient ((m j i).constant t) ((m j i).profile t) x =
        (d i j (t, x) : ℂ))
    (hW : ∀ t x, backwardBesselPhysicalCoefficient (Wconst t) (Vprofile t) x = (W₀ (t, x) : ℂ))
    (χ : Space → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (hχΩ : tsupport χ ⊆ Ω)
    {βInf βtInf : Fin 3 → ℝ → ℝ} {dInf : Fin 3 → Fin 3 → ℝ → ℝ} {WInf : ℝ → ℝ}
    (hβ : ∀ i, JoinCoefficientJetBounds Ksp (Ioi a₀) (sourceScheduleScale h δ) 2
      (fun a x ↦ B (a, x) i) (βInf i))
    (hβt : ∀ i, JoinCoefficientJetBounds Ksp (Ioi a₀) (sourceScheduleScale h δ) 1
      (fun a x ↦ (fderiv ℝ B (a, x) (1, 0)) i) (βtInf i))
    (hD : ∀ i j, JoinCoefficientJetBounds Ksp (Ioi a₀) (sourceScheduleScale h δ) 1
      (fun a x ↦ d i j (a, x)) (dInf i j))
    (hPot : JoinCoefficientJetBounds Ksp (Ioi a₀) (sourceScheduleScale h δ) 0
      (fun a x ↦ W₀ (a, x)) WInf) :
    let H : ℝ → ℝ := sourceScheduleScale h δ
    let χ₁ : 𝓢(Space, ℂ) := (hχc.comp_left Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp hχ)
    ∃ (ε : ℕ → ℝ) (aMoment T Ctemporal : ℝ),
      (∀ i, ε i ∈ Ioc (0 : ℝ) 1) ∧ a₀ ≤ aMoment ∧ aMoment ≤ T ∧ 0 ≤ Ctemporal ∧
      (∀ x, T < x → 1 < levelDelayLog h δ x) ∧
    ∀ {A t K : ℕ → ℝ}
      (hSchedule : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop),
      (∀ i, 0 < t i) → (∀ i, 0 ≤ A i) →
      (∀ i, A i + t i + 10 ≤ A (i + 1) - Real.sqrt (A (i + 1))) →
      1 ≤ K 0 → (∀ i, 2 * K i ≤ K (i + 1)) →
      (∀ i x, A i - Real.sqrt (A i) ≤ x →
        K i ≤ Real.log (H x)⁻¹ ^ (1 / 16 : ℝ)) →
      (∀ x > aMoment,
        0 < (sourceActiveLevels (fun i ↦ A i - Real.sqrt (A i)) hSchedule x).card →
        H x ≤ ε (sourceActiveLevels (fun i ↦ A i - Real.sqrt (A i)) hSchedule x).card) →
      ∀ a : ℝ, T ≤ a →
      ∀ (G : E[a] →L[ℝ] E[a]), ‖G‖ ≤ 1 →
      (∀ F : E[a], G (J[a] F) = J[a] (G F)) →
      let Vpot := fun z : ST ↦ W₀ z + (H z.1 ^ (2 : ℕ))⁻¹ * V₀ z.1
      let adjoint := weightedLevelWaveAdjoint (Ioi a ×ˢ Ω) (V := Vpot) hB hc hd
      let Wplus := weightedLevelFrequencyWeight hSchedule t K (100 * δ) h δ C_b⁻¹
      let Wminus := weightedLevelFrequencyWeight hSchedule t K (100 * δ) h δ C_b
      let W := sourceTemporalWeightedProfile hSchedule t K (100 * δ) h δ (2 * C_b)
      let wF := fun (F : E[a]) z ↦ (Wminus z)⁻¹ • G F z
      let w := fun F ↦ jointSpatialSlice (wF F)
      let q := fun (F : E[a]) t ↦ temporalPDECutoff 0 χ₁ (w F t)
      let g := fun F ↦ (temporalPhysicalCutoffCoefficient χ₁).applyCutoff (wF F)
      (∀ F : E[a], J[a] F = -F → G F = 0) →
      (∀ F (p : weightedLevelCompactTests (Ioi a ×ˢ Ω)),
        let l := fun z ↦ wF F z * conj (weightedLevelTestFourier (adjoint p) z)
        let r := fun z ↦ (weightedFourierSourceReciprocal (levelDelayLog h δ) Wplus z • F z) *
          conj (weightedLevelTestFourier (p : ST → ℝ) z)
        Integrable l (sourceTailMeasure a) ∧ Integrable r (sourceTailMeasure a) ∧
        (∫ z, (l z).re ∂sourceTailMeasure a) = ∫ z, (r z).re ∂sourceTailMeasure a) →
      ∃ (u : E[a] → ℝ → L²) (V : E[a] → ST → ℂ),
        (∀ (r s : ℝ) F H, g (r • F + s • H) =ᵐ[sourceTailMeasure a] r • g F + s • g H) ∧
        (∀ (r s : ℝ) F H, V (r • F + s • H) =ᵐ[sourceTailMeasure a] r • V F + s • V H) ∧
        (∀ F, g (J[a] F) =ᵐ[sourceTailMeasure a] temporalReflect (g F)) ∧
        (∀ F, V (J[a] F) =ᵐ[sourceTailMeasure a] temporalReflect (V F)) ∧
        (∀ F : E[a], J[a] F = F → joint_hermitian_ae (sourceTailMeasure a) (g F) ∧
          joint_hermitian_ae (sourceTailMeasure a) (V F)) ∧
        (∀ F : E[a], J[a] F = -F → temporalReflect (g F) =ᵐ[sourceTailMeasure a] -g F ∧ temporalReflect (V F) =ᵐ[sourceTailMeasure a] -V F) ∧
        ∀ F, Measurable (V F) ∧
          (∀ᵐ x ∂ν[a], q F x =ᵐ[dx] fun ξ ↦ g F (x, ξ)) ∧
          (∀ᵐ x ∂ν[a], u F x =ᵐ[dx] fun ξ ↦ (japaneseBracket ξ ^ (2 : ℕ))⁻¹ • V F (x, ξ)) ∧
          (∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioi a →
            (∫ x, deriv φ x • backwardBesselLower 2 (q F x)) = -(∫ x, φ x • u F x)) ∧
          MemLp (W 0 (g F)) 2 (sourceTailMeasure a) ∧ MemLp (W 1 (V F)) 2 (sourceTailMeasure a) ∧
          lpNorm (W 0 (g F)) 2 (sourceTailMeasure a) + lpNorm (W 1 (V F)) 2 (sourceTailMeasure a) ≤ Ctemporal * ‖F‖ := by
  intro H χ₁
  obtain ⟨ε, aMoment, T, Ctemporal, hε, h₀, hT, hC, hlog, hLate⟩ :=
    exists_weighted_level_temporal_estimate hh hh₁ hδ hCb ha₀ hKsp v m V₀
      hWconst hVprofile hV₀ hB₀ hVbound hB hc hd hW₀ hV hmatch hmatchDeriv hhalf
      hhalfDeriv hmetric hW χ hχ hχc hχΩ hβ hβt hD hPot
  refine ⟨ε, aMoment, T, Ctemporal, hε, h₀, hT, hC, hlog, ?_⟩
  intro A t K hSchedule ht hA hgap hK₀ hK hcap hbudget a ha
    G hnorm hComm Vpot adjoint Wplus Wminus W wF w q g hzero hPair
  have ha' : 0 ≤ a := ha₀.trans (h₀.trans (hT.trans ha))
  have hpos (x : ℝ) (hx : a < x) : 0 < levelDelayLog h δ x :=
    zero_lt_one.trans (hlog x (ha.trans_lt hx))
  have hχreal (x : Space) : conj (χ₁ x) = χ₁ x := Complex.conj_ofReal (χ x)
  refine exists_weighted_level_temporal_branch hSchedule ht hA hh hδ.le ha' hC χ₁ hχreal
    G hComm hzero ?_
  intro F hF
  let FF := fun z ↦ weightedFourierSourceReciprocal (levelDelayLog h δ) Wplus z • F z
  obtain ⟨hMem, hNorm⟩ := sourceX0_weighted_level_decode (t := t) (K := K) (C_b := C_b)
    hSchedule hpos F
  have hHerm : joint_hermitian_ae (sourceTailMeasure a) FF :=
    ((jointConjReflection_eq_self_iff F).1 hF).smul_even
      (weightedFourierSourceReciprocal_even (levelDelayLog h δ)
        (ae_of_all _ (weightedLevelFrequencyWeight_even hSchedule t K (100 * δ) h δ C_b⁻¹)))
  have hEncode : hMem.toLp (sourceX0Profile H Wplus FF) = F := by
    have hpos' : ∀ᵐ z ∂sourceTailMeasure a, 0 < levelDelayLog h δ z.1 ∧ Wplus z ≠ 0 :=
      (ae_time_gt_on_late_product volume volume a).mono fun z hz ↦
        ⟨hpos _ hz, (weightedLevelFrequencyWeight_pos hSchedule t K (100 * δ) h δ C_b⁻¹ z).ne'⟩
    apply Lp.ext
    refine hMem.coeFn_toLp.trans ?_
    change sourceX0Profile H Wplus FF =ᵐ[sourceTailMeasure a] ⇑F
    have hProfile : sourceX0Profile H Wplus FF =
        fun z ↦ (levelDelayLog h δ z.1 ^ (1 / 4 : ℝ) * Wplus z * (lam z.2)⁻¹) • FF z := by
      funext z
      simp only [sourceX0Profile, sourceTimeWeight, H, levelDelayLog, mul_smul]
    rw [hProfile]
    exact (weightedFourier_source_decode_norm hpos' F).1
  have hActual :=
    hLate hSchedule ht hA hgap hK₀ hK hcap hbudget a ha G hnorm hComm
      (fun p F ↦ hPair F p) hMem hHerm
  dsimp only at hActual
  rw [hEncode] at hActual
  obtain ⟨_, u, U, V, hVm, hg, _, _, _, _, _, _, hLocal, hU, hLower, hWeak, hgMem, hVMem, hn⟩ :=
    hActual
  exact ⟨u, U, V, hVm, hg, fun r hr ↦ (hLocal r hr).1, hU, hLower, hWeak, hgMem, hVMem,
    hn.trans_eq (congrArg (Ctemporal * ·) hNorm)⟩

/-- Build the low joining error from the exact inverse on the common temporal
and commutator tail. The delay, moment budget, and constants precede the
schedule. The temporal cutoff acts on the decoded inverse itself. -/
theorem exists_weighted_level_temporal_join_error
    {h δ C_b b a₀ B₀ : ℝ} (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 < δ)
    (hCb : 1 ≤ C_b) (ha₀ : 0 ≤ a₀)
    {Ksp Ω : Set Space} (hKsp : IsCompact Ksp)
    {B : ST → Space} {c W₀ : ST → ℝ} {d : Fin 3 → Fin 3 → ST → ℝ}
    (v : Fin 3 → BackwardBesselCoefficientFamily)
    (m : Fin 3 → Fin 3 → BackwardBesselCoefficientFamily)
    {Wconst : ℝ → ℂ} {Vprofile : ℝ → 𝓢(Space, ℂ)} (V₀ : ℝ → ℝ)
    (hWconst : Continuous Wconst) (hVprofile : Continuous Vprofile)
    (hV₀ : Continuous V₀) (hB₀ : 0 ≤ B₀) (hVbound : ∀ x, |V₀ x| ≤ B₀)
    (hB : ContDiff ℝ ∞ B) (hc : ContDiff ℝ ∞ c) (hd : ∀ i j, ContDiff ℝ ∞ (d i j))
    (hW₀ : Measurable W₀)
    (hV : ContDiff ℝ ∞ (fun z : ST ↦ W₀ z +
      (sourceScheduleScale h δ z.1 ^ (2 : ℕ))⁻¹ * V₀ z.1))
    (hmatch : ∀ t i x,
      backwardBesselPhysicalCoefficient ((v i).constant t) ((v i).profile t) x = (B (t, x) i : ℂ))
    (hmatchDeriv : ∀ t i x,
      backwardBesselPhysicalCoefficient ((v i).constantDeriv t) ((v i).profileDeriv t) x =
        ((fderiv ℝ B (t, x) (1, 0)) i : ℂ))
    (hhalf : ∀ t x, c (t, x) =
      (∑ i : Fin 3, fderiv ℝ (fun y ↦ B (t, y) i) x (EuclideanSpace.basisFun (Fin 3) ℝ i)) / 2 - b)
    (hhalfDeriv : ∀ t x, fderiv ℝ c (t, x) (1, 0) =
      (∑ i : Fin 3, fderiv ℝ (fun y ↦ (fderiv ℝ B (t, y) (1, 0)) i) x (EuclideanSpace.basisFun (Fin 3) ℝ i)) / 2)
    (hmetric : ∀ t i j x,
      backwardBesselPhysicalCoefficient ((m j i).constant t) ((m j i).profile t) x =
        (d i j (t, x) : ℂ))
    (hW : ∀ t x, backwardBesselPhysicalCoefficient (Wconst t) (Vprofile t) x = (W₀ (t, x) : ℂ))
    (χ : Space → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (hχΩ : tsupport χ ⊆ Ω)
    {βInf βtInf : Fin 3 → ℝ → ℝ} {dInf : Fin 3 → Fin 3 → ℝ → ℝ} {WInf : ℝ → ℝ}
    (hβ : ∀ i, JoinCoefficientJetBounds Ksp (Ioi a₀) (sourceScheduleScale h δ) 2
      (fun a x ↦ B (a, x) i) (βInf i))
    (hβt : ∀ i, JoinCoefficientJetBounds Ksp (Ioi a₀) (sourceScheduleScale h δ) 1
      (fun a x ↦ (fderiv ℝ B (a, x) (1, 0)) i) (βtInf i))
    (hD : ∀ i j, JoinCoefficientJetBounds Ksp (Ioi a₀) (sourceScheduleScale h δ) 1
      (fun a x ↦ d i j (a, x)) (dInf i j))
    (hPot : JoinCoefficientJetBounds Ksp (Ioi a₀) (sourceScheduleScale h δ) 0
      (fun a x ↦ W₀ (a, x)) WInf)
    (χout ρ : 𝓢(Space, ℂ)) (hρ : (ρ : Space → ℂ) =ᶠ[𝓝 (0 : Space)] fun _ ↦ 1)
    (hχreal : ∀ x, (χout x).im = 0) (hρeven : Function.Even ρ) (hρreal : ∀ x, (ρ x).im = 0)
    (b₀ : ℕ → ℝ)
    {M N : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N)
    (U₁ : I₁ → ST → ℝ) (U₂ : I₂ → ST → ℝ) (b₁r : I₁ → ℝ → ℝ) (b₂ : I₂ → ℝ → ℝ)
    (hU₁ : ∀ i, Measurable (U₁ i)) (hU₂ : ∀ i, Measurable (U₂ i))
    (hb₁r : ∀ i, Measurable (b₁r i)) (hb₂ : ∀ i, Measurable (b₂ i)) :
    let c₁ := fun (i : I₁) ↦ joinRealCycleDensity (i.elim 0 (fun _ ↦ 1)) (U₁ i) (b₁r i)
    let c₂ := fun (i : I₂) ↦ joinRealCycleDensity
      (i.elim 0 (fun j ↦ j.elim (fun _ ↦ 1) (fun _ ↦ 2))) (U₂ i) (b₂ i)
    let b₁ := fun (i : I₁) a ↦ joinTransportCoefficientScale i * b₁r i a
    ∀ (C : ℕ → ℝ), (∀ n, 0 ≤ C n) →
    (∀ i, ∀ᵐ a ∂ν[a₀],
      Integrable (fun z ↦ ‖z‖ * ‖c₁ i (a, z)‖) ∧ (∫ z, ‖z‖ * ‖c₁ i (a, z)‖) ≤ M) →
    (∀ i, ∀ᵐ a ∂ν[a₀],
      Integrable (fun z ↦ ‖z‖ * ‖c₂ i (a, z)‖) ∧ (∫ z, ‖z‖ * ‖c₂ i (a, z)‖) ≤ M) →
    (∀ i n, ∀ᵐ a ∂ν[a₀], Integrable (fun z ↦ lam z ^ n * ‖c₁ i (a, z)‖) ∧
      (∫ z, lam z ^ n * ‖c₁ i (a, z)‖) ≤ C n * H[h, δ] a ^ (-(((n + 5 : ℕ) : ℝ) / 2))) →
    (∀ i n, ∀ᵐ a ∂ν[a₀], Integrable (fun z ↦ lam z ^ n * ‖c₂ i (a, z)‖) ∧
      (∫ z, lam z ^ n * ‖c₂ i (a, z)‖) ≤ C n * H[h, δ] a ^ (-(((n + 5 : ℕ) : ℝ) / 2))) →
    ∀ (Bmom : Space → ℝ),
    (∀ᵐ a ∂ν[a₀], ∀ᵐ z ∂joinMainShiftMeasure,
      ‖joinMainShiftCoefficient c₁ castB(b₁) none (a, z)‖ + (1 + lam z / 2) *
        ‖joinMainTransportLinear (joinMainShiftCoefficient c₁ castB(b₁)) (a, z)‖ ≤ Bmom z) →
    (∀ n ∈ ({2, 4} : Set ℕ), Integrable (fun z ↦ Bmom z * (2 * lam z) ^ n) joinMainShiftMeasure) →
    (∀ n ∈ ({2, 4} : Set ℕ), (∫ z, Bmom z * (2 * lam z) ^ n ∂joinMainShiftMeasure) ≤ N) →
    let H : ℝ → ℝ := sourceScheduleScale h δ
    let χ₁ : 𝓢(Space, ℂ) := (hχc.comp_left Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp hχ)
    ∃ (ε : ℕ → ℝ) (aMoment Ttemporal Ctemporal : ℝ)
      (delay : ℕ → ℝ) (Terror Derror : ℝ) (hTerror : 0 ≤ Terror),
      (∀ i, ε i ∈ Ioc (0 : ℝ) 1) ∧ a₀ ≤ aMoment ∧ aMoment ≤ Ttemporal ∧ 0 ≤ Ctemporal ∧
      (∀ x, Ttemporal < x → 1 < levelDelayLog h δ x) ∧
      (∀ i, b₀ i ≤ delay i) ∧ a₀ ≤ Terror ∧ 1 ≤ Real.log (H Terror)⁻¹ ∧ 0 ≤ Derror ∧
    let Ccomm := joinUniformCommConstant χout Derror Ctemporal
    0 ≤ Ccomm ∧
    ∀ {A t K : ℕ → ℝ}
      (hSchedule : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
      (ht : ∀ i, 0 < t i),
      (∀ i, 0 ≤ A i) →
      (∀ i, A i + t i + 10 ≤ A (i + 1) - Real.sqrt (A (i + 1))) →
      1 ≤ K 0 → (∀ i, 2 * K i ≤ K (i + 1)) →
      (∀ i x, A i - Real.sqrt (A i) ≤ x →
        K i ≤ Real.log (H x)⁻¹ ^ (1 / 16 : ℝ)) →
      (∀ x > aMoment,
        0 < (sourceActiveLevels (fun i ↦ A i - Real.sqrt (A i)) hSchedule x).card →
        H x ≤ ε (sourceActiveLevels (fun i ↦ A i - Real.sqrt (A i)) hSchedule x).card) →
      Monotone (fun i ↦ A i - Real.sqrt (A i)) →
      (∀ i, delay i ≤ A i - Real.sqrt (A i)) →
      (∀ i, (K i ^ 16 - Real.log h⁻¹) / δ ≤ A i - Real.sqrt (A i)) →
      ∀ a (ha : max Terror Ttemporal ≤ a),
      ∀ (G : E[a] →L[ℝ] E[a]), ‖G‖ ≤ 1 →
      (∀ F : E[a], G (J[a] F) = J[a] (G F)) →
      let Vpot := fun z : ST ↦ W₀ z + (H z.1 ^ (2 : ℕ))⁻¹ * V₀ z.1
      let adjoint := weightedLevelWaveAdjoint (Ioi a ×ˢ Ω) (V := Vpot) hB hc hd
      let Wplus := weightedLevelFrequencyWeight hSchedule t K (100 * δ) h δ C_b⁻¹
      let Wminus := weightedLevelFrequencyWeight hSchedule t K (100 * δ) h δ C_b
      let W := sourceTemporalWeightedProfile hSchedule t K (100 * δ) h δ (2 * C_b)
      let wF := fun (F : E[a]) z ↦ (Wminus z)⁻¹ • G F z
      let w := fun F ↦ jointSpatialSlice (wF F)
      let q := fun (F : E[a]) t ↦ temporalPDECutoff 0 χ₁ (w F t)
      let g := fun F ↦ (temporalPhysicalCutoffCoefficient χ₁).applyCutoff (wF F)
      let haNonneg : 0 ≤ a := hTerror.trans ((le_max_left _ _).trans ha)
      (∀ F : E[a], J[a] F = -F → G F = 0) →
      (∀ F (p : weightedLevelCompactTests (Ioi a ×ˢ Ω)),
        let l := fun z ↦ wF F z * conj (weightedLevelTestFourier (adjoint p) z)
        let r := fun z ↦ (weightedFourierSourceReciprocal (levelDelayLog h δ) Wplus z • F z) *
          conj (weightedLevelTestFourier (p : ST → ℝ) z)
        Integrable l (sourceTailMeasure a) ∧ Integrable r (sourceTailMeasure a) ∧
        (∫ z, (l z).re ∂sourceTailMeasure a) = ∫ z, (r z).re ∂sourceTailMeasure a) →
        let levels := sourceActiveLevels _ hSchedule
        let f := sourceFullExponent levels (smoothStageIncrement A t δ) (fun s ↦ (100 * δ) * s)
        let decode := fun u : E[a] ↦ sourceDecode H f Wplus u
        let enc : E[a] → E[a] := weightedTemporalJoinSourceEncode (K := K) (C_b := C_b)
          hSchedule ht hh hh₁ hδ haNonneg
      ∃ (u : E[a] → ℝ → L²) (V : E[a] → ST → ℂ) (E₁ : E[a] → ST → ℂ),
        (∀ (r s : ℝ) F H, g (r • F + s • H) =ᵐ[sourceTailMeasure a] r • g F + s • g H) ∧
        (∀ (r s : ℝ) F H, V (r • F + s • H) =ᵐ[sourceTailMeasure a] r • V F + s • V H) ∧
        (∀ F, g (J[a] F) =ᵐ[sourceTailMeasure a] temporalReflect (g F)) ∧
        (∀ F, V (J[a] F) =ᵐ[sourceTailMeasure a] temporalReflect (V F)) ∧
        (∀ F : E[a], J[a] F = F → joint_hermitian_ae (sourceTailMeasure a) (g F) ∧
          joint_hermitian_ae (sourceTailMeasure a) (V F)) ∧
        (∀ F : E[a], J[a] F = -F → temporalReflect (g F) =ᵐ[sourceTailMeasure a] -g F ∧ temporalReflect (V F) =ᵐ[sourceTailMeasure a] -V F) ∧
        (∀ F, Measurable (V F) ∧
          (∀ᵐ x ∂ν[a], q F x =ᵐ[dx] fun ξ ↦ g F (x, ξ)) ∧
          (∀ᵐ x ∂ν[a], u F x =ᵐ[dx] fun ξ ↦ (japaneseBracket ξ ^ (2 : ℕ))⁻¹ • V F (x, ξ)) ∧
          (∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioi a →
            (∫ x, deriv φ x • backwardBesselLower 2 (q F x)) = -(∫ x, φ x • u F x)) ∧
          MemLp (W 0 (g F)) 2 (sourceTailMeasure a) ∧ MemLp (W 1 (V F)) 2 (sourceTailMeasure a) ∧
          lpNorm (W 0 (g F)) 2 (sourceTailMeasure a) + lpNorm (W 1 (V F)) 2 (sourceTailMeasure a) ≤ Ctemporal * ‖F‖) ∧
        (∀ F : E[a], J[a] F = F →
          let src := jointSpatialSlice (sourceHnegOneProfile (fun z ↦
            weightedFourierSourceReciprocal (levelDelayLog h δ) Wplus z • F z))
          ∀ (p : ST → ℂ) (hp : ContDiff ℝ ∞ p) (hpc : HasCompactSupport p),
            tsupport p ⊆ Ioi a ×ˢ Ω →
            (∫ x in Ioi a, backwardBesselReconstruct 0 (w F x)
              (backwardTestWave_schwartzSlice hB hc hd hp hpc x)) =
            ∫ x in Ioi a, physicalHnegOneSlice (src x) (weightedPhysicalTestSlice p hp hpc x) -
              backwardBesselReconstruct (-2)
                (backwardBesselCoefficient (-2)
                  (Wconst x + (((H x ^ (2 : ℕ))⁻¹ * V₀ x : ℝ) : ℂ)) (Vprofile x)
                  (backwardBesselLower 2 (w F x))) (weightedPhysicalTestSlice p hp hpc x)) ∧
          (∀ u, Measurable (E₁ u) ∧ E₁ u =ᵐ[sourceTailMeasure a]
            joinLowError χout ρ h δ U₁ U₂ b₁r b₂ (g (enc u)) (V (enc u))) ∧
          (∀ u w, E₁ (u + w) =ᵐ[sourceTailMeasure a] E₁ u + E₁ w) ∧
          (∀ (r : ℝ) u, E₁ (r • u) =ᵐ[sourceTailMeasure a] r • E₁ u) ∧
          (∀ u, MemLp (joinedErrorProfile H f (E₁ u)) 2 (sourceTailMeasure a)) ∧
          (∀ u, lpNorm (joinedErrorProfile H f (E₁ u)) 2 (sourceTailMeasure a) ≤
            (Ccomm * Real.log (H a)⁻¹ ^ (-(3 / 4) : ℝ)) *
              sourceX0 (sourceTailMeasure a) H Wplus (decode u)) ∧
          (∀ u, joint_hermitian_ae (sourceTailMeasure a) (decode u) →
            joint_hermitian_ae (sourceTailMeasure a) (E₁ u)) := by
  intro c₁ c₂ b₁ C hC hm₁ hm₂ hfull₁ hfull₂ Bmom hcoeff hmoment hbound H χ₁
  obtain ⟨ε, aMoment, Ttemporal, Ctemporal, hε, h₀, hTemp, hCtemp, hlogTemp, hTemporal⟩ :=
    exists_weighted_level_temporal_branch_uniform hh hh₁ hδ hCb ha₀ hKsp v m V₀
      hWconst hVprofile hV₀ hB₀ hVbound hB hc hd hW₀ hV hmatch hmatchDeriv hhalf
      hhalfDeriv hmetric hW χ hχ hχc hχΩ hβ hβt hD hPot
  obtain ⟨delay, Terror, Derror, hTerror, hdelay, h₀err, hlogErr, hDerr, hCcomm, hError⟩ :=
    exists_weighted_temporal_join_error_uniform hCtemp Ttemporal χout ρ hρ hχreal hρeven
      hρreal b₀ hh hh₁ hδ hCb hM hN U₁ U₂ b₁r b₂ hU₁ hU₂ hb₁r hb₂
      C hC hm₁ hm₂ hfull₁ hfull₂ Bmom hcoeff hmoment hbound
  refine ⟨ε, aMoment, Ttemporal, Ctemporal, delay, Terror, Derror, hTerror, hε, h₀, hTemp,
    hCtemp, hlogTemp, hdelay, h₀err, hlogErr, hDerr, hCcomm, ?_⟩
  intro A t K hSchedule ht hA hgap hK₀ hK hcap hbudget hmono hactivation hdelayK a ha
    G hG hComm Vpot adjoint Wplus Wminus W wF w q g haNonneg hzero hPair
    levels f decode enc
  obtain ⟨u, V, hg, hv, hgr, hvr, hHerm, hNeg, htemporal⟩ :=
    hTemporal hSchedule ht hA hgap hK₀ hK hcap hbudget a ((le_max_right _ _).trans ha)
      G hG hComm hzero hPair
  obtain ⟨E₁, hE, hAdd, hSmul, hMem, hNorm, hReal⟩ :=
    hError A t K ht hA hSchedule hmono hactivation hdelayK a ha g V hg hv hgr hvr
      (fun F ↦ (htemporal F).2.2.2.2)
  refine ⟨u, V, E₁, hg, hv, hgr, hvr, hHerm, hNeg, htemporal, ?_, hE, hAdd, hSmul,
    hMem, hNorm, hReal⟩
  intro F hF
  have hL (x : ℝ) (hx : a < x) : 1 ≤ levelDelayLog h δ x :=
    (hlogTemp x ((le_max_right _ _).trans ha |>.trans_lt hx)).le
  have hpot (x : ℝ) (y : Space) :
      backwardBesselPhysicalCoefficient
        (Wconst x + (((H x ^ (2 : ℕ))⁻¹ * V₀ x : ℝ) : ℂ)) (Vprofile x) y =
        (Vpot (x, y) : ℂ) := by
    change (Wconst x + (((H x ^ (2 : ℕ))⁻¹ * V₀ x : ℝ) : ℂ)) +
      (𝓕⁻ (Vprofile x) : 𝓢(Space, ℂ)) y = _
    rw [add_right_comm]
    change backwardBesselPhysicalCoefficient (Wconst x) (Vprofile x) y +
      (((H x ^ (2 : ℕ))⁻¹ * V₀ x : ℝ) : ℂ) = _
    rw [hW, ← Complex.ofReal_add]
  exact weighted_level_temporal_assembled_physical (C_b := C_b)
    hSchedule ht hA hδ.le haNonneg hL hB hc hd hV hpot G hComm F hF (hPair F)

end NLW
