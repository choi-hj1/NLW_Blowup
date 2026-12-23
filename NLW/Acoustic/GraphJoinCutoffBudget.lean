module

public import NLW.Acoustic.GraphJoinBranches
public import NLW.Scalar.WeightedTemporalJoinError

import Mathlib.Tactic.Ring

/-! # Cutoff bounds for the Neumann-corrected graph join

The five individual convolutions and the outgoing coordinate estimate use
the same corrected low and backward fields. The cutoff threshold and delay
are chosen before the activation schedule.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set FourierTransform
open scoped ENNReal SchwartzMap Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "E[" a "]" => Lp ℂ 2 (sourceTailMeasure a)
local notation "L[" a "]" => Lp ℂ 2 (backwardSourceMeasure a)
local notation "ν[" a "]" => (volume.restrict (Ioi a) : Measure ℝ)
local notation "H[" h "," δ "]" => sourceScheduleScale h δ
local notation "U[" h "," δ "," A "," t "]" => backwardWaveWeight h δ (100 * δ) A t
local notation "W[" hs "," t "," K "," h "," δ "," C "]" =>
  sourceTemporalWeightedProfile hs t K (100 * δ) h δ (2 * C)
local notation "Out[" hs "," t "," K "," h "," δ "," C "]" =>
  joinRegularProfile hs t K (100 * δ) h δ (4 * C)
local notation "levels[" A "," hs "]" => sourceActiveLevels (fun i ↦ A i - Real.sqrt (A i)) hs
local notation "f[" A "," hs "," t "," δ "]" =>
  sourceFullExponent (levels[A,hs]) (smoothStageIncrement A t δ) (fun s ↦ 100 * δ * s)
local notation "plus[" hs "," t "," K "," h "," δ "," C "]" =>
  weightedLevelFrequencyWeight hs t K (100 * δ) h δ C⁻¹
local notation "X[" a "," A "," hs "," t "," K "," h "," δ "," C "]" =>
  sourceXNorm (sourceTailMeasure a) (H[h,δ]) (f[A,hs,t,δ]) (plus[hs,t,K,h,δ,C])

private theorem joinRegularProfile_low_terms
    {a h δ C : ℝ} {A t K : ℕ → ℝ}
    (hs : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
    (ρ : 𝓢(Space, ℂ)) (hρ : (ρ : Space → ℂ) =ᶠ[𝓝 (0 : Space)] fun _ ↦ 1)
    (hh : 0 < h) (hlog : ∀ᵐ x ∂sourceTailMeasure a, 1 < Real.log (H[h,δ] x.1)⁻¹)
    {w dw : ST → ℂ} (hw : MemLp (W[hs,t,K,h,δ,C] 0 w) 2 (sourceTailMeasure a))
    (hdw : MemLp (W[hs,t,K,h,δ,C] 1 dw) 2 (sourceTailMeasure a)) :
    let P := joinRegularProfile hs t K (100 * δ) h δ (2 * C)
    MemLp (P 0 (fun x ↦ joinLowSymbol ρ h δ x * w x)) 2 (sourceTailMeasure a) ∧
    MemLp (P 1 (fun x ↦ joinLowSymbol ρ h δ x * dw x)) 2 (sourceTailMeasure a) ∧
    MemLp (P 1 (fun x ↦ joinLowSymbolDt ρ h δ x * w x)) 2 (sourceTailMeasure a) := by
  obtain ⟨_, _, hlow⟩ := exists_join_low_field_regular_bound ρ hρ δ
  have hz (j : ℕ) : W[hs,t,K,h,δ,C] j (0 : ST → ℂ) = 0 := by
    funext x
    simp only [sourceTemporalWeightedProfile, Pi.zero_apply, smul_zero]
  have hzero (j : ℕ) : MemLp (W[hs,t,K,h,δ,C] j (0 : ST → ℂ)) 2 (sourceTailMeasure a) := by
    rw [hz j]
    exact MemLp.zero
  obtain ⟨hw', hdt, _⟩ := hlow hh hlog hs t K (100 * δ) C w 0 hw (hzero 1)
  obtain ⟨_, hdw', _⟩ := hlow hh hlog hs t K (100 * δ) C 0 dw (hzero 0) hdw
  dsimp only
  refine ⟨hw', ?_, ?_⟩
  · simp only [Pi.zero_apply, mul_zero, add_zero] at hdw'
    exact hdw'
  · simp only [Pi.zero_apply, mul_zero, zero_add] at hdt
    exact hdt

/-- A common cutoff delay works for the five individual convolutions and for
the joint regular estimate of the displacement and product-rule velocity. -/
theorem exists_graphJoin_cutoff_bounds_with_terms {h δ C : ℝ}
    (ρ ψ : 𝓢(Space, ℂ)) (hρ : (ρ : Space → ℂ) =ᶠ[𝓝 (0 : Space)] fun _ ↦ 1)
    (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 < δ) (hC : 0 < C) :
    ∃ (a₀ C₁ C₂ : ℝ) (delay : ℕ → ℝ), 0 ≤ a₀ ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      ∀ {A t K : ℕ → ℝ} (hs : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop),
        (∀ i, 0 < t i) → (∀ i, 0 ≤ A i) → (∀ i, 1 ≤ K i) →
        Monotone (fun i ↦ A i - Real.sqrt (A i)) →
        (∀ i, delay i ≤ A i - Real.sqrt (A i)) →
        ∀ a ≥ a₀, ∀ w dw z dz : ST → ℂ,
          let T := fun (j : ℕ) (v : ST → ℂ) (x : ST) ↦
            (U[h,δ,A,t] 0 x.1 * (d4 (H[h,δ] x.1) (japaneseBracket x.2) * (japaneseBracket x.2)⁻¹ ^ j)) • v x
          MemLp (W[hs,t,K,h,δ,C] 0 w) 2 (sourceTailMeasure a) →
          MemLp (W[hs,t,K,h,δ,C] 1 dw) 2 (sourceTailMeasure a) →
          MemLp (T 0 z) 2 (sourceTailMeasure a) →
          MemLp (T 1 dz) 2 (sourceTailMeasure a) →
          let pre := graphJoinUncutPair ρ h δ w dw z dz
          let q := Out[hs,t,K,h,δ,C] 0 (joinRegularCutoff ψ pre.1)
          let dq := Out[hs,t,K,h,δ,C] 1 (joinRegularCutoff ψ pre.2)
          (∀ v ∈ ({(fun x ↦ joinLowSymbol ρ h δ x * w x),
              (fun x ↦ joinLowSymbol ρ h δ x * dw x),
              (fun x ↦ joinLowSymbolDt ρ h δ x * w x), z, dz} : Set (ST → ℂ)),
            ∀ᵐ x ∂sourceTailMeasure a, Integrable (fun y ↦ 𝓕 (ψ : Space → ℂ) y * v (x.1, x.2 - y))) ∧
          (∀ᵐ x ∂sourceTailMeasure a, Integrable (fun y ↦ 𝓕 (ψ : Space → ℂ) y * pre.1 (x.1, x.2 - y))) ∧
          (∀ᵐ x ∂sourceTailMeasure a, Integrable (fun y ↦ 𝓕 (ψ : Space → ℂ) y * pre.2 (x.1, x.2 - y))) ∧
          MemLp q 2 (sourceTailMeasure a) ∧ MemLp dq 2 (sourceTailMeasure a) ∧
          lpNorm q 2 (sourceTailMeasure a) + lpNorm dq 2 (sourceTailMeasure a) ≤
            C₂ * (C₁ * (lpNorm (W[hs,t,K,h,δ,C] 0 w) 2 (sourceTailMeasure a) +
              lpNorm (W[hs,t,K,h,δ,C] 1 dw) 2 (sourceTailMeasure a)) +
              (lpNorm (T 0 z) 2 (sourceTailMeasure a) + lpNorm (T 1 dz) 2 (sourceTailMeasure a))) := by
  obtain ⟨aSum, C₁, C₂, bSum, hC₁, hC₂, hsum⟩ :=
    exists_graphJoin_cutoff_bounds ρ ψ hρ hh hh₁ hδ hC
  obtain ⟨_, aTerm, bTerm, _, hlog, hterm⟩ :=
    exists_joinRegularCutoff_regular_bound ψ hh hh₁ hδ hC
  refine ⟨max 0 (max aSum aTerm), C₁, C₂, fun i ↦ max (bSum i) (bTerm i),
    le_max_left _ _, hC₁, hC₂, ?_⟩
  intro A t K hs ht hA hK hmono hb a ha w dw z dz T hw hdw hz hdz pre q dq
  have haSum : aSum ≤ a := (le_max_left _ _).trans ((le_max_right _ _).trans ha)
  have haTerm : aTerm ≤ a := (le_max_right _ _).trans ((le_max_right _ _).trans ha)
  have ha₀ : 0 ≤ a := (le_max_left _ _).trans ha
  have htime := ae_time_gt_on_late_product volume volume a
  have hlate := htime.mono fun x hx ↦ hlog x.1 (haTerm.trans hx.le)
  have hback : ∀ᵐ x ∂sourceTailMeasure a, 0 ≤ x.1 ∧ 1 ≤ Real.log (H[h,δ] x.1)⁻¹ :=
    htime.mp (hlate.mono fun _ hl hx ↦ ⟨ha₀.trans hx.le, hl.le⟩)
  obtain ⟨hpw, hpdw, hptw⟩ := joinRegularProfile_low_terms hs ρ hρ hh hlate hw hdw
  have hz' := (joinRegularProfile_le_of_backwardWaveWeight (K := K) (s := 2 * C)
    hs ht hA hh hδ.le hback 0 z hz).1
  have hdz' := (joinRegularProfile_le_of_backwardWaveWeight (K := K) (s := 2 * C)
    hs ht hA hh hδ.le hback 1 dz hdz).1
  have hν : ∀ᵐ s ∂ν[a], aTerm ≤ s :=
    (ae_restrict_mem (μ := volume) measurableSet_Ioi).mono fun _ hs ↦
      haTerm.trans (mem_Ioi.mp hs).le
  have hcut (j : ℕ) := hterm hs t K (100 * δ) ht hA hK hmono
    (fun i ↦ (le_max_right _ _).trans (hb i)) hν (j := j)
  refine ⟨?_, hsum hs ht hA hK hmono (fun i ↦ (le_max_left _ _).trans (hb i))
    a haSum w dw z dz hw hdw hz hdz⟩
  intro v hv
  simp only [mem_insert_iff, mem_singleton_iff] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl
  · exact (hcut 0 (Nat.zero_le 1) _ hpw).1
  · exact (hcut 1 le_rfl _ hpdw).1
  · exact (hcut 1 le_rfl _ hptw).1
  · exact (hcut 0 (Nat.zero_le 1) _ hz').1
  · exact (hcut 1 le_rfl _ hdz').1

/-- The low input coordinate has exactly the norm of the decoded order-zero
profile, which is bounded by the full source norm. -/
theorem weightedTemporalJoinSourceEncode_norm_le_sourceXNorm
    {a h δ C : ℝ} {A t K : ℕ → ℝ}
    (hs : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
    (ht : ∀ i, 0 < t i) (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 < δ) (ha : 0 ≤ a)
    (F : E[a]) :
    ‖weightedTemporalJoinSourceEncode (K := K) (C_b := C) hs ht hh hh₁ hδ ha F‖ ≤ X[a,A,hs,t,K,h,δ,C] F := by
  have hH : Measurable H[h,δ] :=
    (show Continuous H[h,δ] by unfold sourceScheduleScale; fun_prop).measurable
  have hm := (sourceDecode_lp_rep hH (measurable_weighted_join_exponent (δ := δ) hs ht)
    (measurable_weightedLevelFrequencyWeight ht hs K (100 * δ) h δ C⁻¹)
    (ae_weighted_join_source_pos (K := K) (C_b := C) hs hh hh₁ hδ ha) F).1.1
  change ‖hm.toLp _‖ ≤ _
  rw [Lp.norm_toLp, toReal_eLpNorm]
  exact le_add_of_nonneg_right lpNorm_nonneg

/-- Extracting the low coordinate of a decoded source is real linear. -/
theorem weightedTemporalJoinSourceEncode_smul_add
    {a h δ C : ℝ} {A t K : ℕ → ℝ}
    (hs : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
    (ht : ∀ i, 0 < t i) (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 < δ) (ha : 0 ≤ a)
    (r s : ℝ) (F G : E[a]) :
    let enc := weightedTemporalJoinSourceEncode (K := K) (C_b := C) hs ht hh hh₁ hδ ha
    enc (r • F + s • G) = r • enc F + s • enc G := by
  intro enc
  let m (x : ST) := sourceTimeWeight H[h,δ] x.1 * (plus[hs,t,K,h,δ,C] x * (japaneseBracket x.2)⁻¹) *
    (sourceTotalWeight H[h,δ] f[A,hs,t,δ] plus[hs,t,K,h,δ,C] x)⁻¹
  have henc (u : E[a]) : enc u =ᵐ[sourceTailMeasure a] fun x ↦ m x • u x := by
    dsimp only [enc, weightedTemporalJoinSourceEncode]
    refine MemLp.coeFn_toLp _ |>.mono fun x hx ↦ hx.trans ?_
    simp only [m, sourceX0Profile, sourceDecode, mul_smul]
  apply Lp.ext
  filter_upwards [henc (r • F + s • G), henc F, henc G, Lp.coeFn_add (r • F) (s • G),
    Lp.coeFn_smul r F, Lp.coeFn_smul s G, Lp.coeFn_add (r • enc F) (s • enc G),
    Lp.coeFn_smul r (enc F), Lp.coeFn_smul s (enc G)] with x h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉
  simp only [h₁, h₄, h₇, Pi.add_apply, h₅, h₆, h₈, h₉, Pi.smul_apply, h₂, h₃, smul_add]
  rw [smul_comm (m x) r, smul_comm (m x) s]

private theorem coe_cast_sourceLp {μ ν : Measure ST} (e : μ = ν) (F : Lp ℂ 2 μ) :
    ((cast (congrArg (fun m : Measure ST ↦ ↥(Lp ℂ 2 m)) e) F : Lp ℂ 2 ν) : ST → ℂ) = F := by
  subst ν
  rfl

private theorem coe_graphJoinSourceEquiv {a : ℝ} (F : L[a]) :
    (graphJoinSourceEquiv a F : ST → ℂ) = F := by
  rw [graphJoinSourceEquiv_apply_eq_cast]
  exact coe_cast_sourceLp (backwardSourceMeasure_eq_sourceTailMeasure a) F

private theorem sourceXNorm_cast {μ ν : Measure ST} (e : μ = ν)
    (H₀ f₀ : ℝ → ℝ) (W₀ : ST → ℝ) (F : Lp ℂ 2 μ) :
    sourceXNorm ν H₀ f₀ W₀ (cast (congrArg (fun m : Measure ST ↦ ↥(Lp ℂ 2 m)) e) F) =
      sourceXNorm μ H₀ f₀ W₀ F := by
  subst ν
  rfl

private theorem sourceXNorm_graphJoinSourceEquiv {a : ℝ}
    (H₀ f₀ : ℝ → ℝ) (W₀ : ST → ℝ) (F : L[a]) :
    sourceXNorm (sourceTailMeasure a) H₀ f₀ W₀ (graphJoinSourceEquiv a F) =
      sourceXNorm (backwardSourceMeasure a) H₀ f₀ W₀ F := by
  rw [graphJoinSourceEquiv_apply_eq_cast]
  exact sourceXNorm_cast (backwardSourceMeasure_eq_sourceTailMeasure a) H₀ f₀ W₀ F

/-- Apply the uniform cutoff bounds to the low inverse and the closed backward
map evaluated at the same Neumann-corrected source. The coordinate maps have
bound `D` in the source norm and bound `2 * D` in the input coordinate norm.
The cutoff delay precedes the schedule. -/
theorem exists_graphJoin_maps_of_wave_correction {h δ C : ℝ}
    (ρ ψ : 𝓢(Space, ℂ)) (hρ : (ρ : Space → ℂ) =ᶠ[𝓝 (0 : Space)] fun _ ↦ 1)
    (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 < δ) (hC : 0 < C) :
    ∃ (a₀ C₁ C₂ : ℝ) (delay : ℕ → ℝ) (ha₀ : 0 ≤ a₀), 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      ∀ {A t K : ℕ → ℝ} (hs : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
        (ht : ∀ i, 0 < t i), (∀ i, 0 ≤ A i) → (∀ i, 1 ≤ K i) →
        Monotone (fun i ↦ A i - Real.sqrt (A i)) →
        (∀ i, delay i ≤ A i - Real.sqrt (A i)) →
        ∀ a (ha : a₀ ≤ a) (Ctemporal Creg : ℝ), 0 ≤ Ctemporal → 0 ≤ Creg →
        ∀ (g v : E[a] → ST → ℂ)
          (Rcorr Qhigh : L[a] →L[ℝ] L[a]) (Ghigh : L[a] →L[ℝ] (L[a] × L[a])),
          let enc := weightedTemporalJoinSourceEncode (K := K) (C_b := C)
            hs ht hh hh₁ hδ (ha₀.trans ha)
          let back := (graphJoinSourceEquiv a).symm
          let corrected := fun F : E[a] ↦ graphJoinSourceEquiv a (Rcorr (back F))
          let Xback := sourceXNorm (backwardSourceMeasure a) H[h,δ]
            (smoothLevelLimit (100 * δ) (δ / 32) A t) plus[hs,t,K,h,δ,C]
          let w := fun F ↦ g (enc (corrected F))
          let dw := fun F ↦ v (enc (corrected F))
          let z := fun F : E[a] ↦ backwardDecode U[h,δ,A,t] 0 (Ghigh (Qhigh (Rcorr (back F)))).1
          let dz := fun F : E[a] ↦ backwardDecode U[h,δ,A,t] 1 (Ghigh (Qhigh (Rcorr (back F)))).2
          let T := fun (j : ℕ) (u : ST → ℂ) (x : ST) ↦
            (U[h,δ,A,t] 0 x.1 * (d4 (H[h,δ] x.1) (japaneseBracket x.2) * (japaneseBracket x.2)⁻¹ ^ j)) • u x
          (∀ (r s : ℝ) F G, g (r • F + s • G) =ᵐ[sourceTailMeasure a] r • g F + s • g G) →
          (∀ (r s : ℝ) F G, v (r • F + s • G) =ᵐ[sourceTailMeasure a] r • v F + s • v G) →
          (∀ F, MemLp (W[hs,t,K,h,δ,C] 0 (g F)) 2 (sourceTailMeasure a) ∧
            MemLp (W[hs,t,K,h,δ,C] 1 (v F)) 2 (sourceTailMeasure a) ∧
            lpNorm (W[hs,t,K,h,δ,C] 0 (g F)) 2 (sourceTailMeasure a) +
              lpNorm (W[hs,t,K,h,δ,C] 1 (v F)) 2 (sourceTailMeasure a) ≤ Ctemporal * ‖F‖) →
          (∀ F, Xback (Rcorr F) ≤ 2 * Xback F) →
          (∀ F, MemLp (T 0 (z F)) 2 (sourceTailMeasure a) ∧
            MemLp (T 1 (dz F)) 2 (sourceTailMeasure a) ∧
            lpNorm (T 0 (z F)) 2 (sourceTailMeasure a) +
              lpNorm (T 1 (dz F)) 2 (sourceTailMeasure a) ≤ (2 * Creg) * Xback (back F)) →
          let D := 2 * C₂ * (C₁ * Ctemporal + Creg)
          0 ≤ D ∧ ∃ Q V : E[a] →L[ℝ] E[a], ∀ F,
            let pre := graphJoinUncutPair ρ h δ (w F) (dw F) (z F) (dz F)
            (∀ u ∈ ({(fun x ↦ joinLowSymbol ρ h δ x * w F x),
                (fun x ↦ joinLowSymbol ρ h δ x * dw F x),
                (fun x ↦ joinLowSymbolDt ρ h δ x * w F x), z F, dz F} : Set (ST → ℂ)),
              ∀ᵐ x ∂sourceTailMeasure a, Integrable (fun y ↦ 𝓕 (ψ : Space → ℂ) y * u (x.1, x.2 - y))) ∧
            (uncurry (graphJoinDisplacement (h := h) (δ := δ) (C := C)
              (levels := levels[A,hs]) (K := K) (Δ := smoothStageIncrement A t δ) (Q F)) =ᵐ[sourceTailMeasure a]
                joinRegularCutoff ψ pre.1) ∧
            (uncurry (graphJoinVelocity (h := h) (δ := δ) (C := C)
              (levels := levels[A,hs]) (K := K) (Δ := smoothStageIncrement A t δ) (V F)) =ᵐ[sourceTailMeasure a]
                joinRegularCutoff ψ pre.2) ∧
            ‖Q F‖ + ‖V F‖ ≤ D * X[a,A,hs,t,K,h,δ,C] F ∧
            ‖Q F‖ + ‖V F‖ ≤ (2 * D) * ‖F‖ := by
  obtain ⟨a₀, C₁, C₂, delay, ha₀, hC₁, hC₂, hcut⟩ :=
    exists_graphJoin_cutoff_bounds_with_terms ρ ψ hρ hh hh₁ hδ hC
  refine ⟨a₀, C₁, C₂, delay, ha₀, hC₁, hC₂, ?_⟩
  intro A t K hs ht hA hK hmono hdelay a ha Ctemporal Creg hCt hCr g v Rcorr Qhigh Ghigh
    enc back corrected Xback w dw z dz T hg hv hlow hNeumann hhigh D
  have hD : 0 ≤ D := mul_nonneg (mul_nonneg zero_le_two hC₂)
    (add_nonneg (mul_nonneg hC₁ hCt) hCr)
  let e := graphJoinSourceEquiv a
  have hXtransport (F : L[a]) : X[a,A,hs,t,K,h,δ,C] (e F) = Xback F := by
    have hf : f[A,hs,t,δ] = smoothLevelLimit (100 * δ) (δ / 32) A t :=
      funext (sourceFullExponent_eq_smoothLevelLimit ht hs (100 * δ) δ)
    change X[a,A,hs,t,K,h,δ,C] (graphJoinSourceEquiv a F) =
      sourceXNorm (backwardSourceMeasure a) H[h,δ] (smoothLevelLimit (100 * δ) (δ / 32) A t) plus[hs,t,K,h,δ,C] F
    rw [← hf]
    exact sourceXNorm_graphJoinSourceEquiv H[h,δ] f[A,hs,t,δ] plus[hs,t,K,h,δ,C] F
  have hXback (F : E[a]) : Xback (back F) = X[a,A,hs,t,K,h,δ,C] F := by
    rw [← hXtransport]
    exact congrArg (X[a,A,hs,t,K,h,δ,C]) (e.apply_symm_apply F)
  have hcorrected (F : E[a]) : X[a,A,hs,t,K,h,δ,C] (corrected F) ≤ 2 * X[a,A,hs,t,K,h,δ,C] F := by
    change X[a,A,hs,t,K,h,δ,C] (e (Rcorr (back F))) ≤ 2 * X[a,A,hs,t,K,h,δ,C] F
    rw [hXtransport, ← hXback]
    exact hNeumann (back F)
  have hbounds (F : E[a]) :=
    hcut hs ht hA hK hmono hdelay a ha (w F) (dw F) (z F) (dz F)
      (hlow (enc (corrected F))).1 (hlow (enc (corrected F))).2.1
      (hhigh F).1 (hhigh F).2.1
  have hlowNorm (F : E[a]) :
      lpNorm (W[hs,t,K,h,δ,C] 0 (w F)) 2 (sourceTailMeasure a) +
        lpNorm (W[hs,t,K,h,δ,C] 1 (dw F)) 2 (sourceTailMeasure a) ≤
          (2 * Ctemporal) * X[a,A,hs,t,K,h,δ,C] F := by
    have henc := weightedTemporalJoinSourceEncode_norm_le_sourceXNorm
      (K := K) (C := C) hs ht hh hh₁ hδ (ha₀.trans ha) (corrected F)
    calc
      _ ≤ Ctemporal * ‖enc (corrected F)‖ := (hlow (enc (corrected F))).2.2
      _ ≤ Ctemporal * X[a,A,hs,t,K,h,δ,C] (corrected F) := mul_le_mul_of_nonneg_left henc hCt
      _ ≤ Ctemporal * (2 * X[a,A,hs,t,K,h,δ,C] F) := mul_le_mul_of_nonneg_left (hcorrected F) hCt
      _ = _ := by ring
  have hbudget (F : E[a]) :
      C₂ * (C₁ * (lpNorm (W[hs,t,K,h,δ,C] 0 (w F)) 2 (sourceTailMeasure a) +
        lpNorm (W[hs,t,K,h,δ,C] 1 (dw F)) 2 (sourceTailMeasure a)) +
        (lpNorm (T 0 (z F)) 2 (sourceTailMeasure a) +
          lpNorm (T 1 (dz F)) 2 (sourceTailMeasure a))) ≤ D * X[a,A,hs,t,K,h,δ,C] F := by
    have hhighNorm := (hhigh F).2.2
    rw [hXback F] at hhighNorm
    exact (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left (hlowNorm F) hC₁) hhighNorm) hC₂).trans_eq
      (by dsimp only [D]; ring)
  have hXbound (F : E[a]) : X[a,A,hs,t,K,h,δ,C] F ≤ 2 * ‖F‖ :=
    (sourceXNorm_bounds
      (show Measurable H[h,δ] from
        (show Continuous H[h,δ] by unfold sourceScheduleScale; fun_prop).measurable)
      (measurable_weighted_join_exponent (δ := δ) hs ht)
      (measurable_weightedLevelFrequencyWeight ht hs K (100 * δ) h δ C⁻¹)
      (ae_weighted_join_source_pos (K := K) (C_b := C) hs hh hh₁ hδ (ha₀.trans ha)) F).2
  have hnorm (F : E[a]) : D * X[a,A,hs,t,K,h,δ,C] F ≤ (2 * D) * ‖F‖ := by
    calc
      _ ≤ D * (2 * ‖F‖) := mul_le_mul_of_nonneg_left (hXbound F) hD
      _ = _ := (mul_assoc D 2 _).symm.trans (congrArg (· * ‖F‖) (mul_comm D 2))
  let R : E[a] →L[ℝ] E[a] :=
    e.toContinuousLinearMap.comp (Rcorr.comp e.symm.toContinuousLinearMap)
  have hlin (r s : ℝ) (F G : E[a]) :
      enc (corrected (r • F + s • G)) = r • enc (corrected F) + s • enc (corrected G) := by
    change enc (R (r • F + s • G)) = r • enc (R F) + s • enc (R G)
    rw [map_add, map_smul, map_smul]
    exact weightedTemporalJoinSourceEncode_smul_add hs ht hh hh₁ hδ (ha₀.trans ha) r s (R F) (R G)
  have hlowLin (u : E[a] → ST → ℂ)
      (hu : ∀ (r s : ℝ) F G, u (r • F + s • G) =ᵐ[sourceTailMeasure a] r • u F + s • u G)
      (r s : ℝ) (F G : E[a]) :
      u (enc (corrected (r • F + s • G))) =ᵐ[sourceTailMeasure a]
        r • u (enc (corrected F)) + s • u (enc (corrected G)) := by
    rw [hlin]
    exact hu r s _ _
  let S : E[a] →L[ℝ] (E[a] × E[a]) :=
    (e.toContinuousLinearMap.prodMap e.toContinuousLinearMap).comp
      (Ghigh.comp (Qhigh.comp (Rcorr.comp e.symm.toContinuousLinearMap)))
  have hz (F : E[a]) : backwardDecode U[h,δ,A,t] 0 (S F).1 = z F := by
    change backwardDecode U[h,δ,A,t] 0 ⇑(graphJoinSourceEquiv a (Ghigh (Qhigh (Rcorr (back F)))).1) = z F
    rw [coe_graphJoinSourceEquiv]
  have hdz (F : E[a]) : backwardDecode U[h,δ,A,t] 1 (S F).2 = dz F := by
    change backwardDecode U[h,δ,A,t] 1 ⇑(graphJoinSourceEquiv a (Ghigh (Qhigh (Rcorr (back F)))).2) = dz F
    rw [coe_graphJoinSourceEquiv]
  obtain ⟨Q, V, hmaps⟩ := exists_graphJoin_maps_of_cutoff_bounds hs hh ρ ψ S w dw
    (fun F G ↦ by simpa only [one_smul] using hlowLin g hg 1 1 F G)
    (fun F G ↦ by simpa only [one_smul] using hlowLin v hv 1 1 F G)
    (fun r F ↦ by simpa only [zero_smul, add_zero] using hlowLin g hg r 0 F F)
    (fun r F ↦ by simpa only [zero_smul, add_zero] using hlowLin v hv r 0 F F)
    (fun F ↦ D * X[a,A,hs,t,K,h,δ,C] F) (2 * D) hnorm (by
      intro F
      dsimp only
      rw [hz F, hdz F]
      obtain ⟨_, hi, hdi, hq, hdq, hb⟩ := hbounds F
      exact ⟨hi, hdi, hq, hdq, hb.trans (hbudget F)⟩)
  refine ⟨hD, Q, V, fun F ↦ ?_⟩
  have hm := hmaps F
  dsimp only at hm
  rw [hz F, hdz F] at hm
  exact ⟨(hbounds F).1, hm.1, hm.2.1, hm.2.2, hm.2.2.trans (hnorm F)⟩

end NLW
