module

public import NLW.Acoustic.ShiftedOrderSolves
public import NLW.Radial.JoinedBaseAssembly
public import NLW.Radial.JoinedCombinedError
public import NLW.Radial.JoinedPerturbationAssembly

import all NLW.Acoustic.ShiftedPeriodicEnergySpace

/-! # Native readback and radial regularization for shifted acoustic solves

Sections 5.6 and 6.5: source tests are transported by the two native charts, while the shell part of
the perturbation is tested by moving the radial averages onto the test slot.

The absorption by a shell source alone is not valid for the full native source space when the base
tests detect ball forcing. The transfer below instead uses the two-source bound of (5.40). The chart
measure identity, combined-test consistency, signed estimate, and identification of the remaining
weak form with the actual periodic coefficients are separate inputs.
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace NLW

local notation "Order" => {n : ℕ // 3 ≤ n ∧ n ≤ 200}
local notation "Domain" => OuterTorus × Space

section Source

private noncomputable def pullbackLpTwo {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
    {c : X → Y} (hc : Measurable c) (hμ : μ.map c ≤ ν) : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 μ := by
  let hf (f : Lp ℝ 2 ν) := ((Lp.memLp f).mono_measure hμ).comp_of_map hc.aemeasurable
  refine LinearMap.mkContinuous ⟨⟨fun f => (hf f).toLp (f ∘ c), ?_⟩, ?_⟩ 1 ?_
  · intro f g
    rw [← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ ?_
    exact (ae_of_ae_map hc.aemeasurable ((ae_mono hμ) (Lp.coeFn_add f g)))
  · intro r f
    change (hf (r • f)).toLp ((⇑(r • f)) ∘ c) = r • (hf f).toLp (f ∘ c)
    rw [← MemLp.toLp_const_smul r (hf f)]
    refine MemLp.toLp_congr _ _ ?_
    exact (ae_of_ae_map hc.aemeasurable ((ae_mono hμ) (Lp.coeFn_smul r f)))
  · intro f
    change ‖(hf f).toLp (f ∘ c)‖ ≤ 1 * ‖f‖
    rw [one_mul, Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (hf f).coeFn_toLp,
      ← eLpNorm_map_measure ((Lp.memLp f).mono_measure hμ).aestronglyMeasurable hc.aemeasurable]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) (eLpNorm_mono_measure _ hμ)

private theorem coe_pullbackLpTwo {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
    {c : X → Y} (hc : Measurable c) (hμ : μ.map c ≤ ν) (f : Lp ℝ 2 ν) :
    pullbackLpTwo hc hμ f =ᵐ[μ] f ∘ c :=
  (((Lp.memLp f).mono_measure hμ).comp_of_map hc.aemeasurable).coeFn_toLp

private theorem inner_pullbackLpTwo {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
    {c : X → Y} (hc : Measurable c) (hμ : μ.map c ≤ ν) (f g : Lp ℝ 2 ν) :
    ⟪pullbackLpTwo hc hμ f, pullbackLpTwo hc hμ g⟫_ℝ = ∫ x, f x * g x ∂μ.map c := by
  have hm : AEStronglyMeasurable (fun x => f x * g x) (μ.map c) :=
    ((Lp.memLp f).mono_measure hμ).aestronglyMeasurable.mul
      ((Lp.memLp g).mono_measure hμ).aestronglyMeasurable
  rw [L2.inner_def, integral_map hc.aemeasurable hm]
  apply integral_congr_ae
  filter_upwards [coe_pullbackLpTwo hc hμ f, coe_pullbackLpTwo hc hμ g] with x hx hy
  rw [hx, hy, real_inner_comm, RCLike.inner_apply]
  rfl

variable {I : Type*} [Fintype I] (dirs : I → (ℝ × ℝ) × Space)
variable {R a b S R₀ : ℝ}
variable {ρb : C(BallForcingDomain R, ℝ)} {ρx : C(UnitSphere, ℝ)}
variable {cb : BallForcingDomain R → Domain} {cx : ShellForcingDomain a b → Domain}

local notation "Src" => JoinedL2Source R a b S ρb ρx
local notation "S₂" => Lp ℝ 2 (periodicEnergyMeasure R₀)
local notation "μb" => ballForcingMeasure R ρb
local notation "μx" => shellForcingMeasure a b S ρx
local notation "νb" => Measure.map cb μb
local notation "νx" => Measure.map cx μx
local notation "Core" => periodicDirichletCore R₀

/-- Pull back a periodic source to the two native source charts. The measure
identity includes both the partition of the physical domain and its Jacobians. -/
noncomputable def shiftedNativeSourceTransfer (hb : Measurable cb) (hx : Measurable cx)
    (hμ : νb + νx = periodicEnergyMeasure R₀) : S₂ →L[ℝ] Src :=
  (WithLp.prodContinuousLinearEquiv 1 ℝ _ _).symm.toContinuousLinearMap.comp
    ((pullbackLpTwo hb (show νb ≤ periodicEnergyMeasure R₀ from hμ ▸ Measure.le_add_right le_rfl)).prod
      (pullbackLpTwo hx (show νx ≤ periodicEnergyMeasure R₀ from hμ ▸ Measure.le_add_left le_rfl)))

/-- The native test is the sum of the two pulled-back value-slot pairings. -/
noncomputable def shiftedNativeSourceTest (hb : Measurable cb) (hx : Measurable cx)
    (hμ : νb + νx = periodicEnergyMeasure R₀) (v : Core) : Src →L[ℝ] ℝ :=
  let t := (periodicDirichletCoreInclusion dirs R₀ v).val none
  (innerSL ℝ (pullbackLpTwo hb (show νb ≤ periodicEnergyMeasure R₀ from hμ ▸ Measure.le_add_right le_rfl) t)).comp
    (WithLp.fstL 1 ℝ _ _) +
  (innerSL ℝ (pullbackLpTwo hx (show νx ≤ periodicEnergyMeasure R₀ from hμ ▸ Measure.le_add_left le_rfl) t)).comp
    (WithLp.sndL 1 ℝ _ _)

/-- Section 6.5, Theorem 3(i). The two-chart source transfer and test satisfy the periodic readback
identity. -/
theorem shiftedNativeSourceTest_transfer (hb : Measurable cb) (hx : Measurable cx)
    (hμ : νb + νx = periodicEnergyMeasure R₀) (f : S₂) (v : Core) :
    shiftedNativeSourceTest dirs hb hx hμ v (shiftedNativeSourceTransfer hb hx hμ f) =
      periodicEnergySourceTest dirs R₀ f (periodicDirichletCoreInclusion dirs R₀ v) := by
  let t := (periodicDirichletCoreInclusion dirs R₀ v).val none
  have hb' : νb ≤ periodicEnergyMeasure R₀ := hμ ▸ Measure.le_add_right le_rfl
  have hx' : νx ≤ periodicEnergyMeasure R₀ := hμ ▸ Measure.le_add_left le_rfl
  simp only [shiftedNativeSourceTest, shiftedNativeSourceTransfer, periodicEnergySourceTest,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    WithLp.prodContinuousLinearEquiv_symm_apply, ContinuousLinearMap.prod_apply]
  change ⟪pullbackLpTwo hb hb' t, pullbackLpTwo hb hb' f⟫_ℝ +
    ⟪pullbackLpTwo hx hx' t, pullbackLpTwo hx hx' f⟫_ℝ = ⟪f, t⟫_ℝ
  rw [inner_pullbackLpTwo, inner_pullbackLpTwo, L2.inner_def]
  have hInt : Integrable (fun x : Domain => t x * f x) (periodicEnergyMeasure R₀) := by
    refine (L2.integrable_inner (𝕜 := ℝ) f t).congr (Eventually.of_forall fun x => ?_)
    change ⟪f x, t x⟫_ℝ = t x * f x
    rw [RCLike.inner_apply]
    rfl
  have hadd := integral_add_measure (hInt.mono_measure hb') (hInt.mono_measure hx')
  rw [hμ] at hadd
  rw [← hadd]
  apply integral_congr_ae (Eventually.of_forall fun x => ?_)
  change t x * f x = ⟪f x, t x⟫_ℝ
  rw [RCLike.inner_apply]
  rfl

/-- If a core test sees the ball chart, any combined-test realization of
its native source functional contains a test that detects pure ball forcing. -/
theorem exists_pureBall_source_detected_by_combined_tests {Q : Type*}
    (hb : Measurable cb) (hx : Measurable cx)
    (hμ : νb + νx = periodicEnergyMeasure R₀) (v : Core)
    (rhs : Q → Src →L[ℝ] ℝ) (combine : ℕ → Q →₀ ℝ)
    (hF : ∀ f, Tendsto (fun j => (combine j).sum fun q c => c * rhs q f) atTop
      (𝓝 (shiftedNativeSourceTest dirs hb hx hμ v f)))
    (hv : ¬ ∀ᵐ x ∂μb, (periodicDirichletCoreInclusion dirs R₀ v).val none (cb x) = 0) :
    ∃ (f : Src) (q : Q), f.snd = 0 ∧ rhs q f ≠ 0 := by
  let t := (periodicDirichletCoreInclusion dirs R₀ v).val none
  have hb' : νb ≤ periodicEnergyMeasure R₀ := hμ ▸ Measure.le_add_right le_rfl
  let g := pullbackLpTwo hb hb' t
  have hg : g ≠ 0 := by
    intro he
    apply hv
    filter_upwards [coe_pullbackLpTwo hb hb' t, Lp.coeFn_zero (E := ℝ) (p := 2) (μ := μb)] with x h hzero
    change g x = t (cb x) at h
    rw [he, hzero] at h
    exact h.symm
  let f : Src := WithLp.toLp 1 (g, 0)
  by_contra! hall
  have hz (q : Q) : rhs q f = 0 := hall f q rfl
  have ht : Tendsto (fun _ : ℕ => 0) atTop (𝓝 (shiftedNativeSourceTest dirs hb hx hμ v f)) :=
    (hF f).congr (fun j => by classical simp [Finsupp.sum, hz])
  have he := tendsto_nhds_unique ht tendsto_const_nhds
  simp only [shiftedNativeSourceTest] at he
  have hx' : νx ≤ periodicEnergyMeasure R₀ := hμ ▸ Measure.le_add_left le_rfl
  change ⟪g, g⟫_ℝ + (innerSL ℝ (pullbackLpTwo hx hx' t)) 0 = 0 at he
  rw [map_zero, add_zero, real_inner_self_eq_norm_sq] at he
  exact hg (norm_eq_zero.mp (mul_self_eq_zero.mp (by simpa only [pow_two] using he)))

end Source

section Radial

variable {R a b S : ℝ}
local notation "E" => JoinedPhysicalModalL2 R a b S
local notation "Hx" => JoinedPhysicalShellScalarL2 a b S

/-- The two radial averages enclose the order's bounded flux coefficient. -/
noncomputable def shiftedOrderShellSandwich (M : Order → Hx →L[ℝ] Hx)
    (n : Order) (τ : ℝ) : Hx →L[ℝ] Hx :=
  joinedShellAverage a b S τ ∘L (M n ∘L joinedShellAverage a b S τ)

/-- Move both native radial averages, and the coefficient between them,
to the test side of the shell flux pairing. -/
theorem inner_shiftedOrderShellSandwich (M : Order → Hx →L[ℝ] Hx)
    (n : Order) (τ : ℝ) (v u : Hx) :
    ⟪v, shiftedOrderShellSandwich M n τ u⟫_ℝ =
      ⟪shiftedOrderShellSandwich (fun j => (M j).adjoint) n τ v, u⟫_ℝ := by
  change ⟪v, joinedShellAverage a b S τ (M n (joinedShellAverage a b S τ u))⟫_ℝ =
    ⟪joinedShellAverage a b S τ ((M n).adjoint (joinedShellAverage a b S τ v)), u⟫_ℝ
  rw [← joinedShellAverage_symm, ← ContinuousLinearMap.adjoint_inner_left,
    ← joinedShellAverage_symm]

/-- The unaveraged coefficient is the strong limit of the two-sided radial
regularization, including along the entire interval of positive widths. -/
theorem tendsto_shiftedOrderShellSandwich (M : Order → Hx →L[ℝ] Hx)
    (n : Order) (v : Hx) :
    Tendsto (fun τ : ℝ => shiftedOrderShellSandwich M n τ v) (𝓝[>] 0) (𝓝 (M n v)) := by
  have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝 0 := nhdsWithin_le_nhds
  have hv := (tendsto_joinedShellAverage a b S v).mono_left hle
  have hMv : Tendsto (fun τ => M n (joinedShellAverage a b S τ v)) (𝓝[>] 0) (𝓝 (M n v)) :=
    ((M n).continuous.tendsto v).comp hv
  have hfixed := (tendsto_joinedShellAverage a b S (M n v)).mono_left hle
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (g := fun τ => ‖M n (joinedShellAverage a b S τ v) - M n v‖ +
    ‖joinedShellAverage a b S τ (M n v) - M n v‖) (fun _ => norm_nonneg _) (fun τ => ?_) ?_
  · change ‖joinedShellAverage a b S τ (M n (joinedShellAverage a b S τ v)) - M n v‖ ≤
      ‖M n (joinedShellAverage a b S τ v) - M n v‖ +
        ‖joinedShellAverage a b S τ (M n v) - M n v‖
    calc
      _ ≤ ‖joinedShellAverage a b S τ (M n (joinedShellAverage a b S τ v)) -
          joinedShellAverage a b S τ (M n v)‖ +
          ‖joinedShellAverage a b S τ (M n v) - M n v‖ := norm_sub_le_norm_sub_add_norm_sub ..
      _ ≤ _ := by
        rw [← map_sub]
        let d : Hx := M n (joinedShellAverage a b S τ v) - M n v
        have h₁ : ‖joinedShellAverage a b S τ d‖ ≤ ‖joinedShellAverage a b S τ‖ * ‖d‖ :=
          (joinedShellAverage a b S τ).le_opNorm d
        have h₂ : ‖joinedShellAverage a b S τ‖ * ‖d‖ ≤ ‖d‖ :=
          mul_le_of_le_one_left (norm_nonneg d) (norm_joinedShellAverage_le a b S τ)
        exact add_le_add (h₁.trans h₂) le_rfl
  · simpa only [add_zero] using (tendsto_iff_norm_sub_tendsto_zero.mp hMv).add
      (tendsto_iff_norm_sub_tendsto_zero.mp hfixed)

/-- Section 5.4: the shell flux perturbation converges in the operator norm on ambient energy tests,
not just on fixed fields. -/
theorem tendsto_shiftedOrderShellFluxTest (M : Order → Hx →L[ℝ] Hx)
    (n : Order) (v : Hx) :
    Tendsto (fun τ : ℝ => (innerSL ℝ v).comp
      ((shiftedOrderShellSandwich M n τ).comp (joinedFluxSlot R a b S))) (𝓝[>] 0)
      (𝓝 ((innerSL ℝ ((M n).adjoint v)).comp (joinedFluxSlot R a b S))) := by
  let J := joinedFluxSlot R a b S
  have h := tendsto_shiftedOrderShellSandwich (fun n => (M n).adjoint) n v
  have hcont : Continuous (fun z : Hx => (innerSL ℝ z).comp J) :=
    ((ContinuousLinearMap.compL ℝ E Hx ℝ).flip J).continuous.comp (innerSL ℝ).continuous
  refine ((hcont.tendsto _).comp h).congr ?_
  intro τ
  ext u
  exact (inner_shiftedOrderShellSandwich M n τ v (J u)).symm

end Radial

section BasicB

variable {R a b S : ℝ} {ρb : C(BallForcingDomain R, ℝ)}
local notation "E" => JoinedPhysicalModalL2 R a b S
local notation "Hx" => JoinedPhysicalShellScalarL2 a b S
local notation "Src" => JoinedL2Source R a b S ρb 1
local notation "Sb₂" => Lp ℝ 2 (ballForcingMeasure R ρb)

/-- Section 5.4, (5.40): the native joined estimate uses both components of the source. The radial
test uses the actual flux slot and radial average; the ball contribution is tested directly in the
ball source space. -/
theorem norm_le_shiftedOrder_of_signedNativePairing
    {ε₀ ε τ lam K ρ Cb Ib A₀ : ℝ} (hε : ε ∈ Ioo 0 ε₀)
    (hlam : 0 ≤ lam) (hK : 0 < K) (hρ : 0 < ρ) (hCb : 0 ≤ Cb) (hIb : 0 ≤ Ib)
    (u : E) (f : Src) (tb : Sb₂) (V F MV : Hx) (S₀ : Hx →L[ℝ] Hx) :
    let U := joinedFluxSlot R a b S u
    let hx := joinedShellForcingStripIsometry a b S f.snd
    let E₀ := Ib + ε * (‖U‖ ^ 2 + (lam / K) * ‖V‖ ^ 2 + lam * A₀ ^ 2)
    let ℬ := (Real.sqrt ε)⁻¹ * Real.sqrt E₀
    let T := U + (MV + (ε * lam) • F) + ε • joinedPairingMultiplier (joinedShellAverage a b S τ) S₀ U
    ‖F‖ ≤ 4 * K / ε * ‖U‖ → ‖MV‖ ≤ 5 * lam * ‖V‖ →
    ε * (‖u‖ / ρ) ^ 2 ≤ E₀ → ‖tb‖ ≤ Cb * ℬ →
    (1 / 32) * E₀ ≤ ⟪f.fst, tb⟫_ℝ - ⟪hx, T⟫_ℝ →
    ‖u‖ ≤ ρ * (32 * (1 + 5 * Real.sqrt (lam * K) + 4 * (lam * K) + ε * ‖S₀‖ + Cb) / ε) * ‖f‖ := by
  intro U hx E₀ ℬ T hF hMV hE htb hpair
  have hball : |⟪f.fst, tb⟫_ℝ| ≤ Cb * ‖f.fst‖ * ℬ := calc
    _ ≤ ‖f.fst‖ * ‖tb‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖f.fst‖ * (Cb * ℬ) := mul_le_mul_of_nonneg_left htb (norm_nonneg _)
    _ = _ := by ring
  have hB := joined_basic_B_of_absorbed_pairing (τ := τ) (S₀ := S₀) hε.1 hlam hK
    (by norm_num : (0 : ℝ) < 1 / 32) hIb hCb (norm_nonneg f.fst) hF hMV hpair hball
  let k := 1 + 5 * Real.sqrt (lam * K) + 4 * (lam * K) + ε * ‖S₀‖
  have hεpos := hε.1
  have hk : 0 ≤ k := by dsimp only [k]; positivity
  have hxle : ‖hx‖ ≤ ‖f‖ := by
    dsimp only [hx]
    rw [LinearIsometryEquiv.norm_map]
    exact WithLp.norm_snd_le (x := f)
  have hB' : ε * ℬ ≤ (k * ‖f‖ + Cb * ‖f.fst‖) / (1 / 32) :=
    hB.trans (div_le_div_of_nonneg_right
      (add_le_add (mul_le_mul_of_nonneg_left hxle hk) le_rfl) (by norm_num))
  have hu := le_of_joinedBasicB_conclusion hε.1 (div_nonneg (norm_nonneg u) hρ.le) hE
    (mul_le_mul_of_nonneg_left (WithLp.norm_fst_le (x := f)) hCb) hB'
  calc
    ‖u‖ = ρ * (‖u‖ / ρ) := by field_simp
    _ ≤ ρ * (32 * (k + Cb) / ε * ‖f‖) := mul_le_mul_of_nonneg_left hu hρ.le
    _ = _ := (mul_assoc ..).symm

/-- Section 5.4, (5.40): with the actual shell readout, the extra shell-only absorption in the
shifted transfer would force a solution with a pure ball source to vanish. This is not the estimate
(5.40), which contains both sources. -/
theorem eq_zero_of_pureBall_of_shiftedOrderBasicB
    {ε₀ ε ρ k Cb s E₀ Sb : ℝ} (hε : ε ∈ Ioo 0 ε₀) (u : E) (f : Src)
    (hf : f.snd = 0) (U : Hx) (hGU : ‖u‖ ≤ ρ * ‖U‖) (hE : ε * ‖U‖ ^ 2 ≤ E₀)
    (hS : Cb * Sb ≤ s * ‖joinedShellForcingStripIsometry a b S f.snd‖)
    (hB : ε * ((Real.sqrt ε)⁻¹ * Real.sqrt E₀) ≤
      (k * ‖joinedShellForcingStripIsometry a b S f.snd‖ + Cb * Sb) / (1 / 32)) : u = 0 := by
  have hU := le_of_joinedBasicB_conclusion hε.1 (norm_nonneg U) hE hS hB
  simp only [hf, map_zero, norm_zero, mul_zero] at hU
  rw [norm_le_zero_iff.mp hU, norm_zero, mul_zero] at hGU
  exact norm_le_zero_iff.mp hGU

/-- The shell-only absorption is incompatible with a compactly regularized
radial solve if a base equation test detects a pure ball source. It is
already incompatible on a dense set of inputs to the radial solver. -/
theorem not_shiftedOrderBasicB_shellOnly {ε₀ ε : ℝ} (hε : ε ∈ Ioo 0 ε₀)
    {Q : Type*} (lhs : Q → E →L[ℝ] ℝ) (rhs : Q → Src →L[ℝ] ℝ)
    (G : Src →L[ℝ] E) (hG : ∀ g q, lhs q (G g) = rhs q g)
    (B : E →L[ℝ] Src) (hB : IsCompactOperator B)
    (D : Set Src) (hD : Dense D) {ρ k Cb s : ℝ} (hρ : 0 ≤ ρ) (hk : 0 ≤ k) (hs : 0 ≤ s)
    (f : Src) (hf : f.snd = 0) (q : Q) (hq : rhs q f ≠ 0) :
    ¬ (∀ g ∈ D, ∃ (U : Hx) (E₀ Sb : ℝ),
        let hx := joinedShellForcingStripIsometry a b S (g + B (G g)).snd
        ‖G g‖ ≤ ρ * ‖U‖ ∧ ε * ‖U‖ ^ 2 ≤ E₀ ∧ Cb * Sb ≤ s * ‖hx‖ ∧
          ε * ((Real.sqrt ε)⁻¹ * Real.sqrt E₀) ≤ (k * ‖hx‖ + Cb * Sb) / (1 / 32)) := by
  intro hw
  let C := ρ * (32 * (k + s) / ε)
  let J := WithLp.sndL 1 ℝ Sb₂ (Lp ℝ 2 (shellForcingMeasure a b S 1))
  have hC : 0 ≤ C := by
    dsimp only [C]
    exact mul_nonneg hρ (div_nonneg (mul_nonneg (by norm_num) (add_nonneg hk hs)) hε.1.le)
  have hbound (g : Src) : ‖G g‖ ≤ C * ‖J (g + B (G g))‖ := by
    have hclosed : IsClosed {g : Src | ‖G g‖ ≤ C * ‖J (g + B (G g))‖} :=
      isClosed_le G.continuous.norm (continuous_const.mul
        (J.continuous.comp (continuous_id.add (B.continuous.comp G.continuous))).norm)
    refine closure_minimal (fun g hg => ?_) hclosed (hD g)
    obtain ⟨U, E₀, Sb, hGU, hE, hS, hP⟩ := hw g hg
    have hU := le_of_joinedBasicB_conclusion hε.1 (norm_nonneg U) hE hS hP
    rw [LinearIsometryEquiv.norm_map] at hU
    change ‖G g‖ ≤ C * ‖(g + B (G g)).snd‖
    exact hGU.trans ((mul_le_mul_of_nonneg_left hU hρ).trans_eq (mul_assoc ..).symm)
  obtain ⟨N, hN, _⟩ := exists_compactRegularizedSourceSolver_of_bound G B hB
    (fun g => (hbound g).trans (mul_le_mul_of_nonneg_left (WithLp.norm_snd_le
      (x := g + B (G g))) hC))
  have hz := hbound (N f)
  rw [hN f, show J f = 0 from hf, norm_zero, mul_zero] at hz
  have hu := norm_le_zero_iff.mp hz
  have hf' := hN f
  rw [hu, map_zero, add_zero] at hf'
  apply hq
  rw [← hf', ← hG, hu, map_zero]

end BasicB

section Transfer

variable {R a b S R₀ ε ε₀ α L δ : ℝ} {Ω : ℝ × ℝ} {H d : ℝ → ℝ}
variable {ρb : C(BallForcingDomain R, ℝ)}
local notation "E" => JoinedPhysicalModalL2 R a b S
local notation "Hx" => JoinedPhysicalShellScalarL2 a b S
local notation "Src" => JoinedL2Source R a b S ρb 1
local notation "Core" => periodicDirichletCore R₀
local notation "S₂" => Lp ℝ 2 (periodicEnergyMeasure R₀)
local notation "Kernels" => Order → ℝ → C(ℝ × (OuterTorus × UnitSphere), E →L[ℝ] ℝ)

/-- The regularized perturbation with separate ball and shell kernels, transferred
with the native seam chart and reciprocal acoustic source factors. -/
noncomputable def shiftedOrderNativeRegularizer (Ω : ℝ × ℝ) (ρ : C(BallForcingDomain R, ℝ))
    (hH : Continuous H) (hε : ε ∈ Ioo 0 ε₀) (hα : 0 < α) (hL : 0 < L) (hδ : 0 < δ)
    (hd : Continuous d) (hd₀ : ∀ r, d r ≠ 0) (Kb Kx : Kernels) (n : Order) (τ : ℝ) :
    E →L[ℝ] JoinedL2Source R a b S ρ 1 :=
  joinedNativeFixedWidthPerturbation (a := a) (xc := b) (S := S) (Ω := Ω)
    ρ 1 hH hε.1 hα hL hδ hd hd₀ (Kb n τ) (Kx n τ)

/-- Each fixed-width native perturbation is compact on the joined energy. -/
theorem isCompactOperator_shiftedOrderNativeRegularizer
    (hH : Continuous H) (hε : ε ∈ Ioo 0 ε₀) (hα : 0 < α) (hL : 0 < L) (hδ : 0 < δ)
    (hd : Continuous d) (hd₀ : ∀ r, d r ≠ 0) (Kb Kx : Kernels) (n : Order) (τ : ℝ) :
    IsCompactOperator (shiftedOrderNativeRegularizer (a := a) (b := b) (S := S) (Ω := Ω)
      ρb hH hε hα hL hδ hd hd₀ Kb Kx n τ) :=
  isCompactOperator_joinedNativeFixedWidthPerturbation (a := a) (xc := b) (S := S) (Ω := Ω)
    ρb 1 hH hε.1 hα hL hδ hd hd₀ (Kb n τ) (Kx n τ)

variable {I : Type*} [Fintype I] (dirs : I → (ℝ × ℝ) × Space)
local notation "V" => (periodicDirichletEnergy dirs R₀ : Type _)

/-- Section 6.5, Theorem 3(i). The native source tests, compact chart perturbations and shell
adjoint limit give a periodic solve provided the signed energy estimate and the remaining weak form
identifications hold. The signed estimate uses both source norms, not shell-only absorption. -/
theorem exists_orderIndexed_periodicEnergySolvers_of_signedNativePairing
    {J Q : Type*} (hab : a < b)
    (hH : Continuous H) (hε : ε ∈ Ioo 0 ε₀) (hα : 0 < α) (hL : 0 < L) (hδ : 0 < δ)
    (hd : Continuous d) (hd₀ : ∀ r, d r ≠ 0) (Kb Kx : Kernels)
    (test : Order → J → E →L[ℝ] ℝ)
    (lhs : Order → Q → E →L[ℝ] ℝ) (rhs : Order → Q → Src →L[ℝ] ℝ)
    (G : ∀ n, Src →L[ℝ] joinedDirichletEnergy (test n) (joinedPhysicalModalTrace hab))
    (hG : ∀ n g q, lhs n q (G n g : E) = rhs n q g)
    {cb : BallForcingDomain R → Domain} {cx : ShellForcingDomain a b → Domain}
    (hb : Measurable cb) (hx : Measurable cx)
    (hμ : (ballForcingMeasure R ρb).map cb + (shellForcingMeasure a b S 1).map cx =
      periodicEnergyMeasure R₀)
    (L₀ : Order → Core → E →L[ℝ] ℝ) (combine : Order → Core → ℕ → Q →₀ ℝ)
    (hLcomb : ∀ n v u, Tendsto (fun j => (combine n v j).sum fun q c => c * lhs n q u)
      atTop (𝓝 (L₀ n v u)))
    (hF : ∀ n v f, Tendsto (fun j => (combine n v j).sum fun q c => c * rhs n q f)
      atTop (𝓝 (shiftedNativeSourceTest dirs hb hx hμ v f)))
    (Dsrc : Order → Set Src) (hDsrc : ∀ n, Dense (Dsrc n))
    (lam K ρ Cb : Order → ℝ) (hlam : ∀ n, 0 ≤ lam n) (hK : ∀ n, 0 < K n)
    (hρ : ∀ n, 0 < ρ n) (hCb : ∀ n, 0 ≤ Cb n) (S₀ : Order → Hx →L[ℝ] Hx)
    (hpair : ∀ n τ, 0 < τ → ∀ g, g ∈ Dsrc n →
      let B := shiftedOrderNativeRegularizer (Ω := Ω) ρb hH hε hα hL hδ hd hd₀ Kb Kx n τ
      let u : E := G n g
      let f := g + B u
      let U := joinedFluxSlot R a b S u
      let h := joinedShellForcingStripIsometry a b S f.snd
      ∃ (Vx F MV : Hx) (Ib A₀ : ℝ) (tb : Lp ℝ 2 (ballForcingMeasure R ρb)),
        let E₀ := Ib + ε * (‖U‖ ^ 2 + (lam n / K n) * ‖Vx‖ ^ 2 + lam n * A₀ ^ 2)
        let W := U + (MV + (ε * lam n) • F) +
          ε • joinedPairingMultiplier (joinedShellAverage a b S τ) (S₀ n) U
        0 ≤ Ib ∧ ‖F‖ ≤ 4 * K n / ε * ‖U‖ ∧ ‖MV‖ ≤ 5 * lam n * ‖Vx‖ ∧
        ε * (‖u‖ / ρ n) ^ 2 ≤ E₀ ∧ ‖tb‖ ≤ Cb n * ((Real.sqrt ε)⁻¹ * Real.sqrt E₀) ∧
        (1 / 32) * E₀ ≤ ⟪f.fst, tb⟫_ℝ - ⟪h, W⟫_ℝ)
    (P : Order → ℝ → Core → E →L[ℝ] ℝ) (P₀ : Order → Core → E →L[ℝ] ℝ)
    (hP : ∀ n v, Tendsto (fun τ => P n τ v) (𝓝[>] 0) (𝓝 (P₀ n v)))
    (M : Order → Hx →L[ℝ] Hx) (w : Order → Core → Hx)
    (hsplit : ∀ n τ, 0 < τ → ∀ v,
      (shiftedNativeSourceTest dirs hb hx hμ v).comp
          (shiftedOrderNativeRegularizer (Ω := Ω) ρb hH hε hα hL hδ hd hd₀ Kb Kx n τ) =
        P n τ v + (innerSL ℝ (w n v)).comp
          ((shiftedOrderShellSandwich M n τ).comp (joinedFluxSlot R a b S)))
    (T : ∀ n, joinedDirichletEnergy (test n) (joinedPhysicalModalTrace hab) →L[ℝ] V)
    (embed : Order → V →L[ℝ] E) (hread : ∀ n u, embed n (T n u) = u.val)
    (A : Order → PeriodicEnergyCoefficients I R₀)
    (hform : ∀ n (u v : Core),
      (L₀ n v + (P₀ n v + (innerSL ℝ ((M n).adjoint (w n v))).comp (joinedFluxSlot R a b S)))
          (embed n (periodicDirichletCoreInclusion dirs R₀ u)) =
        periodicEnergyForm dirs R₀ (A n) (periodicDirichletCoreInclusion dirs R₀ u)
          (periodicDirichletCoreInclusion dirs R₀ v)) :
    ∃ G₀ : Order → S₂ →L[ℝ] V,
      ∀ n f v, periodicEnergyForm dirs R₀ (A n) (G₀ n f) v = periodicEnergySourceTest dirs R₀ f v := by
  let c : Ioi (0 : ℝ) → ℝ := Subtype.val
  let l := Filter.comap c (𝓝[>] (0 : ℝ))
  have hmap : l.map c = 𝓝[>] (0 : ℝ) := by
    apply Filter.map_comap_of_mem
    rw [show range c = Ioi (0 : ℝ) from Subtype.range_val]
    exact self_mem_nhdsWithin
  let instNeBotShiftedOrderSolverActual : l.NeBot := (Filter.map_neBot_iff c).mp
    (hmap.symm ▸ nhdsWithin_Ioi_neBot le_rfl)
  let B := shiftedOrderNativeRegularizer (Ω := Ω) ρb hH hε hα hL hδ hd hd₀ Kb Kx
  let F₀ := shiftedNativeSourceTest dirs hb hx hμ
  let C n := ρ n * (32 * (1 + 5 * Real.sqrt (lam n * K n) + 4 * (lam n * K n) +
    ε * ‖S₀ n‖ + Cb n) / ε)
  have hεpos := hε.1
  have hC (n : Order) : 0 ≤ C n := by
    have := (hρ n).le
    have := hCb n
    have := hlam n
    have := (hK n).le
    dsimp only [C]
    positivity
  have hbound (n : Order) (τ : Ioi (0 : ℝ)) (g : Src) (hg : g ∈ Dsrc n) :
      ‖(G n g : E)‖ ≤ C n * ‖g + B n τ (G n g : E)‖ := by
    obtain ⟨Vx, F, MV, Ib, A₀, tb, hIb, hF', hMV, hE, htb, hp⟩ := hpair n τ τ.property g hg
    exact norm_le_shiftedOrder_of_signedNativePairing hε (hlam n) (hK n) (hρ n) (hCb n) hIb
      (G n g : E) (g + B n τ (G n g : E)) tb Vx F MV (S₀ n) hF' hMV hE htb hp
  let Pfull n (τ : ℝ) v := (F₀ v).comp (B n τ)
  let Pfull₀ n v := P₀ n v + (innerSL ℝ ((M n).adjoint (w n v))).comp (joinedFluxSlot R a b S)
  have hfull (n : Order) (v : Core) :
      Tendsto (fun τ : Ioi (0 : ℝ) => Pfull n τ v) l (𝓝 (Pfull₀ n v)) := by
    have ht : Tendsto (fun τ : ℝ => Pfull n τ v) (𝓝[>] 0) (𝓝 (Pfull₀ n v)) := by
      refine ((hP n v).add (tendsto_shiftedOrderShellFluxTest (R := R) M n (w n v))).congr' ?_
      filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with τ hτ
      exact (hsplit n τ hτ v).symm
    exact ht.comp (show Tendsto c l (𝓝[>] 0) from hmap.le)
  have hex (n : Order) : ∃ Gn : S₂ →L[ℝ] V,
      ∀ f v, periodicEnergyForm dirs R₀ (A n) (Gn f) v = periodicEnergySourceTest dirs R₀ f v := by
    obtain ⟨Gn, _, heq⟩ := exists_periodicEnergySolver_of_joinedCompactBound dirs R₀
      (l := l) hab (test n) (lhs n) (rhs n) (G n) (hG n)
      (L₀ n) F₀ (combine n) (hLcomb n) (hF n) (fun τ : Ioi (0 : ℝ) => B n τ)
      (fun τ => isCompactOperator_shiftedOrderNativeRegularizer (Ω := Ω) hH hε hα hL hδ hd hd₀ Kb Kx n τ)
      (hC n) (hDsrc n) (hbound n) (fun τ : Ioi (0 : ℝ) => Pfull n τ) (Pfull₀ n) (hfull n) (fun _ => 0)
      (fun _ => ContinuousLinearMap.id ℝ E) (fun _ => 0)
      (fun τ v => by change Pfull n τ v - Pfull n τ v = _; simp)
      (fun _ => by simp) (fun _ => ContinuousLinearMap.norm_id_le)
      dense_univ (fun _ _ => tendsto_const_nhds) (T n) (embed n) (hread n)
      (shiftedNativeSourceTransfer hb hx hμ) (A n) (fun u v => by simpa only [zero_add] using hform n u v)
      (shiftedNativeSourceTest_transfer dirs hb hx hμ)
    exact ⟨Gn, heq⟩
  choose G₀ hG₀ using hex
  exact ⟨G₀, hG₀⟩

end Transfer

end NLW
