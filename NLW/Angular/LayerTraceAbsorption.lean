module

public import NLW.Angular.InwardActualTrace
public import NLW.Angular.LayerActualMotionJets

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Absorption of the quadratic velocity trace remainder in the moving layer -/

public section

open Set Filter
open scoped ContDiff Topology BigOperators

namespace NLW

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem trace_jet_nonneg {n : ℕ} {p : E} {f : E → ℝ} {C : ℝ}
    (h : LayerMovingJetLE n p f C) : 0 ≤ C :=
  (norm_nonneg _).trans (h 0 (Nat.zero_le n))

private theorem trace_jet_const (n : ℕ) (p : E) (c : ℝ) :
    LayerMovingJetLE n p (fun _ ↦ c) |c| := by
  intro j _
  cases j with
  | zero => rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
  | succ j =>
    rw [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]
    exact abs_nonneg _

private theorem trace_jet_add {n : ℕ} {p : E} {f g : E → ℝ} {C D : ℝ}
    (hf : ContDiffAt ℝ ∞ f p) (hg : ContDiffAt ℝ ∞ g p)
    (h : LayerMovingJetLE n p f C) (h' : LayerMovingJetLE n p g D) :
    LayerMovingJetLE n p (fun z ↦ f z + g z) (C + D) := by
  intro j hj
  change ‖iteratedFDeriv ℝ j (f + g) p‖ ≤ _
  rw [iteratedFDeriv_add_apply (hf.of_le (by simp)) (hg.of_le (by simp))]
  exact (norm_add_le _ _).trans (add_le_add (h j hj) (h' j hj))

private theorem trace_jet_scale {n : ℕ} {p : E} {f : E → ℝ} {C : ℝ}
    (hf : ContDiffAt ℝ ∞ f p) (h : LayerMovingJetLE n p f C) (c : ℝ) :
    LayerMovingJetLE n p (fun z ↦ c * f z) (|c| * C) := by
  intro j hj
  change ‖iteratedFDeriv ℝ j (c • f) p‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply (hf.of_le (by simp)), norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (h j hj) (abs_nonneg _)

private theorem trace_jet_mul {n : ℕ} {p : E} {f g : E → ℝ} {C D : ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (h : LayerMovingJetLE n p f C) (h' : LayerMovingJetLE n p g D) :
    LayerMovingJetLE n p (fun z ↦ f z * g z) (2 ^ n * (C * D)) := by
  intro j hj
  have hsum : ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) = 2 ^ j := by
    exact_mod_cast Nat.sum_range_choose j
  refine (norm_iteratedFDeriv_mul_le hf hg p (by simp)).trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (C * D) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (h i ((Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans hj))
          (h' _ ((Nat.sub_le j i).trans hj)) (norm_nonneg _) (trace_jet_nonneg h)) (by positivity)
    _ = 2 ^ j * (C * D) := by rw [← Finset.sum_mul, hsum]
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj)
      (mul_nonneg (trace_jet_nonneg h) (trace_jet_nonneg h'))

private theorem norm_trace_iteratedFDeriv_inv (n : ℕ) (y : ℝ) :
    ‖iteratedFDeriv ℝ n (Inv.inv : ℝ → ℝ) y‖ = (n.factorial : ℝ) * |y⁻¹| ^ (n + 1) := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate, iter_deriv_inv]
  have h : (-1 - (n : ℤ)) = -((n + 1 : ℕ) : ℤ) := by omega
  rw [h, zpow_neg, zpow_natCast, ← inv_pow]
  simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Real.norm_eq_abs,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n.factorial)]

private theorem trace_jet_inv {n : ℕ} {p : E} {f : E → ℝ} {C I : ℝ}
    (hf : ContDiff ℝ ∞ f) (hf₀ : ∀ z, f z ≠ 0)
    (h : LayerMovingJetLE n p f C) (hI : 1 ≤ I) (hm : |(f p)⁻¹| ≤ I) :
    LayerMovingJetLE n p (fun z ↦ (f z)⁻¹)
      ((n.factorial : ℝ) ^ 2 * I ^ (n + 1) * max 1 C ^ n) := by
  let U : Set ℝ := ({0} : Set ℝ)ᶜ
  have hU : IsOpen U := isClosed_singleton.isOpen_compl
  have hbase : 1 ≤ max 1 C := le_max_left _ _
  intro j hj
  refine (norm_iteratedFDeriv_comp_le' (fun _ ⟨z, hz⟩ ↦ hz ▸ hf₀ z) hU.uniqueDiffOn
    (contDiffOn_inv ℝ (n := ∞)) hf (by simp) p (C := (n.factorial : ℝ) * I ^ (n + 1))
    (D := max 1 C) ?_ ?_).trans ?_
  · intro i hi
    rw [iteratedFDerivWithin_of_isOpen _ hU (show f p ∈ U from hf₀ p),
      norm_trace_iteratedFDeriv_inv]
    have hin := hi.trans hj
    exact mul_le_mul (Nat.cast_le.mpr (Nat.factorial_le hin))
      ((pow_le_pow_left₀ (abs_nonneg _) hm _).trans
        (pow_le_pow_right₀ hI (Nat.succ_le_succ hin))) (by positivity) (by positivity)
  · intro i hi hij
    exact (h i (hij.trans hj)).trans ((le_max_right _ _).trans
      (by simpa only [pow_one] using pow_le_pow_right₀ hbase hi))
  · rw [pow_two]
    calc
      _ ≤ (n.factorial : ℝ) * ((n.factorial : ℝ) * I ^ (n + 1)) * max 1 C ^ n :=
        mul_le_mul (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.factorial_le hj))
          (by positivity)) (pow_le_pow_right₀ hbase hj) (by positivity) (by positivity)
      _ = _ := by ring

/-- A jet bound for the reciprocal endpoint slope remainder, with budgets
for the effective trace coefficient, the slope profile, the radial remainder,
and the reciprocal of the physical trace. -/
@[expose] noncomputable def layerTraceSlopeBudget (n : ℕ) (C KZ Kl I : ℝ) : ℝ :=
  let D := (n.factorial : ℝ) ^ 2 * I ^ (n + 1) * max 1 (1 + C) ^ n
  2 ^ n * ((Kl + 2 ^ n * ((1 + KZ) * (2 * C + 2 ^ n * (C * C)))) * (2 ^ n * (D * D)))

/-- The absorbed trace coefficient has jets bounded by the sum of the two
trace budgets. The reciprocal slope remainder inherits its bound from the
trace margin and the differentiated trace expansion. -/
theorem layer_trace_reciprocal_slope_jets {n : ℕ} {p : E} {ε m Kq Kw KZ Kl : ℝ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hm : 0 < m) {q w Z l T : E → ℝ}
    (hq : ContDiff ℝ ∞ q) (hw : ContDiff ℝ ∞ w)
    (hZ : ContDiff ℝ ∞ Z) (hl : ContDiff ℝ ∞ l)
    (hT : ∀ z, T z = 1 + ε * q z + ε ^ 2 * w z)
    (hT₀ : ∀ z, T z ≠ 0) (hTp : m ≤ |T p|)
    (hqj : LayerMovingJetLE n p q Kq) (hwj : LayerMovingJetLE n p w Kw)
    (hZj : LayerMovingJetLE n p Z KZ) (hlj : LayerMovingJetLE n p l Kl) :
    let qEff := fun z ↦ q z + ε * w z
    LayerMovingJetLE n p qEff (Kq + Kw) ∧
    LayerMovingJetLE n p
      (fun z ↦ (l z + (1 - Z z) * (2 * qEff z + ε * qEff z ^ 2)) / T z ^ 2)
      (layerTraceSlopeBudget n (Kq + Kw) KZ Kl (max 1 m⁻¹)) := by
  intro qEff
  have hqEff : ContDiff ℝ ∞ qEff := hq.add (contDiff_const.mul hw)
  have scale (f : E → ℝ) (hf : ContDiff ℝ ∞ f) {C : ℝ}
      (hfj : LayerMovingJetLE n p f C) :
      LayerMovingJetLE n p (fun z ↦ ε * f z) C := by
    intro j hj
    exact (trace_jet_scale hf.contDiffAt hfj ε j hj).trans
      (by rw [abs_of_pos hε]; exact mul_le_of_le_one_left (trace_jet_nonneg hfj) hε₁)
  have hEj := trace_jet_add hq.contDiffAt (contDiff_const.mul hw).contDiffAt hqj (scale w hw hwj)
  refine ⟨hEj, ?_⟩
  have hTe : T = fun z ↦ 1 + ε * qEff z := by
    funext z
    rw [hT]
    dsimp [qEff]
    ring
  have hTs : ContDiff ℝ ∞ T := hTe.symm ▸ contDiff_const.add (contDiff_const.mul hqEff)
  have hTj : LayerMovingJetLE n p T (1 + (Kq + Kw)) := by
    rw [hTe]
    simpa only [abs_one] using trace_jet_add contDiffAt_const
      (contDiff_const.mul hqEff).contDiffAt (trace_jet_const n p 1) (scale qEff hqEff hEj)
  have hTi : |(T p)⁻¹| ≤ max 1 m⁻¹ := by
    rw [abs_inv]
    exact (inv_le_inv₀ (hm.trans_le hTp) hm |>.mpr hTp).trans (le_max_right _ _)
  have hinvj := trace_jet_inv hTs hT₀ hTj (le_max_left _ _) hTi
  have hinv : ContDiff ℝ ∞ (fun z ↦ (T z)⁻¹) := hTs.inv hT₀
  have hneg := trace_jet_scale hZ.contDiffAt hZj (-1)
  have hZ' : LayerMovingJetLE n p (fun z ↦ 1 - Z z) (1 + KZ) := by
    simpa only [abs_one, abs_neg, neg_one_mul, one_mul, sub_eq_add_neg] using
      trace_jet_add contDiffAt_const (contDiff_const.mul hZ).contDiffAt (trace_jet_const n p 1) hneg
  have hsq := trace_jet_mul hqEff hqEff hEj hEj
  have htwo := trace_jet_scale hqEff.contDiffAt hEj 2
  have hpoly : LayerMovingJetLE n p (fun z ↦ 2 * qEff z + ε * (qEff z * qEff z))
      (2 * (Kq + Kw) + 2 ^ n * ((Kq + Kw) * (Kq + Kw))) := by
    simpa only [abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)] using
      trace_jet_add (contDiff_const.mul hqEff).contDiffAt
        (contDiff_const.mul (hqEff.mul hqEff)).contDiffAt htwo (scale _ (hqEff.mul hqEff) hsq)
  have hsmooth : ContDiff ℝ ∞ (fun z ↦ 2 * qEff z + ε * (qEff z * qEff z)) := (contDiff_const.mul hqEff).add (contDiff_const.mul (hqEff.mul hqEff))
  have hprod := trace_jet_mul ((contDiff_const (c := (1 : ℝ))).sub hZ) hsmooth hZ' hpoly
  have hnum := trace_jet_add hl.contDiffAt ((contDiff_const.sub hZ).mul hsmooth).contDiffAt hlj hprod
  simpa only [layerTraceSlopeBudget, div_eq_mul_inv, pow_two (qEff _), ← inv_pow, pow_two ((T _)⁻¹)] using
    trace_jet_mul (hl.add ((contDiff_const.sub hZ).mul hsmooth)) (hinv.mul hinv) hnum
      (trace_jet_mul hinv hinv hinvj hinvj)

/-- The moving tilt estimate for the actual quadratic trace expansion at radius one.
The bound on the reciprocal endpoint slope is supplied by the physical trace margin. -/
theorem layer_actual_moved_tilt_sub_trace_jets
    {ε J K D M KV KZ Kq Kw Kl KQ KS m : ℝ}
    (n : ℕ) (p : E) (hε : 0 < ε) (hε₁ : ε ≤ 1) (r : E →L[ℝ] ℝ) (v₀ v₁ v₂ vᵣ : E)
    (hv₀ : r v₀ = 0) (hv₁ : r v₁ = 0) (hv₂ : r v₂ = 0) (hvᵣ : r vᵣ = 0)
    {A q w Z l s : E → ℝ} {Q R : ℝ × E → ℝ}
    (hA : ContDiff ℝ ∞ A) (hQ : ContDiff ℝ ∞ Q) (hR : ContDiff ℝ ∞ R)
    (hq : ContDiff ℝ ∞ q) (hw : ContDiff ℝ ∞ w) (hZ : ContDiff ℝ ∞ Z) (hl : ContDiff ℝ ∞ l) (hs : ContDiff ℝ ∞ s)
    (hRpos : ∀ z, R z ≠ 0)
    (hm : 0 < m) (hRp : m ≤ |R (1, p)|)
    (hR₀ : ∀ z, R (1, z) = 1 + ε * q z + ε ^ 2 * w z)
    (hR₁ : ∀ z, inwardTraceDirectional (1, 0) R (1, z) = -1 + Z z + ε * l z)
    (hQ₁ : ∀ z, inwardTraceDirectional (1, 0) (inwardTraceDirectional (0, v₀) Q) (0, z) =
      -Z z + ε * s z)
    :
    let V := layerMovingOutgoingChange ε r Q
    let B := fun z ↦ A z - r z + ε * V z
    let F := fun z : ℝ × E ↦ (1 - 1 / R (1 + ε * z.1, z.2)) / ε
    let KL := layerTraceSlopeBudget n (Kq + Kw) KZ Kl (max 1 m⁻¹)
    LayerMovingJetLE (n + 1) p A K →
    LayerMovingJetLE (n + 1) p B K →
    LayerMovingJetLE (n + 1) p (fun z ↦ B z - A z) D →
    LayerMovingJetLE (n + 1) p V KV →
    LayerMovingJetLE n p Z KZ →
    LayerMovingJetLE n p q Kq →
    LayerMovingJetLE n p w Kw →
    LayerMovingJetLE n p l Kl →
    LayerMovingJetLE n p r K →
    LayerMovingJetLE n p s KS →
    0 ≤ M → 0 ≤ KQ →
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1, ∀ j ≤ n,
      ‖iteratedFDeriv ℝ j (inwardTraceDirectional (1, 0) (inwardTraceDirectional (1, 0) F))
        (u * ((1 - t) * (ε * A p) + t * (ε * B p)), p)‖ ≤ M) →
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1, ∀ j ≤ n,
      ‖iteratedFDeriv ℝ j (inwardTraceDirectional (1, 0) (inwardTraceDirectional (1, 0)
        (inwardTraceDirectional (0, v₀) Q))) (u * (t * (ε * r p)), p)‖ ≤ KQ) →
    LayerMovingJetLE n p (fun z ↦ layerMovingNegativeTilt ε J v₀ v₁ v₂ vᵣ F B z -
      layerMovingNegativeTilt ε J v₀ v₁ v₂ vᵣ F A z)
      (ε * (2 ^ n * (K * (2 ^ n * (K * (n.factorial * KQ * max 1 K ^ n)))) +
        2 ^ n * (K * KS) + 2 ^ n * (KV * KZ) + 2 ^ n * (max D KV * KL) +
        2 ^ n * (max D KV * (2 ^ n * (K * (n.factorial * M * max 1 K ^ n)))) +
        4⁻¹ * (2 ^ n * (max D KV * (K + K))) *
          (‖v₁‖ ^ 2 + ‖v₂‖ ^ 2 + (J ^ 2)⁻¹ * ‖vᵣ‖ ^ 2))) := by
  intro V B F KL hAj hBj hDj hVj hZj hqj hwj hlj hrj hsj hM hKQ hF₂ hQ₂
  let qEff := fun z ↦ q z + ε * w z
  have hqEff : ContDiff ℝ ∞ qEff := hq.add (contDiff_const.mul hw)
  have hR₀' (z : E) : R (1, z) = 1 + ε * qEff z := by
    rw [hR₀]
    dsimp [qEff]
    ring
  have hLj := (layer_trace_reciprocal_slope_jets hε hε₁ hm hq hw hZ hl hR₀
    (fun z ↦ hRpos (1, z)) hRp hqj hwj hZj hlj).2
  exact layer_actual_moved_tilt_sub_endpoint_jets hε hε₁ r v₀ v₁ v₂ vᵣ
    hv₀ hv₁ hv₂ hvᵣ hA hQ hR hqEff hZ hl hs hRpos hR₀' hR₁ hQ₁ n p
    hAj hBj hDj hVj hZj hLj hrj hsj hM hKQ hF₂ hQ₂

private theorem trace_directional_congr {f g : E → ℝ} {p : E}
    (h : f =ᶠ[𝓝 p] g) (v : E) :
    inwardTraceDirectional v f =ᶠ[𝓝 p] inwardTraceDirectional v g :=
  h.fderiv.mono fun _ hz ↦ congrFun (congrArg DFunLike.coe hz) v

private theorem trace_jet_congr {n : ℕ} {p : E} {f g : E → ℝ} {C : ℝ}
    (he : f =ᶠ[𝓝 p] g) (h : LayerMovingJetLE n p g C) : LayerMovingJetLE n p f C :=
  fun j hj ↦ (he.iteratedFDeriv ℝ j).eq_of_nhds.symm ▸ h j hj

omit [NormedSpace ℝ E] in
private theorem trace_eventuallyEq_comp {X : Type*} [TopologicalSpace X]
    {f g : E → ℝ} {a : X → E} {p : X}
    (he : f =ᶠ[𝓝 (a p)] g) (ha : ContinuousAt a p) : f ∘ a =ᶠ[𝓝 p] g ∘ a :=
  ha he

/-- Extend a smooth chart function near a closed subset of its domain.
If the function and the exterior constant are positive, the extension remains positive. -/
theorem exists_contDiff_trace_extension [FiniteDimensional ℝ E]
    {U K : Set E} {f : E → ℝ} (hU : IsOpen U) (hK : IsClosed K) (hKU : K ⊆ U)
    (hf : ContDiffOn ℝ ∞ f U) (c : ℝ) :
    ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ (∀ z ∈ K, g =ᶠ[𝓝 z] f) ∧
      ((∀ z ∈ U, 0 < f z) → 0 < c → ∀ z, 0 < g z) := by
  obtain ⟨V, hVo, hKV, hVU⟩ := normal_exists_closure_subset hK hU hKU
  obtain ⟨W, hWo, hVW, hWU⟩ := normal_exists_closure_subset isClosed_closure hU hVU
  obtain ⟨χ, hχ, hχr, hχs, hχv⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) hWo isClosed_closure hVW
  let g := fun z ↦ χ z * f z + (1 - χ z) * c
  have hcst (z : E) (hz : z ∉ W) : g z = c := by
    have hzero : χ z = 0 := by
      simpa only [← Function.notMem_support, hχs] using hz
    simp [g, hzero]
  refine ⟨g, contDiff_iff_contDiffAt.mpr (fun z ↦ ?_), ?_, ?_⟩
  · by_cases hz : z ∈ U
    · exact (hχ.contDiffAt.mul ((hf z hz).contDiffAt (hU.mem_nhds hz))).add
        ((contDiffAt_const.sub hχ.contDiffAt).mul contDiffAt_const)
    · have hout : z ∈ (closure W)ᶜ := fun h ↦ hz (hWU h)
      refine (contDiffAt_const (c := c)).congr_of_eventuallyEq ?_
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hout] with y hy
      exact hcst y (fun h ↦ hy (subset_closure h))
  · intro z hz
    filter_upwards [hVo.mem_nhds (hKV hz)] with y hy
    have hone := (hχv y).mp (subset_closure hy)
    simp [g, hone]
  · intro hpos hc z
    by_cases hz : z ∈ W
    · have hr := hχr (mem_range_self z)
      have hχpos : 0 < χ z := lt_of_le_of_ne hr.1 (Ne.symm (by
        have : z ∈ Function.support χ := hχs.symm ▸ hz
        exact this))
      exact add_pos_of_pos_of_nonneg
        (mul_pos hχpos (hpos z (hWU (subset_closure hz))))
        (mul_nonneg (sub_nonneg.mpr hr.2) hc.le)
    · rw [hcst z hz]
      exact hc

/-- The trace absorption estimate on an open chart. The incoming and outgoing
profiles are needed only near the radial segments in their respective charts.
The remainder identities are used as germs at the evaluated tangential point. -/
theorem layer_actual_moved_tilt_sub_trace_jets_local
    {ε J K D M KV KZ Kq Kw Kl KQ KS m : ℝ}
    (n : ℕ) (p : E) (hε : 0 < ε) (hε₁ : ε ≤ 1) (r : E →L[ℝ] ℝ) (v₀ v₁ v₂ vᵣ : E)
    (hv₀ : r v₀ = 0) (hv₁ : r v₁ = 0) (hv₂ : r v₂ = 0) (hvᵣ : r vᵣ = 0)
    {A q w Z l s : E → ℝ} {Q R : ℝ × E → ℝ}
    [FiniteDimensional ℝ E] {U : Set E} {UQ UR : Set (ℝ × E)}
    (hU : IsOpen U) (hp : p ∈ U) (hUQ : IsOpen UQ) (hUR : IsOpen UR)
    (hA : ContDiffOn ℝ ∞ A U) (hQ : ContDiffOn ℝ ∞ Q UQ) (hR : ContDiffOn ℝ ∞ R UR)
    (hq : ContDiffOn ℝ ∞ q U) (hZ : ContDiffOn ℝ ∞ Z U)
    (hRpos : ∀ z ∈ UR, 0 < R z) (hm : 0 < m) (hRp : m ≤ |R (1, p)|)
    (hR₀ : ∀ᶠ z in 𝓝 p, R (1, z) = 1 + ε * q z + ε ^ 2 * w z)
    (hR₁ : ∀ᶠ z in 𝓝 p,
      inwardTraceDirectional (1, 0) R (1, z) = -1 + Z z + ε * l z)
    (hQ₁ : ∀ᶠ z in 𝓝 p,
      inwardTraceDirectional (1, 0) (inwardTraceDirectional (0, v₀) Q) (0, z) =
        -Z z + ε * s z)
    :
    let V := layerMovingOutgoingChange ε r Q
    let B := fun z ↦ A z - r z + ε * V z
    let F := fun z : ℝ × E ↦ (1 - 1 / R (1 + ε * z.1, z.2)) / ε
    let KL := layerTraceSlopeBudget n (Kq + Kw) KZ Kl (max 1 m⁻¹)
    (∀ t ∈ Icc (0 : ℝ) 1, (t * (ε * r p), p) ∈ UQ) →
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1,
      (1 + ε * (u * ((1 - t) * (ε * A p) + t * (ε * B p))), p) ∈ UR) →
    LayerMovingJetLE (n + 1) p A K →
    LayerMovingJetLE (n + 1) p B K →
    LayerMovingJetLE (n + 1) p (fun z ↦ B z - A z) D →
    LayerMovingJetLE (n + 1) p V KV →
    LayerMovingJetLE n p Z KZ →
    LayerMovingJetLE n p q Kq →
    LayerMovingJetLE n p w Kw →
    LayerMovingJetLE n p l Kl →
    LayerMovingJetLE n p r K →
    LayerMovingJetLE n p s KS →
    0 ≤ M → 0 ≤ KQ →
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1, ∀ j ≤ n,
      ‖iteratedFDeriv ℝ j (inwardTraceDirectional (1, 0) (inwardTraceDirectional (1, 0) F))
        (u * ((1 - t) * (ε * A p) + t * (ε * B p)), p)‖ ≤ M) →
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1, ∀ j ≤ n,
      ‖iteratedFDeriv ℝ j (inwardTraceDirectional (1, 0) (inwardTraceDirectional (1, 0)
        (inwardTraceDirectional (0, v₀) Q))) (u * (t * (ε * r p)), p)‖ ≤ KQ) →
    LayerMovingJetLE n p (fun z ↦ layerMovingNegativeTilt ε J v₀ v₁ v₂ vᵣ F B z -
      layerMovingNegativeTilt ε J v₀ v₁ v₂ vᵣ F A z)
      (ε * (2 ^ n * (K * (2 ^ n * (K * (n.factorial * KQ * max 1 K ^ n)))) +
        2 ^ n * (K * KS) + 2 ^ n * (KV * KZ) + 2 ^ n * (max D KV * KL) +
        2 ^ n * (max D KV * (2 ^ n * (K * (n.factorial * M * max 1 K ^ n)))) +
        4⁻¹ * (2 ^ n * (max D KV * (K + K))) *
          (‖v₁‖ ^ 2 + ‖v₂‖ ^ 2 + (J ^ 2)⁻¹ * ‖vᵣ‖ ^ 2))) := by
  intro V B F KL hsegQ hsegR hAj hBj hDj hVj hZj hqj hwj hlj hrj hsj hM hKQ hF₂ hQ₂
  have hunit : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have hzero : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  let pathQ := fun t : ℝ ↦ (t * (ε * r p), p)
  let pathR := fun a : ℝ × ℝ ↦
    (1 + ε * (a.2 * ((1 - a.1) * (ε * A p) + a.1 * (ε * B p))), p)
  have hpathQ : Continuous pathQ := by unfold pathQ; fun_prop
  have hpathR : Continuous pathR := by unfold pathR; fun_prop
  have hcompactQ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).image hpathQ
  have hIcc : IsCompact (Icc (0 : ℝ) 1) := isCompact_Icc
  have hcompactR := (hIcc.prod hIcc).image hpathR
  obtain ⟨Q', hQ', heQ, _⟩ := exists_contDiff_trace_extension hUQ hcompactQ.isClosed
    (image_subset_iff.mpr hsegQ) hQ 0
  obtain ⟨R', hR', heR, hpos⟩ := exists_contDiff_trace_extension hUR hcompactR.isClosed
    (image_subset_iff.mpr (fun a ha ↦ hsegR a.1 ha.1 a.2 ha.2)) hR 1
  obtain ⟨A', hA', heA, _⟩ := exists_contDiff_trace_extension hU isClosed_singleton
    (singleton_subset_iff.mpr hp) hA 0
  obtain ⟨q', hq', heq, _⟩ := exists_contDiff_trace_extension hU isClosed_singleton
    (singleton_subset_iff.mpr hp) hq 0
  obtain ⟨Z', hZ', heZ, _⟩ := exists_contDiff_trace_extension hU isClosed_singleton
    (singleton_subset_iff.mpr hp) hZ 0
  replace heA := heA p rfl
  replace heq := heq p rfl
  replace heZ := heZ p rfl
  have heQ₁ : Q' =ᶠ[𝓝 (ε * r p, p)] Q := by
    simpa only [pathQ, one_mul] using heQ (pathQ 1) ⟨1, hunit, rfl⟩
  have heQ₀ : Q' =ᶠ[𝓝 (0, p)] Q := by
    simpa only [pathQ, zero_mul] using heQ (pathQ 0) ⟨0, hzero, rfl⟩
  have heR₀ : R' =ᶠ[𝓝 (1, p)] R := by
    simpa only [pathR, zero_mul, mul_zero, add_zero] using
      heR (pathR (0, 0)) ⟨(0, 0), ⟨hzero, hzero⟩, rfl⟩
  let w' := fun z ↦ (R' (1, z) - 1 - ε * q' z) / ε ^ 2
  let l' := fun z ↦ (inwardTraceDirectional (1, 0) R' (1, z) + 1 - Z' z) / ε
  let s' := fun z ↦ (inwardTraceDirectional (1, 0) (inwardTraceDirectional (0, v₀) Q') (0, z) +
    Z' z) / ε
  have hs₀ (a : ℝ) : ContDiff ℝ ∞ (fun z : E ↦ (a, z)) := contDiff_const.prodMk contDiff_id
  have hw' : ContDiff ℝ ∞ w' :=
    (((hR'.comp (hs₀ 1)).sub contDiff_const).sub (contDiff_const.mul hq')).div_const _
  have hl' : ContDiff ℝ ∞ l' :=
    ((((contDiff_inwardTraceDirectional hR' (1, 0)).comp (hs₀ 1)).add contDiff_const).sub hZ').div_const _
  have hs' : ContDiff ℝ ∞ s' := (((contDiff_inwardTraceDirectional
    (contDiff_inwardTraceDirectional hQ' (0, v₀)) (1, 0)).comp (hs₀ 0)).add hZ').div_const _
  have hew : w' =ᶠ[𝓝 p] w := by
    have he := trace_eventuallyEq_comp (a := fun z : E ↦ (1, z)) heR₀ (hs₀ 1).continuous.continuousAt
    filter_upwards [he, heq, hR₀] with z hz hqz hRz
    change R' (1, z) = R (1, z) at hz
    dsimp only [w']
    rw [hz, hqz, hRz]
    field_simp [hε.ne']
    ring
  have hel : l' =ᶠ[𝓝 p] l := by
    have he := trace_eventuallyEq_comp (a := fun z : E ↦ (1, z))
      (trace_directional_congr heR₀ (1, 0)) (hs₀ 1).continuous.continuousAt
    filter_upwards [he, heZ, hR₁] with z hz hZz hRz
    change inwardTraceDirectional (1, 0) R' (1, z) =
      inwardTraceDirectional (1, 0) R (1, z) at hz
    dsimp only [l']
    rw [hz, hZz, hRz]
    field_simp [hε.ne']
    ring
  have hes : s' =ᶠ[𝓝 p] s := by
    have he := trace_eventuallyEq_comp (a := fun z : E ↦ (0, z))
      (trace_directional_congr (trace_directional_congr heQ₀ (0, v₀)) (1, 0))
      (hs₀ 0).continuous.continuousAt
    filter_upwards [he, heZ, hQ₁] with z hz hZz hQz
    change inwardTraceDirectional (1, 0) (inwardTraceDirectional (0, v₀) Q') (0, z) =
      inwardTraceDirectional (1, 0) (inwardTraceDirectional (0, v₀) Q) (0, z) at hz
    dsimp only [s']
    rw [hz, hZz, hQz]
    field_simp [hε.ne']
    ring
  have hR₀' (z : E) : R' (1, z) = 1 + ε * q' z + ε ^ 2 * w' z := by
    dsimp only [w']
    field_simp [hε.ne']
    ring
  have hR₁' (z : E) :
      inwardTraceDirectional (1, 0) R' (1, z) = -1 + Z' z + ε * l' z := by
    dsimp only [l']
    field_simp [hε.ne']
    ring
  have hQ₁' (z : E) :
      inwardTraceDirectional (1, 0) (inwardTraceDirectional (0, v₀) Q') (0, z) =
        -Z' z + ε * s' z := by
    dsimp only [s']
    field_simp [hε.ne']
    ring
  let V' := layerMovingOutgoingChange ε r Q'
  let B' := fun z ↦ A' z - r z + ε * V' z
  let F' := fun z : ℝ × E ↦ (1 - 1 / R' (1 + ε * z.1, z.2)) / ε
  have heV : V' =ᶠ[𝓝 p] V := by
    have he₁ := trace_eventuallyEq_comp (a := fun z ↦ (ε * r z, z)) heQ₁ (by fun_prop)
    have he₀ := trace_eventuallyEq_comp (a := fun z : E ↦ (0, z)) heQ₀
      (hs₀ 0).continuous.continuousAt
    filter_upwards [he₁, he₀] with z hz₁ hz₀
    change (Q' (ε * r z, z) - Q' (0, z)) / ε = (Q (ε * r z, z) - Q (0, z)) / ε
    rw [show Q' (ε * r z, z) = Q (ε * r z, z) from hz₁,
      show Q' (0, z) = Q (0, z) from hz₀]
  have heB : B' =ᶠ[𝓝 p] B :=
    (heA.sub (Filter.EventuallyEq.rfl)).add ((Filter.EventuallyEq.rfl (f := fun _ : E ↦ ε)).mul heV)
  have heD : (fun z ↦ B' z - A' z) =ᶠ[𝓝 p] (fun z ↦ B z - A z) := heB.sub heA
  have heF (t u : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1) :
      F' =ᶠ[𝓝 (u * ((1 - t) * (ε * A p) + t * (ε * B p)), p)] F := by
    have he := heR (pathR (t, u)) ⟨(t, u), ⟨ht, hu⟩, rfl⟩
    have hc : Continuous (fun z : ℝ × E ↦ (1 + ε * z.1, z.2)) := by fun_prop
    have he' := trace_eventuallyEq_comp (a := fun z : ℝ × E ↦ (1 + ε * z.1, z.2))
      (p := (u * ((1 - t) * (ε * A p) + t * (ε * B p)), p)) he hc.continuousAt
    filter_upwards [he'] with z hz
    change R' (1 + ε * z.1, z.2) = R (1 + ε * z.1, z.2) at hz
    simp only [F', F, hz]
  have hF₂' (t) (ht : t ∈ Icc (0 : ℝ) 1) (u) (hu : u ∈ Icc (0 : ℝ) 1) (j) (hj : j ≤ n) :
      ‖iteratedFDeriv ℝ j (inwardTraceDirectional (1, 0) (inwardTraceDirectional (1, 0) F'))
        (u * ((1 - t) * (ε * A' p) + t * (ε * B' p)), p)‖ ≤ M := by
    rw [heA.eq_of_nhds, heB.eq_of_nhds]
    exact (trace_jet_congr (trace_directional_congr (trace_directional_congr (heF t u ht hu)
      (1, 0)) (1, 0)) (hF₂ t ht u hu)) j hj
  have hQ₂' (t) (ht : t ∈ Icc (0 : ℝ) 1) (u) (hu : u ∈ Icc (0 : ℝ) 1) (j) (hj : j ≤ n) :
      ‖iteratedFDeriv ℝ j (inwardTraceDirectional (1, 0) (inwardTraceDirectional (1, 0)
        (inwardTraceDirectional (0, v₀) Q'))) (u * (t * (ε * r p)), p)‖ ≤ KQ := by
    have htu : u * t ∈ Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg hu.1 ht.1, (mul_le_of_le_one_left ht.1 hu.2).trans ht.2⟩
    have he := heQ (pathQ (u * t)) ⟨u * t, htu, rfl⟩
    change Q' =ᶠ[𝓝 ((u * t) * (ε * r p), p)] Q at he
    rw [mul_assoc] at he
    exact (trace_jet_congr (trace_directional_congr (trace_directional_congr
      (trace_directional_congr he (0, v₀)) (1, 0)) (1, 0)) (hQ₂ t ht u hu)) j hj
  have hestimate := layer_actual_moved_tilt_sub_trace_jets (J := J) n p hε hε₁ r v₀ v₁ v₂ vᵣ
    hv₀ hv₁ hv₂ hvᵣ hA' hQ' hR' hq' hw' hZ' hl' hs'
    (fun z ↦ (hpos hRpos zero_lt_one z).ne') hm (heR₀.eq_of_nhds.symm ▸ hRp)
    hR₀' hR₁' hQ₁' (trace_jet_congr heA hAj) (trace_jet_congr heB hBj)
    (trace_jet_congr heD hDj) (trace_jet_congr heV hVj) (trace_jet_congr heZ hZj)
    (trace_jet_congr heq hqj) (trace_jet_congr hew hwj) (trace_jet_congr hel hlj) hrj
    (trace_jet_congr hes hsj) hM hKQ hF₂' hQ₂'
  have htilt {G' G : E → ℝ} (heG : G' =ᶠ[𝓝 p] G) (hG' : ContinuousAt G' p)
      (he : F' =ᶠ[𝓝 (ε * G p, p)] F) :
      layerMovingNegativeTilt ε J v₀ v₁ v₂ vᵣ F' G' =ᶠ[𝓝 p]
        layerMovingNegativeTilt ε J v₀ v₁ v₂ vᵣ F G := by
    have hh : ContinuousAt (fun z : E ↦ (ε * G' z, z)) p :=
      (continuousAt_const.mul hG').prodMk continuousAt_id
    have he' : F' =ᶠ[𝓝 (ε * G' p, p)] F := by rwa [heG.eq_of_nhds]
    have hcomp := trace_eventuallyEq_comp (a := fun z ↦ (ε * G' z, z)) (p := p) he' hh
    filter_upwards [heG, hcomp, trace_directional_congr heG v₀, trace_directional_congr heG v₁,
      trace_directional_congr heG v₂, trace_directional_congr heG vᵣ]
      with z hz hFz h₀ h₁ h₂ hᵣ
    change F' (ε * G' z, z) = F (ε * G' z, z) at hFz
    rw [hz] at hFz
    simp only [layerMovingNegativeTilt, layerMovingSlope, hz, h₀, h₁, h₂, hᵣ, hFz]
  have hB' : ContinuousAt B' p := by
    have hQcont := hQ'.continuous
    have hAcont := hA'.continuous
    apply Continuous.continuousAt
    unfold B' V' layerMovingOutgoingChange
    fun_prop
  have heFA : F' =ᶠ[𝓝 (ε * A p, p)] F := by
    simpa only [sub_zero, one_mul, zero_mul, add_zero] using heF 0 1 hzero hunit
  have heFB : F' =ᶠ[𝓝 (ε * B p, p)] F := by
    simpa only [sub_self, one_mul, zero_mul, zero_add] using heF 1 1 hunit hunit
  exact trace_jet_congr ((htilt heB hB' heFB).sub
    (htilt heA hA'.continuous.continuousAt heFA)).symm hestimate

private theorem trace_jet_of_unit_directions {n : ℕ} {p : E} {f : E → ℝ} {C : ℝ}
    (hC : 0 ≤ C)
    (h : ∀ j ≤ n, ∀ v : Fin j → E, (∀ i, ‖v i‖ ≤ 1) →
      |iteratedFDeriv ℝ j f p v| ≤ C) : LayerMovingJetLE n p f C := by
  intro j hj
  let T := iteratedFDeriv ℝ j f p
  apply T.opNorm_le_bound hC
  intro v
  by_cases hz : ∃ i, v i = 0
  · obtain ⟨i, hi⟩ := hz
    rw [show T v = 0 from T.toMultilinearMap.map_coord_zero i hi, norm_zero]
    exact mul_nonneg hC (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
  · have hn (i : Fin j) : ‖v i‖ ≠ 0 := fun he ↦ hz ⟨i, norm_eq_zero.mp he⟩
    let b := fun i ↦ ‖v i‖⁻¹ • v i
    have hb (i : Fin j) : ‖b i‖ = 1 := by
      rw [show b i = ‖v i‖⁻¹ • v i from rfl, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (hn i)]
    have he : (fun i ↦ ‖v i‖ • b i) = v := by
      funext i
      rw [show b i = ‖v i‖⁻¹ • v i from rfl, smul_smul, mul_inv_cancel₀ (hn i), one_smul]
    have hmap := T.toMultilinearMap.map_smul_univ (fun i ↦ ‖v i‖) b
    change T (fun i ↦ ‖v i‖ • b i) = (∏ i, ‖v i‖) • T b at hmap
    rw [he] at hmap
    rw [hmap, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _),
      mul_comm C]
    exact mul_le_mul_of_nonneg_left (h j hj b (fun i ↦ (hb i).le))
      (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)

private theorem iteratedFDeriv_trace_slice {R : ℝ × E → ℝ} (hR : ContDiff ℝ ∞ R)
    (a : ℝ) (p : E) (j : ℕ) (v : Fin j → E) :
    iteratedFDeriv ℝ j (fun z ↦ R (a, z)) p v =
      iteratedFDeriv ℝ j R (a, p) (fun i ↦ (0, v i)) := by
  let L := ContinuousLinearMap.inr ℝ ℝ E
  have hL (z : E) : (a, (0 : E)) + L z = (a, z) := by
    simp only [L, ContinuousLinearMap.inr_apply, Prod.mk_add_mk, add_zero, zero_add]
  let f := fun z : ℝ × E ↦ R ((a, (0 : E)) + z)
  have hf : ContDiff ℝ ∞ f := hR.comp (contDiff_const.add contDiff_id)
  have he : (fun z ↦ R (a, z)) = f ∘ L := funext fun z ↦ congrArg R (hL z).symm
  rw [he]
  rw [L.iteratedFDeriv_comp_right hf p (by simp)]
  change iteratedFDeriv ℝ j (fun z ↦ R ((a, (0 : E)) + z)) (L p) (fun i ↦ L (v i)) = _
  rw [iteratedFDeriv_comp_add_left, hL]
  rfl

private theorem iteratedFDeriv_trace_radial_slice {R : ℝ × E → ℝ} (hR : ContDiff ℝ ∞ R)
    (a : ℝ) (p : E) (j : ℕ) (v : Fin j → E) :
    iteratedFDeriv ℝ j (fun z ↦ inwardTraceDirectional (1, 0) R (a, z)) p v =
      iteratedFDeriv ℝ (j + 1) R (a, p) (Fin.snoc (fun i ↦ (0, v i)) (1, 0)) := by
  rw [iteratedFDeriv_trace_slice (contDiff_inwardTraceDirectional hR _),
    iteratedFDeriv_succ_apply_right, Fin.init_snoc, Fin.snoc_last]
  exact iteratedFDeriv_clm_apply_const_apply (hR.fderiv_right (m := ∞) (by simp)) (by simp)

private theorem trace_iteratedFDeriv_const_apply (c : ℝ) (j : ℕ) (p : E) (v : Fin j → E) :
    iteratedFDeriv ℝ j (fun _ ↦ c) p v = if j = 0 then c else 0 := by
  cases j with
  | zero => simp only [iteratedFDeriv_zero_apply, ite_true]
  | succ j => simp only [iteratedFDeriv_succ_const, Pi.zero_apply, zero_apply,
      Nat.succ_ne_zero, ite_false]

/-- Radius-one value and radial slope estimates in unit tangential directions
give operator-norm bounds for the two normalized trace remainders. The mixed
derivatives are taken at fixed chart parameters before restricting to radius one. -/
theorem layer_trace_remainder_jets_of_mixed_bounds {n : ℕ} {p : E} {ε C D : ℝ}
    (hε : 0 < ε) (hC : 0 ≤ C) (hD : 0 ≤ D)
    {R : ℝ × E → ℝ} {q Z : E → ℝ}
    (hR : ContDiff ℝ ∞ R) (hq : ContDiff ℝ ∞ q) (hZ : ContDiff ℝ ∞ Z)
    (hval : ∀ j ≤ n, ∀ v : Fin j → E, (∀ i, ‖v i‖ ≤ 1) →
      |iteratedFDeriv ℝ j R (1, p) (fun i ↦ (0, v i)) -
        ((if j = 0 then 1 else 0) + ε * iteratedFDeriv ℝ j q p v)| ≤ C * ε ^ 2)
    (hder : ∀ j ≤ n, ∀ v : Fin j → E, (∀ i, ‖v i‖ ≤ 1) →
      |iteratedFDeriv ℝ (j + 1) R (1, p) (Fin.snoc (fun i ↦ (0, v i)) (1, 0)) -
        ((if j = 0 then -1 else 0) + iteratedFDeriv ℝ j Z p v)| ≤ D * ε) :
    LayerMovingJetLE n p (fun z ↦ (R (1, z) - (1 + ε * q z)) / ε ^ 2) C ∧
    LayerMovingJetLE n p
      (fun z ↦ (inwardTraceDirectional (1, 0) R (1, z) - (-1 + Z z)) / ε) D := by
  have hs : ContDiff ℝ ∞ (fun z : E ↦ ((1 : ℝ), z)) := contDiff_const.prodMk contDiff_id
  have hRval := hR.comp hs
  have hRslope := (contDiff_inwardTraceDirectional hR (1, 0)).comp hs
  have quotient {f g : E → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
      {c K : ℝ} (hc : 0 < c) (hK : 0 ≤ K)
      (hb : ∀ j ≤ n, ∀ v : Fin j → E, (∀ i, ‖v i‖ ≤ 1) →
        |iteratedFDeriv ℝ j f p v - iteratedFDeriv ℝ j g p v| ≤ K * c) :
      LayerMovingJetLE n p (fun z ↦ (f z - g z) / c) K := by
    apply trace_jet_of_unit_directions hK
    intro j hj v hv
    have he : (fun z ↦ (f z - g z) / c) = c⁻¹ • (f - g) := by
      funext z
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, div_eq_inv_mul]
    have hsub : ContDiffAt ℝ j (f - g) p := (hf.sub hg).contDiffAt.of_le (by simp)
    rw [he, iteratedFDeriv_const_smul_apply hsub,
      iteratedFDeriv_sub_apply (hf.of_le (by simp)).contDiffAt (hg.of_le (by simp)).contDiffAt,
      smul_apply, sub_apply, smul_eq_mul,
      abs_mul, abs_of_pos (inv_pos.mpr hc), ← div_eq_inv_mul]
    exact (div_le_iff₀ hc).mpr (hb j hj v hv)
  constructor
  · apply quotient hRval (contDiff_const.add (contDiff_const.mul hq)) (sq_pos_of_pos hε) hC
    intro j hj v hv
    have he : (fun z ↦ 1 + ε * q z) = (fun _ ↦ 1) + ε • q := rfl
    have hscale : ContDiffAt ℝ j (ε • q) p := (hq.const_smul ε).contDiffAt.of_le (by simp)
    change |iteratedFDeriv ℝ j (fun z ↦ R (1, z)) p v -
      iteratedFDeriv ℝ j (fun z ↦ 1 + ε * q z) p v| ≤ _
    rw [he, iteratedFDeriv_add_apply contDiffAt_const hscale,
      iteratedFDeriv_const_smul_apply (hq.of_le (by simp)).contDiffAt,
      add_apply, smul_apply, smul_eq_mul,
      trace_iteratedFDeriv_const_apply, iteratedFDeriv_trace_slice hR]
    exact hval j hj v hv
  · apply quotient hRslope (contDiff_const.add hZ) hε hD
    intro j hj v hv
    change |iteratedFDeriv ℝ j (fun z ↦ inwardTraceDirectional (1, 0) R (1, z)) p v -
      iteratedFDeriv ℝ j ((fun _ ↦ -1) + Z) p v| ≤ _
    rw [iteratedFDeriv_add_apply contDiffAt_const (hZ.of_le (by simp)).contDiffAt,
      add_apply, trace_iteratedFDeriv_const_apply,
      iteratedFDeriv_trace_radial_slice hR]
    exact hder j hj v hv

/-- On the physical slab, the within derivatives used in the actual velocity
trace estimates give the normalized remainder jets on a local chart. The
radius-one point may also lie on the boundary of the slab. -/
theorem layer_trace_remainder_jets_of_within_bounds [FiniteDimensional ℝ E]
    {n : ℕ} {p : E} {a ε C D : ℝ} (ha : a ≤ 1) (hε : 0 < ε) (hC : 0 ≤ C) (hD : 0 ≤ D)
    {R : ℝ × E → ℝ} {q Z : E → ℝ} {U : Set (ℝ × E)} {V : Set E}
    (hU : IsOpen U) (hV : IsOpen V) (hpU : (1, p) ∈ U) (hpV : p ∈ V)
    (hR : ContDiffOn ℝ ∞ R U) (hq : ContDiffOn ℝ ∞ q V) (hZ : ContDiffOn ℝ ∞ Z V)
    (hval : ∀ j ≤ n, ∀ v : Fin j → E, (∀ i, ‖v i‖ ≤ 1) →
      |iteratedFDerivWithin ℝ (j + 0) R (Ici a ×ˢ univ) (1, p)
        (Fin.append (fun i ↦ (0, v i)) (fun _ : Fin 0 ↦ (1, 0))) -
        ((if j = 0 then 1 else 0) + ε * iteratedFDeriv ℝ j q p v)| ≤ C * ε ^ 2)
    (hder : ∀ j ≤ n, ∀ v : Fin j → E, (∀ i, ‖v i‖ ≤ 1) →
      |iteratedFDerivWithin ℝ (j + 1) R (Ici a ×ˢ univ) (1, p)
        (Fin.append (fun i ↦ (0, v i)) (fun _ : Fin 1 ↦ (1, 0))) -
        ((if j = 0 then -1 else 0) + iteratedFDeriv ℝ j Z p v)| ≤ D * ε) :
    LayerMovingJetLE n p (fun z ↦ (R (1, z) - (1 + ε * q z)) / ε ^ 2) C ∧
    LayerMovingJetLE n p
      (fun z ↦ (inwardTraceDirectional (1, 0) R (1, z) - (-1 + Z z)) / ε) D := by
  obtain ⟨R', hR', heR, _⟩ := exists_contDiff_trace_extension hU isClosed_singleton
    (singleton_subset_iff.mpr hpU) hR 0
  obtain ⟨q', hq', heq, _⟩ := exists_contDiff_trace_extension hV isClosed_singleton
    (singleton_subset_iff.mpr hpV) hq 0
  obtain ⟨Z', hZ', heZ, _⟩ := exists_contDiff_trace_extension hV isClosed_singleton
    (singleton_subset_iff.mpr hpV) hZ 0
  replace heR := heR (1, p) rfl
  replace heq := heq p rfl
  replace heZ := heZ p rfl
  have hR₀ : ContDiffAt ℝ ∞ R (1, p) := (hR _ hpU).contDiffAt (hU.mem_nhds hpU)
  have hmem : (1, p) ∈ Ici a ×ˢ (univ : Set E) := ⟨ha, mem_univ p⟩
  have hamb (j : ℕ) :
      iteratedFDerivWithin ℝ j R (Ici a ×ˢ univ) (1, p) = iteratedFDeriv ℝ j R' (1, p) :=
    (iteratedFDerivWithin_eq_iteratedFDeriv
      ((uniqueDiffOn_Ici a).prod uniqueDiffOn_univ) (hR₀.of_le (by simp))
      hmem).trans ((heR.iteratedFDeriv ℝ j).eq_of_nhds.symm)
  have hsnoc (j : ℕ) (v : Fin j → E) :
      Fin.append (fun i ↦ ((0 : ℝ), v i)) (fun _ : Fin 1 ↦ (1, 0)) =
        Fin.snoc (fun i ↦ (0, v i)) (1, 0) :=
    Fin.append_right_eq_snoc _ _
  obtain ⟨hw, hl⟩ := layer_trace_remainder_jets_of_mixed_bounds hε hC hD hR' hq' hZ'
    (fun j hj v hv ↦ by
      have h := hval j hj v hv
      rw [hamb, Fin.append_right_nil _ _ rfl] at h
      rw [(heq.iteratedFDeriv ℝ j).eq_of_nhds]
      simpa only [Nat.add_zero, Function.comp_def, Fin.cast_eq_self] using h)
    (fun j hj v hv ↦ by
      rw [(heZ.iteratedFDeriv ℝ j).eq_of_nhds, ← hsnoc j v, ← hamb]
      exact hder j hj v hv)
  have hin : ContinuousAt (fun z : E ↦ ((1 : ℝ), z)) p := by fun_prop
  have hev := trace_eventuallyEq_comp heR hin
  have hed := trace_eventuallyEq_comp (trace_directional_congr heR (1, 0)) hin
  constructor
  · refine trace_jet_congr (he := EventuallyEq.symm ?_) hw
    filter_upwards [hev, heq] with z hz hqz
    change R' (1, z) = R (1, z) at hz
    rw [hz, hqz]
  · refine trace_jet_congr (he := EventuallyEq.symm ?_) hl
    filter_upwards [hed, heZ] with z hz hZz
    change inwardTraceDirectional (1, 0) R' (1, z) = inwardTraceDirectional (1, 0) R (1, z) at hz
    rw [hz, hZz]

/-- The actual inward trace jets on the physical slab supply the two
remainder budgets used in the open-chart moving tilt estimate. -/
theorem layer_trace_remainder_jets_of_actual_trace {n : ℕ} {p : InwardTraceParameters}
    {a ε C D : ℝ} (ha : a ≤ 1) (hε : 0 < ε) (hC : 0 ≤ C) (hD : 0 ≤ D)
    {R : ℝ × InwardTraceParameters → ℝ} {q Z : InwardTraceParameters → ℝ}
    {U : Set (ℝ × InwardTraceParameters)} {V : Set InwardTraceParameters}
    (hU : IsOpen U) (hV : IsOpen V) (hpU : (1, p) ∈ U) (hpV : p ∈ V)
    (hR : ContDiffOn ℝ ∞ R U) (hq : ContDiffOn ℝ ∞ q V) (hZ : ContDiffOn ℝ ∞ Z V)
    (hval : ∀ j ≤ n, ∀ v : Fin j → InwardTraceParameters, (∀ i, ‖v i‖ ≤ 1) →
      |inwardActualTraceJet a R 0 v 1 p -
        ((if j = 0 then 1 else 0) + ε * iteratedFDeriv ℝ j q p v)| ≤ C * ε ^ 2)
    (hder : ∀ j ≤ n, ∀ v : Fin j → InwardTraceParameters, (∀ i, ‖v i‖ ≤ 1) →
      |inwardActualTraceJet a R 1 v 1 p -
        ((if j = 0 then -1 else 0) + iteratedFDeriv ℝ j Z p v)| ≤ D * ε) :
    LayerMovingJetLE n p (fun z ↦ (R (1, z) - (1 + ε * q z)) / ε ^ 2) C ∧
    LayerMovingJetLE n p
      (fun z ↦ (inwardTraceDirectional (1, 0) R (1, z) - (-1 + Z z)) / ε) D := by
  apply layer_trace_remainder_jets_of_within_bounds ha hε hC hD hU hV hpU hpV hR hq hZ
  · simpa only [inwardActualTraceJet] using hval
  · simpa only [inwardActualTraceJet] using hder

end NLW
