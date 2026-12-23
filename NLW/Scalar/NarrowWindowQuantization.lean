module

public import NLW.Scalar.NarrowGapSymbolJets
public import NLW.Scalar.WindowPhysicalSharp

import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Slice quantization of the simultaneous narrow-gap tests -/

public section

namespace NLW

noncomputable section

open Filter MeasureTheory Set WithLp
open scoped ContDiff ComplexConjugate ComplexOrder FourierTransform InnerProductSpace Matrix Matrix.Norms.Elementwise Topology

local notation "MatR" => Matrix (Fin 2) (Fin 2) ℝ
local notation "MatC" => Matrix (Fin 2) (Fin 2) ℂ
local notation "PairL²" => PiLp 2 (fun _ : Fin 2 ↦ Lp ℂ 2 (volume : Measure Space))

/-- The angular-frequency Weyl pairing, with the exterior value separated as
a zero-shift contribution. -/
@[expose] noncomputable def narrowWindowWeylPairing (y₀ : Space) (H : ℝ)
    (q : Space → Space → MatC) (u v : PairL²) : ℂ :=
  windowMatrixWeylPairing
    (fun i j l z ↦ windowMatrixSpatialFourier (fun y w ↦ q y w - q y₀ w) z i j l)
    (q y₀) (2 * Real.pi * H) u v

/-- The compact Weyl kernel is evaluated at the angular midpoint
`π H (ξ + η)` in Mathlib Fourier coordinates. The exterior symbol
acts at the output frequency through the zero-shift atom. -/
theorem narrowWindow_fourier_row_eq (q : Space → Space → MatC) (y₀ : Space)
    (H : ℝ) (u : PairL²) (i : Fin 2) (ξ : Space) :
    let a := fun y z ↦ q y z - q y₀ z
    windowMatrixWeylFourierRow (fun i j l z ↦ windowMatrixSpatialFourier a z i j l)
      (q y₀) (2 * Real.pi * H) u i ξ =
      ∑ j, ((∫ η : Space, windowMatrixSpatialFourier a
        ((Real.pi * H) • (ξ + η)) i j (ξ - η) * (𝓕 (u j) : Lp ℂ 2 volume) η) +
        q y₀ ((2 * Real.pi * H) • ξ) i j * (𝓕 (u j) : Lp ℂ 2 volume) ξ) := by
  dsimp only
  rw [windowMatrixWeylFourierRow, Finset.sum_apply]
  have hhalf : (2 * Real.pi * H) / 2 = Real.pi * H := by ring
  simp only [Pi.add_apply, weylFourierOp_scaled_volume_eq, weylFourierOp_scaled_dirac_zero, hhalf]

private theorem jet_affine_slice {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : F → G} (J : E →L[ℝ] F) (hJ : ‖J‖ ≤ 1) (c : F)
    {N : ℕ∞ω} (hf : ContDiff ℝ N f) {r : ℕ} (hr : r ≤ N) (x : E) :
    ‖iteratedFDeriv ℝ r (fun y ↦ f (J y + c)) x‖ ≤
      ‖iteratedFDeriv ℝ r f (J x + c)‖ := by
  have hf' : ContDiff ℝ N (fun y ↦ f (y + c)) :=
    hf.comp (contDiff_id.add contDiff_const)
  change ‖iteratedFDeriv ℝ r ((fun y ↦ f (y + c)) ∘ J) x‖ ≤ _
  rw [J.iteratedFDeriv_comp_right hf' x hr, iteratedFDeriv_comp_add_right]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hJ)

private theorem norm_inl_le_one : ‖ContinuousLinearMap.inl ℝ Space Space‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  simp

private theorem norm_inr_le_one : ‖ContinuousLinearMap.inr ℝ Space Space‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  simp

private theorem jet_freeze {q : Space → Space → MatC} {y₀ : Space} {L : ℝ}
    (hq : ∀ i j, ContDiff ℝ 10 (fun t : Space × Space ↦ q t.1 t.2 i j))
    (hL : ∀ r ≤ 10, ∀ t i j,
      ‖iteratedFDeriv ℝ r (fun v : Space × Space ↦ q v.1 v.2 i j) t‖ ≤ L) :
    ∀ r ≤ 10, ∀ t : Space × Space, ∀ i j,
      ‖iteratedFDeriv ℝ r (fun v : Space × Space ↦ q y₀ v.2 i j) t‖ ≤ L := by
  let J : Space × Space →L[ℝ] Space × Space :=
    (ContinuousLinearMap.inr ℝ Space Space).comp (ContinuousLinearMap.snd ℝ Space Space)
  have hJ : ‖J‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    change ‖((0 : Space), x.2)‖ ≤ _
    rw [one_mul, norm_prod_le_iff]
    exact ⟨by simp, norm_snd_le x⟩
  intro r hr t i j
  have heq (v : Space × Space) : J v + (y₀, 0) = (y₀, v.2) := by
    change ((0 : Space), v.2) + (y₀, 0) = _
    simp
  simpa only [heq] using
    (jet_affine_slice J hJ (y₀, 0) (hq i j) (by exact_mod_cast hr) t).trans
      (hL r hr (J t + (y₀, 0)) i j)

private theorem compact_part_support {K : Set Space} (hK : IsCompact K)
    {q : Space → Space → MatC} {y₀ : Space}
    (hext : ∀ y ∉ K, ∀ z, q y z = q y₀ z) (z : Space) (i j : Fin 2) :
    tsupport (fun y ↦ (q y z - q y₀ z) i j) ⊆ K :=
  closure_minimal (fun y hy ↦ by
    by_contra hn
    apply hy
    change (q y z - q y₀ z) i j = 0
    rw [hext y hn z, sub_self, Matrix.zero_apply]) hK.isClosed

private theorem compact_part_jets {q : Space → Space → MatC} {L : ℝ} (y₀ : Space)
    (hq : ∀ i j, ContDiff ℝ 10 (fun t : Space × Space ↦ q t.1 t.2 i j))
    (hL : ∀ r ≤ 10, ∀ t i j,
      ‖iteratedFDeriv ℝ r (fun v : Space × Space ↦ q v.1 v.2 i j) t‖ ≤ L) :
    (∀ i j, ContDiff ℝ 10 (fun t : Space × Space ↦ (q t.1 t.2 - q y₀ t.2) i j)) ∧
    (∀ r ≤ 10, ∀ t i j,
      ‖iteratedFDeriv ℝ r (fun v : Space × Space ↦ (q v.1 v.2 - q y₀ v.2) i j) t‖ ≤ 2 * L) := by
  have hp (i j : Fin 2) : ContDiff ℝ 10 (fun t : Space × Space ↦ q y₀ t.2 i j) :=
    (hq i j).comp (contDiff_const.prodMk contDiff_snd)
  refine ⟨fun i j ↦ (hq i j).sub (hp i j), ?_⟩
  intro r hr t i j
  have hr' : (r : ℕ∞ω) ≤ 10 := by exact_mod_cast hr
  change ‖iteratedFDeriv ℝ r ((fun v : Space × Space ↦ q v.1 v.2 i j) -
    (fun v : Space × Space ↦ q y₀ v.2 i j)) t‖ ≤ _
  rw [iteratedFDeriv_sub_apply ((hq i j).contDiffAt.of_le hr') ((hp i j).contDiffAt.of_le hr')]
  exact (norm_sub_le _ _).trans ((add_le_add (hL r hr t i j)
    (jet_freeze hq hL r hr t i j)).trans_eq (by ring))

/-- Fourier inversion of the compact part and the frozen exterior value
recovers the metric symbol. The compact part has an integrable shift envelope
from its first eight spatial jets. -/
theorem narrowWindow_fourier_reconstruction {K : Set Space} (hK : IsCompact K)
    {q : Space → Space → MatC} {y₀ : Space} {L : ℝ}
    (hq : ∀ i j, ContDiff ℝ 10 (fun t : Space × Space ↦ q t.1 t.2 i j))
    (hL : ∀ r ≤ 10, ∀ t i j,
      ‖iteratedFDeriv ℝ r (fun v : Space × Space ↦ q v.1 v.2 i j) t‖ ≤ L)
    (hext : ∀ y ∉ K, ∀ z, q y z = q y₀ z) :
    let a := fun y z ↦ q y z - q y₀ z
    ∃ A : Space → ℝ,
      (∀ l, A l = (4112 * (9 * (volume.real K * (2 * L)))) * japaneseBracket l ^ (-8 : ℤ)) ∧
      Integrable A ∧ (∀ z i j l, ‖windowMatrixSpatialFourier a z i j l‖ ≤ A l) ∧
      ∀ z y, windowMatrixSymbol (windowMatrixSpatialFourier a z) (q y₀ z) y = q y z := by
  dsimp only
  let a := fun y z ↦ q y z - q y₀ z
  obtain ⟨ha, hd⟩ := compact_part_jets y₀ hq hL
  have hs := compact_part_support hK hext
  have ha₈ (z : Space) (i j : Fin 2) : ContDiff ℝ 8 (fun y ↦ a y z i j) :=
    ((ha i j).of_le (by norm_num : (8 : ℕ∞ω) ≤ 10)).comp (contDiff_id.prodMk contDiff_const)
  have hsp (r : ℕ) (hr : r ≤ 8) (y z : Space) (i j : Fin 2) :
      ‖iteratedFDeriv ℝ r (fun x ↦ a x z i j) y‖ ≤ 2 * L := by
    have h := jet_affine_slice _ norm_inl_le_one (0, z) (ha i j)
      (by exact_mod_cast (show r ≤ 10 by omega)) y
    simp only [ContinuousLinearMap.inl_apply, Prod.mk_add_mk, add_zero, zero_add] at h
    exact h.trans (hd r (by omega) (y, z) i j)
  obtain ⟨A, hA, hi, hb⟩ := exists_window_matrix_fourier_envelope hK ha₈ hs
    (window_matrix_integral_spatial_derivatives_le hK ha₈ hs hsp)
  obtain ⟨_, _, hinv⟩ := window_matrix_fourier_of_compact_support hK
    (fun i j ↦ (ha i j).continuous) hs hi hb (q y₀)
  refine ⟨A, hA, hi, hb, fun z y ↦ ?_⟩
  rw [hinv]
  exact sub_add_cancel _ _

/-- The integrable Fourier majorant controls absolute convergence
at almost every output and the norm of each compact shift operator.
The bound holds at any frequency rescaling. -/
theorem narrowWindow_fourier_shift_bound {K : Set Space} (hK : IsCompact K)
    {q : Space → Space → MatC} {y₀ : Space} {L : ℝ}
    (hq : ∀ i j, ContDiff ℝ 10 (fun t : Space × Space ↦ q t.1 t.2 i j))
    (hL : ∀ r ≤ 10, ∀ t i j,
      ‖iteratedFDeriv ℝ r (fun v : Space × Space ↦ q v.1 v.2 i j) t‖ ≤ L)
    (hext : ∀ y ∉ K, ∀ z, q y z = q y₀ z)
    (H : ℝ) (i j : Fin 2) {v : Space → ℂ} (hv : MemLp v 2 volume) :
    let a := fun y z ↦ q y z - q y₀ z
    let Q := scaledWeylAmplitude (fun l z ↦ windowMatrixSpatialFourier a z i j l) (2 * Real.pi * H)
    (∀ᵐ ξ ∂(volume : Measure Space),
      Integrable (fun l ↦ Q l (ξ - (1 / 2 : ℝ) • l) * v (ξ - l))) ∧
    MemLp (weylFourierOp volume Q v) 2 volume ∧
    lpNorm (weylFourierOp volume Q v) 2 volume ≤
      (4112 * (9 * (volume.real K * (2 * L))) *
        (∫ l : Space, japaneseBracket l ^ (-8 : ℤ))) * lpNorm v 2 volume := by
  dsimp only
  obtain ⟨A, hA, hi, hb, _⟩ := narrowWindow_fourier_reconstruction hK hq hL hext
  obtain ⟨ha, _⟩ := compact_part_jets y₀ hq hL
  have hm := (continuous_window_spatial_fourier_of_compact_support
      (a := fun y z ↦ (q y z - q y₀ z) i j) hK
    (ha i j).continuous (fun z ↦ compact_part_support hK hext z i j)).measurable
  have hms : Measurable (Function.uncurry
      (scaledWeylAmplitude (fun l z ↦ windowMatrixSpatialFourier
        (fun y w ↦ q y w - q y₀ w) z i j l) (2 * Real.pi * H))) :=
    hm.comp (measurable_fst.prodMk (measurable_snd.const_smul (2 * Real.pi * H)))
  have h := memLp_weylFourierOp_of_norm_le hms
    (.of_forall fun l z ↦ hb ((2 * Real.pi * H) • z) i j l) hi hv
  simpa only [funext hA, integral_const_mul] using h

private theorem narrowWindow_rows {K : Set Space} (hK : IsCompact K)
    {q : Space → Space → MatC} {y₀ : Space} {L : ℝ}
    (hq : ∀ i j, ContDiff ℝ 10 (fun t : Space × Space ↦ q t.1 t.2 i j))
    (hL : ∀ r ≤ 10, ∀ t i j,
      ‖iteratedFDeriv ℝ r (fun v : Space × Space ↦ q v.1 v.2 i j) t‖ ≤ L)
    (hext : ∀ y ∉ K, ∀ z, q y z = q y₀ z) (H : ℝ) (u : PairL²) (i : Fin 2) :
    let a := fun y z ↦ q y z - q y₀ z
    MemLp (windowMatrixWeylFourierRow (fun i j l z ↦ windowMatrixSpatialFourier a z i j l)
      (q y₀) (2 * Real.pi * H) u i) 2 volume := by
  dsimp only
  obtain ⟨A, _, hi, hb, _⟩ := narrowWindow_fourier_reconstruction hK hq hL hext
  obtain ⟨ha, _⟩ := compact_part_jets y₀ hq hL
  refine memLp_windowMatrixWeylFourierRow
    (q := fun i j l z ↦ windowMatrixSpatialFourier (fun y w ↦ q y w - q y₀ w) z i j l)
    (p := q y₀)
    (fun i j ↦ (continuous_window_spatial_fourier_of_compact_support
      (a := fun y z ↦ (q y z - q y₀ z) i j) hK
      (ha i j).continuous (fun z ↦ compact_part_support hK hext z i j)).measurable)
    (fun i j ↦ .of_forall fun l z ↦ hb z i j l) (fun _ _ ↦ hi)
    (fun i j ↦ (hq i j).continuous.comp (continuous_const.prodMk continuous_id))
    (fun i j z ↦ by simpa only [norm_iteratedFDeriv_zero] using hL 0 (by omega) (y₀, z) i j) u i

private theorem narrowWindow_fourier_sub_smul (q p : Space → Space → MatC)
    (y₀ : Space) (c : ℂ) (z l : Space) (i j : Fin 2)
    (hq : Integrable (fun y ↦ (q y z - q y₀ z) i j))
    (hp : Integrable (fun y ↦ (p y z - p y₀ z) i j)) :
    windowMatrixSpatialFourier (fun y w ↦ (q y w - c • p y w) - (q y₀ w - c • p y₀ w)) z i j l =
      windowMatrixSpatialFourier (fun y w ↦ q y w - q y₀ w) z i j l -
        c * windowMatrixSpatialFourier (fun y w ↦ p y w - p y₀ w) z i j l := by
  have h : (fun y ↦ ((q y z - c • p y z) - (q y₀ z - c • p y₀ z)) i j) =
      (fun y ↦ (q y z - q y₀ z) i j) - c • (fun y ↦ (p y z - p y₀ z) i j) := by
    funext y
    simp only [Matrix.sub_apply, Matrix.smul_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  change 𝓕 (fun y ↦ ((q y z - c • p y z) - (q y₀ z - c • p y₀ z)) i j) l =
    𝓕 (fun y ↦ (q y z - q y₀ z) i j) l - c * 𝓕 (fun y ↦ (p y z - p y₀ z) i j) l
  rw [h]
  simp only [Real.fourier_eq, Pi.sub_apply, Pi.smul_apply, smul_sub]
  let F (y : Space) := 𝐞 (-inner ℝ y l) • (q y z - q y₀ z) i j
  let G (y : Space) := 𝐞 (-inner ℝ y l) • (p y z - p y₀ z) i j
  have hF : Integrable F := (Real.fourierIntegral_convergent_iff l).2 hq
  have hG : Integrable G := (Real.fourierIntegral_convergent_iff l).2 hp
  have hm (y : Space) : 𝐞 (-inner ℝ y l) • (c • (p y z - p y₀ z) i j) = c * G y :=
    smul_comm _ _ _
  simp_rw [hm]
  change (∫ y, F y - c * G y) = (∫ y, F y) - c * ∫ y, G y
  rw [integral_sub hF (hG.const_mul c), integral_const_mul]

/-- The physical Weyl pairing is linear in the symbol on slices with a
common compact exterior decomposition and bounded jets. -/
theorem narrowWindowWeylPairing_sub_smul {K : Set Space} (hK : IsCompact K)
    {q p : Space → Space → MatC} {y₀ : Space} {Lq Lp₀ : ℝ}
    (hq : ∀ i j, ContDiff ℝ 10 (fun t : Space × Space ↦ q t.1 t.2 i j))
    (hp : ∀ i j, ContDiff ℝ 10 (fun t : Space × Space ↦ p t.1 t.2 i j))
    (hLq : ∀ r ≤ 10, ∀ t i j,
      ‖iteratedFDeriv ℝ r (fun v : Space × Space ↦ q v.1 v.2 i j) t‖ ≤ Lq)
    (hLp : ∀ r ≤ 10, ∀ t i j,
      ‖iteratedFDeriv ℝ r (fun v : Space × Space ↦ p v.1 v.2 i j) t‖ ≤ Lp₀)
    (hqext : ∀ y ∉ K, ∀ z, q y z = q y₀ z) (hpext : ∀ y ∉ K, ∀ z, p y z = p y₀ z)
    (c : ℂ) (H : ℝ) (u v : PairL²) :
    narrowWindowWeylPairing y₀ H (fun y z ↦ q y z - c • p y z) u v =
      narrowWindowWeylPairing y₀ H q u v - c * narrowWindowWeylPairing y₀ H p u v := by
  let A (f : Space → Space → MatC) := fun y z ↦ f y z - f y₀ z
  let row (f : Space → Space → MatC) :=
    windowMatrixWeylFourierRow (fun i j l z ↦ windowMatrixSpatialFourier (A f) z i j l)
      (f y₀) (2 * Real.pi * H) u
  let d := fun y z ↦ q y z - c • p y z
  have hcomp {f : Space → Space → MatC} (hf : ∀ i j, ContDiff ℝ 10
      (fun t : Space × Space ↦ f t.1 t.2 i j))
      (he : ∀ y ∉ K, ∀ z, f y z = f y₀ z) (z : Space) (i j : Fin 2) :
      Integrable (fun y ↦ A f y z i j) := by
    have hcont : Continuous (fun y ↦ f y z i j) :=
      (hf i j).continuous.comp (continuous_id.prodMk continuous_const)
    exact (hcont.sub continuous_const).integrable_of_hasCompactSupport
      (hK.of_isClosed_subset isClosed_closure (compact_part_support hK he z i j))
  have hsplit (z l : Space) (i j : Fin 2) :=
    narrowWindow_fourier_sub_smul q p y₀ c z l i j (hcomp hq hqext z i j) (hcomp hp hpext z i j)
  have hrow (i : Fin 2) : ∀ᵐ ξ ∂(volume : Measure Space), row d i ξ = row q i ξ - c * row p i ξ := by
    have hqi (j : Fin 2) := (narrowWindow_fourier_shift_bound hK hq hLq hqext H i j
      (Lp.memLp (𝓕 (u j) : Lp ℂ 2 volume))).1
    have hpi (j : Fin 2) := (narrowWindow_fourier_shift_bound hK hp hLp hpext H i j
      (Lp.memLp (𝓕 (u j) : Lp ℂ 2 volume))).1
    filter_upwards [eventually_all.mpr hqi, eventually_all.mpr hpi] with ξ hξq hξp
    simp only [row, windowMatrixWeylFourierRow, Finset.sum_apply, Pi.add_apply,
      weylFourierOp_scaled_dirac_zero, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [weylFourierOp, scaledWeylAmplitude, A, d, hsplit,
      sub_mul, mul_assoc c]
    simp only [scaledWeylAmplitude] at hξq hξp
    rw [integral_sub (hξq j) ((hξp j).const_mul c), integral_const_mul]
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hint {f : Space → ℂ} (hf : MemLp f 2 volume) (w : Lp ℂ 2 (volume : Measure Space)) :
      Integrable (fun ξ ↦ conj (w ξ) * f ξ) := by
    apply (L2.integrable_inner (𝕜 := ℂ) w (hf.toLp f)).congr
    filter_upwards [hf.coeFn_toLp] with ξ hξ
    rw [RCLike.inner_apply', hξ]
  change (∑ i, ∫ ξ, conj ((𝓕 (v i) : Lp ℂ 2 volume) ξ) * row d i ξ) =
    (∑ i, ∫ ξ, conj ((𝓕 (v i) : Lp ℂ 2 volume) ξ) * row q i ξ) -
      c * ∑ i, ∫ ξ, conj ((𝓕 (v i) : Lp ℂ 2 volume) ξ) * row p i ξ
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let w : Lp ℂ 2 (volume : Measure Space) := 𝓕 (v i)
  have hiq := hint (narrowWindow_rows hK hq hLq hqext H u i) w
  have hip := hint (narrowWindow_rows hK hp hLp hpext H u i) w
  change (∫ ξ, conj (w ξ) * row d i ξ) =
    (∫ ξ, conj (w ξ) * row q i ξ) - c * ∫ ξ, conj (w ξ) * row p i ξ
  rw [← integral_const_mul, ← integral_sub hiq (hip.const_mul c)]
  apply integral_congr_ae
  filter_upwards [hrow i] with ξ hξ
  rw [hξ]
  ring

/-- The sharp norm and lower bounds for a slice with jet cost
`L * H ^ (-1/100)`. The error constant is uniform over the slice and
depends on the common spatial compact set and the jet constant. -/
theorem exists_narrowWindow_weyl_of_jets {K : Set Space} (hK : IsCompact K) {L : ℝ}
    (hL : 0 ≤ L) :
    ∃ C ≥ (0 : ℝ), ∀ {q : Space → Space → MatC} {y₀ : Space} {H M : ℝ},
      0 < H →
      (∀ i j, ContDiff ℝ 10 (fun t : Space × Space ↦ q t.1 t.2 i j)) →
      (∀ r ≤ 10, ∀ t i j,
        ‖iteratedFDeriv ℝ r (fun v : Space × Space ↦ q v.1 v.2 i j) t‖ ≤
          L * H ^ (-(1 / 100 : ℝ))) →
      (∀ y ∉ K, ∀ z, q y z = q y₀ z) →
      (∀ y z, ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (q y z)‖ ≤ M) →
      ∃ W : PairL² →L[ℂ] PairL²,
        (∀ u v, ⟪v, W u⟫_ℂ = narrowWindowWeylPairing y₀ H q u v) ∧
        ‖W‖ ≤ M + C * H ^ (1 - (1 / 100 : ℝ)) ∧
        ((∀ y z, (q y z).PosSemidef) → ∀ u,
          -(C * H ^ (1 - (1 / 100 : ℝ))) * ‖u‖ ^ 2 ≤ (⟪u, W u⟫_ℂ).re) := by
  obtain ⟨D, hD, hW⟩ := exists_window_physical_weyl_of_contDiff hK
  refine ⟨D * (2 * L), by positivity, ?_⟩
  intro q y₀ H M hH hq hd hext hM
  let B := L * H ^ (-(1 / 100 : ℝ))
  have hB : 0 ≤ B := mul_nonneg hL (Real.rpow_nonneg hH.le _)
  obtain ⟨ha, hda⟩ := compact_part_jets y₀ hq hd
  have hp (i j : Fin 2) : ContDiff ℝ 2 (fun z ↦ q y₀ z i j) :=
    ((hq i j).of_le (by norm_num : (2 : ℕ∞ω) ≤ 10)).comp (contDiff_const.prodMk contDiff_id)
  have hp₀ (z : Space) (i j : Fin 2) : ‖q y₀ z i j‖ ≤ 2 * B := by
    have h := hd 0 (by omega) (y₀, z) i j
    rw [norm_iteratedFDeriv_zero] at h
    linarith only [h, hB]
  have hp₂ (z : Space) (i j : Fin 2) :
      ‖fderiv ℝ (fderiv ℝ (fun w ↦ q y₀ w i j)) z‖ ≤ 2 * B := by
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    have h := jet_affine_slice _ norm_inr_le_one (y₀, 0) (hq i j)
      (by norm_num : (2 : ℕ∞ω) ≤ 10) z
    have h' : ‖iteratedFDeriv ℝ 2 (fun w ↦ q y₀ w i j) z‖ ≤ B := by
      simp only [ContinuousLinearMap.inr_apply, Prod.mk_add_mk, add_zero, zero_add] at h
      exact h.trans (hd 2 (by omega) (y₀, z) i j)
    linarith only [h', hB]
  have hadd (y z : Space) : (q y z - q y₀ z) + q y₀ z = q y z := sub_add_cancel _ _
  obtain ⟨W, hw, hn, hl⟩ := hW hH (show 0 ≤ 2 * B by positivity) ha
    (compact_part_support hK hext) hda hp hp₀ hp₂
    (fun y z ↦ by rw [hadd]; exact hM y z)
  have hscale : D * H * (2 * B) = (D * (2 * L)) * H ^ (1 - (1 / 100 : ℝ)) := by
    rw [sub_eq_add_neg, Real.rpow_add hH, Real.rpow_one]
    dsimp only [B]
    ring
  rw [hscale] at hn hl
  exact ⟨W, hw, hn, fun hpos ↦ hl (fun y z ↦ by rw [hadd]; exact hpos y z)⟩


private def covectorCoordinates : Space →L[ℝ] (Fin 3 → ℝ) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).toContinuousLinearMap

private theorem norm_covectorCoordinates_le_one : ‖covectorCoordinates‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro z
  rw [one_mul]
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg z)).2 fun i ↦ PiLp.norm_apply_le z i

private def complexEntry (i j : Fin 2) : (Fin 2 → Fin 2 → ℝ) →L[ℝ] ℂ :=
  let P : (Fin 2 → Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) := ContinuousLinearMap.proj i
  let Q : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
  Complex.ofRealCLM.comp (Q.comp P)

private theorem norm_complexEntry_le_one (i j : Fin 2) : ‖complexEntry i j‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro A
  simpa only [complexEntry, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    Complex.ofRealCLM_apply, Complex.norm_real, one_mul] using
    (norm_le_pi_norm (A i) j).trans (norm_le_pi_norm A i)

private def complexDiagonal (i j : Fin 2) : ℝ →L[ℝ] ℂ :=
  (if i = j then 1 else 0 : ℝ) • Complex.ofRealCLM

private theorem norm_complexDiagonal_le_one (i j : Fin 2) : ‖complexDiagonal i j‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  by_cases h : i = j <;> simp [complexDiagonal, h, Complex.norm_real]

private theorem metric_entry_jets {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Space × (Fin 3 → ℝ) → F} {A : ℝ}
    (hf : ContDiff ℝ 30 f)
    (hA : ∀ x r, r ≤ 30 → ‖iteratedFDeriv ℝ r f x‖ ≤ A)
    (P : F →L[ℝ] ℂ) (hP : ‖P‖ ≤ 1) :
    (ContDiff ℝ 10 (fun t : Space × Space ↦ P (f (t.1, covectorCoordinates t.2)))) ∧
      ∀ r ≤ 10, ∀ t : Space × Space,
        ‖iteratedFDeriv ℝ r (fun v : Space × Space ↦ P (f (v.1, covectorCoordinates v.2))) t‖ ≤
          A := by
  let J : Space × Space →L[ℝ] Space × (Fin 3 → ℝ) :=
    (ContinuousLinearMap.id ℝ Space).prodMap covectorCoordinates
  have hJ : ‖J‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro t
    change ‖(t.1, covectorCoordinates t.2)‖ ≤ _
    rw [one_mul, norm_prod_le_iff]
    refine ⟨norm_fst_le t, ?_⟩
    exact (covectorCoordinates.le_opNorm t.2).trans
      ((mul_le_of_le_one_left (norm_nonneg _) norm_covectorCoordinates_le_one).trans
        (norm_snd_le t))
  have hc : ContDiff ℝ 30 (f ∘ J) := hf.comp_continuousLinearMap
  refine ⟨P.contDiff.comp (hc.of_le (by norm_num)), ?_⟩
  intro r hr t
  have hr' : (r : ℕ∞ω) ≤ 30 := by exact_mod_cast (show r ≤ 30 by omega)
  have hj := jet_affine_slice J hJ 0 hf hr' t
  rw [show (fun y ↦ f (J y + 0)) = f ∘ J by simp [Function.comp_def], add_zero] at hj
  change ‖iteratedFDeriv ℝ r (P ∘ (f ∘ J)) t‖ ≤ A
  exact (P.norm_iteratedFDeriv_comp_left hc.contDiffAt hr').trans
    ((mul_le_of_le_one_left (norm_nonneg _) hP).trans
      (hj.trans (hA (J t) r (by omega))))

private theorem contDiff_narrowGapQ_slice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n w : ℕ → ℝ} (hn : Tendsto n atTop atTop) {a : ℝ} (ha : 0 < a) (J₀ : ℕ)
    {χ ψ : ℝ → ℝ} {H : ℝ} {k : E → ℝ} (hχ : ContDiff ℝ 30 χ)
    (hk : ContDiff ℝ 30 k) :
    ContDiff ℝ 30 (fun x ↦ narrowGapQ hn ha J₀ w χ ψ H (k x)) := by
  unfold narrowGapQ narrowGapScalarWeight
  exact ContDiff.sum fun j _ ↦ contDiff_const.mul
    (hχ.comp ((hk.sub contDiff_const).div_const _))

private theorem contDiff_narrowGapS_slice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n w : ℕ → ℝ} (hn : Tendsto n atTop atTop) {a : ℝ} (ha : 0 < a) (J₀ : ℕ)
    {χ ψ : ℝ → ℝ} {S : ℕ → ℝ → ℝ → MatR} {H θ : ℝ} {k : E → ℝ}
    (hw : ∀ j, 0 < w j) (hχ : ContDiff ℝ 30 χ)
    (hχsupp : ∀ u, 3 ≤ |u| → χ u = 0) (hk : ContDiff ℝ 30 k)
    (hS : ∀ j u, u ∈ Ioo (n j - 4 * w j) (n j + 4 * w j) →
      ContDiffAt ℝ 30 (fun v ↦ S j v θ) u) :
    ContDiff ℝ 30 (fun x ↦ narrowGapS hn ha J₀ w χ ψ S H (k x) θ) := by
  unfold narrowGapS narrowGapFormWeight
  apply ContDiff.sum
  intro j _
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : |k x - n j| ≤ 3 * w j
  · have hstrip : k x ∈ Ioo (n j - 4 * w j) (n j + 4 * w j) :=
      ⟨by linarith only [(abs_le.mp hx).1, hw j], by linarith only [(abs_le.mp hx).2, hw j]⟩
    have hc : ContDiff ℝ 30 (fun y ↦ ψ (n j / (Real.log (1 / H) / a)) ^ 2 /
        w j ^ 5 * χ ((k y - n j) / w j) ^ 2) :=
      contDiff_const.mul ((hχ.comp ((hk.sub contDiff_const).div_const (w j))).pow 2)
    exact hc.contDiffAt.smul ((hS j (k x) hstrip).comp x hk.contDiffAt)
  · have hev : ∀ᶠ y in 𝓝 x, 3 * w j < |k y - n j| :=
      ((hk.continuous.sub continuous_const).abs.continuousAt.eventually
        (lt_mem_nhds (lt_of_not_ge hx)))
    refine (contDiffAt_const (c := (0 : MatR))).congr_of_eventuallyEq ?_
    filter_upwards [hev] with y hy
    have hzero := hχsupp ((k y - n j) / w j) (by
      rw [abs_div, abs_of_pos (hw j), le_div_iff₀ (hw j)]
      exact hy.le)
    rw [hzero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, zero_smul]

/-- Real positive semidefinite two-by-two matrices remain positive
semidefinite when used on complex Fourier fields. -/
theorem narrowWindow_posSemidef_ofReal {A : MatR} (hA : A.PosSemidef) :
    (A.map Complex.ofReal).PosSemidef := by
  have hs (i j : Fin 2) : A j i = A i j := by
    have h := congrArg (fun B : MatR ↦ B i j) hA.isHermitian
    simpa only [Matrix.conjTranspose_apply, star_trivial] using h
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · ext i j
    simp [Matrix.conjTranspose_apply, hs i j]
  · intro x
    have hr := hA.dotProduct_mulVec_nonneg (fun i ↦ (x i).re)
    have hi := hA.dotProduct_mulVec_nonneg (fun i ↦ (x i).im)
    have hsym := hs 0 1
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two] at hr hi
    rw [Complex.nonneg_iff]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply, Matrix.map_apply,
      Complex.star_def, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
    constructor
    · linarith only [hr, hi]
    · rw [hsym]
      ring


/-- An oscillator form evaluated at the physical metric frequency and
extended entrywise to complex test fields. -/
@[expose] noncomputable def narrowWindowMetricSymbol
    (b : Space → Matrix (Fin 3) (Fin 3) ℝ) (H : ℝ) (F : ℝ → MatR)
    (y z : Space) : MatC :=
  (F (narrowGapFrequency b H y (WithLp.ofLp z))).map Complex.ofReal

/-- A scalar oscillator profile evaluated at the metric frequency and
acting identically on the two components. -/
@[expose] noncomputable def narrowWindowMetricScalar
    (b : Space → Matrix (Fin 3) (Fin 3) ℝ) (H : ℝ) (F : ℝ → ℝ)
    (y z : Space) : MatC :=
  (F (narrowGapFrequency b H y (WithLp.ofLp z)) : ℂ) • (1 : MatC)

private theorem norm_matrix_action_le_of_entry_le {A : MatC} {M : ℝ} (hM : 0 ≤ M)
    (hA : ∀ i j, ‖A i j‖ ≤ M) :
    ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) A‖ ≤ 2 * M := by
  rw [Matrix.l2_opNorm_toEuclideanCLM]
  refine (Matrix.l2_opNorm_le_sqrt_card_mul_norm A).trans ?_
  have hsqrt : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  simpa only [Fintype.card_fin, Nat.cast_ofNat, show (2 : ℝ) * 2 = 4 by norm_num, hsqrt] using
    mul_le_mul_of_nonneg_left ((Matrix.norm_le_iff hM).2 hA) (show (0 : ℝ) ≤ 2 by norm_num)

private theorem metric_form_jets {b : Space → Matrix (Fin 3) (Fin 3) ℝ} {H A : ℝ}
    {F : ℝ → MatR}
    (hf : ContDiff ℝ 30 (fun t : Space × (Fin 3 → ℝ) ↦ F (narrowGapFrequency b H t.1 t.2)))
    (hA : ∀ x r, r ≤ 30 → ‖iteratedFDeriv ℝ r
      (fun t : Space × (Fin 3 → ℝ) ↦ F (narrowGapFrequency b H t.1 t.2)) x‖ ≤ A) :
    (∀ i j, ContDiff ℝ 10 (fun t : Space × Space ↦ narrowWindowMetricSymbol b H F t.1 t.2 i j)) ∧
      ∀ r ≤ 10, ∀ t : Space × Space, ∀ i j,
        ‖iteratedFDeriv ℝ r (fun v : Space × Space ↦
          narrowWindowMetricSymbol b H F v.1 v.2 i j) t‖ ≤ A := by
  let f : Space × (Fin 3 → ℝ) → Fin 2 → Fin 2 → ℝ :=
    fun t ↦ F (narrowGapFrequency b H t.1 t.2)
  have hf' : ContDiff ℝ 30 f := hf
  have hA' : ∀ x r, r ≤ 30 → ‖iteratedFDeriv ℝ r f x‖ ≤ A := hA
  have h (i j : Fin 2) := metric_entry_jets hf' hA' (complexEntry i j) (norm_complexEntry_le_one i j)
  have heq (i j : Fin 2) : (fun t : Space × Space ↦ narrowWindowMetricSymbol b H F t.1 t.2 i j) =
      (fun t : Space × Space ↦ complexEntry i j (f (t.1, covectorCoordinates t.2))) := by
    rfl
  exact ⟨fun i j ↦ heq i j ▸ (h i j).1, fun r hr t i j ↦ heq i j ▸ (h i j).2 r hr t⟩

private theorem metric_scalar_jets {b : Space → Matrix (Fin 3) (Fin 3) ℝ} {H A : ℝ}
    {F : ℝ → ℝ}
    (hf : ContDiff ℝ 30 (fun t : Space × (Fin 3 → ℝ) ↦ F (narrowGapFrequency b H t.1 t.2)))
    (hA : ∀ x r, r ≤ 30 → ‖iteratedFDeriv ℝ r
      (fun t : Space × (Fin 3 → ℝ) ↦ F (narrowGapFrequency b H t.1 t.2)) x‖ ≤ A) :
    (∀ i j, ContDiff ℝ 10 (fun t : Space × Space ↦ narrowWindowMetricScalar b H F t.1 t.2 i j)) ∧
      ∀ r ≤ 10, ∀ t : Space × Space, ∀ i j,
        ‖iteratedFDeriv ℝ r (fun v : Space × Space ↦
          narrowWindowMetricScalar b H F v.1 v.2 i j) t‖ ≤ A := by
  have heq (i j : Fin 2) : (fun t : Space × Space ↦ narrowWindowMetricScalar b H F t.1 t.2 i j) =
      (fun t : Space × Space ↦ complexDiagonal i j (F (narrowGapFrequency b H t.1
        (covectorCoordinates t.2)))) := by
    funext t
    have hz : covectorCoordinates t.2 = WithLp.ofLp t.2 := rfl
    rw [hz]
    by_cases hij : i = j <;> simp [narrowWindowMetricScalar, complexDiagonal, hij]
  have h (i j : Fin 2) := metric_entry_jets hf hA (complexDiagonal i j) (norm_complexDiagonal_le_one i j)
  exact ⟨fun i j ↦ heq i j ▸ (h i j).1, fun r hr t i j ↦ heq i j ▸ (h i j).2 r hr t⟩

private theorem metric_window_bounds {s g q q₂ : Space → Space → MatC}
    {K : Set Space} (hK : IsCompact K) {y₀ : Space} {Js Jg Jq J₂ cₚ H C : ℝ}
    (hJs : 0 < Js) (hJg : 0 < Jg) (hJq : 0 < Jq) (hJ₂ : 0 < J₂)
    (hcₚ : 0 < cₚ) (hH : 0 < H) (hH₁ : H ≤ 1) (hC : 0 ≤ C)
    (hs : ∀ i j, ContDiff ℝ 10 (fun t : Space × Space ↦ s t.1 t.2 i j))
    (hg : ∀ i j, ContDiff ℝ 10 (fun t : Space × Space ↦ g t.1 t.2 i j))
    (hq : ∀ i j, ContDiff ℝ 10 (fun t : Space × Space ↦ q t.1 t.2 i j))
    (h₂ : ∀ i j, ContDiff ℝ 10 (fun t : Space × Space ↦ q₂ t.1 t.2 i j))
    (hsB : ∀ r ≤ 10, ∀ t : Space × Space, ∀ i j, ‖iteratedFDeriv ℝ r
      (fun v : Space × Space ↦ s v.1 v.2 i j) t‖ ≤ Js * H ^ (-(1 / 100 : ℝ)))
    (hgB : ∀ r ≤ 10, ∀ t : Space × Space, ∀ i j, ‖iteratedFDeriv ℝ r
      (fun v : Space × Space ↦ g v.1 v.2 i j) t‖ ≤ Jg * H ^ (-(1 / 100 : ℝ)))
    (hqB : ∀ r ≤ 10, ∀ t : Space × Space, ∀ i j, ‖iteratedFDeriv ℝ r
      (fun v : Space × Space ↦ q v.1 v.2 i j) t‖ ≤ Jq * H ^ (-(1 / 100 : ℝ)))
    (h₂B : ∀ r ≤ 10, ∀ t : Space × Space, ∀ i j, ‖iteratedFDeriv ℝ r
      (fun v : Space × Space ↦ q₂ v.1 v.2 i j) t‖ ≤ J₂ * H ^ (-(1 / 100 : ℝ)))
    (hse : ∀ y ∉ K, ∀ z, s y z = s y₀ z) (hge : ∀ y ∉ K, ∀ z, g y z = g y₀ z)
    (hqe : ∀ y ∉ K, ∀ z, q y z = q y₀ z) (h₂e : ∀ y ∉ K, ∀ z, q₂ y z = q₂ y₀ z)
    (hpos : ∀ y z, (g y z - (cₚ : ℂ) • q₂ y z).PosSemidef)
    (hW : ∀ {p : Space → Space → MatC} {M : ℝ},
      (∀ i j, ContDiff ℝ 10 (fun t : Space × Space ↦ p t.1 t.2 i j)) →
      (∀ r ≤ 10, ∀ t i j, ‖iteratedFDeriv ℝ r
        (fun v : Space × Space ↦ p v.1 v.2 i j) t‖ ≤
          (Js + Jg + Jq + (1 + cₚ) * J₂) * H ^ (-(1 / 100 : ℝ))) →
      (∀ y ∉ K, ∀ z, p y z = p y₀ z) →
      (∀ y z, ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (p y z)‖ ≤ M) →
      ∃ W : PairL² →L[ℂ] PairL²,
        (∀ u v, ⟪v, W u⟫_ℂ = narrowWindowWeylPairing y₀ H p u v) ∧
        ‖W‖ ≤ M + C * H ^ (1 - (1 / 100 : ℝ)) ∧
        ((∀ y z, (p y z).PosSemidef) → ∀ u,
          -(C * H ^ (1 - (1 / 100 : ℝ))) * ‖u‖ ^ 2 ≤ (⟪u, W u⟫_ℂ).re)) :
      (∀ p ∈ ({s, g, q, q₂} : Set (Space → Space → MatC)), ∀ M,
        (∀ y z, ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (p y z)‖ ≤ M) →
        ∃ W : PairL² →L[ℂ] PairL²,
          (∀ u v, ⟪v, W u⟫_ℂ = narrowWindowWeylPairing y₀ H p u v) ∧
          ‖W‖ ≤ M + C * H ^ (1 - (1 / 100 : ℝ)) ∧
          ‖W‖ ≤ (2 * (Js + Jg + Jq + (1 + cₚ) * J₂) + C) * H ^ (-(1 / 100 : ℝ))) ∧
      ∀ u : PairL², -(C * H ^ (1 - (1 / 100 : ℝ))) * ‖u‖ ^ 2 ≤
        (narrowWindowWeylPairing y₀ H g u u - (cₚ : ℂ) *
          narrowWindowWeylPairing y₀ H q₂ u u).re := by
  let L := Js + Jg + Jq + (1 + cₚ) * J₂
  have hL : 0 ≤ L := by dsimp [L]; positivity
  let e := H ^ (-(1 / 100 : ℝ))
  have he : 0 ≤ e := Real.rpow_nonneg hH.le _
  refine ⟨?_, ?_⟩
  · intro p hp M hM
    have hbound {f : Space → Space → MatC} {J : ℝ} (hJ : J ≤ L)
        (hf : ∀ i j, ContDiff ℝ 10 (fun t : Space × Space ↦ f t.1 t.2 i j))
        (hd : ∀ r ≤ 10, ∀ t : Space × Space, ∀ i j, ‖iteratedFDeriv ℝ r
          (fun v : Space × Space ↦ f v.1 v.2 i j) t‖ ≤ J * e)
        (hextf : ∀ y ∉ K, ∀ z, f y z = f y₀ z)
        (hM' : ∀ y z, ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (f y z)‖ ≤ M) :
        ∃ W : PairL² →L[ℂ] PairL²,
          (∀ u v, ⟪v, W u⟫_ℂ = narrowWindowWeylPairing y₀ H f u v) ∧
          ‖W‖ ≤ M + C * H ^ (1 - (1 / 100 : ℝ)) ∧
          ‖W‖ ≤ (2 * L + C) * e := by
      have hd' (r : ℕ) (hr : r ≤ 10) (t : Space × Space) (i j : Fin 2) :
          ‖iteratedFDeriv ℝ r (fun v : Space × Space ↦ f v.1 v.2 i j) t‖ ≤ L * e :=
        (hd r hr t i j).trans (mul_le_mul_of_nonneg_right hJ he)
      have hMc (y z : Space) : ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (f y z)‖ ≤
          min M (2 * (L * e)) := by
        refine le_min (hM' y z) (norm_matrix_action_le_of_entry_le (mul_nonneg hL he) ?_)
        intro i j
        simpa only [norm_iteratedFDeriv_zero] using hd' 0 (by omega) (y, z) i j
      obtain ⟨W, hw, hnorm, _⟩ := hW hf hd' hextf hMc
      refine ⟨W, hw, hnorm.trans (add_le_add (min_le_left _ _) le_rfl), ?_⟩
      have hscale : H ^ (1 - (1 / 100 : ℝ)) ≤ e :=
        Real.rpow_le_rpow_of_exponent_ge hH hH₁ (by linarith : -(1 / 100 : ℝ) ≤ 1 - 1 / 100)
      exact hnorm.trans ((add_le_add (min_le_right _ _) (mul_le_mul_of_nonneg_left hscale hC)).trans_eq
        (by ring))
    change p ∈ ({s, g, q, q₂} : Set (Space → Space → MatC)) at hp
    simp only [mem_insert_iff, mem_singleton_iff] at hp
    have hpositive : 0 ≤ cₚ * J₂ := mul_nonneg hcₚ.le hJ₂.le
    rcases hp with rfl | rfl | rfl | rfl
    · exact hbound (by dsimp [L]; linarith only [hJg, hJq, hJ₂, hpositive]) hs hsB hse hM
    · exact hbound (by dsimp [L]; linarith only [hJs, hJq, hJ₂, hpositive]) hg hgB hge hM
    · exact hbound (by dsimp [L]; linarith only [hJs, hJg, hJ₂, hpositive]) hq hqB hqe hM
    · exact hbound (by dsimp [L]; linarith only [hJs, hJg, hJq, hpositive]) h₂ h₂B h₂e hM
  · let p := fun y z ↦ g y z - (cₚ : ℂ) • q₂ y z
    have hpc (i j : Fin 2) : ContDiff ℝ 10 (fun t : Space × Space ↦ p t.1 t.2 i j) :=
      (hg i j).sub ((h₂ i j).const_smul (cₚ : ℂ))
    have hpj (r : ℕ) (hr : r ≤ 10) (t : Space × Space) (i j : Fin 2) :
        ‖iteratedFDeriv ℝ r (fun v : Space × Space ↦ p v.1 v.2 i j) t‖ ≤ L * e := by
      have hr' : (r : ℕ∞ω) ≤ 10 := by exact_mod_cast hr
      have hg' : ContDiffAt ℝ r (fun v : Space × Space ↦ g v.1 v.2 i j) t := (hg i j).contDiffAt.of_le hr'
      have h₂' : ContDiffAt ℝ r (fun v : Space × Space ↦ q₂ v.1 v.2 i j) t := (h₂ i j).contDiffAt.of_le hr'
      change ‖iteratedFDeriv ℝ r ((fun v : Space × Space ↦ g v.1 v.2 i j) -
        (fun v : Space × Space ↦ (cₚ : ℂ) • q₂ v.1 v.2 i j)) t‖ ≤ _
      rw [iteratedFDeriv_sub_apply hg' (h₂'.const_smul _),
        iteratedFDeriv_const_smul_apply' h₂', norm_sub_rev]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hcₚ.le]
      calc
        _ ≤ cₚ * (J₂ * e) + Jg * e :=
          add_le_add (mul_le_mul_of_nonneg_left (h₂B r hr t i j) hcₚ.le) (hgB r hr t i j)
        _ ≤ L * e := by
          rw [← mul_assoc, ← add_mul]
          apply mul_le_mul_of_nonneg_right _ he
          dsimp [L]
          linarith only [hJs, hJq, hJ₂]
    have hpe : ∀ y ∉ K, ∀ z, p y z = p y₀ z := fun y hy z ↦ by
      simp only [p, hge y hy z, h₂e y hy z]
    have hpM (y z : Space) : ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (p y z)‖ ≤
        2 * (L * e) := by
      apply norm_matrix_action_le_of_entry_le (mul_nonneg hL he)
      intro i j
      simpa only [norm_iteratedFDeriv_zero] using hpj 0 (by omega) (y, z) i j
    obtain ⟨W, hw, _, hlow⟩ := hW hpc hpj hpe hpM
    intro u
    rw [← narrowWindowWeylPairing_sub_smul (Lq := Jg * e) (Lp₀ := J₂ * e)
      (hK := hK) hg h₂ hgB h₂B hge h₂e (cₚ : ℂ) H u u, ← hw]
    exact hlow hpos u


private theorem metric_window_form_jet
    {b : ℝ → Space → Matrix (Fin 3) (Fin 3) ℝ}
    {n w : ℕ → ℝ} (hn : Tendsto n atTop atTop) {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    {J₀ : ℕ} (hw : ∀ j, c * Real.exp (-(2 * a * n j)) ≤ w j)
    (hw₁ : ∀ j, J₀ ≤ j → w j ≤ 1)
    (hdisj : Pairwise fun i j ↦
      Disjoint (Icc (n i - 4 * w i) (n i + 4 * w i)) (Icc (n j - 4 * w j) (n j + 4 * w j)))
    {χ ψ : ℝ → ℝ} (hχ : ContDiff ℝ 30 χ) (hχsupp : ∀ u, 3 ≤ |u| → χ u = 0)
    (hψ : ∀ u, |ψ u| ≤ 1) {A C₀ D : ℝ} (hA : 0 < A) (hC₀ : 0 < C₀)
    (hD : 1 ≤ D) (m : ℕ) (hn₀ : ∀ j, 0 ≤ n j)
    (hχ₂ : ∀ i ≤ 30, ∀ u, ‖iteratedDeriv i (fun v ↦ χ v ^ 2) u‖ ≤ A)
    (hk : ∀ H, 0 < H → H ≤ 1 →
      ContDiff ℝ 30 (fun t : Space × (Fin 3 → ℝ) ↦ narrowGapFrequency (b H) H t.1 t.2))
    (hmetric : ∀ H, 0 < H → H ≤ 1 →
      ∀ j ∈ scaledNarrowWindowActive n hn ha J₀ H, ∀ x : Space × (Fin 3 → ℝ),
        |narrowGapFrequency (b H) H x.1 x.2 - n j| ≤ 3 * w j →
        ∀ i, 1 ≤ i → i ≤ 30 →
          ‖iteratedFDeriv ℝ i (fun y : Space × (Fin 3 → ℝ) ↦
            narrowGapFrequency (b H) H y.1 y.2) x‖ ≤ (D * (1 + Real.log (1 / H) / a) ^ 1) ^ i)
    (F : ℕ → ℝ → ℝ → MatR)
      (hF : ∀ θ j u, u ∈ Ioo (n j - 4 * w j) (n j + 4 * w j) →
        ContDiffAt ℝ 30 (fun v ↦ F j v θ) u ∧
        ∀ i ≤ 30, ‖iteratedDeriv i (fun v ↦ F j v θ) u‖ ≤ C₀ * (1 + n j) ^ m) :
      ∃ J > (0 : ℝ), ∀ θ H, 0 < H → H ≤ 1 →
        (∀ i j, ContDiff ℝ 10 (fun t : Space × Space ↦
          narrowWindowMetricSymbol (b H) H (fun v ↦ narrowGapS hn ha J₀ w χ ψ F H v θ)
            t.1 t.2 i j)) ∧
        (∀ r ≤ 10, ∀ t : Space × Space, ∀ i j, ‖iteratedFDeriv ℝ r
          (fun v : Space × Space ↦ narrowWindowMetricSymbol (b H) H
            (fun u ↦ narrowGapS hn ha J₀ w χ ψ F H u θ) v.1 v.2 i j) t‖ ≤
            J * H ^ (-(1 / 100 : ℝ))) := by
  obtain ⟨J, hJ, hJ'⟩ := narrowGapS_jet_le hn ha hc hw hw₁ hdisj
      (hχ.pow 2) hχsupp hψ hA hC₀ hD m 1 hχ₂ hk
      hmetric F hF hn₀
  refine ⟨J, hJ, fun θ H hH hH₁ ↦ ?_⟩
  exact metric_form_jets
      (contDiff_narrowGapS_slice hn ha J₀ (fun j ↦ (mul_pos hc (Real.exp_pos _)).trans_le (hw j)) hχ hχsupp (hk H hH hH₁)
        (fun j u hu ↦ (hF θ j u hu).1)) (hJ' θ H hH hH₁)

private theorem metric_window_sub_scalar_posSemidef
    {b : Space → Matrix (Fin 3) (Fin 3) ℝ} {H c : ℝ} {f : ℝ → MatR} {d : ℝ → ℝ}
    (h : ∀ k, (f k - (c * d k) • (1 : MatR)).PosSemidef) (y z : Space) :
    (narrowWindowMetricSymbol b H f y z - (c : ℂ) • narrowWindowMetricScalar b H d y z).PosSemidef := by
  have hp := h (narrowGapFrequency b H y (WithLp.ofLp z))
  apply (show (narrowWindowMetricSymbol b H f y z -
    (c : ℂ) • narrowWindowMetricScalar b H d y z) =
      (f (narrowGapFrequency b H y (WithLp.ofLp z)) -
        (c * d (narrowGapFrequency b H y (WithLp.ofLp z))) • (1 : MatR)).map
          Complex.ofReal from ?_) ▸ narrowWindow_posSemidef_ofReal hp
  ext i j
  by_cases hij : i = j <;>
    simp [narrowWindowMetricSymbol, narrowWindowMetricScalar, hij]

/-- The angularly uniform norm bound for the actual metric narrow-window
symbols. The four tests are the Hill form, its covariant derivative,
the scalar test, and its pointwise square. The same scale constant
also controls the lower bound for the positive gap deficit. -/
theorem exists_narrowGap_metric_window_weyl
    {K : Set Space} (hK : IsCompact K) (y₀ : Space)
    {b : ℝ → Space → Matrix (Fin 3) (Fin 3) ℝ} {B κ : ℝ} (hB : 0 < B) (hκ : 0 < κ)
    (hb : ∀ τ i j, ContDiff ℝ 30 (fun y ↦ b τ y i j))
    (hbB : ∀ τ i j r, r ≤ 30 → ∀ y, ‖iteratedFDeriv ℝ r (fun z ↦ b τ z i j) y‖ ≤ B)
    (hell : ∀ τ y (z : Fin 3 → ℝ), κ * ‖z‖ ^ 2 ≤ ∑ i, ∑ j, b τ y i j * z i * z j)
    (hext : ∀ τ y, y ∉ K → b τ y = b τ y₀)
    {n w : ℕ → ℝ} (hn : Tendsto n atTop atTop) {a c cₚ : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hcₚ : 0 < cₚ) {J₀ : ℕ}
    (hw : ∀ j, c * Real.exp (-(2 * a * n j)) ≤ w j)
    (hw₁ : ∀ j, J₀ ≤ j → w j ≤ 1)
    (hhigh : ∀ j, J₀ ≤ j → 1 ≤ n j - 3 * w j)
    (hn₀ : ∀ j, 0 ≤ n j)
    (hdisj : Pairwise fun i j ↦
      Disjoint (Icc (n i - 4 * w i) (n i + 4 * w i)) (Icc (n j - 4 * w j) (n j + 4 * w j)))
    {χ ψ V : ℝ → ℝ} {S : ℕ → ℝ → ℝ → MatR}
    (hχ : ContDiff ℝ 30 χ) (hχsupp : ∀ u, 3 ≤ |u| → χ u = 0)
    (hψ : ∀ u, |ψ u| ≤ 1) {A C₀ : ℝ} (hA : 0 < A) (hC₀ : 0 < C₀) (m : ℕ)
    (hχ₁ : ∀ i ≤ 30, ∀ u, ‖iteratedDeriv i χ u‖ ≤ A)
    (hχ₂ : ∀ i ≤ 30, ∀ u, ‖iteratedDeriv i (fun v ↦ χ v ^ 2) u‖ ≤ A)
    (hS : ∀ θ j u, u ∈ Ioo (n j - 4 * w j) (n j + 4 * w j) →
      ContDiffAt ℝ 30 (fun v ↦ S j v θ) u ∧
      ∀ i ≤ 30, ‖iteratedDeriv i (fun v ↦ S j v θ) u‖ ≤ C₀ * (1 + n j) ^ m)
    (hG : ∀ θ j u, u ∈ Ioo (n j - 4 * w j) (n j + 4 * w j) →
      ContDiffAt ℝ 30 (fun v ↦ hillFormCovariantDerivative V (S j v) v θ) u ∧
      ∀ i ≤ 30, ‖iteratedDeriv i (fun v ↦ hillFormCovariantDerivative V (S j v) v θ) u‖ ≤
        C₀ * (1 + n j) ^ m)
    (hgap : ∀ θ j k, k ∈ Icc (n j - 4 * w j) (n j + 4 * w j) →
      DifferentiableAt ℝ (S j k) θ ∧ (∀ t, (S j k t).IsSymm) ∧
      ∀ x : Fin 2 → ℝ, cₚ * w j * ‖WithLp.toLp 2 x‖ ^ 2 ≤
        x ⬝ᵥ (hillFormCovariantDerivative V (S j k) k θ *ᵥ x)) :
    ∃ C ≥ (0 : ℝ), ∃ D ≥ (0 : ℝ), ∀ H θ, 0 < H → H ≤ 1 →
      let s := narrowWindowMetricSymbol (b H) H (fun k ↦ narrowGapS hn ha J₀ w χ ψ S H k θ)
      let g := narrowWindowMetricSymbol (b H) H (fun k ↦ narrowGapG hn ha J₀ w χ ψ V S H k θ)
      let q := narrowWindowMetricScalar (b H) H (narrowGapQ hn ha J₀ w χ ψ H)
      let q₂ := narrowWindowMetricScalar (b H) H (fun k ↦ narrowGapQ hn ha J₀ w χ ψ H k ^ 2)
      (∀ p ∈ ({s, g, q, q₂} : Set (Space → Space → MatC)), ∀ M,
        (∀ y z, ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (p y z)‖ ≤ M) →
        ∃ W : PairL² →L[ℂ] PairL²,
          (∀ u v, ⟪v, W u⟫_ℂ = narrowWindowWeylPairing y₀ H p u v) ∧
          ‖W‖ ≤ M + C * H ^ (1 - (1 / 100 : ℝ)) ∧
          ‖W‖ ≤ D * H ^ (-(1 / 100 : ℝ))) ∧
      ∀ u : PairL², -(C * H ^ (1 - (1 / 100 : ℝ))) * ‖u‖ ^ 2 ≤
        (narrowWindowWeylPairing y₀ H g u u - (cₚ : ℂ) *
          narrowWindowWeylPairing y₀ H q₂ u u).re := by
  have hwpos (j : ℕ) : 0 < w j := (mul_pos hc (Real.exp_pos _)).trans_le (hw j)
  have hχsq := hχ.pow 2
  let k (H : ℝ) (t : Space × (Fin 3 → ℝ)) := narrowGapFrequency (b H) H t.1 t.2
  have hk H (hH : 0 < H) (_ : H ≤ 1) : ContDiff ℝ 30 (k H) :=
    contDiff_narrowGapFrequency hH (hb H)
      (fun y z ↦ (mul_nonneg hκ.le (sq_nonneg _)).trans (hell H y z))
  obtain ⟨D, hD, hmetric⟩ := narrowGapFrequency_active_jet_le hB hκ hb hbB hell
    hn ha hw₁ hhigh
  let gForm := fun j u θ ↦ hillFormCovariantDerivative V (S j u) u θ
  have hfreq H (hH : 0 < H) (hH₁ : H ≤ 1) :
      ∀ j ∈ scaledNarrowWindowActive n hn ha J₀ H, ∀ x : Space × (Fin 3 → ℝ),
      |k H x - n j| ≤ 3 * w j → ∀ i, 1 ≤ i → i ≤ 30 →
        ‖iteratedFDeriv ℝ i (k H) x‖ ≤ (D * (1 + Real.log (1 / H) / a) ^ 1) ^ i := by
    simpa only [pow_one] using hmetric H H hH hH₁
  have hforms := metric_window_form_jet (b := b) hn ha hc hw hw₁ hdisj
    hχ hχsupp hψ hA hC₀ hD m hn₀ hχ₂ hk hfreq
  obtain ⟨Js, hJs, hsj⟩ := hforms S hS
  obtain ⟨Jg, hJg, hgj⟩ := hforms gForm hG
  obtain ⟨Jq, hJq, hqj⟩ := narrowGapQ_jet_le (k := k) hn ha hc hw hw₁ hdisj
    hχ hχsupp hψ hA hD 1 hχ₁ hk
    hfreq
  obtain ⟨J₂, hJ₂, h₂j⟩ := narrowGapQ_sq_jet_le (k := k) hn ha hc hw hw₁ hdisj
    hχsq hχsupp hψ hA hD 1 hχ₂ hk
    hfreq
  let L := Js + Jg + Jq + (1 + cₚ) * J₂
  have hL : 0 ≤ L := by dsimp [L]; positivity
  obtain ⟨C, hC, hW⟩ := exists_narrowWindow_weyl_of_jets hK hL
  refine ⟨C, hC, 2 * L + C, by positivity, ?_⟩
  intro H θ hH hH₁
  dsimp only
  let s := narrowWindowMetricSymbol (b H) H (fun u ↦ narrowGapS hn ha J₀ w χ ψ S H u θ)
  let g := narrowWindowMetricSymbol (b H) H (fun u ↦ narrowGapG hn ha J₀ w χ ψ V S H u θ)
  let q := narrowWindowMetricScalar (b H) H (narrowGapQ hn ha J₀ w χ ψ H)
  let q₂ := narrowWindowMetricScalar (b H) H (fun u ↦ narrowGapQ hn ha J₀ w χ ψ H u ^ 2)
  obtain ⟨hs, hsB⟩ := hsj θ H hH hH₁
  have hg0 := hgj θ H hH hH₁
  change (∀ i j, ContDiff ℝ 10 (fun t : Space × Space ↦ g t.1 t.2 i j)) ∧
    (∀ r ≤ 10, ∀ t : Space × Space, ∀ i j, ‖iteratedFDeriv ℝ r
      (fun v : Space × Space ↦ g v.1 v.2 i j) t‖ ≤ Jg * H ^ (-(1 / 100 : ℝ))) at hg0
  obtain ⟨hg, hgB⟩ := hg0
  have hqDiff := contDiff_narrowGapQ_slice hn ha J₀ (w := w) (ψ := ψ) (H := H) hχ (hk H hH hH₁)
  obtain ⟨hq, hqB⟩ := metric_scalar_jets (b := b H) (H := H) (F := narrowGapQ hn ha J₀ w χ ψ H) hqDiff (hqj H hH hH₁)
  obtain ⟨h₂, h₂B⟩ := metric_scalar_jets (b := b H) (H := H)
    (F := fun u ↦ narrowGapQ hn ha J₀ w χ ψ H u ^ 2) (hqDiff.pow 2) (h₂j H hH hH₁)
  have hfrozen (y : Space) (hy : y ∉ K) (z : Space) :
      narrowGapFrequency (b H) H y (WithLp.ofLp z) =
        narrowGapFrequency (b H) H y₀ (WithLp.ofLp z) := by
    unfold narrowGapFrequency
    rw [hext H y hy]
  have hse : ∀ y ∉ K, ∀ z, s y z = s y₀ z := fun y hy z ↦ by
    simp only [s, narrowWindowMetricSymbol, hfrozen y hy z]
  have hge : ∀ y ∉ K, ∀ z, g y z = g y₀ z := fun y hy z ↦ by
    simp only [g, narrowWindowMetricSymbol, hfrozen y hy z]
  have hqe : ∀ y ∉ K, ∀ z, q y z = q y₀ z := fun y hy z ↦ by
    simp only [q, narrowWindowMetricScalar, hfrozen y hy z]
  have h₂e : ∀ y ∉ K, ∀ z, q₂ y z = q₂ y₀ z := fun y hy z ↦ by
    simp only [q₂, narrowWindowMetricScalar, hfrozen y hy z]
  have hpos (y z : Space) : (g y z - (cₚ : ℂ) • q₂ y z).PosSemidef :=
    metric_window_sub_scalar_posSemidef (b := b H) (H := H) (c := cₚ)
      (f := fun u ↦ narrowGapG hn ha J₀ w χ ψ V S H u θ)
      (d := fun u ↦ narrowGapQ hn ha J₀ w χ ψ H u ^ 2)
      (fun u ↦ narrowGapG_sub_sq_posSemidef hn ha J₀ hχsupp hwpos hdisj
        (fun j hj ↦ hgap θ j u hj)) y z
  exact metric_window_bounds hK (s := s) (g := g) (q := q) (q₂ := q₂) hJs hJg hJq hJ₂ hcₚ hH hH₁ hC hs hg hq h₂ hsB hgB hqB h₂B
    hse hge hqe h₂e hpos (hW hH)

end

end NLW
