module

public import NLW.Acoustic.GraphCarrierApproximateInverse
public import Mathlib.Analysis.Distribution.TemperedDistribution
import all NLW.Acoustic.GraphTrialCoefficientMatch
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Tactic.Positivity

/-! # Sobolev approximation of shifted carrier fields -/

public section

open Filter LineDeriv MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace LineDeriv NNReal Topology

namespace NLW

noncomputable section

section FourierJets

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]

local notation "S" => SchwartzMap X ℂ
local notation "L²" => Lp ℂ 2 (volume : Measure X)

private theorem fourier_iterated_line_apply (f : S) {j : ℕ} (v : Fin j → X) (x : X) :
    (𝓕 (∂^{v} f) : S) x =
      (∏ i, (2 * (Real.pi : ℂ) * Complex.I) * (inner ℝ x (v i) : ℂ)) * (𝓕 f : S) x := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iteratedLineDerivOp_succ_left, SchwartzMap.fourier_lineDerivOp_eq,
      smul_apply, Fin.prod_univ_succ]
    have h : (fun y : X ↦ inner ℝ y (v 0)).HasTemperateGrowth :=
      ((innerSL ℝ).flip (v 0)).hasTemperateGrowth
    rw [SchwartzMap.smulLeftCLM_apply_apply h, ih]
    simp only [Complex.real_smul, smul_eq_mul, Fin.tail]
    ac_rfl

private theorem norm_fourier_iterated_line_le (f : S) {k j : ℕ} (hj : j ≤ k)
    (v : Fin j → X) (hv : ∀ i, ‖v i‖ ≤ 1) (x : X) :
    ‖(𝓕 (∂^{v} f) : S) x‖ ≤
      (2 * Real.pi) ^ j * ‖japaneseBracket x ^ k • (𝓕 f : S) x‖ := by
  have hbr : ‖x‖ ≤ japaneseBracket x := by
    unfold japaneseBracket
    exact Real.le_sqrt_of_sq_le (by linarith)
  have hfac (i : Fin j) :
      ‖(2 * (Real.pi : ℂ) * Complex.I) * (inner ℝ x (v i) : ℂ)‖ ≤
        (2 * Real.pi) * japaneseBracket x := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_two, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    have hinner := (abs_real_inner_le_norm x (v i)).trans
      ((mul_le_of_le_one_right (norm_nonneg x) (hv i)).trans hbr)
    simpa using mul_le_mul_of_nonneg_left hinner (show 0 ≤ 2 * Real.pi by positivity)
  rw [fourier_iterated_line_apply, norm_mul, norm_prod, norm_smul,
    Real.norm_of_nonneg (pow_nonneg (japaneseBracket_pos x).le _)]
  calc
    _ ≤ (∏ _ : Fin j, (2 * Real.pi) * japaneseBracket x) * ‖(𝓕 f : S) x‖ :=
      mul_le_mul_of_nonneg_right
        (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun i _ ↦ hfac i)) (norm_nonneg _)
    _ = (2 * Real.pi) ^ j * (japaneseBracket x ^ j * ‖(𝓕 f : S) x‖) := by
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (one_le_japaneseBracket x) hj) (norm_nonneg _)) (by positivity)

/-- Plancherel bounds every ordered derivative in unit directions by the
weighted Fourier norm at any order at least as large as the derivative order. -/
theorem norm_toLp_iterated_line_le_carrier_weighted_fourier (f : S) {k j : ℕ}
    (hj : j ≤ k) (v : Fin j → X) (hv : ∀ i, ‖v i‖ ≤ 1)
    (hf : MemLp (carrierWeightedFourier k (f.toLp 2 volume)) 2 volume) :
    ‖(∂^{v} f).toLp 2 volume‖ ≤ (2 * Real.pi) ^ j * ‖hf.toLp _‖ := by
  rw [← Lp.norm_fourier_eq, SchwartzMap.toLp_fourier_eq, ← norm_smul_of_nonneg
    (t := (2 * Real.pi) ^ j) (by positivity)]
  rw [Lp.norm_def, Lp.norm_def]
  apply ENNReal.toReal_mono (Lp.eLpNorm_ne_top _)
  apply eLpNorm_mono_ae (Lp.memLp _).aestronglyMeasurable
  filter_upwards [(𝓕 (∂^{v} f) : S).coeFn_toLp two_ne_zero volume,
    (𝓕 f : S).coeFn_toLp two_ne_zero volume, hf.coeFn_toLp,
    Lp.coeFn_smul ((2 * Real.pi) ^ j) (hf.toLp _)] with x h₁ h₂ h₃ h₄
  rw [h₁, h₄, Pi.smul_apply, h₃, carrierWeightedFourier, SchwartzMap.toLp_fourier_eq,
    h₂, norm_smul, Real.norm_of_nonneg (by positivity)]
  exact norm_fourier_iterated_line_le f hj v hv x

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
private theorem norm_multilinear_le_sum_basis {ι : Type*} [Fintype ι] {j : ℕ}
    (b : OrthonormalBasis ι ℝ X) (T : ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ X) ℂ) :
    ‖T‖ ≤ ∑ v : Fin j → ι, ‖T (fun i ↦ b (v i))‖ := by
  classical
  apply ContinuousMultilinearMap.opNorm_le_bound (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  intro y
  have heq (i : Fin j) : y i = ∑ a, inner ℝ (b a) (y i) • b a :=
    (b.sum_repr' (y i)).symm
  have hexpand : T y =
      ∑ v : Fin j → ι, (∏ i, inner ℝ (b (v i)) (y i)) • T (fun i ↦ b (v i)) := by
    conv_lhs => rw [show y = _ from funext heq]
    change T.toMultilinearMap (fun i ↦ ∑ a, inner ℝ (b a) (y i) • b a) = _
    rw [MultilinearMap.map_sum]
    simp only [MultilinearMap.map_smul_univ, ContinuousMultilinearMap.coe_coe, RingHom.id_apply]
  rw [hexpand, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun v _ ↦ ?_)
  rw [norm_smul, norm_prod, mul_comm ‖T _‖]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
  intro i _
  simpa only [Real.norm_eq_abs, b.norm_eq_one, one_mul] using
    abs_real_inner_le_norm (b (v i)) (y i)

/-- The full Fréchet jet, in operator norm, has an L² bound from the
weighted Fourier norm. The constant depends only on order and dimension. -/
theorem memLp_iteratedFDeriv_and_lpNorm_le_carrier_weighted_fourier (f : S)
    {k j : ℕ} (hj : j ≤ k)
    (hf : MemLp (carrierWeightedFourier k (f.toLp 2 volume)) 2 volume) :
    MemLp (iteratedFDeriv ℝ j f) 2 volume ∧
      lpNorm (iteratedFDeriv ℝ j f) 2 volume ≤
        ((Module.finrank ℝ X : ℝ) ^ j * (2 * Real.pi) ^ j) * ‖hf.toLp _‖ := by
  let b := stdOrthonormalBasis ℝ X
  let d (v : Fin j → Fin (Module.finrank ℝ X)) : S := ∂^{fun i ↦ b (v i)} f
  let g (v : Fin j → Fin (Module.finrank ℝ X)) (x : X) := ‖d v x‖
  have hg (v : Fin j → Fin (Module.finrank ℝ X)) : MemLp (g v) 2 volume :=
    ((d v).memLp 2 two_ne_zero volume).norm
  have hs : MemLp (∑ v, g v) 2 volume := memLp_finsetSum' _ (fun v _ ↦ hg v)
  have hdom (x : X) : ‖iteratedFDeriv ℝ j f x‖ ≤ (∑ v, g v) x := by
    simpa only [Finset.sum_apply, g, d, SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv] using
      norm_multilinear_le_sum_basis b (iteratedFDeriv ℝ j f x)
  refine ⟨hs.mono' (f.smooth ⊤ |>.continuous_iteratedFDeriv (by simp)).aestronglyMeasurable
    (Eventually.of_forall hdom), (lpNorm_mono_real hs hdom).trans ?_⟩
  apply (lpNorm_sum_le (fun v _ ↦ hg v) (by norm_num)).trans
  calc
    _ ≤ ∑ _v : Fin j → Fin (Module.finrank ℝ X), (2 * Real.pi) ^ j * ‖hf.toLp _‖ := by
      apply Finset.sum_le_sum
      intro v _
      change lpNorm (fun x ↦ ‖d v x‖) 2 volume ≤ _
      rw [lpNorm_norm (d v).continuous.aestronglyMeasurable]
      have he : lpNorm (d v) 2 volume = ‖(d v).toLp 2 volume‖ := by
        rw [← toReal_eLpNorm, SchwartzMap.toLp, dite_eq_right two_ne_zero, Lp.norm_toLp]
      rw [he]
      exact norm_toLp_iterated_line_le_carrier_weighted_fourier f hj _ (fun i ↦ (b.norm_eq_one _).le) hf
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, mul_assoc]

private theorem weighted_sub_toLp (k : ℕ) (f g : S)
    (hf : MemLp (carrierWeightedFourier k (f.toLp 2 volume)) 2 volume)
    (hg : MemLp (carrierWeightedFourier k (g.toLp 2 volume)) 2 volume) :
    ∃ h : MemLp (carrierWeightedFourier k ((f - g).toLp 2 volume)) 2 volume,
      h.toLp _ = hf.toLp _ - hg.toLp _ := by
  have heq : (f - g).toLp 2 volume = f.toLp 2 volume - g.toLp 2 volume :=
    (SchwartzMap.toLpCLM ℂ ℂ 2 volume).map_sub f g
  have hw : carrierWeightedFourier k ((f - g).toLp 2 volume) =ᵐ[volume]
      carrierWeightedFourier k (f.toLp 2 volume) - carrierWeightedFourier k (g.toLp 2 volume) := by
    rw [heq]
    change (fun x ↦ japaneseBracket x ^ k • (𝓕 (f.toLp 2 volume - g.toLp 2 volume) : L²) x)
      =ᵐ[volume] fun x ↦ japaneseBracket x ^ k • (𝓕 (f.toLp 2 volume) : L²) x -
        japaneseBracket x ^ k • (𝓕 (g.toLp 2 volume) : L²) x
    rw [show 𝓕 (f.toLp 2 volume - g.toLp 2 volume) =
      (𝓕 (f.toLp 2 volume) : L²) - 𝓕 (g.toLp 2 volume) from
      (Lp.fourierTransformₗᵢ X ℂ).map_sub _ _]
    filter_upwards [Lp.coeFn_sub (𝓕 (f.toLp 2 volume)) (𝓕 (g.toLp 2 volume))] with x hx
    rw [hx, Pi.sub_apply, smul_sub]
  let h := (hf.sub hg).ae_eq hw.symm
  refine ⟨h, Lp.ext ?_⟩
  rw [← MemLp.toLp_sub hf hg]
  exact h.coeFn_toLp.trans (hw.trans (hf.sub hg).coeFn_toLp.symm)

/-- The full classical derivatives of a weighted Fourier approximation are
Cauchy in L², as a direct consequence of the difference estimate. -/
theorem cauchySeq_toLp_iteratedFDeriv_of_weighted_fourier {k j : ℕ} (hj : j ≤ k)
    (f : ℕ → S) (hf : ∀ n, MemLp (carrierWeightedFourier k ((f n).toLp 2 volume)) 2 volume)
    (hc : CauchySeq (fun n ↦ (hf n).toLp _)) :
    CauchySeq (fun n ↦
      ((memLp_iteratedFDeriv_and_lpNorm_le_carrier_weighted_fourier
        (f n) hj (hf n)).1).toLp (iteratedFDeriv ℝ j (f n))) := by
  let C := (Module.finrank ℝ X : ℝ) ^ j * (2 * Real.pi) ^ j
  let h (n : ℕ) := (memLp_iteratedFDeriv_and_lpNorm_le_carrier_weighted_fourier
    (f n) hj (hf n)).1
  refine Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hc (ε / (C + 1)) (by dsimp [C]; positivity)
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  obtain ⟨hsub, hsubeq⟩ := weighted_sub_toLp k (f m) (f n) (hf m) (hf n)
  have hb := (memLp_iteratedFDeriv_and_lpNorm_le_carrier_weighted_fourier
    (f m - f n) hj hsub).2
  have he : iteratedFDeriv ℝ j (⇑(f m - f n)) =
      iteratedFDeriv ℝ j (f m) - iteratedFDeriv ℝ j (f n) :=
    iteratedFDeriv_sub ((f m).smooth _) ((f n).smooth _)
  rw [he, hsubeq] at hb
  have hnorm : ‖(h m).toLp _ - (h n).toLp _‖ =
      lpNorm (iteratedFDeriv ℝ j (f m) - iteratedFDeriv ℝ j (f n)) 2 volume := by
    rw [← MemLp.toLp_sub (h m) (h n), Lp.norm_toLp, toReal_eLpNorm]
  rw [dist_eq_norm, hnorm]
  have hN' := hN m hm n hn
  rw [dist_eq_norm] at hN'
  have hC : 0 ≤ C := by dsimp [C]; positivity
  apply hb.trans_lt
  calc
    C * ‖(hf m).toLp _ - (hf n).toLp _‖ ≤ (C + 1) * ‖(hf m).toLp _ - (hf n).toLp _‖ :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
    _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left hN' (by positivity)
    _ = ε := by rw [mul_div_cancel₀ _ (by positivity)]

local notation "Jet" j => ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ X) ℂ

/-- The classical derivative of a Schwartz function as an L² class. -/
def carrierSchwartzJet {k j : ℕ} (hj : j ≤ k) (f : S)
    (hf : MemLp (carrierWeightedFourier k (f.toLp 2 volume)) 2 volume) :
    Lp (Jet j) 2 (volume : Measure X) :=
  (memLp_iteratedFDeriv_and_lpNorm_le_carrier_weighted_fourier f hj hf).1.toLp _

/-- The Schwartz jet agrees almost everywhere with its classical value. -/
theorem carrierSchwartzJet_ae {k j : ℕ} (hj : j ≤ k) (f : S)
    (hf : MemLp (carrierWeightedFourier k (f.toLp 2 volume)) 2 volume) :
    (carrierSchwartzJet hj f hf : X → Jet j) =ᵐ[volume] iteratedFDeriv ℝ j f :=
  MemLp.coeFn_toLp _

private theorem norm_carrierSchwartzJet_sub_le {k j : ℕ} (hj : j ≤ k) (f g : S)
    (hf : MemLp (carrierWeightedFourier k (f.toLp 2 volume)) 2 volume)
    (hg : MemLp (carrierWeightedFourier k (g.toLp 2 volume)) 2 volume) :
    ‖carrierSchwartzJet hj f hf - carrierSchwartzJet hj g hg‖ ≤
      ((Module.finrank ℝ X : ℝ) ^ j * (2 * Real.pi) ^ j) * ‖hf.toLp _ - hg.toLp _‖ := by
  obtain ⟨hsub, hsubeq⟩ := weighted_sub_toLp k f g hf hg
  have h := (memLp_iteratedFDeriv_and_lpNorm_le_carrier_weighted_fourier (f - g) hj hsub).2
  rw [show iteratedFDeriv ℝ j (⇑(f - g)) = iteratedFDeriv ℝ j f - iteratedFDeriv ℝ j g
    from iteratedFDeriv_sub (f.smooth _) (g.smooth _), hsubeq] at h
  unfold carrierSchwartzJet
  rw [← MemLp.toLp_sub, Lp.norm_toLp, toReal_eLpNorm]
  exact h

private theorem exists_carrier_jet_limit {k j : ℕ} (hj : j ≤ k) (u : L²)
    (hu : MemLp (carrierWeightedFourier k u) 2 volume) :
    ∃ J : Lp (Jet j) 2 (volume : Measure X), ∀ (f : ℕ → S)
      (hf : ∀ n, MemLp (carrierWeightedFourier k ((f n).toLp 2 volume)) 2 volume),
      Tendsto (fun n ↦ (hf n).toLp _) atTop (𝓝 (hu.toLp _)) →
      Tendsto (fun n ↦ carrierSchwartzJet hj (f n) (hf n)) atTop (𝓝 J) := by
  obtain ⟨g, hg, _, _, _, hgw⟩ := exists_compact_schwartz_sequence_weighted_fourier k u hu zero_lt_one
  obtain ⟨J, hJ⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_toLp_iteratedFDeriv_of_weighted_fourier hj g hg hgw.cauchySeq)
  change Tendsto (fun n ↦ carrierSchwartzJet hj (g n) (hg n)) atTop (𝓝 J) at hJ
  refine ⟨J, fun f hf hfw ↦ ?_⟩
  have hnorm : Tendsto (fun n ↦ ‖carrierSchwartzJet hj (f n) (hf n) -
      carrierSchwartzJet hj (g n) (hg n)‖) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds _
      (fun _ ↦ norm_nonneg _) (fun n ↦ norm_carrierSchwartzJet_sub_le hj _ _ _ _)
    have h := (hfw.sub hgw).norm.const_mul
      ((Module.finrank ℝ X : ℝ) ^ j * (2 * Real.pi) ^ j)
    simpa only [sub_self, norm_zero, mul_zero] using h
  have hd : Tendsto (fun n ↦ carrierSchwartzJet hj (f n) (hf n) -
      carrierSchwartzJet hj (g n) (hg n)) atTop (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simpa only [sub_zero] using hnorm
  simpa only [zero_add, sub_add_cancel] using hd.add hJ

/-- The L² Sobolev derivative is the completion of Schwartz jets in the
weighted Fourier norm. Every weighted Schwartz approximation yields this class. -/
def carrierSobolevJet {k j : ℕ} (hj : j ≤ k) (u : L²)
    (hu : MemLp (carrierWeightedFourier k u) 2 volume) : Lp (Jet j) 2 (volume : Measure X) :=
  (exists_carrier_jet_limit hj u hu).choose

/-- Weighted Fourier convergence implies strong L² convergence of the full
Sobolev jet through the weight order. -/
theorem tendsto_carrierSchwartzJet {k j : ℕ} (hj : j ≤ k) (u : L²)
    (hu : MemLp (carrierWeightedFourier k u) 2 volume) (f : ℕ → S)
    (hf : ∀ n, MemLp (carrierWeightedFourier k ((f n).toLp 2 volume)) 2 volume)
    (hlim : Tendsto (fun n ↦ (hf n).toLp _) atTop (𝓝 (hu.toLp _))) :
    Tendsto (fun n ↦ carrierSchwartzJet hj (f n) (hf n)) atTop
      (𝓝 (carrierSobolevJet hj u hu)) :=
  (exists_carrier_jet_limit hj u hu).choose_spec f hf hlim

private theorem iteratedLineDerivOp_toTemperedDistribution_carrier (g : S)
    {j : ℕ} (v : Fin j → X) :
    ∂^{v} (SchwartzMap.toTemperedDistributionCLM X ℂ volume g) =
      SchwartzMap.toTemperedDistributionCLM X ℂ volume (∂^{v} g) := by
  induction j generalizing g with
  | zero => simp only [iteratedLineDerivOp_fin_zero]
  | succ j ih =>
    rw [iteratedLineDerivOp_succ_left, iteratedLineDerivOp_succ_left, ih,
      TemperedDistribution.lineDerivOp_toTemperedDistributionCLM_eq]

/-- Evaluation of a completed Sobolev jet along fixed directions represents
the ordered weak directional derivative as a tempered distribution. -/
theorem toTemperedDistribution_carrierSobolevJet {k j : ℕ} (hj : j ≤ k) (u : L²)
    (hu : MemLp (carrierWeightedFourier k u) 2 volume) (v : Fin j → X) :
    Lp.toTemperedDistribution
      ((ContinuousMultilinearMap.apply ℝ _ ℂ v).compLp (carrierSobolevJet hj u hu)) =
      ∂^{v} (Lp.toTemperedDistribution u) := by
  let D := Lp.toTemperedDistributionCLM ℂ (volume : Measure X) 2
  let E := (ContinuousMultilinearMap.apply ℝ _ ℂ v).compLpL 2 (volume : Measure X)
  let B := iteratedLineDerivOpCLM ℂ (TemperedDistribution X ℂ) v
  obtain ⟨f, hf, _, _, hfu, hfw⟩ := exists_compact_schwartz_sequence_weighted_fourier k u hu zero_lt_one
  have hleft := (D.continuous.tendsto _).comp
    ((E.continuous.tendsto _).comp (tendsto_carrierSchwartzJet hj u hu f hf hfw))
  have hright := (B.continuous.tendsto _).comp ((D.continuous.tendsto _).comp hfu)
  apply tendsto_nhds_unique hleft
  refine hright.congr fun n ↦ ?_
  change ∂^{v} (Lp.toTemperedDistribution ((f n).toLp 2 volume)) =
    Lp.toTemperedDistribution (E (carrierSchwartzJet hj (f n) (hf n)))
  have heq : E (carrierSchwartzJet hj (f n) (hf n)) = (∂^{v} (f n)).toLp 2 volume := by
    apply Lp.ext
    filter_upwards [(ContinuousMultilinearMap.apply ℝ _ ℂ v).coeFn_compLpL
      (carrierSchwartzJet hj (f n) (hf n)), carrierSchwartzJet_ae hj (f n) (hf n),
      (∂^{v} (f n)).coeFn_toLp two_ne_zero volume] with x h₁ h₂ h₃
    change E (carrierSchwartzJet hj (f n) (hf n)) x = _
    rw [h₁, h₂, h₃, SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv]
    rfl
  rw [heq]
  have hs (g : S) :
      Lp.toTemperedDistribution (g.toLp 2 volume) =
        SchwartzMap.toTemperedDistributionCLM X ℂ volume g :=
    Lp.toTemperedDistribution_toLp_eq g
  rw [hs, hs]
  exact iteratedLineDerivOp_toTemperedDistribution_carrier (f n) v

end FourierJets

section LocalOperator

variable {X E F : Type*} [TopologicalSpace X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem memLp_localized_apply (μ : Measure X) {K : Set X} (hK : IsCompact K)
    {A : X → E →L[ℝ] F} (hA : ContinuousOn A K) {u : X → E} (hu : MemLp u 2 μ) :
    MemLp (K.indicator (fun x ↦ A x (u x))) 2 μ := by
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hA
  have hm : AEStronglyMeasurable (K.indicator (fun x ↦ A x (u x))) μ := by
    apply (aestronglyMeasurable_indicator_iff hK.isClosed.measurableSet).mpr
    have hAm : AEStronglyMeasurable A (μ.restrict K) :=
      hA.aestronglyMeasurable_of_isCompact hK hK.isClosed.measurableSet
    exact (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      (hAm.prodMk hu.aestronglyMeasurable.restrict)
  apply (hu.norm.const_smul (max B 0)).mono' hm
  filter_upwards with x
  by_cases hx : x ∈ K
  · rw [indicator_of_mem hx]
    exact (A x).le_of_opNorm_le ((hB x hx).trans (le_max_left _ _)) _
  · rw [indicator_of_notMem hx, norm_zero]
    exact mul_nonneg (le_max_right _ _) (norm_nonneg _)

/-- A continuous operator coefficient on a compact set acts on L² by
pointwise application there and by zero outside. -/
def carrierLocalizedApply (μ : Measure X) {K : Set X} (hK : IsCompact K)
    {A : X → E →L[ℝ] F} (hA : ContinuousOn A K) (u : Lp E 2 μ) : Lp F 2 μ :=
  (memLp_localized_apply μ hK hA (Lp.memLp u)).toLp _

/-- The localized L² operator is represented by its pointwise formula. -/
theorem carrierLocalizedApply_ae (μ : Measure X) {K : Set X} (hK : IsCompact K)
    {A : X → E →L[ℝ] F} (hA : ContinuousOn A K) (u : Lp E 2 μ) :
    (carrierLocalizedApply μ hK hA u : X → F) =ᵐ[μ] K.indicator (fun x ↦ A x (u x)) :=
  MemLp.coeFn_toLp _

/-- Localized application of a continuous coefficient preserves strong L²
convergence, including for tensor-valued derivatives. -/
theorem continuous_carrierLocalizedApply (μ : Measure X) {K : Set X} (hK : IsCompact K)
    {A : X → E →L[ℝ] F} (hA : ContinuousOn A K) :
    Continuous (carrierLocalizedApply μ hK hA) := by
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hA
  let C : ℝ≥0 := ⟨max B 0, le_max_right _ _⟩
  apply (LipschitzWith.of_dist_le_mul (K := C) (f := carrierLocalizedApply μ hK hA) ?_).continuous
  intro u v
  rw [dist_eq_norm, dist_eq_norm, ← norm_smul_of_nonneg (t := (C : ℝ)) C.coe_nonneg]
  rw [Lp.norm_def, Lp.norm_def]
  apply ENNReal.toReal_mono (Lp.eLpNorm_ne_top _)
  apply eLpNorm_mono_ae (Lp.memLp _).aestronglyMeasurable
  filter_upwards [Lp.coeFn_sub (carrierLocalizedApply μ hK hA u) (carrierLocalizedApply μ hK hA v),
    carrierLocalizedApply_ae μ hK hA u, carrierLocalizedApply_ae μ hK hA v,
    Lp.coeFn_smul (C : ℝ) (u - v), Lp.coeFn_sub u v] with x hs hu hv hc hd
  rw [hs, hc, Pi.smul_apply, hd, Pi.sub_apply, Pi.sub_apply, hu, hv, norm_smul,
    Real.norm_of_nonneg C.coe_nonneg]
  by_cases hx : x ∈ K
  · rw [indicator_of_mem hx, indicator_of_mem hx, ← map_sub]
    exact (A x).le_of_opNorm_le ((hB x hx).trans (le_max_left _ _)) _
  · simp only [indicator_of_notMem hx, sub_self, norm_zero]
    exact mul_nonneg C.coe_nonneg (norm_nonneg _)

end LocalOperator

section SecondOrderResidual

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]

local notation "S" => SchwartzMap X ℂ
local notation "L²" => Lp ℂ 2 (volume : Measure X)
local notation "Jet" j => ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ X) ℂ

/-- A localized second-order equation on the Sobolev jets passes to compact
Schwartz approximations with strong L² convergence of the classical residual. -/
theorem tendsto_lpNorm_localized_second_order_residual
    {k : ℕ} (hk : 2 ≤ k) (u : L²) (hu : MemLp (carrierWeightedFourier k u) 2 volume)
    {K : Set X} (hK : IsCompact K) (A : (j : Fin 3) → X → (Jet (j.val)) →L[ℝ] ℂ)
    (hA : ∀ j, ContinuousOn (A j) K) {F : X → ℂ} (hF : MemLp (K.indicator F) 2 volume)
    (hEquation : (∑ j : Fin 3, carrierLocalizedApply volume hK (hA j)
      (carrierSobolevJet (show j.val ≤ k from (Nat.le_of_lt_succ j.isLt).trans hk) u hu)) =
      hF.toLp _)
    (f : ℕ → S) (hf : ∀ n, MemLp (carrierWeightedFourier k ((f n).toLp 2 volume)) 2 volume)
    (hlim : Tendsto (fun n ↦ (hf n).toLp _) atTop (𝓝 (hu.toLp _))) :
    let R (n : ℕ) := K.indicator (fun x ↦
      (∑ j : Fin 3, A j x (iteratedFDeriv ℝ j.val (f n) x)) - F x)
    (∀ n, MemLp (R n) 2 volume) ∧
      Tendsto (fun n ↦ lpNorm (R n) 2 volume) atTop (𝓝 0) := by
  intro R
  have hj (j : Fin 3) : j.val ≤ k := (Nat.le_of_lt_succ j.isLt).trans hk
  let Z (j : Fin 3) (n : ℕ) := carrierLocalizedApply volume hK (hA j)
    (carrierSchwartzJet (hj j) (f n) (hf n))
  let P (n : ℕ) : L² := ∑ j, Z j n
  have hZ (j : Fin 3) (n : ℕ) : (Z j n : X → ℂ) =ᵐ[volume]
      K.indicator (fun x ↦ A j x (iteratedFDeriv ℝ j.val (f n) x)) := by
    apply (carrierLocalizedApply_ae volume hK (hA j) _).trans
    filter_upwards [carrierSchwartzJet_ae (hj j) (f n) (hf n)] with x hx
    by_cases h : x ∈ K
    · simp only [indicator_of_mem h, hx]
    · simp only [indicator_of_notMem h]
  have hrep (n : ℕ) : (P n - hF.toLp _ : L²) =ᵐ[volume] R n := by
    have he : ∀ᵐ x ∂(volume : Measure X), ∀ j : Fin 3,
        Z j n x = K.indicator (fun y ↦ A j y (iteratedFDeriv ℝ j.val (f n) y)) x :=
      ae_all_iff.mpr fun j ↦ hZ j n
    filter_upwards [Lp.coeFn_sub (P n) (hF.toLp _), Lp.coeFn_finsetSum Finset.univ (fun j ↦ Z j n),
      hF.coeFn_toLp, he] with x hsub hsum hforce hx
    rw [hsub, Pi.sub_apply, hforce]
    change (∑ j, Z j n) x - (K.indicator F) x = _
    rw [hsum, Finset.sum_apply, Finset.sum_congr rfl (fun j _ ↦ hx j)]
    by_cases h : x ∈ K
    · simp only [R, indicator_of_mem h]
    · simp only [R, indicator_of_notMem h, Finset.sum_const_zero, sub_zero]
  have hm (n : ℕ) := (Lp.memLp (P n - hF.toLp _)).ae_eq (hrep n)
  refine ⟨hm, ?_⟩
  have hp : Tendsto P atTop (𝓝 (hF.toLp _)) := by
    rw [← hEquation]
    exact tendsto_finsetSum _ fun j _ ↦
      ((continuous_carrierLocalizedApply volume hK (hA j)).tendsto _).comp
        (tendsto_carrierSchwartzJet (hj j) u hu f hf hlim)
  have he (n : ℕ) : lpNorm (R n) 2 volume = ‖P n - hF.toLp _‖ := by
    have heq : (hm n).toLp _ = P n - hF.toLp _ :=
      Lp.ext ((hm n).coeFn_toLp.trans (hrep n).symm)
    rw [← heq, Lp.norm_toLp, toReal_eLpNorm]
  exact (tendsto_iff_norm_sub_tendsto_zero.mp hp).congr fun n ↦ (he n).symm

end SecondOrderResidual

section PhysicalJets

local notation "ST" => ℝ × Space
local notation "CT" => ScalarCoordinates 3
local notation "E₀" => WithLp 2 ST
local notation "chart" => graphTrialProductChart.symm
local notation "liftST" => (ContinuousLinearEquiv.symm (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Space))

/-- Pullback from the Fourier product space to the Cartesian test chart
preserves the volume used in L². -/
theorem measurePreserving_carrier_cartesian_to_fourier :
    MeasurePreserving (liftST ∘ chart) (volume : Measure CT) (volume : Measure E₀) := by
  have h : MeasurePreserving chart volume volume := by
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
    exact (MeasurePreserving.id _).prod (PiLp.volume_preserving_toLp (Fin 3))
  exact (WithLp.volume_preserving_toLp ℝ Space).comp h

/-- The order-forty-one jet bound depends only on the product chart and
the Fourier normalization. -/
def graphCarrierPhysicalJetConstant : ℝ :=
  ∑ k ∈ Finset.range 42,
    ((‖Complex.reCLM‖ + ‖Complex.imCLM‖) * ‖(liftST : ST →L[ℝ] E₀)‖ ^ k *
      ((Module.finrank ℝ E₀ : ℝ) ^ k * (2 * Real.pi) ^ k))

/-- The physical jet constant is nonnegative. -/
theorem graphCarrierPhysicalJetConstant_nonneg : 0 ≤ graphCarrierPhysicalJetConstant :=
  Finset.sum_nonneg fun _ _ ↦ by positivity

/-- The real and imaginary parts, pulled back to physical spacetime, have
the order-forty-one L² jet bound used in the carrier pairing estimate. -/
theorem memLp_graph_carrier_physical_jets
    (f : SchwartzMap E₀ ℂ)
    (hf : MemLp (carrierWeightedFourier 41 (f.toLp 2 volume)) 2 volume) :
    let φ₁ : ST → ℝ := Complex.reCLM ∘ f ∘ liftST
    let φ₂ : ST → ℝ := Complex.imCLM ∘ f ∘ liftST
    let T (x : CT) := ∑ k ∈ Finset.range 42,
      (‖iteratedFDeriv ℝ k φ₁ (chart x)‖ + ‖iteratedFDeriv ℝ k φ₂ (chart x)‖)
    ContDiff ℝ ∞ φ₁ ∧ ContDiff ℝ ∞ φ₂ ∧ MemLp T 2 volume ∧
      lpNorm T 2 volume ≤ graphCarrierPhysicalJetConstant * ‖hf.toLp _‖ := by
  intro φ₁ φ₂ T
  let e : ST →L[ℝ] E₀ := liftST
  have hs : ContDiff ℝ ∞ (f ∘ e) := (f.smooth ⊤).comp e.contDiff
  have h₁ : ContDiff ℝ ∞ φ₁ := Complex.reCLM.contDiff.comp hs
  have h₂ : ContDiff ℝ ∞ φ₂ := Complex.imCLM.contDiff.comp hs
  let g (k : ℕ) (x : CT) := ‖iteratedFDeriv ℝ k φ₁ (chart x)‖ +
    ‖iteratedFDeriv ℝ k φ₂ (chart x)‖
  let c (k : ℕ) := (‖Complex.reCLM‖ + ‖Complex.imCLM‖) * ‖e‖ ^ k
  have hc (k : ℕ) : 0 ≤ c k := by dsimp [c]; positivity
  let u (k : ℕ) : E₀ → ℝ := fun x ↦ ‖iteratedFDeriv ℝ k f x‖
  have hdom (k : ℕ) (x : CT) : ‖g k x‖ ≤ c k * u k (liftST (chart x)) := by
    have hcomp :
        ‖iteratedFDeriv ℝ k (f ∘ e) (chart x)‖ ≤ ‖e‖ ^ k * u k (liftST (chart x)) := by
      change ‖iteratedFDeriv ℝ k (f ∘ e) (chart x)‖ ≤ ‖e‖ ^ k * u k (e (chart x))
      rw [e.iteratedFDeriv_comp_right (f.smooth ⊤) _ (by simp)]
      simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_comm, u] using
        (iteratedFDeriv ℝ k f (e (chart x))).norm_compContinuousLinearMap_le (fun _ ↦ e)
    have ha (P : ℂ →L[ℝ] ℝ) :
        ‖iteratedFDeriv ℝ k (P ∘ (f ∘ e)) (chart x)‖ ≤
          ‖P‖ * (‖e‖ ^ k * u k (liftST (chart x))) :=
      by
      rw [P.iteratedFDeriv_comp_left hs.contDiffAt (by simp)]
      exact (P.norm_compContinuousMultilinearMap_le _).trans
        (mul_le_mul_of_nonneg_left hcomp (norm_nonneg _))
    rw [Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact (add_le_add (ha Complex.reCLM) (ha Complex.imCLM)).trans_eq (by
      dsimp only [c]
      rw [add_mul, add_mul, mul_assoc, mul_assoc])
  have hterm (k : ℕ) (hk : k ∈ Finset.range 42) :
      MemLp (g k) 2 volume ∧ lpNorm (g k) 2 volume ≤
        (c k * ((Module.finrank ℝ E₀ : ℝ) ^ k * (2 * Real.pi) ^ k)) * ‖hf.toLp _‖ := by
    obtain ⟨hu, hb⟩ := memLp_iteratedFDeriv_and_lpNorm_le_carrier_weighted_fourier
      f (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) hf
    have hmem : MemLp (u k) 2 volume := hu.norm
    have hcomp := hmem.comp_measurePreserving measurePreserving_carrier_cartesian_to_fourier
    have hmajor : MemLp (c k • (u k ∘ (liftST ∘ chart))) 2 volume := hcomp.const_smul _
    have hmeas : AEStronglyMeasurable (g k) volume :=
      ((((h₁.continuous_iteratedFDeriv (by simp)).comp (chart).continuous).norm).add
        (((h₂.continuous_iteratedFDeriv (by simp)).comp (chart).continuous).norm)).aestronglyMeasurable
    refine ⟨hmajor.mono' hmeas (Eventually.of_forall (hdom k)), (lpNorm_mono_real hmajor (hdom k)).trans ?_⟩
    rw [lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg (hc k)]
    have he : lpNorm (u k ∘ (liftST ∘ chart)) 2 volume =
        lpNorm (iteratedFDeriv ℝ k f) 2 volume := by
      rw [← toReal_eLpNorm, eLpNorm_comp_measurePreserving hmem.aestronglyMeasurable
        measurePreserving_carrier_cartesian_to_fourier, toReal_eLpNorm]
      exact lpNorm_norm hu.aestronglyMeasurable 2
    rw [he, mul_assoc (c k)]
    exact mul_le_mul_of_nonneg_left hb (hc k)
  have hT : T = ∑ k ∈ Finset.range 42, g k := by
    ext x
    simp only [T, g, Finset.sum_apply]
  rw [hT]
  refine ⟨h₁, h₂, memLp_finsetSum' _ (fun k hk ↦ (hterm k hk).1),
    (lpNorm_sum_le (fun k hk ↦ (hterm k hk).1) (by norm_num)).trans ?_⟩
  rw [graphCarrierPhysicalJetConstant, Finset.sum_mul]
  exact Finset.sum_le_sum fun k hk ↦ (hterm k hk).2

local notation "RJ" => (ℝ × (Fin 4 → ℝ) × (Fin 4 → Fin 4 → ℝ))
local notation "CJ" j => ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ E₀) ℂ
local notation "d" => spacetimeBasisDirection
local notation "r" => (fun i : Fin 4 ↦ Prod.fst (spacetimeBasisDirection i))

private def carrierJetEval {j : ℕ} (P : ℂ →L[ℝ] ℝ) (m : Fin j → ST) :
    (CJ j) →L[ℝ] ℝ :=
  P.comp (ContinuousMultilinearMap.apply ℝ _ ℂ (fun i ↦ liftST (m i)))

private def shiftedTrialJetZero (γ : ℝ) (P : ℂ →L[ℝ] ℝ) : (CJ 0) →L[ℝ] RJ :=
  (carrierJetEval P Fin.elim0).smulRight
    (1, (fun i ↦ -(γ * r i)), fun i j ↦ (γ * r i) * (γ * r j))

private def shiftedTrialJetOne (γ : ℝ) (P : ℂ →L[ℝ] ℝ) : (CJ 1) →L[ℝ] RJ :=
  let D i := carrierJetEval P (fun _ : Fin 1 ↦ d i)
  (0 : (CJ 1) →L[ℝ] ℝ).prod ((ContinuousLinearMap.pi D).prod
    (ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.pi fun j ↦
      -(γ * r j) • D i - (γ * r i) • D j))

private def shiftedTrialJetTwo (P : ℂ →L[ℝ] ℝ) : (CJ 2) →L[ℝ] RJ :=
  (0 : (CJ 2) →L[ℝ] ℝ).prod ((0 : (CJ 2) →L[ℝ] (Fin 4 → ℝ)).prod
    (ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.pi fun j ↦
      carrierJetEval P ![d i, d j]))

private def shiftedTrialJetParts (γ : ℝ) (P : ℂ →L[ℝ] ℝ) :
    (j : Fin 3) → (CJ (j.val)) →L[ℝ] RJ :=
  Fin.cases (shiftedTrialJetZero γ P)
    (Fin.cases (shiftedTrialJetOne γ P) (Fin.cases (shiftedTrialJetTwo P) (fun i ↦ Fin.elim0 i)))

/-- The frozen shifted graph derivative, with the physical weight used in the
carrier residual. It acts on the value, shifted gradient and shifted Hessian. -/
def graphCarrierWeightedFrozenJet (p : ℕ) (δ : ℝ) (ψ : ST → ℝ) (z : ST) : RJ →L[ℝ] ℝ :=
  Real.sqrt (physicalGraphSigma p ψ z) •
    fderiv ℝ (graphTrialAcousticJetMap (2 / ((p : ℝ) - 1)) δ z)
      (trialDegreeJet δ r trialChartDirection 0 ψ z)

/-- Coefficients of the weighted shifted graph equation on the unshifted
Fourier jets. The zeroth and first order terms include the time shift. -/
def graphCarrierShiftedJetCoefficient (p : ℕ) (δ γ : ℝ) (ψ : ST → ℝ)
    (j : Fin 3) (x : E₀) : (CJ (j.val)) →L[ℝ] ℂ :=
  let B := graphCarrierWeightedFrozenJet p δ ψ (WithLp.ofLp x)
  (Complex.ofRealCLM.comp (B.comp (shiftedTrialJetParts γ Complex.reCLM j))) +
    (((ContinuousLinearMap.id ℝ ℝ).smulRight Complex.I).comp
      (B.comp (shiftedTrialJetParts γ Complex.imCLM j)))

open private analyticAt_trialAcousticVelocity analyticAt_trialAcousticMassSq
  trial_analyticAt_clm_apply trial_analyticAt_trace from NLW.Acoustic.GraphTrialCoefficientMatch

private theorem analyticAt_uncurry_graphTrialAcousticJetMap (α δ : ℝ) (q : ST × RJ)
    (hs : 1 + q.2.2.1 0 ≠ 0)
    (hm : trialAcousticMassSq (q.1, q.2.1, q.2.2.1) ≠ 0) :
    AnalyticAt ℝ (Function.uncurry (graphTrialAcousticJetMap α δ)) q := by
  let S (z : ST × RJ) := (z.1, z.2.1, z.2.2.1)
  let V (v : ST) (z : ST × RJ) := trialAcousticVelocity v (S z)
  let D (v : ST) (z : ST × RJ) := trialAcousticJetDirection (S z) z.2.2.2 v
  have hS : AnalyticAt ℝ S q :=
    analyticAt_fst.prod ((analyticAt_fst.comp analyticAt_snd).prod
      (analyticAt_fst.comp (analyticAt_snd.comp analyticAt_snd)))
  have hV (v : ST) : AnalyticAt ℝ (V v) q :=
    (analyticAt_trialAcousticVelocity hs v).comp hS
  have hD (v : ST) : AnalyticAt ℝ (D v) q := by
    apply Finset.analyticAt_fun_sum
    intro i _
    have hb := (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i).comp
      boxCoordinates.toContinuousLinearMap).analyticAt _).comp (hV v)
    have hp := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i).analyticAt _).comp
      (analyticAt_fst.comp (analyticAt_snd.comp analyticAt_snd : AnalyticAt ℝ
        (fun z : ST × RJ ↦ z.2.2) q))
    have hK := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ Fin 4 → ℝ) i).analyticAt _).comp
      (analyticAt_snd.comp (analyticAt_snd.comp analyticAt_snd : AnalyticAt ℝ
        (fun z : ST × RJ ↦ z.2.2) q))
    exact hb.fun_smul (analyticAt_const.prod (hp.prod hK))
  have hM := analyticAt_trialAcousticMassSq (s := S q) hs
  have hMs := hM.comp hS
  have hAcc (v : ST) := trial_analyticAt_clm_apply
    ((analyticAt_fst.comp (analyticAt_trialAcousticVelocity hs v)).fderiv.comp hS) (hD v)
  have hLog (v : ST) := (analyticAt_fst.comp (hV v)).mul
    ((trial_analyticAt_clm_apply (hM.fderiv.comp hS) (hD v)).div hMs hm)
  exact (((trial_analyticAt_trace hAcc).add
    (analyticAt_const.mul (trial_analyticAt_trace hLog))).div hMs hm).add analyticAt_const

/-- Smooth graph geometry and the nonzero acoustic mass make the frozen
weighted shifted coefficient continuous at the test point. -/
theorem continuousAt_graphCarrierWeightedFrozenJet (p : ℕ) (δ : ℝ)
    {ψ : ST → ℝ} {z : ST} (hψ : ContDiffAt ℝ ∞ ψ z)
    (hs : 0 < phaseGraphSlope 1 ψ z) (hr : 0 < physicalGraphRadicand ψ z)
    (hm : let J := trialDegreeJet δ r trialChartDirection 0 ψ z
          trialAcousticMassSq (z, J.1, J.2.1) ≠ 0) :
    ContinuousAt (graphCarrierWeightedFrozenJet p δ ψ) z := by
  let J := trialDegreeJet δ r trialChartDirection 0 ψ
  have hfirst (i : Fin 4) : ContDiffAt ℝ ∞ (fun x ↦ fderiv ℝ ψ x (d i)) z :=
    (hψ.fderiv_right (by simp)).clm_apply contDiffAt_const
  have hsecond (i j : Fin 4) :
      ContDiffAt ℝ ∞ (fun x ↦ fderiv ℝ (fun q ↦ fderiv ℝ ψ q (d j)) x (d i)) z :=
    ((hfirst j).fderiv_right (by simp)).clm_apply contDiffAt_const
  have hfield (j : Fin 4) : trialDegreeField δ (r j) (trialChartDirection j) 0 ψ =
      fun x ↦ fderiv ℝ ψ x (d j) := by
    funext x
    simp only [trialDegreeField, Nat.cast_zero, zero_mul, sub_zero,
      acousticFieldDeriv, trialChartDirection]
  have hjfun : J = fun x ↦ (ψ x, (fun i ↦ fderiv ℝ ψ x (d i)),
      fun i j ↦ fderiv ℝ (fun q ↦ fderiv ℝ ψ q (d j)) x (d i)) := by
    funext x
    simp only [J, trialDegreeJet, hfield, trialDegreeField, Nat.cast_zero, zero_mul,
      sub_zero, acousticFieldDeriv, trialChartDirection]
  have hJ : ContDiffAt ℝ ∞ J z := by
    rw [hjfun]
    exact hψ.prodMk
      ((contDiffAt_pi.mpr hfirst).prodMk (contDiffAt_pi.mpr fun i ↦ contDiffAt_pi.mpr (hsecond i)))
  have hs' : 1 + (J z).2.1 0 ≠ 0 := by
    simpa only [J, trialDegreeJet, trialDegreeField, Nat.cast_zero, zero_mul, sub_zero,
      phaseGraphSlope, acousticFieldDeriv, trialChartDirection, spacetimeBasisDirection_zero, one_mul]
      using hs.ne'
  have hA := analyticAt_uncurry_graphTrialAcousticJetMap (2 / ((p : ℝ) - 1)) δ (z, J z) hs' hm
  have hB := hA.contDiffAt.fderiv (f := graphTrialAcousticJetMap (2 / ((p : ℝ) - 1)) δ)
    (hJ.of_le (show (0 : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)) (show (0 : ℕ∞ω) + 1 ≤ (∞ : ℕ∞ω) by simp)
  exact (contDiffAt_physicalGraphMass_sigma p hψ hr hs).2.continuousAt.sqrt.smul hB.continuousAt

/-- Continuity of the weighted frozen derivative implies continuity of all
three unshifted jet coefficients. -/
theorem continuousOn_graphCarrierShiftedJetCoefficient (p : ℕ) (δ γ : ℝ)
    (ψ : ST → ℝ) {K : Set E₀}
    (hB : ContinuousOn (graphCarrierWeightedFrozenJet p δ ψ ∘ (@WithLp.ofLp 2 ST)) K)
    (j : Fin 3) :
    ContinuousOn (graphCarrierShiftedJetCoefficient p δ γ ψ j) K := by
  exact (continuousOn_const.clm_comp (hB.clm_comp continuousOn_const)).add
    (continuousOn_const.clm_comp (hB.clm_comp continuousOn_const))

private theorem shiftedTrialJet_eq_classical (γ : ℝ) (P : ℂ →L[ℝ] ℝ)
    (f : SchwartzMap E₀ ℂ) (z : ST) :
    (∑ j : Fin 3, shiftedTrialJetParts γ P j (iteratedFDeriv ℝ j.val f (WithLp.toLp 2 z))) =
      trialDegreeJet γ r trialChartDirection 1 (P ∘ f ∘ liftST) z := by
  let u : ST → ℝ := P ∘ f ∘ liftST
  let e : ST →L[ℝ] E₀ := liftST
  have hu : ContDiff ℝ ∞ u := P.contDiff.comp ((f.smooth ⊤).comp e.contDiff)
  have heval {j : ℕ} (v : Fin j → ST) :
      carrierJetEval P v (iteratedFDeriv ℝ j f (WithLp.toLp 2 z)) =
        iteratedFDeriv ℝ j u z v := by
    change _ = iteratedFDeriv ℝ j (P ∘ (f ∘ e)) z v
    rw [P.iteratedFDeriv_comp_left ((f.smooth ⊤).comp e.contDiff).contDiffAt (by simp),
      e.iteratedFDeriv_comp_right (f.smooth ⊤) z (by simp)]
    rfl
  have h0 : carrierJetEval P (Fin.elim0 : Fin 0 → ST) (iteratedFDeriv ℝ 0 f (WithLp.toLp 2 z)) = u z := by
    rw [heval, iteratedFDeriv_zero_apply]
  have h1 (i : Fin 4) : carrierJetEval P (fun _ : Fin 1 ↦ d i)
      (iteratedFDeriv ℝ 1 f (WithLp.toLp 2 z)) = fderiv ℝ u z (d i) := by
    rw [heval, iteratedFDeriv_one_apply]
  have h2 (i j : Fin 4) : carrierJetEval P ![d i, d j]
      (iteratedFDeriv ℝ 2 f (WithLp.toLp 2 z)) = fderiv ℝ (fderiv ℝ u) z (d i) (d j) := by
    rw [heval, iteratedFDeriv_two_apply]
    rfl
  have hD (j : Fin 4) : HasFDerivAt (fun y ↦ fderiv ℝ u y (d j))
      ((ContinuousLinearMap.apply ℝ ℝ (d j)).comp (fderiv ℝ (fderiv ℝ u) z)) z :=
    (ContinuousLinearMap.apply ℝ ℝ (d j)).hasFDerivAt.comp z
      (((hu.fderiv_right (m := 1) (by simp)).differentiable (by simp)) z).hasFDerivAt
  have hsecond (i j : Fin 4) :
      trialDegreeField γ (r i) (trialChartDirection i) 1
        (trialDegreeField γ (r j) (trialChartDirection j) 1 u) z =
      fderiv ℝ (fderiv ℝ u) z (d i) (d j) - (γ * r j) * fderiv ℝ u z (d i) -
        (γ * r i) * fderiv ℝ u z (d j) + (γ * r i) * (γ * r j) * u z := by
    have hd := (hD j).sub (((hu.differentiable (by simp)) z).hasFDerivAt.const_mul (γ * r j))
    change HasFDerivAt (fun y ↦ fderiv ℝ u y (d j) - γ * r j * u y) _ z at hd
    simp only [trialDegreeField, Nat.cast_one, one_mul, acousticFieldDeriv, trialChartDirection]
    have hj : trialDegreeField γ (r j) (trialChartDirection j) 1 u =
        fun y ↦ fderiv ℝ u y (d j) - γ * r j * u y := by
      funext y
      simp only [trialDegreeField, acousticFieldDeriv, trialChartDirection, Nat.cast_one, one_mul]
    rw [hj, hd.fderiv]
    change (fderiv ℝ (fderiv ℝ u) z (d i) (d j) - (γ * r j) * fderiv ℝ u z (d i)) -
      γ * r i * (fderiv ℝ u z (d j) - γ * r j * u z) = _
    ring
  rw [Fin.sum_univ_three]
  change shiftedTrialJetZero γ P (iteratedFDeriv ℝ 0 f (WithLp.toLp 2 z)) +
      shiftedTrialJetOne γ P (iteratedFDeriv ℝ 1 f (WithLp.toLp 2 z)) +
      shiftedTrialJetTwo P (iteratedFDeriv ℝ 2 f (WithLp.toLp 2 z)) =
    trialDegreeJet γ r trialChartDirection 1 u z
  apply Prod.ext
  · simp [shiftedTrialJetZero, shiftedTrialJetOne, shiftedTrialJetTwo, trialDegreeJet, h0]
  · apply Prod.ext
    · funext i
      simp [shiftedTrialJetZero, shiftedTrialJetOne, shiftedTrialJetTwo, trialDegreeJet,
        trialDegreeField, acousticFieldDeriv, trialChartDirection, h0, h1]
      ring
    · funext i j
      simp [shiftedTrialJetZero, shiftedTrialJetOne, shiftedTrialJetTwo, trialDegreeJet, h0, h1,
        h2, hsecond]
      ring

/-- The coefficient expansion recovers the two real copies of the classical
weighted shifted graph equation for a Schwartz input. -/
theorem graphCarrierShiftedJetCoefficient_classical
    (p : ℕ) (δ γ : ℝ) (ψ : ST → ℝ) (f : SchwartzMap E₀ ℂ) (z : ST) :
    let φ₁ : ST → ℝ := Complex.reCLM ∘ f ∘ liftST
    let φ₂ : ST → ℝ := Complex.imCLM ∘ f ∘ liftST
    (∑ j : Fin 3, graphCarrierShiftedJetCoefficient p δ γ ψ j (liftST z)
      (iteratedFDeriv ℝ j.val f (liftST z))) =
      ⟨Real.sqrt (physicalGraphSigma p ψ z) *
          graphTrialShiftedPhaseLinearization (2 / ((p : ℝ) - 1)) δ γ ψ φ₁ z,
        Real.sqrt (physicalGraphSigma p ψ z) *
          graphTrialShiftedPhaseLinearization (2 / ((p : ℝ) - 1)) δ γ ψ φ₂ z⟩ := by
  intro φ₁ φ₂
  unfold graphCarrierShiftedJetCoefficient
  have hz : WithLp.ofLp (liftST z) = z := rfl
  rw [hz]
  let B := graphCarrierWeightedFrozenJet p δ ψ z
  let I := (ContinuousLinearMap.id ℝ ℝ).smulRight Complex.I
  change (∑ j : Fin 3, (Complex.ofRealCLM (B (shiftedTrialJetParts γ Complex.reCLM j
      (iteratedFDeriv ℝ j.val f (liftST z)))) +
    I (B (shiftedTrialJetParts γ Complex.imCLM j (iteratedFDeriv ℝ j.val f (liftST z)))))) = _
  simp only [Finset.sum_add_distrib, ← map_sum]
  rw [shiftedTrialJet_eq_classical, shiftedTrialJet_eq_classical]
  apply Complex.ext
  · simp [B, I, graphCarrierWeightedFrozenJet, graphTrialShiftedPhaseLinearization, φ₁,
      Complex.real_smul, Complex.mul_re]
  · simp [B, I, graphCarrierWeightedFrozenJet, graphTrialShiftedPhaseLinearization, φ₂,
      Complex.real_smul, Complex.mul_im]

local notation "cart" => (graphTrialProductChart ∘ (@WithLp.ofLp 2 ST))
local notation "L²₀" => Lp ℂ 2 (volume : Measure E₀)

/-- The Cartesian test support has a compact preimage in the Fourier product space. -/
theorem isCompact_carrier_fourier_support {K : Set CT} (hK : IsCompact K) :
    IsCompact (cart ⁻¹' K) :=
  (((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Space).toHomeomorph).trans
    graphTrialProductChart.toHomeomorph).isCompact_preimage.mpr hK

/-- Compact Schwartz approximations of an H⁴¹ solution of the localized
shifted graph equation have vanishing Cartesian L² residual and uniformly
bounded physical variation jets through order forty-one. -/
theorem exists_graph_carrier_sobolev_approximation
    (p : ℕ) (δ γ : ℝ) (ψ : ST → ℝ) (u : L²₀)
    (hu : MemLp (carrierWeightedFourier 41 u) 2 volume)
    {K : Set CT} (hK : IsCompact K) {F : CT → ℂ} {ε : ℝ} (hε : 0 < ε)
    (hB : ContinuousOn (graphCarrierWeightedFrozenJet p δ ψ ∘ (@WithLp.ofLp 2 ST))
      (cart ⁻¹' K))
    (hF : MemLp ((cart ⁻¹' K).indicator (F ∘ cart)) 2 volume)
    (hEquation :
      (∑ j : Fin 3, carrierLocalizedApply volume (isCompact_carrier_fourier_support hK)
        (continuousOn_graphCarrierShiftedJetCoefficient p δ γ ψ hB j)
        (carrierSobolevJet (show j.val ≤ 41 from (Nat.le_of_lt_succ j.isLt).trans (by decide))
          u hu)) = hF.toLp _) :
    ∃ (f : ℕ → SchwartzMap E₀ ℂ)
      (hf : ∀ n, MemLp (carrierWeightedFourier 41 ((f n).toLp 2 volume)) 2 volume),
      (∀ n, HasCompactSupport (f n : E₀ → ℂ)) ∧
      Tendsto (fun n ↦ (f n).toLp 2 volume) atTop (𝓝 u) ∧
      Tendsto (fun n ↦ (hf n).toLp _) atTop (𝓝 (hu.toLp _)) ∧
      let φ₁ (n : ℕ) : ST → ℝ := Complex.reCLM ∘ f n ∘ liftST
      let φ₂ (n : ℕ) : ST → ℝ := Complex.imCLM ∘ f n ∘ liftST
      let R (n : ℕ) := K.indicator (fun x : CT ↦
        let z := chart x
        let L := graphTrialShiftedPhaseLinearization (2 / ((p : ℝ) - 1)) δ γ ψ
        let s := Real.sqrt (physicalGraphSigma p ψ z)
        (⟨s * L (φ₁ n) z, s * L (φ₂ n) z⟩ : ℂ) - F x)
      let T (n : ℕ) (x : CT) := ∑ k ∈ Finset.range 42,
        (‖iteratedFDeriv ℝ k (φ₁ n) (chart x)‖ + ‖iteratedFDeriv ℝ k (φ₂ n) (chart x)‖)
      (∀ n, MemLp (R n) 2 volume) ∧
      Tendsto (fun n ↦ lpNorm (R n) 2 volume) atTop (𝓝 0) ∧
      ∀ n, ContDiff ℝ ∞ (φ₁ n) ∧ ContDiff ℝ ∞ (φ₂ n) ∧ MemLp (T n) 2 volume ∧
        lpNorm (T n) 2 volume ≤ graphCarrierPhysicalJetConstant * (‖hu.toLp _‖ + ε) := by
  obtain ⟨f, hf, hc, hb, ht, hw⟩ := exists_compact_schwartz_sequence_weighted_fourier 41 u hu hε
  refine ⟨f, hf, hc, ht, hw, ?_⟩
  intro φ₁ φ₂ R T
  let A := graphCarrierShiftedJetCoefficient p δ γ ψ
  let R₀ (n : ℕ) := (cart ⁻¹' K).indicator (fun x : E₀ ↦
    (∑ j : Fin 3, A j x (iteratedFDeriv ℝ j.val (f n) x)) - F (cart x))
  obtain ⟨hR, hlim⟩ := tendsto_lpNorm_localized_second_order_residual
    (by decide) u hu (isCompact_carrier_fourier_support hK) A
    (continuousOn_graphCarrierShiftedJetCoefficient p δ γ ψ hB) hF hEquation f hf hw
  let e : CT → E₀ := liftST ∘ chart
  have he : MeasurePreserving e volume volume := measurePreserving_carrier_cartesian_to_fourier
  have heq (n : ℕ) : R₀ n ∘ e = R n := by
    funext x
    have hcart : cart (e x) = x := graphTrialProductChart.apply_symm_apply x
    have hmem : e x ∈ cart ⁻¹' K ↔ x ∈ K := by rw [mem_preimage, hcart]
    change R₀ n (e x) = R n x
    by_cases hx : x ∈ K
    · simp only [R₀, R, indicator_of_mem (hmem.mpr hx), indicator_of_mem hx, hcart]
      rw [show e x = liftST (chart x) from rfl, graphCarrierShiftedJetCoefficient_classical]
    · simp only [R₀, R, indicator_of_notMem (hmem.not.mpr hx), indicator_of_notMem hx]
  refine ⟨fun n ↦ heq n ▸ (hR n).comp_measurePreserving he, ?_, ?_⟩
  · refine hlim.congr fun n ↦ ?_
    change lpNorm (R₀ n) 2 volume = lpNorm (R n) 2 volume
    rw [← heq n, ← toReal_eLpNorm, ← toReal_eLpNorm,
      eLpNorm_comp_measurePreserving (show AEStronglyMeasurable (R₀ n) volume from
        (hR n).aestronglyMeasurable) he]
  · intro n
    obtain ⟨h₁, h₂, hT, hbound⟩ := memLp_graph_carrier_physical_jets (f n) (hf n)
    exact ⟨h₁, h₂, hT, hbound.trans (mul_le_mul_of_nonneg_left (hb n) graphCarrierPhysicalJetConstant_nonneg)⟩

/-- The weighted third-order jet majorant in the forward carrier error has
the same L² bound as the full variation jet, times the local density bound. -/
theorem memLp_graph_carrier_remainder_jet
    {K : Set CT} (hK : IsCompact K) {s : CT → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hs : ContinuousOn s K)
    (hsbound : ∀ x ∈ K, 0 ≤ s x ∧ s x ≤ M)
    {φ₁ φ₂ : ST → ℝ} (h₁ : ContDiff ℝ ∞ φ₁) (h₂ : ContDiff ℝ ∞ φ₂) :
    let T (x : CT) := ∑ k ∈ Finset.range 42,
      (‖iteratedFDeriv ℝ k φ₁ (chart x)‖ + ‖iteratedFDeriv ℝ k φ₂ (chart x)‖)
    let J := K.indicator (fun x : CT ↦ s x * ∑ k ∈ Finset.range 4,
      (‖iteratedFDeriv ℝ k φ₁ (chart x)‖ + ‖iteratedFDeriv ℝ k φ₂ (chart x)‖))
    MemLp T 2 volume →
      MemLp J 2 volume ∧ lpNorm J 2 volume ≤ M * lpNorm T 2 volume := by
  intro T J hT
  let g (k : ℕ) (x : CT) := ‖iteratedFDeriv ℝ k φ₁ (chart x)‖ +
    ‖iteratedFDeriv ℝ k φ₂ (chart x)‖
  have hg (k : ℕ) (x : CT) : 0 ≤ g k x := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hgs : Continuous (fun x : CT ↦ ∑ k ∈ Finset.range 4, g k x) :=
    continuous_finsetSum _ fun _ _ ↦
      (((h₁.continuous_iteratedFDeriv (by simp)).comp (chart).continuous).norm).add
        (((h₂.continuous_iteratedFDeriv (by simp)).comp (chart).continuous).norm)
  have hm : AEStronglyMeasurable J volume :=
    (aestronglyMeasurable_indicator_iff hK.isClosed.measurableSet).mpr
      ((hs.mul hgs.continuousOn).aestronglyMeasurable_of_isCompact hK hK.isClosed.measurableSet)
  have hdom (x : CT) : ‖J x‖ ≤ (M • T) x := by
    change ‖J x‖ ≤ M * ∑ k ∈ Finset.range 42, g k x
    by_cases hx : x ∈ K
    · obtain ⟨hpos, hb⟩ := hsbound x hx
      have hn : 0 ≤ ∑ k ∈ Finset.range 4, g k x := Finset.sum_nonneg fun k _ ↦ hg k x
      rw [show J x = s x * ∑ k ∈ Finset.range 4, g k x from indicator_of_mem hx _,
        Real.norm_of_nonneg (mul_nonneg hpos hn)]
      exact mul_le_mul hb
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by decide)) (fun k _ _ ↦ hg k x))
        hn hM
    · rw [show J x = 0 from indicator_of_notMem hx _, norm_zero]
      exact mul_nonneg hM (Finset.sum_nonneg fun k _ ↦ hg k x)
  have hmajor : MemLp (M • T) 2 volume := hT.const_smul M
  refine ⟨hmajor.mono' hm (Eventually.of_forall hdom), (lpNorm_mono_real hmajor hdom).trans_eq ?_⟩
  rw [lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg hM]

end PhysicalJets

end

end NLW
