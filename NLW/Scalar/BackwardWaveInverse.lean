module

public import NLW.Scalar.BackwardPhysicalEstimate
public import NLW.Scalar.BackwardPhysicalInverse

/-! # The bounded backward wave inverse

The physical coefficient hypotheses determine the common weight baseline and
the bounded joint inverse for the encoded field and its time derivative.
The common encoding allows comparison on nested time tails.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

namespace NLW

local notation "ST" => ℝ × Space
local notation "TailLp" => fun a : ℝ ↦ Lp ℂ 2 (backwardSourceMeasure a)

private theorem backwardPhysical_elliptic_closed_tail
    {d : Fin 3 → Fin 3 → ST → ℝ} (hd : ∀ i k, ContDiff ℝ ∞ (d i k))
    {ell a : ℝ}
    (hell : ∀ s ∈ Ioi a, ∀ x (z : Fin 3 → ℝ),
      ell * (∑ i, z i ^ 2) ≤ ∑ i, ∑ k, d i k (s, x) * (z i * z k)) :
    ∀ s ∈ Ici a, ∀ x (z : Fin 3 → ℝ),
      ell * (∑ i, z i ^ 2) ≤ ∑ i, ∑ k, d i k (s, x) * (z i * z k) := by
  intro s hs x z
  let S := {u : ℝ | ell * (∑ i, z i ^ 2) ≤ ∑ i, ∑ k, d i k (u, x) * (z i * z k)}
  have hS : IsClosed S := isClosed_le continuous_const
    (continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun k _ ↦
      ((hd i k).continuous.comp (continuous_id.prodMk continuous_const)).mul continuous_const)
  have hsub : closure (Ioi a) ⊆ S := closure_minimal (fun u hu ↦ hell u hu x z) hS
  rw [closure_Ioi] at hsub
  exact hsub hs

/-- The later time-tail measure is dominated by the earlier one. -/
theorem backwardSourceMeasure_antitone : Antitone backwardSourceMeasure := by
  intro a a' haa
  exact Measure.restrict_mono (Set.prod_mono (Ioi_subset_Ioi haa) subset_rfl) le_rfl

private noncomputable def waveRestrictLinear {a a' : ℝ} (haa : a ≤ a') :
    TailLp a →ₗ[ℝ] TailLp a' where
  toFun f := ((Lp.memLp f).mono_measure (backwardSourceMeasure_antitone haa)).toLp f
  map_add' f g := by
    rw [← MemLp.toLp_add, MemLp.toLp_eq_toLp_iff]
    exact (Lp.coeFn_add f g).filter_mono (ae_mono (backwardSourceMeasure_antitone haa))
  map_smul' c f := by
    rw [← MemLp.toLp_const_smul, MemLp.toLp_eq_toLp_iff]
    exact (Lp.coeFn_smul c f).filter_mono (ae_mono (backwardSourceMeasure_antitone haa))

/-- Restriction from an earlier to a later time-tail is a contraction
in the encoded source norm. -/
noncomputable def backwardWaveTailRestriction {a a' : ℝ} (haa : a ≤ a') :
    TailLp a →L[ℝ] TailLp a' :=
  (waveRestrictLinear haa).mkContinuous 1 fun f ↦ by
    change ‖((Lp.memLp f).mono_measure (backwardSourceMeasure_antitone haa)).toLp f‖ ≤ 1 * ‖f‖
    rw [Lp.norm_toLp, Lp.norm_def, one_mul]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f)
      (eLpNorm_mono_measure _ (backwardSourceMeasure_antitone haa))

/-- Restriction preserves the representative almost everywhere on the later
tail. -/
theorem backwardWaveTailRestriction_ae {a a' : ℝ} (haa : a ≤ a') (f : TailLp a) :
    ⇑(backwardWaveTailRestriction haa f) =ᵐ[backwardSourceMeasure a'] ⇑f :=
  MemLp.coeFn_toLp ((Lp.memLp f).mono_measure (backwardSourceMeasure_antitone haa))

section NestedTails

variable {h δ γ a a' : ℝ} {A t : ℕ → ℝ}
variable (hh : 0 < h) (hδ : 0 < δ) (ht : ∀ i, 0 < t i) (hA : Tendsto A atTop atTop)
variable (ha : Real.log h / δ < a) (ha' : Real.log h / δ < a') (haa : a ≤ a')
variable {B : ST → Space} {d : Fin 3 → Fin 3 → ST → ℝ}
variable (b : ℝ) (hB : ContDiff ℝ ∞ B) (hd : ∀ i j, ContDiff ℝ ∞ (d i j))

local notation "Ra" => backwardWaveTailRestriction haa
local notation "La" => backwardWaveEncodedRealLinear (γ := γ) b hB hd hh hδ ht hA ha
local notation "La'" => backwardWaveEncodedRealLinear (γ := γ) b hB hd hh hδ ht hA ha'
local notation "Za" => backwardWaveEncodedField (γ := γ) hh hδ ht hA ha
local notation "Za'" => backwardWaveEncodedField (γ := γ) hh hδ ht hA ha'
local notation "Da" => backwardWaveEncodedTimeDerivative (γ := γ) hh hδ ht hA ha
local notation "Da'" => backwardWaveEncodedTimeDerivative (γ := γ) hh hδ ht hA ha'

private theorem waveRestriction_eq_of_ae {f : TailLp a} {g : TailLp a'} {F : ST → ℂ}
    (hf : ⇑f =ᵐ[backwardSourceMeasure a] F) (hg : ⇑g =ᵐ[backwardSourceMeasure a'] F) :
    Ra f = g :=
  Lp.ext ((backwardWaveTailRestriction_ae haa f).trans
    ((hf.filter_mono (ae_mono (backwardSourceMeasure_antitone haa))).trans hg.symm))

/-- On compact smooth tests, the source, field and time derivative encodings
restrict to the corresponding encodings on the later tail. -/
theorem backwardWaveTailRestriction_test (z : backwardWaveTestSpace) :
    Ra (La z) = La' z ∧ Ra (Za z) = Za' z ∧ Ra (Da z) = Da' z :=
  ⟨waveRestriction_eq_of_ae haa
      (backwardWaveEncodedRealLinear_ae (γ := γ) hh hδ ht hA ha b hB hd z)
      (backwardWaveEncodedRealLinear_ae (γ := γ) hh hδ ht hA ha' b hB hd z),
    waveRestriction_eq_of_ae haa (backwardWaveEncodedField_ae (γ := γ) hh hδ ht hA ha z)
      (backwardWaveEncodedField_ae (γ := γ) hh hδ ht hA ha' z),
    waveRestriction_eq_of_ae haa (backwardWaveEncodedTimeDerivative_ae (γ := γ) hh hδ ht hA ha z)
      (backwardWaveEncodedTimeDerivative_ae (γ := γ) hh hδ ht hA ha' z)⟩

/-- With the same baseline on nested tails, restricting both outputs of the
backward inverse equals applying the later inverse to the restricted source. -/
theorem backwardWaveInverse_restrict
    {G : TailLp a →L[ℝ] (TailLp a × TailLp a)}
    {G' : TailLp a' →L[ℝ] (TailLp a' × TailLp a')}
    (hgraph : closure (range (fun z : backwardWaveTestSpace ↦ (La z, (Za z, Da z)))) =
      (fun y ↦ G y).graph)
    (hagree' : ∀ z : backwardWaveTestSpace, G' (La' z) = (Za' z, Da' z))
    (y : TailLp a) :
    (Ra (G y).1, Ra (G y).2) = G' (Ra y) := by
  let S : Set (TailLp a × (TailLp a × TailLp a)) :=
    {q | (Ra q.2.1, Ra q.2.2) = G' (Ra q.1)}
  have hS : IsClosed S := isClosed_eq
    (((Ra).continuous.comp (continuous_fst.comp continuous_snd)).prodMk
      ((Ra).continuous.comp (continuous_snd.comp continuous_snd)))
    (G'.continuous.comp ((Ra).continuous.comp continuous_fst))
  have htest : range (fun z : backwardWaveTestSpace ↦ (La z, (Za z, Da z))) ⊆ S := by
    rintro _ ⟨z, rfl⟩
    obtain ⟨hL, hZ, hD⟩ := backwardWaveTailRestriction_test (γ := γ) hh hδ ht hA ha ha' haa b hB hd z
    change (Ra (Za z), Ra (Da z)) = G' (Ra (La z))
    rw [hL, hZ, hD, hagree']
  have hy : (y, G y) ∈ closure (range (fun z : backwardWaveTestSpace ↦ (La z, (Za z, Da z)))) := by
    rw [hgraph]
    rfl
  exact closure_minimal htest hS hy

include haa in
/-- A source with no future part has no future field or time derivative.
The conclusion holds for the encoded representatives on the later tail. -/
theorem backwardWaveInverse_zero_later
    {G : TailLp a →L[ℝ] (TailLp a × TailLp a)}
    {G' : TailLp a' →L[ℝ] (TailLp a' × TailLp a')}
    (hgraph : closure (range (fun z : backwardWaveTestSpace ↦ (La z, (Za z, Da z)))) =
      (fun y ↦ G y).graph)
    (hagree' : ∀ z : backwardWaveTestSpace, G' (La' z) = (Za' z, Da' z))
    (y : TailLp a) (hy : (y : ST → ℂ) =ᵐ[backwardSourceMeasure a'] 0) :
    ((G y).1 : ST → ℂ) =ᵐ[backwardSourceMeasure a'] 0 ∧
      ((G y).2 : ST → ℂ) =ᵐ[backwardSourceMeasure a'] 0 := by
  have hzero : Ra y = 0 := Lp.ext ((backwardWaveTailRestriction_ae haa y).trans
    (hy.trans (Lp.coeFn_zero ℂ 2 (backwardSourceMeasure a')).symm))
  have hrestrict := backwardWaveInverse_restrict (γ := γ) hh hδ ht hA ha ha' haa b hB hd hgraph hagree' y
  rw [hzero, map_zero] at hrestrict
  have hz₁ := congrArg Prod.fst hrestrict
  have hz₂ := congrArg Prod.snd hrestrict
  refine ⟨(backwardWaveTailRestriction_ae haa (G y).1).symm.trans ?_,
    (backwardWaveTailRestriction_ae haa (G y).2).symm.trans ?_⟩
  · rw [show Ra (G y).1 = 0 from hz₁]
    exact Lp.coeFn_zero ℂ 2 (backwardSourceMeasure a')
  · rw [show Ra (G y).2 = 0 from hz₂]
    exact Lp.coeFn_zero ℂ 2 (backwardSourceMeasure a')

end NestedTails

section Physical

variable {B : ST → Space} {d : Fin 3 → Fin 3 → ST → ℝ}
variable (b : ℝ) (hB : ContDiff ℝ ∞ B) (hd : ∀ i j, ContDiff ℝ ∞ (d i j))
variable (Bbase : ℝ → Space) (dbase : Fin 3 → Fin 3 → ℝ → ℝ) {K : Set Space}
variable (hBbase : ContDiff ℝ ∞ Bbase) (hdbase : ∀ i j, ContDiff ℝ ∞ (dbase i j))
variable (hK : IsCompact K) (hB_out : ∀ s x, x ∉ K → B (s, x) = Bbase s)
variable (hd_out : ∀ i j s x, x ∉ K → d i j (s, x) = dbase i j s)
variable {a M ell : ℝ} (hM : 0 ≤ M) (hell : 0 < ell)
variable (hβc : ∀ t ∈ Ioi a, ∀ i, ‖Bbase t i‖ ≤ M)
variable (hgc : ∀ t ∈ Ioi a, ∀ i k, ‖dbase i k t‖ ≤ M ∧ ‖deriv (dbase i k) t‖ ≤ M)
variable (hβjet : ∀ t ∈ Ioi a, ∀ i n, n ≤ 7 → ∀ x,
  ‖iteratedFDeriv ℝ n (fun y ↦ B (t, y) i - Bbase t i) x‖ ≤ M)
variable (hgjet : ∀ t ∈ Ioi a, ∀ i k n, n ≤ 6 → ∀ x,
  ‖iteratedFDeriv ℝ n (fun y ↦ d i k (t, y) - dbase i k t) x‖ ≤ M)
variable (hgdjet : ∀ t ∈ Ioi a, ∀ i k n, n ≤ 2 → ∀ x,
  ‖iteratedFDeriv ℝ n (fun y ↦ fderiv ℝ (d i k) (t, y) (1, 0) - deriv (dbase i k) t) x‖ ≤ M)
variable (hsymm : ∀ s x i k, d i k (s, x) = d k i (s, x))
variable (helliptic : ∀ t ∈ Ioi a, ∀ x (z : Fin 3 → ℝ),
  ell * (∑ i, z i ^ 2) ≤ ∑ i, ∑ k, d i k (t, x) * (z i * z k))
variable {h δ : ℝ} {A t : ℕ → ℝ}
variable (hh : 0 < h) (hδ : 0 < δ) (ht : ∀ i, 0 < t i) (hA : Tendsto A atTop atTop)
variable (ha : Real.log h / δ < a)

local notation "Cphy" => backwardPhysicalTestConstant K b M ell
local notation "γ₀" => backwardPhysicalTestBaseline δ K b M ell
local notation "W" => backwardWaveWeight h δ γ₀ A t
local notation "L²" => TailLp a
local notation "hW" => (fun p (_ : p ∈ backwardWavePairs) ↦
  measurable_backwardWaveWeight (h := h) (δ := δ) (γ := γ₀) ht hA (Prod.snd p))
local notation "hpos" => ae_backwardWaveWeight_pos_backwardSourceMeasure
  (γ := γ₀) (A := A) (t := t) hh hδ ha
local notation "Ltest" => backwardWaveEncodedRealLinear (γ := γ₀) b hB hd hh hδ ht hA ha
local notation "Ztest" => backwardWaveEncodedField (γ := γ₀) hh hδ ht hA ha
local notation "DtTest" => backwardWaveEncodedTimeDerivative (γ := γ₀) hh hδ ht hA ha

include Bbase dbase hBbase hdbase hK hB_out hd_out hM hell hβc hgc hβjet hgjet hgdjet hsymm helliptic in
/-- The physical low-moment bounds and ellipticity give a unique joint bounded
real-linear backward inverse, with the four weighted estimates and Hermitian
decoded outputs. The baseline depends only on the physical bounds and the
stage scale, independently of the tail start. -/
theorem existsUnique_backwardWaveInverse_of_physical_bounds :
    ∃! G : L² →L[ℝ] (L² × L²),
      (∀ z : backwardWaveTestSpace, G (Ltest z) = (Ztest z, DtTest z)) ∧
      (∀ (p : ↥backwardWavePairs) (y : L²),
        ‖backwardCoordinate hW hpos (loss := 0) p (G y).1‖ +
          ‖backwardCoordinate hW hpos (loss := 1) p (G y).2‖ ≤
        (2 * Cphy) * ‖backwardCoordinate hW hpos (loss := 1) p y‖) ∧
      (∀ R : Set (L² × (L² × L²)), IsClosed R →
        (∀ z : backwardWaveTestSpace, (Ltest z, (Ztest z, DtTest z)) ∈ R) →
        ∀ y, (y, G y) ∈ R) ∧
      closure (range (fun z : backwardWaveTestSpace ↦ (Ltest z, (Ztest z, DtTest z)))) =
        (fun y ↦ G y).graph ∧
      ‖G‖ ≤ (∑ _ : ↥backwardWavePairs, 2 * Cphy) ∧
      ∀ y : L², joint_hermitian_ae (backwardSourceMeasure a) y →
        joint_hermitian_ae (backwardSourceMeasure a) (backwardDecode W 0 (G y).1) ∧
          joint_hermitian_ae (backwardSourceMeasure a) (backwardDecode W 1 (G y).2) := by
  have hclosed := backwardPhysical_elliptic_closed_tail hd helliptic
  exact existsUnique_backwardWavePhysicalInverse_of_unweighted_bound (C := fun _ ↦ Cphy)
    hh hδ ht hA ha b hB hd Bbase dbase hBbase hdbase hK hB_out hd_out hsymm
    (fun _ _ ↦ ⟨ell, hell, fun s hs ↦ hclosed s hs.1⟩)
    (fun _ _ ↦ (backwardPhysicalTestConstant_pos K b ell hM).le)
    (backward_physical_unweighted_test_pair_bounds b hB hd Bbase dbase hBbase hdbase hK
      hB_out hd_out hM hell hβc hgc hβjet hgjet hgdjet hsymm helliptic)

include Bbase dbase hBbase hdbase hK hB_out hd_out hM hell hβc hgc hβjet hgjet hgdjet hsymm helliptic in
/-- If the source vanishes on a later tail, the decoded physical field and
time-derivative outputs vanish there. The same physical bounds produce the
later inverse without changing the baseline. -/
theorem backwardWaveInverse_zero_future_of_physical_bounds
    {a' : ℝ} (haa : a ≤ a') {G : L² →L[ℝ] (L² × L²)}
    (hgraph : closure (range (fun z : backwardWaveTestSpace ↦ (Ltest z, (Ztest z, DtTest z)))) =
      (fun y ↦ G y).graph)
    (y : L²) (hy : (y : ST → ℂ) =ᵐ[backwardSourceMeasure a'] 0) :
    backwardDecode W 0 (G y).1 =ᵐ[backwardSourceMeasure a'] 0 ∧
      backwardDecode W 1 (G y).2 =ᵐ[backwardSourceMeasure a'] 0 := by
  have ha' := ha.trans_le haa
  have hsub : Ioi a' ⊆ Ioi a := Ioi_subset_Ioi haa
  obtain ⟨G', hagree, _⟩ := existsUnique_backwardWaveInverse_of_physical_bounds
    (a := a') b hB hd Bbase dbase hBbase hdbase hK hB_out hd_out hM hell
    (fun t ht ↦ hβc t (hsub ht)) (fun t ht ↦ hgc t (hsub ht))
    (fun t ht ↦ hβjet t (hsub ht)) (fun t ht ↦ hgjet t (hsub ht))
    (fun t ht ↦ hgdjet t (hsub ht)) hsymm (fun t ht ↦ helliptic t (hsub ht))
    hh hδ ht hA ha'
  obtain ⟨hz, hdt⟩ := backwardWaveInverse_zero_later (γ := γ₀)
    hh hδ ht hA ha ha' haa b hB hd hgraph hagree.1 y hy
  constructor
  · filter_upwards [hz] with q hq
    simp only [backwardDecode, hq, Pi.zero_apply, smul_zero]
  · filter_upwards [hdt] with q hq
    simp only [backwardDecode, hq, Pi.zero_apply, smul_zero]

end Physical

end NLW
