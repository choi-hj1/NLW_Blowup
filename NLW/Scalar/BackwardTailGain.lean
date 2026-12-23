module

public import NLW.Scalar.BackwardGainPhysicalData
public import NLW.Scalar.BackwardTailInverse
public import NLW.Scalar.TerminalTail

/-! # The physical late inverse and terminal Sobolev decay -/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace

namespace NLW

local notation "ST" => ℝ × Space

/-- Terminal Sobolev decay in the joint measure and weight notation used by
the backward graph. -/
theorem scalarTailDecay_iff_backwardBracket_memLp {h δ a : ℝ}
    {u : ST → ℂ} {k : ℕ} :
    scalarTailDecay (sourceScheduleScale h δ) japaneseBracket k a volume u ↔
      ∀ p : ℝ, 0 < p → MemLp
        (fun q ↦ backwardBracketWeight (fun s ↦ sourceScheduleScale h δ s ^ (-p)) (k : ℤ) q • u q)
        2 (backwardSourceMeasure a) := by
  have hμ : backwardSourceMeasure a = (volume.restrict (Ioi a)).prod (volume : Measure Space) := by
    change volume.restrict (Ioi a ×ˢ univ) = _
    rw [Measure.volume_eq_prod, ← Measure.restrict_prod_eq_prod_univ]
  simp only [scalarTailDecay, backwardBracketWeight, zpow_natCast, hμ]

section Physical

variable {B : ST → Space} {d : Fin 3 → Fin 3 → ST → ℝ}
variable (b : ℝ) (hB : ContDiff ℝ ∞ B) (hd : ∀ i j, ContDiff ℝ ∞ (d i j))
variable (Bbase : ℝ → Space) (dbase : Fin 3 → Fin 3 → ℝ → ℝ) {K : Set Space}
variable (hBbase : ContDiff ℝ ∞ Bbase) (hdbase : ∀ i j, ContDiff ℝ ∞ (dbase i j))
variable (hK : IsCompact K) (hB_out : ∀ s x, x ∉ K → B (s, x) = Bbase s)
variable (hd_out : ∀ i j s x, x ∉ K → d i j (s, x) = dbase i j s)
variable {a₀ M ell : ℝ} (hM : 0 ≤ M) (hell : 0 < ell)
variable (hβc : ∀ s ∈ Ioi a₀, ∀ i, ‖Bbase s i‖ ≤ M)
variable (hgc : ∀ s ∈ Ioi a₀, ∀ i j, ‖dbase i j s‖ ≤ M ∧ ‖deriv (dbase i j) s‖ ≤ M)
variable (hβjet : ∀ s ∈ Ioi a₀, ∀ i n, n ≤ 7 → ∀ x,
  ‖iteratedFDeriv ℝ n (fun y ↦ B (s, y) i - Bbase s i) x‖ ≤ M)
variable (hgjet : ∀ s ∈ Ioi a₀, ∀ i j n, n ≤ 6 → ∀ x,
  ‖iteratedFDeriv ℝ n (fun y ↦ d i j (s, y) - dbase i j s) x‖ ≤ M)
variable (hgdjet : ∀ s ∈ Ioi a₀, ∀ i j n, n ≤ 2 → ∀ x,
  ‖iteratedFDeriv ℝ n (fun y ↦ fderiv ℝ (d i j) (s, y) (1, 0) - deriv (dbase i j) s) x‖ ≤ M)
variable (hsymm : ∀ s x i j, d i j (s, x) = d j i (s, x))
variable (helliptic : ∀ s ∈ Ioi a₀, ∀ x (z : Fin 3 → ℝ),
  ell * (∑ i, z i ^ 2) ≤ ∑ i, ∑ j, d i j (s, x) * (z i * z j))
variable {h δ : ℝ} {A t : ℕ → ℝ}
variable (hh : 0 < h) (hδ : 0 < δ) (ht : ∀ i, 0 < t i) (hA : Tendsto A atTop atTop)

local notation "Cphy" => backwardPhysicalTestConstant K b M ell
local notation "γ₁" => (100 * δ)
local notation "W" => backwardWaveWeight h δ γ₁ A t
local notation "adjointWave" => backwardTestWave B (backwardHalfDivergenceShift B (-b)) d

variable {Jβ Jg : ℕ → ℝ} (hJβ : ∀ n, 0 ≤ Jβ n) (hJg : ∀ n, 0 ≤ Jg n)
variable (hβgrow : ∀ s ∈ Ioi a₀, ∀ i n x,
  ‖iteratedFDeriv ℝ n (fun y ↦ B (s, y) i - Bbase s i) x‖ ≤
    Jβ n * sourceScheduleScale h δ s ^ (-(n : ℝ) / 2))
variable (hggrow : ∀ s ∈ Ioi a₀, ∀ i j n x,
  ‖iteratedFDeriv ℝ n (fun y ↦ d i j (s, y) - dbase i j s) x‖ ≤
    Jg n * sourceScheduleScale h δ s ^ (-(n : ℝ) / 2))

include Bbase dbase hBbase hdbase hK hB_out hd_out hM hell hβc hgc hβjet hgjet hgdjet hsymm
  helliptic hJβ hJg hβgrow hggrow in
/-- One threshold gives the prescribed inverse at rate 100δ on every later
tail. The same inverse satisfies the weak wave equations and maps a source in
`Dₖ` to displacement in `Dₖ₊₁` and physical time derivative in `Dₖ`. -/
theorem exists_late_backwardWaveSolution_and_gain_of_physical_bounds :
    ∃ a₁ ≥ a₀, ∃ hlate : Real.log h / δ < a₁, ∀ (a : ℝ) (ha : a₁ ≤ a),
      let μ := backwardSourceMeasure a
      let L := Lp ℂ 2 μ
      let ha' := hlate.trans_le ha
      let Ltest := backwardWaveEncodedRealLinear (γ := γ₁) b hB hd hh hδ ht hA ha'
      let Ztest := backwardWaveEncodedField (γ := γ₁) hh hδ ht hA ha'
      let DtTest := backwardWaveEncodedTimeDerivative (γ := γ₁) hh hδ ht hA ha'
      ∃! G : L →L[ℝ] (L × L),
        (∀ z : backwardWaveTestSpace, G (Ltest z) = (Ztest z, DtTest z)) ∧
        closure (range (fun z : backwardWaveTestSpace ↦ (Ltest z, (Ztest z, DtTest z)))) =
          (fun y ↦ G y).graph ∧
        ‖G‖ ≤ (∑ _ : ↥backwardWavePairs, 2 * Cphy) ∧
        (∀ (k : ℕ) (y : L),
          scalarTailDecay (sourceScheduleScale h δ) japaneseBracket k a volume (backwardDecode W 1 y) →
          scalarTailDecay (sourceScheduleScale h δ) japaneseBracket (k + 1) a volume
            (backwardDecode W 0 (G y).1) ∧
          scalarTailDecay (sourceScheduleScale h δ) japaneseBracket k a volume
            (backwardDecode W 1 (G y).2)) ∧
        ∀ y : L,
          let F := backwardDecode W 1 y
          let z := backwardDecode W 0 (G y).1
          let v := backwardDecode W 1 (G y).2
          (∀ p : ↥backwardWavePairs,
            MemLp (fun q ↦ backwardCoordinateWeight W 0 p q • z q) 2 μ ∧
            MemLp (fun q ↦ backwardCoordinateWeight W 1 p q • v q) 2 μ ∧
            lpNorm (fun q ↦ backwardCoordinateWeight W 0 p q • z q) 2 μ +
              lpNorm (fun q ↦ backwardCoordinateWeight W 1 p q • v q) 2 μ ≤
              (2 * Cphy) * lpNorm (fun q ↦ backwardCoordinateWeight W 1 p q • F q) 2 μ) ∧
          (joint_hermitian_ae μ F → joint_hermitian_ae μ z ∧ joint_hermitian_ae μ v) ∧
          ∀ ψ : ST → ℂ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
            tsupport ψ ⊆ Ioi a ×ˢ (univ : Set Space) →
            (∫ q, ⟪backwardWaveSpatialFourier ψ q, v q⟫_ℂ ∂μ) =
              -(∫ q, ⟪backwardWaveSpatialFourier (backwardWavePhysicalTimeDerivative ψ) q, z q⟫_ℂ ∂μ) ∧
            (∫ q, ⟪backwardWaveSpatialFourier ψ q, F q⟫_ℂ ∂μ) =
              ∫ q, ⟪backwardWaveSpatialFourier (adjointWave ψ) q, z q⟫_ℂ ∂μ := by
  obtain ⟨a₁, h₀₁, hlate, hinverse⟩ := exists_late_backwardWaveSolution_of_physical_bounds
    b hB hd Bbase dbase hBbase hdbase hK hB_out hd_out hM hell hβc hgc hβjet hgjet hgdjet
    hsymm helliptic hh hδ ht hA
  refine ⟨a₁, h₀₁, hlate, fun a ha ↦ ?_⟩
  dsimp only
  obtain ⟨G, ⟨hagree, hgraph, hnorm, hsol⟩, huniq⟩ := hinverse a ha
  refine ⟨G, ⟨hagree, hgraph, hnorm, ?_, hsol⟩, ?_⟩
  · have hsub : Ioi a ⊆ Ioi a₀ := Ioi_subset_Ioi (h₀₁.trans ha)
    have hgain := backwardWavePhysicalOutputs_all_order_gain_of_physical_jets
      (γ := γ₁) hB hd (fun i s ↦ Bbase s i) dbase
      (fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hBbase) hdbase hK
      (fun s x hx i ↦ congrArg (fun v : Space ↦ v i) (hB_out s x hx)) (fun s x hx i j ↦ hd_out i j s x hx)
      hh hδ ht hA (hlate.trans_le ha) b hM hell
      (fun s hs ↦ hβc s (hsub hs)) (fun s hs ↦ hgc s (hsub hs))
      (fun s hs ↦ hβjet s (hsub hs)) (fun s hs ↦ hgjet s (hsub hs)) (fun s hs ↦ hgdjet s (hsub hs))
      (fun q i j ↦ hsymm q.1 q.2 i j) (fun s hs ↦ helliptic s (hsub hs))
      hJβ hJg (fun s hs ↦ hβgrow s (hsub hs)) (fun s hs ↦ hggrow s (hsub hs)) G hgraph
    intro k y hsource
    have hsource' := scalarTailDecay_iff_backwardBracket_memLp.mp hsource
    have hbound (p : ℝ) (hp : 0 < p) :
        MemLp (fun q ↦ backwardBracketWeight (fun s ↦ sourceScheduleScale h δ s ^ (-p))
          ((k : ℤ) + 1) q • backwardDecode W 0 (G y).1 q) 2 (backwardSourceMeasure a) ∧
        MemLp (fun q ↦ backwardBracketWeight (fun s ↦ sourceScheduleScale h δ s ^ (-p))
          (k : ℤ) q • backwardDecode W 1 (G y).2 q) 2 (backwardSourceMeasure a) := by
      obtain ⟨D, hpD, C, hC, h⟩ := hgain k p
      obtain ⟨⟨hZ, _⟩, hT, _⟩ := h y (hsource' D (hp.trans_le hpD))
      exact ⟨hZ, hT⟩
    refine ⟨scalarTailDecay_iff_backwardBracket_memLp.mpr ?_, scalarTailDecay_iff_backwardBracket_memLp.mpr ?_⟩
    · intro p hp
      simpa only [Nat.cast_succ] using (hbound p hp).1
    · exact fun p hp ↦ (hbound p hp).2
  · intro G' hG'
    exact huniq G' ⟨hG'.1, hG'.2.1, hG'.2.2.1, hG'.2.2.2.2⟩

end Physical

end NLW
