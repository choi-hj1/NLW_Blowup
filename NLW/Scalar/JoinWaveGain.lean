module

public import NLW.Scalar.JoinWaveSolution
public import NLW.Scalar.BackwardTailGain

/-! # All-order gain for the complementary join solution -/

public section

open Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "Lp[" a "]" => Lp ℂ 2 (backwardSourceMeasure a)

/-- The same graph inverse used for the join solution gains one spatial order
on every decay class. Its second component has the same spatial order as the
complementary source. The graph and the join source map are fixed at all orders. -/
theorem joinWaveSolution_tailDecay_gain
    {B : ST → Space} {d : Fin 3 → Fin 3 → ST → ℝ}
    (hB : ContDiff ℝ ∞ B) (hd : ∀ i j, ContDiff ℝ ∞ (d i j))
    (Bbase : ℝ → Space) (dbase : Fin 3 → Fin 3 → ℝ → ℝ)
    (hBbase : ContDiff ℝ ∞ Bbase) (hdbase : ∀ i j, ContDiff ℝ ∞ (dbase i j))
    {K : Set Space} (hK : IsCompact K)
    (hB_out : ∀ s x, x ∉ K → B (s, x) = Bbase s)
    (hd_out : ∀ i j s x, x ∉ K → d i j (s, x) = dbase i j s)
    {h δ a₀ a M ell : ℝ} {A t : ℕ → ℝ}
    (hh : 0 < h) (hδ : 0 < δ) (ht : ∀ i, 0 < t i) (hA : Tendsto A atTop atTop)
    (ha₀ : a₀ ≤ a) (ha : Real.log h / δ < a) (b : ℝ)
    (hM : 0 ≤ M) (hell : 0 < ell)
    (hβc : ∀ t ∈ Ioi a₀, ∀ i, ‖Bbase t i‖ ≤ M)
    (hgc : ∀ t ∈ Ioi a₀, ∀ i j, ‖dbase i j t‖ ≤ M ∧ ‖deriv (dbase i j) t‖ ≤ M)
    (hβjet : ∀ t ∈ Ioi a₀, ∀ i n, n ≤ 7 → ∀ x,
      ‖iteratedFDeriv ℝ n (fun y ↦ B (t, y) i - Bbase t i) x‖ ≤ M)
    (hgjet : ∀ t ∈ Ioi a₀, ∀ i j n, n ≤ 6 → ∀ x,
      ‖iteratedFDeriv ℝ n (fun y ↦ d i j (t, y) - dbase i j t) x‖ ≤ M)
    (hgdjet : ∀ t ∈ Ioi a₀, ∀ i j n, n ≤ 2 → ∀ x,
      ‖iteratedFDeriv ℝ n (fun y ↦ fderiv ℝ (d i j) (t, y) (1, 0) - deriv (dbase i j) t) x‖ ≤ M)
    (hsymm : ∀ s x i j, d i j (s, x) = d j i (s, x))
    (helliptic : ∀ t ∈ Ioi a₀, ∀ x (z : Fin 3 → ℝ),
      ell * (∑ i, z i ^ 2) ≤ ∑ i, ∑ j, d i j (t, x) * (z i * z j))
    {Jβ Jg : ℕ → ℝ} (hJβ : ∀ n, 0 ≤ Jβ n) (hJg : ∀ n, 0 ≤ Jg n)
    (hβgrow : ∀ t ∈ Ioi a₀, ∀ i n x,
      ‖iteratedFDeriv ℝ n (fun y ↦ B (t, y) i - Bbase t i) x‖ ≤
        Jβ n * sourceScheduleScale h δ t ^ (-(n : ℝ) / 2))
    (hggrow : ∀ t ∈ Ioi a₀, ∀ i j n x,
      ‖iteratedFDeriv ℝ n (fun y ↦ d i j (t, y) - dbase i j t) x‖ ≤
        Jg n * sourceScheduleScale h δ t ^ (-(n : ℝ) / 2))
    (χ : 𝓢(Space, ℂ)) (plus : ST → ℝ)
    (Q : Lp[a] →L[ℝ] Lp[a]) (G : Lp[a] →L[ℝ] (Lp[a] × Lp[a]))
    (hgraph : closure (range (fun w : backwardWaveTestSpace ↦
      (backwardWaveEncodedRealLinear (γ := 100 * δ) b hB hd hh hδ ht hA ha w,
        (backwardWaveEncodedField (γ := 100 * δ) hh hδ ht hA ha w,
          backwardWaveEncodedTimeDerivative (γ := 100 * δ) hh hδ ht hA ha w)))) =
      (fun y ↦ G y).graph)
    (hQae : ∀ u : Lp[a], Q u =ᵐ[backwardSourceMeasure a]
      backwardEncode (backwardWaveWeight h δ (100 * δ) A t) 1
        (joinBackwardSource χ h δ (sourceDecode (sourceScheduleScale h δ)
          (smoothLevelLimit (100 * δ) (δ / 32) A t) plus u))) :
    ∀ (n : ℕ) (u : Lp[a]),
      let H := sourceScheduleScale h δ
      let W := backwardWaveWeight h δ (100 * δ) A t
      let src := joinBackwardSource χ h δ
        (sourceDecode H (smoothLevelLimit (100 * δ) (δ / 32) A t) plus u)
      scalarTailDecay H japaneseBracket n a volume src →
        scalarTailDecay H japaneseBracket (n + 1) a volume (backwardDecode W 0 (G (Q u)).1) ∧
        scalarTailDecay H japaneseBracket n a volume (backwardDecode W 1 (G (Q u)).2) := by
  have hsub : Ioi a ⊆ Ioi a₀ := Ioi_subset_Ioi ha₀
  have hgain := backwardWavePhysicalOutputs_all_order_gain_of_physical_jets
    (γ := 100 * δ) hB hd (fun i s ↦ Bbase s i) dbase
    (fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hBbase) hdbase
    hK (fun s x hx i ↦ congrArg (fun v : Space ↦ v i) (hB_out s x hx))
    (fun s x hx i j ↦ hd_out i j s x hx)
    hh hδ ht hA ha b hM hell
    (fun s hs ↦ hβc s (hsub hs)) (fun s hs ↦ hgc s (hsub hs))
    (fun s hs ↦ hβjet s (hsub hs)) (fun s hs ↦ hgjet s (hsub hs))
    (fun s hs ↦ hgdjet s (hsub hs)) (fun q ↦ hsymm q.1 q.2)
    (fun s hs ↦ helliptic s (hsub hs)) hJβ hJg
    (fun s hs ↦ hβgrow s (hsub hs)) (fun s hs ↦ hggrow s (hsub hs)) G hgraph
  intro n u
  dsimp only
  intro hsrc
  let W := backwardWaveWeight h δ (100 * δ) A t
  let H := sourceScheduleScale h δ
  let F := joinBackwardSource χ h δ
    (sourceDecode H (smoothLevelLimit (100 * δ) (δ / 32) A t) plus u)
  have hpos : ∀ᵐ q ∂backwardSourceMeasure a, ∀ p ∈ backwardWavePairs, 0 < W p.2 q.1 :=
    ae_backwardWaveWeight_pos_backwardSourceMeasure (γ := 100 * δ) hh hδ (t := t) (A := A) ha
  have hdecode : backwardDecode W 1 (Q u) =ᵐ[backwardSourceMeasure a] F := by
    filter_upwards [hQae u, backwardDecode_encode_ae hpos (loss := 1) (F := F)] with q h₁ h₂
    change (backwardTotalWeight W 1 q)⁻¹ • (Q u) q = F q
    rw [h₁]
    exact h₂
  have hout (m : ℝ) (hm : 0 < m) :
      MemLp (fun q ↦ backwardBracketWeight (fun s ↦ H s ^ (-m)) ((n : ℤ) + 1) q •
        backwardDecode W 0 (G (Q u)).1 q) 2 (backwardSourceMeasure a) ∧
      MemLp (fun q ↦ backwardBracketWeight (fun s ↦ H s ^ (-m)) (n : ℤ) q •
        backwardDecode W 1 (G (Q u)).2 q) 2 (backwardSourceMeasure a) := by
    obtain ⟨D, hD, C, hC, hest⟩ := hgain n m
    have hs := scalarTailDecay_iff_backwardBracket_memLp.mp hsrc D (hm.trans_le hD)
    have hmF : MemLp (fun q : ST ↦ backwardBracketWeight (fun s ↦ H s ^ (-D)) (n : ℤ) q •
        backwardDecode W 1 (Q u) q) 2 (backwardSourceMeasure a) :=
      hs.ae_eq (hdecode.mono fun q hq ↦
        congrArg (backwardBracketWeight (fun s ↦ H s ^ (-D)) (n : ℤ) q • ·) hq.symm)
    exact ⟨(hest (Q u) hmF).1.1, (hest (Q u) hmF).2.1⟩
  refine ⟨scalarTailDecay_iff_backwardBracket_memLp.mpr ?_,
    scalarTailDecay_iff_backwardBracket_memLp.mpr (fun m hm ↦ (hout m hm).2)⟩
  intro m hm
  simpa only [Nat.cast_succ] using (hout m hm).1

end NLW
