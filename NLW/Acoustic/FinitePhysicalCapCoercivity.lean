module

public import NLW.Acoustic.FinitePhysicalHorizon
public import NLW.Acoustic.FinitePhysicalWordEmbedding
public import NLW.Acoustic.FinitePhysicalUniformVelocity
public import NLW.Acoustic.FiniteNonlinearCompactness
import Mathlib.Analysis.Calculus.MeanValue

/-! # Coercivity and Sobolev step for the finite physical horizon

Appendix B.2, the energy in the proof of Lemma B.4: the summed top-order energy `∑_w ∫ (I u)ᵗ A⁰ (I
u)` is bounded below by a positive multiple of the squared word norm (only this coercive lower bound
is proved here, not a two-sided equivalence), and the word norm controls the values and first words
of the state by Sobolev embedding. We prove that a top-order energy bound, valid as long as the
state stays in the compact set and its low-order words stay below a threshold, yields the a priori
word bound and the compact range consumed by `exists_finiteAcousticNonlinearEvolution_of_apriori`.
The energy inequality itself is an explicit hypothesis.
-/

public section

namespace NLW

open Filter Set
open scoped BigOperators ContDiff InnerProductSpace Matrix NNReal Topology

local notation "X" => OuterTorus × UnitSphere
local notation "H" => L2Array (Fin 6) outerTransverseMeasure
local notation "Letter" => ShiftedAcousticTangentialLetter

/-- The top-order energy of word data `d` through order `m`, measured in the
actual mass matrix of the state `p`. -/
noncomputable def finiteAcousticTopEnergy (mode : FiniteGraphNormalization)
    {ε : ℝ} (hε : ε ≠ 0) (α ℓ δ γ : ℝ) (p : C(X, FiniteAcousticPoint)) (m : ℕ)
    (d : List Letter → H) : ℝ :=
  ∑ w ∈ graphWordsThrough Letter m,
    inner ℝ (d w) (continuousMatrixMultiplier (ν := outerTransverseMeasure)
      (finiteAcousticSectionCoefficientsOfPoint mode hε α ℓ δ γ p).1 (d w))

/-- Coercivity: the mass bound carried by a local evolution bounds the squared
word norm by the top-order energy at every time of the interval. -/
theorem FiniteAcousticLocalEvolution.mul_sum_sq_le_topEnergy
    {mode : FiniteGraphNormalization} {ε : ℝ} {hε : ε ≠ 0}
    {α ℓ δ γ J : ℝ} {Ω : ℝ × ℝ}
    {B : ℝ → C(X, FiniteAcousticBackground)} {a b c : ℝ} {k : ℕ}
    {g : C(X, Fin 6 → ℝ)} {G : List Letter → ℝ → C(X, Fin 6 → ℝ)}
    {V : ℝ → C(X, Fin 6 → ℝ)}
    (h : FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B a b c k g G V)
    {r : ℝ} (hr : r ∈ Icc a b) (m : ℕ) (d : List Letter → H) :
    c * ∑ w ∈ graphWordsThrough Letter m, ‖d w‖ ^ 2 ≤
      finiteAcousticTopEnergy mode hε α ℓ δ γ ((B r).prodMk (G [] r)) m d := by
  have ht := h.2.2.2.2 r hr
  let p : C(X, FiniteAcousticPoint) := (B r).prodMk (G [] r)
  have hp : ∀ x, p x ∈ finiteAcousticPointDomain mode ε α ℓ γ := fun x => (ht.2 x).1
  have hM : ∀ x (z : Fin 6 → ℝ), c * (∑ i, z i ^ 2) ≤
      dotProduct z ((Matrix.of (finiteAcousticPointCoefficients mode ε α ℓ δ γ (p x)).1).mulVec z) := by
    intro x z
    have he : (finiteAcousticSectionCoefficientsOfPoint mode hε α ℓ δ γ p).1 x =
        (finiteAcousticPointCoefficients mode ε α ℓ δ γ (p x)).1 :=
      congrArg Prod.fst (finiteAcousticSectionCoefficientsOfPoint_apply mode hε α ℓ δ γ p hp x)
    rw [← he]
    exact (ht.2 x).2.1 z
  unfold finiteAcousticTopEnergy
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun w _ =>
    finiteAcousticSectionCoefficientsOfPoint_coercive mode hε α ℓ δ γ p hp hM (d w)

/-- An energy bound gives the full word bound `√(E / c)` at that time. -/
theorem FiniteAcousticLocalEvolution.finiteAcousticWordBound_of_topEnergy_le
    {mode : FiniteGraphNormalization} {ε : ℝ} {hε : ε ≠ 0}
    {α ℓ δ γ J : ℝ} {Ω : ℝ × ℝ}
    {B : ℝ → C(X, FiniteAcousticBackground)} {a b c : ℝ} {k m : ℕ}
    {g : C(X, Fin 6 → ℝ)} {G : List Letter → ℝ → C(X, Fin 6 → ℝ)}
    {V : ℝ → C(X, Fin 6 → ℝ)}
    (h : FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B a b c k g G V)
    (hc : 0 < c) {r : ℝ} (hr : r ∈ Icc a b) {d : List Letter → H}
    (hd : ∀ w : List Letter, w.length ≤ m →
      HasShiftedAcousticTangentialWord J w (shiftedAcousticArrayToL2 (G [] r)) (d w))
    {E : ℝ} (hE : finiteAcousticTopEnergy mode hε α ℓ δ γ ((B r).prodMk (G [] r)) m d ≤ E) :
    FiniteAcousticWordBound J m (shiftedAcousticArrayToL2 (G [] r)) (√(E / c)) := by
  refine ⟨d, hd, Real.sqrt_le_sqrt ?_⟩
  rw [le_div_iff₀ hc, mul_comm]
  exact (h.mul_sum_sq_le_topEnergy hr m d).trans hE

private theorem exists_first_bad {a t : ℝ} {bad : Set ℝ} (hcl : IsClosed bad)
    (hsub : bad ⊆ Icc a t) (hne : bad.Nonempty) :
    ∃ s₀ ∈ bad, ∀ s ∈ Ico a s₀, s ∉ bad := by
  have hbdd : BddBelow bad := ⟨a, fun s hs => (hsub hs).1⟩
  refine ⟨sInf bad, hcl.csInf_mem hne hbdd, fun s hs hb => ?_⟩
  exact (not_le.mpr hs.2) (csInf_le hbdd hb)

private theorem norm_apply_sub_le (u g : C(X, Fin 6 → ℝ)) (x : X) :
    ‖u x - g x‖ ≤ ‖u - g‖ :=
  (u - g).norm_coe_le_norm x

/-- Weighted estimate, coercivity and Sobolev step (Lemma B.4). Assume the top-order energy
inequality: on every evolution from `g`, the energy at time `r` is at most `E` as long as on `[a,
r]` the state stays in `K` and the words through order `n` stay below `L`. If the initial range has
an `η`-tube in `K`, the initial and energy word bounds embed strictly below `L`, and `M * (D - a) <
η`, then every evolution on `[a, t] ⊆ [a, D]` has word bound `√(E / (c / 4))` and range in `K`. The
energy inequality is an explicit hypothesis, not proved here. The evolution must already have some
finite order-`m` word bound (the `∃ S` hypothesis); the theorem improves that bound to `√(E / (c /
4))` and range in `K`, and does not establish regularity. This is the a priori hypothesis of
`exists_finiteAcousticNonlinearEvolution_of_apriori`. -/
theorem exists_finiteAcousticApriori_of_topEnergy
    (m n : ℕ) (hn : 1 ≤ n) (hnm : n + 9 ≤ m) (mode : FiniteGraphNormalization)
    {ε : ℝ} (hε : ε ≠ 0) (α ℓ δ γ : ℝ) {J : ℝ} (Ω : ℝ × ℝ) (hJ : 4 ≤ J)
    {c : ℝ} (hc : 0 < c) {K : Set FiniteAcousticPoint} (hK : IsCompact K)
    (hKU : K ⊆ finiteAcousticPointDomain mode ε α ℓ γ)
    (hMass : ∀ p ∈ K, ∀ z : Fin 6 → ℝ, c * (∑ i, z i ^ 2) ≤
      z ⬝ᵥ (Matrix.of (finiteAcousticPointCoefficients mode ε α ℓ δ γ p).1 *ᵥ z))
    (L : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ (B : ℝ → C(X, FiniteAcousticBackground)) (a D η E Q : ℝ) (g : C(X, Fin 6 → ℝ)),
        M * (D - a) < η →
        FiniteAcousticWordBound J m (shiftedAcousticArrayToL2 g) Q →
        (536 * √(4 * Real.pi * J ^ 2)) * Q < L →
        (536 * √(4 * Real.pi * J ^ 2)) * √(E / (c / 4)) < L →
        (∀ r ∈ Icc a D, ∀ (x : X) (y : Fin 6 → ℝ), ‖y - g x‖ < η → (B r x, y) ∈ K) →
        (∀ t : ℝ, a < t → t ≤ D →
          ∀ (G : List Letter → ℝ → C(X, Fin 6 → ℝ)) (V : ℝ → C(X, Fin 6 → ℝ)),
            FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B a t (c / 4) (m - 5) g G V →
            ∀ r ∈ Icc a t,
              (∀ s ∈ Icc a r, ∀ x : X, (B s x, G [] s x) ∈ K) →
              (∀ s ∈ Icc a r, ∀ w : List Letter, w.length ≤ n → ‖G w s‖ ≤ L) →
              ∀ d : List Letter → H, (∀ w : List Letter, w.length ≤ m →
                HasShiftedAcousticTangentialWord J w (shiftedAcousticArrayToL2 (G [] r)) (d w)) →
              finiteAcousticTopEnergy mode hε α ℓ δ γ ((B r).prodMk (G [] r)) m d ≤ E) →
        ∀ t : ℝ, a < t → t ≤ D →
          ∀ (G : List Letter → ℝ → C(X, Fin 6 → ℝ)) (V : ℝ → C(X, Fin 6 → ℝ)),
            FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B a t (c / 4) (m - 5) g G V →
            (∃ S : ℝ, ∀ r ∈ Icc a t,
              FiniteAcousticWordBound J m (shiftedAcousticArrayToL2 (G [] r)) S) →
            ∀ r ∈ Icc a t,
              FiniteAcousticWordBound J m (shiftedAcousticArrayToL2 (G [] r)) (√(E / (c / 4))) ∧
              ∀ x : X, (B r x, G [] r x) ∈ K := by
  have hc4 : 0 < c / 4 := by positivity
  have hMass4 : ∀ p ∈ K, ∀ z : Fin 6 → ℝ, c / 4 * (∑ i, z i ^ 2) ≤
      z ⬝ᵥ (Matrix.of (finiteAcousticPointCoefficients mode ε α ℓ δ γ p).1 *ᵥ z) :=
    fun p hp z => (mul_le_mul_of_nonneg_right (by linarith : c / 4 ≤ c)
      (Finset.sum_nonneg fun i _ => sq_nonneg (z i))).trans (hMass p hp z)
  obtain ⟨M, hM, hVel⟩ :=
    exists_finiteAcousticLocalEvolution_velocity_uniformBound mode hε α ℓ δ γ J Ω hc4 hK hKU
      hMass4 L
  refine ⟨M, hM, ?_⟩
  intro B a D η E Q g hMD hg hQL hEL hTube hEnergy t hat htD G V h hS
  have hk : n + 4 ≤ m - 5 := by omega
  -- good times give the word bound through the energy
  have hword : ∀ r ∈ Icc a t, (∀ s ∈ Icc a r, ∀ x : X, (B s x, G [] s x) ∈ K) →
      (∀ s ∈ Icc a r, ∀ w : List Letter, w.length ≤ n → ‖G w s‖ ≤ L) →
      FiniteAcousticWordBound J m (shiftedAcousticArrayToL2 (G [] r)) (√(E / (c / 4))) := by
    intro r hr hK' hL'
    obtain ⟨S, hS'⟩ := hS
    obtain ⟨d, hd, -⟩ := hS' r hr
    exact h.finiteAcousticWordBound_of_topEnergy_le hc4 hr hd
      (hEnergy t hat htD G V h r hr hK' hL' d hd)
  -- the bad set of the continuity argument
  let bad : Set ℝ := (Icc a t ∩ (fun s => ‖G [] s - g‖) ⁻¹' Ici η) ∪
    ⋃ w ∈ graphWordsThrough Letter n, (Icc a t ∩ (fun s => ‖G w s‖) ⁻¹' Ici L)
  have hcl : IsClosed bad := by
    refine IsClosed.union ?_ (isClosed_biUnion_finset fun w hw => ?_)
    · exact (((h.2.2.1 [] (Nat.zero_le _)).sub continuousOn_const).norm).preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_Ici
    · have hw' : w.length ≤ m - 5 := (mem_graphWordsThrough.mp hw).trans (by omega)
      exact ((h.2.2.1 w hw').norm).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hsub : bad ⊆ Icc a t := by
    intro s hs
    rcases hs with hs | hs
    · exact hs.1
    · obtain ⟨w, -, hs⟩ := mem_iUnion₂.mp hs
      exact hs.1
  have hgood : ∀ s ∈ Icc a t, s ∉ bad →
      ‖G [] s - g‖ < η ∧ ∀ w : List Letter, w.length ≤ n → ‖G w s‖ < L := by
    intro s hs hb
    refine ⟨not_le.mp fun hle => hb (Or.inl ⟨hs, hle⟩), fun w hw => not_le.mp fun hle => ?_⟩
    exact hb (Or.inr (mem_iUnion₂.mpr ⟨w, mem_graphWordsThrough.mpr hw, hs, hle⟩))
  have hInK : ∀ s ∈ Icc a t, ‖G [] s - g‖ < η → ∀ x : X, (B s x, G [] s x) ∈ K :=
    fun s hs hη x => hTube s ⟨hs.1, hs.2.trans htD⟩ x (G [] s x)
      ((norm_apply_sub_le _ _ x).trans_lt hη)
  have hnone : ∀ s ∈ Icc a t, s ∉ bad := by
    by_contra hcon
    push Not at hcon
    obtain ⟨s₁, -, hs₁⟩ := hcon
    obtain ⟨s₀, hs₀, hbefore⟩ := exists_first_bad hcl hsub ⟨s₁, hs₁⟩
    have hs₀I := hsub hs₀
    have hIco : ∀ s ∈ Ico a s₀, s ∈ Icc a t := fun s hs => ⟨hs.1, hs.2.le.trans hs₀I.2⟩
    have hgood₀ : ∀ s ∈ Ico a s₀,
        ‖G [] s - g‖ < η ∧ ∀ w : List Letter, w.length ≤ n → ‖G w s‖ < L :=
      fun s hs => hgood s (hIco s hs) (hbefore s hs)
    -- velocity bound before the first bad time
    have hVs : ∀ s ∈ Ico a s₀, ‖V s‖ ≤ M := by
      intro s hs
      refine (ContinuousMap.norm_le _ hM).2 fun x => ?_
      refine hVel B a t (m - 5) g G V h s (hIco s hs) x
        (hInK s (hIco s hs) (hgood₀ s hs).1 x) fun j => ?_
      exact ((G [j] s).norm_coe_le_norm x).trans
        ((hgood₀ s hs).2 [j] (by simpa using hn)).le
    have hmv := norm_image_sub_le_of_norm_deriv_right_le_segment (f := G []) (a := a) (b := s₀)
      ((h.2.2.1 [] (Nat.zero_le _)).mono (Icc_subset_Icc_right hs₀I.2))
      (fun s hs => ((h.2.2.2.2 s (hIco s hs)).1).mono_of_mem_nhdsWithin
        (mem_of_superset (Icc_mem_nhdsGE (hs.2.trans_le hs₀I.2))
          (Icc_subset_Icc_left hs.1)))
      hVs s₀ ⟨hs₀I.1, le_rfl⟩
    rw [h.1] at hmv
    have hf₀ : ‖G [] s₀ - g‖ < η :=
      hmv.trans_lt ((mul_le_mul_of_nonneg_left (by linarith [hs₀I.2]) hM).trans_lt hMD)
    -- low-order words at the first bad time
    have hlow₀ : ∀ w : List Letter, w.length ≤ n → ‖G w s₀‖ < L := by
      intro w hw
      have hwk : w.length + 4 ≤ m - 5 := by omega
      have hwm : w.length + 4 ≤ m := by omega
      rcases eq_or_lt_of_le hs₀I.1 with ha | ha
      · subst ha
        have hR : FiniteAcousticWordBound J m (shiftedAcousticArrayToL2 (G [] a)) Q := by
          rw [h.1]; exact hg
        exact (h.norm_word_le_of_finiteAcousticWordBound hs₀I w hwk hwm hR hJ).trans_lt hQL
      · refine lt_of_le_of_lt ?_ hEL
        have hcont : ContinuousOn (fun s => ‖G w s‖) (Icc a t) :=
          (h.2.2.1 w (by omega)).norm
        have hcw : ContinuousWithinAt (fun s => ‖G w s‖) (Ico a s₀) s₀ :=
          (hcont s₀ hs₀I).mono fun s hs => hIco s hs
        refine hcw.closure_le (by rw [closure_Ico ha.ne]; exact ⟨ha.le, le_rfl⟩)
          continuousWithinAt_const fun s hs => ?_
        have hR := hword s (hIco s hs)
          (fun s' hs' => hInK s' (hIco s' ⟨hs'.1, hs'.2.trans_lt hs.2⟩)
            (hgood₀ s' ⟨hs'.1, hs'.2.trans_lt hs.2⟩).1)
          (fun s' hs' w' hw' => ((hgood₀ s' ⟨hs'.1, hs'.2.trans_lt hs.2⟩).2 w' hw').le)
        exact h.norm_word_le_of_finiteAcousticWordBound (hIco s hs) w hwk hwm hR hJ
    rcases hs₀ with hb | hb
    · exact (not_le.mpr hf₀) hb.2
    · obtain ⟨w, hw, hb⟩ := mem_iUnion₂.mp hb
      exact (not_le.mpr (hlow₀ w (mem_graphWordsThrough.mp hw))) hb.2
  intro r hr
  have hall : ∀ s ∈ Icc a r,
      ‖G [] s - g‖ < η ∧ ∀ w : List Letter, w.length ≤ n → ‖G w s‖ < L :=
    fun s hs => hgood s ⟨hs.1, hs.2.trans hr.2⟩ (hnone s ⟨hs.1, hs.2.trans hr.2⟩)
  have hrange : ∀ s ∈ Icc a r, ∀ x : X, (B s x, G [] s x) ∈ K :=
    fun s hs => hInK s ⟨hs.1, hs.2.trans hr.2⟩ (hall s hs).1
  exact ⟨hword r hr hrange (fun s hs w hw => ((hall s hs).2 w hw).le),
    hrange r ⟨hr.1, le_rfl⟩⟩

/-- Continuation to the horizon (Lemma B.4(ii)) from the top-order energy inequality: the coercivity
and Sobolev step supplies the a priori hypothesis of
`exists_finiteAcousticNonlinearEvolution_of_apriori`. The time restriction is `M * (D - a) < η` with
`M` depending only on `K`, `c`, `L` and the parameters. -/
theorem exists_finiteAcousticNonlinearEvolution_of_topEnergy
    (m n : ℕ) (hn : 1 ≤ n) (hnm : n + 9 ≤ m)
    (mode : FiniteGraphNormalization) {ε : ℝ} (hε : ε ≠ 0)
    (α ℓ δ γ : ℝ) {J : ℝ} (Ω : ℝ × ℝ) (hJ : 4 ≤ J)
    {c : ℝ} (hc : 0 < c) {K : Set FiniteAcousticPoint} (hK : IsCompact K)
    (hKU : K ⊆ finiteAcousticPointDomain mode ε α ℓ γ)
    (hMass : ∀ p ∈ K, ∀ z : Fin 6 → ℝ, c * (∑ i, z i ^ 2) ≤
      z ⬝ᵥ (Matrix.of (finiteAcousticPointCoefficients mode ε α ℓ δ γ p).1 *ᵥ z))
    (L : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ (B : ℝ → C(X, FiniteAcousticBackground))
        (F : ℝ × ((ℝ × ℝ) × Space) → FiniteAcousticBackground), ContDiff ℝ ∞ F →
        (∀ (t : ℝ) (θ : ℝ × ℝ) (y : UnitSphere),
          B t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) = F (t, (θ, y))) →
        ∀ (a D η E Q : ℝ) (g : C(X, Fin 6 → ℝ)), a < D →
        M * (D - a) < η →
        FiniteAcousticWordBound J m (shiftedAcousticArrayToL2 g) Q →
        (536 * √(4 * Real.pi * J ^ 2)) * Q < L →
        (536 * √(4 * Real.pi * J ^ 2)) * √(E / (c / 4)) < L →
        (∀ r ∈ Icc a D, ∀ (x : X) (y : Fin 6 → ℝ), ‖y - g x‖ < η → (B r x, y) ∈ K) →
        (∀ t : ℝ, a < t → t ≤ D →
          ∀ (G : List Letter → ℝ → C(X, Fin 6 → ℝ)) (V : ℝ → C(X, Fin 6 → ℝ)),
            FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B a t (c / 4) (m - 5) g G V →
            ∀ r ∈ Icc a t,
              (∀ s ∈ Icc a r, ∀ x : X, (B s x, G [] s x) ∈ K) →
              (∀ s ∈ Icc a r, ∀ w : List Letter, w.length ≤ n → ‖G w s‖ ≤ L) →
              ∀ d : List Letter → H, (∀ w : List Letter, w.length ≤ m →
                HasShiftedAcousticTangentialWord J w (shiftedAcousticArrayToL2 (G [] r)) (d w)) →
              finiteAcousticTopEnergy mode hε α ℓ δ γ ((B r).prodMk (G [] r)) m d ≤ E) →
        ∃ (G : List Letter → ℝ → C(X, Fin 6 → ℝ)) (V : ℝ → C(X, Fin 6 → ℝ)),
          FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B a D c (m - 5) g G V ∧
          ∀ r ∈ Icc a D,
            FiniteAcousticWordBound J m (shiftedAcousticArrayToL2 (G [] r)) (√(E / (c / 4))) ∧
            ∀ x : X, (B r x, G [] r x) ∈ K := by
  obtain ⟨M, hM, hA⟩ := exists_finiteAcousticApriori_of_topEnergy m n hn hnm mode hε α ℓ δ γ Ω
    hJ hc hK hKU hMass L
  refine ⟨M, hM, ?_⟩
  intro B F hF hB a D η E Q g haD hMD hg hQL hEL hTube hEnergy
  have hη : 0 < η := lt_of_le_of_lt (mul_nonneg hM (by linarith)) hMD
  exact exists_finiteAcousticNonlinearEvolution_of_apriori m (by omega) mode hε α ℓ δ γ Ω hJ B F hF hB
    a g hg hc haD (√(E / (c / 4))) hK hKU
    (fun x => hTube a ⟨le_rfl, haD.le⟩ x (g x) (by simpa using hη)) hMass
    (hA B a D η E Q g hMD hg hQL hEL hTube hEnergy)

end NLW
