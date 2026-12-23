module

public import NLW.Acoustic.FinitePhysicalEnergyGronwall
import all NLW.Acoustic.FinitePhysicalCapCoercivity
import NLW.Acoustic.FiniteNonlinearLifespan
import NLW.Acoustic.FiniteNonlinearTrace
import NLW.Acoustic.FiniteTrialEmbedding

/-! # A fixed-parameter outward bootstrap for the finite physical evolution

Use a first crossing of the squared order-`m - 1` word norm. Only the empty
word is embedded to control the point range. The tame comparison includes an
additive energy allowance, so its scalar budget limits the horizon even for
zero initial energy. This does not give the parameter-uniform weighted
estimate on the outgoing slab.
-/

public section

namespace NLW

open Filter Set
open scoped ContDiff Matrix Topology

local notation "X" => OuterTorus × UnitSphere
local notation "Vec" => Fin 6 → ℝ
local notation "H" => L2Array (Fin 6) outerTransverseMeasure
local notation "Letter" => ShiftedAcousticTangentialLetter
local notation "sob(" J ")" => (536 * √(4 * Real.pi * J ^ 2))

private theorem norm_trace_le_of_finiteAcousticWordBound {J R : ℝ} {m : ℕ}
    (hJ : 4 ≤ J) (hm : 4 ≤ m) {g : C(X, Vec)}
    (hg : FiniteAcousticWordBound J m (shiftedAcousticArrayToL2 g) R) :
    ‖g‖ ≤ sob(J) * R := by
  have hproj := (finiteAcousticWordBound_iff_projected J m (shiftedAcousticArrayToL2 g) R).mp hg
  obtain ⟨d, hd, _⟩ := hg
  have ht := tendsto_shiftedAcousticArrayLift_trace
    (fun _ z => norm_shiftedAcousticTrialArrayLift_le hJ z) g d
    (fun w hw => hd w (hw.trans hm))
  apply le_of_tendsto ht.norm
  exact Eventually.of_forall fun N => (norm_shiftedAcousticTrialArrayLift_le hJ _).trans
    (mul_le_mul_of_nonneg_left ((shifted_projected_word_norm_mono J hm _).trans (hproj N))
      (by positivity))

private theorem lt_cap_of_prefix {f : ℝ → ℝ} {a b A : ℝ}
    (hf : ContinuousOn f (Icc a b)) (ha : f a < A)
    (hstep : ∀ t ∈ Ioc a b, (∀ s ∈ Icc a t, f s ≤ A) → f t < A) :
    ∀ t ∈ Icc a b, f t < A := by
  intro t ht
  by_contra! hbad
  let bad := Icc a b ∩ f ⁻¹' Ici A
  have hcl : IsClosed bad := hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hne : bad.Nonempty := ⟨t, ht, hbad⟩
  have hbdd : BddBelow bad := ⟨a, fun _ hs => hs.1.1⟩
  let r := sInf bad
  have hr : r ∈ bad := hcl.csInf_mem hne hbdd
  have har : a < r := hr.1.1.lt_of_ne (fun he => ha.not_ge (he ▸ hr.2))
  have hbefore : ∀ s ∈ Ico a r, f s < A := by
    intro s hs
    by_contra! hge
    exact hs.2.not_ge (csInf_le hbdd (show s ∈ bad from ⟨⟨hs.1, hs.2.le.trans hr.1.2⟩, hge⟩))
  have hcr := (hf r hr.1).mono (show Ico a r ⊆ Icc a b from
    fun s hs => ⟨hs.1, hs.2.le.trans hr.1.2⟩)
  have hre : f r ≤ A := hcr.closure_le (by rw [closure_Ico har.ne]; exact ⟨har.le, le_rfl⟩)
    continuousWithinAt_const (fun s hs => (hbefore s hs).le)
  exact hr.2.not_gt (hstep r ⟨har, hr.1.2⟩ fun s hs =>
    hs.2.eq_or_lt.elim (fun h => h ▸ hre) (fun h => (hbefore s ⟨hs.1, h⟩).le))

private theorem finiteAcoustic_sum_sq_words_mono {k m : ℕ} (hkm : k ≤ m) (d : List Letter → H) :
    ∑ w ∈ graphWordsThrough Letter k, ‖d w‖ ^ 2 ≤ ∑ w ∈ graphWordsThrough Letter m, ‖d w‖ ^ 2 :=
  Finset.sum_le_sum_of_subset_of_nonneg
    (fun _ hw => mem_graphWordsThrough.mpr ((mem_graphWordsThrough.mp hw).trans hkm))
    (fun _ _ _ => sq_nonneg _)

/-- Section 4.4 (outgoing waves): fixed-parameter continuation under a scalar energy budget. The
tame rate is chosen on the background slab before the initial data and the horizon are given. The
zero-state tube is a condition on the background alone. The comparison closes on the `L²` word norm
through `m - 1`, without embedding words of that order. -/
theorem exists_finiteAcousticNonlinearEvolution_of_outward_energy_budget
    (m : ℕ) (hm : 12 ≤ m) (mode : FiniteGraphNormalization) {ε : ℝ} (hε : ε ≠ 0)
    (α ℓ δ γ : ℝ) {J : ℝ} (Ω : ℝ × ℝ) (hJ : 4 ≤ J)
    (B : ℝ → C(X, FiniteAcousticBackground))
    (F : ℝ × ((ℝ × ℝ) × Space) → FiniteAcousticBackground) (hF : ContDiff ℝ ∞ F)
    (hB : ∀ (t : ℝ) (θ : ℝ × ℝ) (z : UnitSphere),
      B t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), z) = F (t, (θ, z)))
    (a D₀ : ℝ) {c L : ℝ} (hc : 0 < c) (hL : 0 < L)
    {K : Set FiniteAcousticPoint} (hK : IsCompact K)
    (hKU : K ⊆ finiteAcousticPointDomain mode ε α ℓ γ)
    (hMass : ∀ p ∈ K, ∀ z : Vec, c * (∑ i, z i ^ 2) ≤
      z ⬝ᵥ (Matrix.of (finiteAcousticPointCoefficients mode ε α ℓ δ γ p).1 *ᵥ z))
    (hTube : ∀ t ∈ Icc a D₀, ∀ (x : X) (u : Vec), ‖u‖ ≤ sob(J) * L → (B t x, u) ∈ K) :
    ∃ C ≥ (0 : ℝ), ∀ {D : ℝ}, a < D → D ≤ D₀ →
      ∀ (g : C(X, Vec)) (d₀ : List Letter → H),
        (∀ w, w.length ≤ m → HasShiftedAcousticTangentialWord J w (shiftedAcousticArrayToL2 g) (d₀ w)) →
        (∑ w ∈ graphWordsThrough Letter (m - 1), ‖d₀ w‖ ^ 2) < L ^ 2 →
        (1 + finiteAcousticTopEnergy mode hε α ℓ δ γ ((B a).prodMk g) m d₀) *
          Real.exp (C * (D - a)) < 1 + (c / 4) * L ^ 2 →
        ∃ R : ℝ, ∃ (G : List Letter → ℝ → C(X, Vec)) (V : ℝ → C(X, Vec)),
          FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B a D c (m - 5) g G V ∧
          ∀ t ∈ Icc a D, FiniteAcousticWordBound J m (shiftedAcousticArrayToL2 (G [] t)) R ∧
            FiniteAcousticWordBound J (m - 1) (shiftedAcousticArrayToL2 (G [] t)) L ∧
            ∀ x, (B t x, G [] t x) ∈ K := by
  classical
  obtain ⟨C, hC, hrate⟩ := exists_finiteAcousticTopEnergy_tame_growth m hm mode hε α ℓ δ γ Ω
    hJ B F hF hB a D₀ hc hL.le hK hKU hMass
  refine ⟨C, hC, ?_⟩
  intro D haD hDD₀ g d₀ hd₀ hlow₀ hbudget
  have hc4 : 0 < c / 4 := by positivity
  have hg : FiniteAcousticWordBound J m (shiftedAcousticArrayToL2 g)
      (√(∑ w ∈ graphWordsThrough Letter m, ‖d₀ w‖ ^ 2)) := ⟨d₀, hd₀, le_rfl⟩
  have hglo : FiniteAcousticWordBound J (m - 1) (shiftedAcousticArrayToL2 g) L :=
    ⟨d₀, fun w hw => hd₀ w (by omega), Real.sqrt_le_iff.mpr ⟨hL.le, hlow₀.le⟩⟩
  have hgn := norm_trace_le_of_finiteAcousticWordBound hJ (by omega) hglo
  have hinit x := hTube a ⟨le_rfl, haD.le.trans hDD₀⟩ x (g x) ((g.norm_coe_le_norm x).trans hgn)
  suffices hControls : ∀ b : ℝ, a < b → b ≤ D →
      ∀ (G : List Letter → ℝ → C(X, Vec)) (V : ℝ → C(X, Vec)),
        FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B a b (c / 4) (m - 5) g G V →
        (∃ R : ℝ, ∀ t ∈ Icc a b, FiniteAcousticWordBound J m (shiftedAcousticArrayToL2 (G [] t)) R) →
        ∀ t ∈ Icc a b, (∀ x, (B t x, G [] t x) ∈ K) ∧
          FiniteAcousticWordBound J (m - 1) (shiftedAcousticArrayToL2 (G [] t)) L by
    obtain ⟨R, G, V, he, hR⟩ := exists_finiteAcousticNonlinearEvolution_of_lowerWordBound m hm mode hε
      α ℓ δ γ Ω hJ B F hF hB haD g hg hc hL.le hK hKU hinit hMass hControls
    have he' := he.mass_of_compact_range (fun t ht => (hR t ht).2) (c' := c / 4)
      (fun p hp z => (mul_le_mul_of_nonneg_right (by linarith only [hc])
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans (hMass p hp z))
    have hlo := hControls D haD le_rfl G V he' ⟨R, fun t ht => (hR t ht).1⟩
    exact ⟨R, G, V, he, fun t ht => ⟨(hR t ht).1, (hlo t ht).2, (hR t ht).2⟩⟩
  intro b hab hbD G V he hwords
  obtain ⟨R, hR⟩ := hwords
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  let y (t : ℝ) : List Letter → H := if ht : t ∈ Icc a b then (hR t ht).choose else 0
  have hy (t : ℝ) (ht : t ∈ Icc a b) (w : List Letter) (hw : w.length ≤ m) :
      HasShiftedAcousticTangentialWord J w (shiftedAcousticArrayToL2 (G [] t)) (y t w) := by
    rw [show y t = (hR t ht).choose from dite_eq_left ht]
    exact (hR t ht).choose_spec.1 w hw
  have hya w (hw : w.length ≤ m) : y a w = d₀ w := by
    have h := hy a ha w hw
    rw [he.1] at h
    exact h.unique (hd₀ w hw)
  let f (t : ℝ) := ∑ w ∈ graphWordsThrough Letter (m - 1), ‖y t w‖ ^ 2
  have hf : ContinuousOn f (Icc a b) := by
    apply continuousOn_finsetSum
    intro w hw
    have hw' : w.length ≤ m := (mem_graphWordsThrough.mp hw).trans (Nat.sub_le _ _)
    apply ContinuousOn.pow (ContinuousOn.norm ?_)
    intro s hs
    rcases eq_or_lt_of_le hs.1 with rfl | has
    · exact he.continuousWithinAt_right_words hJ F hF hB (by omega) hc4 ⟨le_rfl, hab⟩ (hR _ hs) hy w hw'
    rcases eq_or_lt_of_le hs.2 with rfl | hsb
    · exact he.continuousWithinAt_left_words hJ F hF hB (by omega) hc4 ⟨hab, le_rfl⟩ (hR _ hs) hy w hw'
    exact (he.continuousAt_words hJ F hF hB (by omega) hc4 ⟨has, hsb⟩ (hR _ hs) hy w hw').continuousWithinAt
  have hf₀ : f a < L ^ 2 := by
    unfold f
    rwa [Finset.sum_congr rfl (fun w hw => congrArg (fun z : H => ‖z‖ ^ 2)
      (hya w ((mem_graphWordsThrough.mp hw).trans (Nat.sub_le _ _))))]
  have hE₀ : finiteAcousticTopEnergy mode hε α ℓ δ γ ((B a).prodMk g) m (y a) =
      finiteAcousticTopEnergy mode hε α ℓ δ γ ((B a).prodMk g) m d₀ := by
    unfold finiteAcousticTopEnergy
    exact Finset.sum_congr rfl fun w hw => by rw [hya w (mem_graphWordsThrough.mp hw)]
  have hdata (t : ℝ) (ht : t ∈ Icc a b) (hft : f t ≤ L ^ 2) :
      (∀ x, (B t x, G [] t x) ∈ K) ∧
        FiniteAcousticWordBound J (m - 1) (shiftedAcousticArrayToL2 (G [] t)) L := by
    have hlo : FiniteAcousticWordBound J (m - 1) (shiftedAcousticArrayToL2 (G [] t)) L :=
      ⟨y t, fun w hw => hy t ht w (by omega), Real.sqrt_le_iff.mpr ⟨hL.le, hft⟩⟩
    have hnorm := he.norm_word_le_of_finiteAcousticWordBound ht []
      (by simp; omega) (by simp; omega) hlo hJ
    exact ⟨fun x => hTube t ⟨ht.1, ht.2.trans (hbD.trans hDD₀)⟩ x (G [] t x)
      (((G [] t).norm_coe_le_norm x).trans hnorm), hlo⟩
  have hlt : ∀ t ∈ Icc a b, f t < L ^ 2 := by
    apply lt_cap_of_prefix hf hf₀
    intro t ht hbefore
    have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
    have htt : t ∈ Icc a t := ⟨ht.1.le, le_rfl⟩
    have hctl s (hs : s ∈ Icc a t) := hdata s (hsub hs) (hbefore s hs)
    have hgrowth := hrate ht.1 (ht.2.trans (hbD.trans hDD₀)) (he.shorten ht.2)
      (fun s hs => (hctl s hs).1) (fun s hs => (hctl s hs).2) y (fun s hs => hy s (hsub hs)) t htt
    rw [hE₀] at hgrowth
    have hEpos : 0 ≤ finiteAcousticTopEnergy mode hε α ℓ δ γ ((B a).prodMk g) m d₀ := by
      have hh := he.mul_sum_sq_le_topEnergy ha m (y a)
      rw [he.1, hE₀] at hh
      exact (mul_nonneg hc4.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans hh
    have hexp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (sub_le_sub_right (ht.2.trans hbD) a) hC)
    have hE := (hgrowth.trans (mul_le_mul_of_nonneg_left hexp (by positivity))).trans_lt hbudget
    have hco := (mul_le_mul_of_nonneg_left (finiteAcoustic_sum_sq_words_mono (Nat.sub_le m 1) (y t))
      hc4.le).trans (he.mul_sum_sq_le_topEnergy (hsub htt) m (y t))
    exact (mul_lt_mul_iff_right₀ hc4).mp (hco.trans_lt (lt_of_add_lt_add_left hE))
  exact fun t ht => hdata t ht (hlt t ht).le

/-- Section 4.4 (outgoing waves): the compact tube in the fixed-parameter bootstrap can be chosen
using only the margins at the zero perturbation. The perturbation budget and the tame rate are
independent of the data. -/
theorem exists_finiteAcousticNonlinearEvolution_of_zero_state_budget
    (m : ℕ) (hm : 12 ≤ m) (mode : FiniteGraphNormalization) {ε : ℝ} (hε : ε ≠ 0)
    (α ℓ δ γ : ℝ) {J : ℝ} (Ω : ℝ × ℝ) (hJ : 4 ≤ J)
    (B : ℝ → C(X, FiniteAcousticBackground))
    (F : ℝ × ((ℝ × ℝ) × Space) → FiniteAcousticBackground) (hF : ContDiff ℝ ∞ F)
    (hB : ∀ (t : ℝ) (θ : ℝ × ℝ) (z : UnitSphere),
      B t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), z) = F (t, (θ, z)))
    (a D₀ : ℝ) {c : ℝ} (hc : 0 < c)
    (hDomain : ∀ t ∈ Icc a D₀, ∀ x : X, (B t x, (0 : Vec)) ∈ finiteAcousticPointDomain mode ε α ℓ γ)
    (hMass : ∀ t ∈ Icc a D₀, ∀ (x : X) (z : Vec), c * (∑ i, z i ^ 2) ≤
      z ⬝ᵥ (Matrix.of (finiteAcousticPointCoefficients mode ε α ℓ δ γ (B t x, 0)).1 *ᵥ z)) :
    ∃ L > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∃ K : Set FiniteAcousticPoint, IsCompact K ∧
      K ⊆ finiteAcousticPointDomain mode ε α ℓ γ ∧
      ∀ {D : ℝ}, a < D → D ≤ D₀ → ∀ (g : C(X, Vec)) (d₀ : List Letter → H),
        (∀ w, w.length ≤ m → HasShiftedAcousticTangentialWord J w (shiftedAcousticArrayToL2 g) (d₀ w)) →
        (∑ w ∈ graphWordsThrough Letter (m - 1), ‖d₀ w‖ ^ 2) < L ^ 2 →
        (1 + finiteAcousticTopEnergy mode hε α ℓ δ γ ((B a).prodMk g) m d₀) *
          Real.exp (C * (D - a)) < 1 + (c / 2 / 4) * L ^ 2 →
        ∃ R : ℝ, ∃ (G : List Letter → ℝ → C(X, Vec)) (V : ℝ → C(X, Vec)),
          FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B a D (c / 2) (m - 5) g G V ∧
          ∀ t ∈ Icc a D, FiniteAcousticWordBound J m (shiftedAcousticArrayToL2 (G [] t)) R ∧
            FiniteAcousticWordBound J (m - 1) (shiftedAcousticArrayToL2 (G [] t)) L ∧
            ∀ x, (B t x, G [] t x) ∈ K := by
  have hBc := (finiteAcousticBackground_regular_of_ambient J B F hF hB).1.continuous
  let p (q : ℝ × X) : FiniteAcousticPoint := (B q.1 q.2, 0)
  let K₀ := p '' (Icc a D₀ ×ˢ (univ : Set X))
  have hp : Continuous p := (continuous_eval.comp
    ((hBc.comp continuous_fst).prodMk continuous_snd)).prodMk continuous_const
  have hK₀ : IsCompact K₀ := (isCompact_Icc.prod isCompact_univ).image hp
  have hU₀ : K₀ ⊆ finiteAcousticPointDomain mode ε α ℓ γ := by
    rintro _ ⟨q, hq, rfl⟩
    exact hDomain q.1 hq.1 q.2
  have hM₀ : ∀ p ∈ K₀, ∀ z : Vec, c * (∑ i, z i ^ 2) ≤
      z ⬝ᵥ (Matrix.of (finiteAcousticPointCoefficients mode ε α ℓ δ γ p).1 *ᵥ z) := by
    rintro _ ⟨q, hq, rfl⟩ z
    exact hMass q.1 hq.1 q.2 z
  obtain ⟨r, hr, hK, hU, hM⟩ := exists_finiteAcousticPointMass_margin mode hε α ℓ δ γ hK₀ hU₀ hc hM₀
  have hs : 0 < sob(J) := by positivity
  let L := r / sob(J)
  have hL : 0 < L := div_pos hr hs
  have hTube (t : ℝ) (ht : t ∈ Icc a D₀) (x : X) (u : Vec) (hu : ‖u‖ ≤ sob(J) * L) :
      (B t x, u) ∈ Metric.cthickening r K₀ := by
    apply Metric.mem_cthickening_of_dist_le _ (B t x, (0 : Vec)) _ _
      (mem_image_of_mem p (show (t, x) ∈ Icc a D₀ ×ˢ univ from ⟨ht, mem_univ _⟩))
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_zero_right]
    exact hu.trans (by rw [mul_comm]; exact (div_mul_cancel₀ r hs.ne').le)
  obtain ⟨C, hC, hsolve⟩ := exists_finiteAcousticNonlinearEvolution_of_outward_energy_budget m hm mode hε
    α ℓ δ γ Ω hJ B F hF hB a D₀ (half_pos hc) hL hK hU hM hTube
  exact ⟨L, hL, C, hC, _, hK, hU, hsolve⟩

end NLW
