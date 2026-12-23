module

public import NLW.Acoustic.FinitePhysicalMixedTame
import all NLW.Acoustic.FinitePhysicalMixedTame
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Words of coefficients near a compact set of jets

Corollary 6.4, the limit `δ → 0`, at fixed parameters. The mixed words of a smooth function of a
field are values of a continuous function of finitely many words of the field. Near a compact set of
jets they are bounded, and they are small if they vanish on that set and the coefficients depend
affinely on a small damping. These statements replace explicit constants when all parameters are
fixed.
-/

public section

noncomputable section

open Filter Metric Set
open scoped ContDiff Topology

namespace NLW

local notation "X" => OuterTorus × UnitSphere
local notation "MixedLetter" => AcousticMixedLetter
local notation "Jet" => AcousticJet

local instance instCompactSpaceUnitSphereOuterDampingComposition : CompactSpace UnitSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)

/-- A property which holds near every point of a compact set holds in a
uniform neighborhood of the set. -/
theorem exists_dist_le_of_eventually_nhds {Y : Type*} [PseudoMetricSpace Y] {K : Set Y}
    (hK : IsCompact K) {P : Y → Prop} (h : ∀ y ∈ K, ∀ᶠ z in 𝓝 y, P z) :
    ∃ η > (0 : ℝ), ∀ y ∈ K, ∀ z, dist z y ≤ η → P z := by
  obtain ⟨η, hη, hsub⟩ := hK.exists_cthickening_subset_open isOpen_interior
    (fun y hy ↦ mem_interior_iff_mem_nhds.mpr (h y hy) : K ⊆ interior {z | P z})
  exact ⟨η, hη, fun y hy z hz ↦ interior_subset (hsub (mem_cthickening_of_dist_le z y η K hy hz))⟩

/-- The words of length at most `M` in the time and the tangential letters. -/
abbrev DampingWord (M : ℕ) := ↥(graphWordsThrough MixedLetter M)

/-- The extension by zero of a family of values at the words through order `M`. -/
def dampingExtend {E : Type} [Zero E] {M : ℕ} (v : DampingWord M → E) (p : List MixedLetter) : E :=
  if h : p ∈ graphWordsThrough MixedLetter M then v ⟨p, h⟩ else 0

theorem dampingExtend_apply {E : Type} [Zero E] {M : ℕ} (u : List MixedLetter → E)
    {p : List MixedLetter} (hp : p.length ≤ M) :
    dampingExtend (fun q : DampingWord M ↦ u q) p = u p := by
  simp only [dampingExtend, dite_eq_left (mem_graphWordsThrough.mpr hp)]

section Chain

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The value of a composition word as a function of the words of the field at
one point. -/
def dampingChain (f : E → F) (u : List MixedLetter → E) (w : List MixedLetter) : F :=
  ((mixedChainTerms w).map fun p ↦
    iteratedFDeriv ℝ p.arity f (u []) fun i ↦ u (p.word i)).sum

theorem finiteAcousticCompositionJet_eq_chain (f : E → F) (u : Jet E) (w : List MixedLetter)
    (t : ℝ) (x : X) :
    finiteAcousticCompositionJet f u w t x = dampingChain f (fun p ↦ u p t x) w := by
  rfl

/-- A composition word of order at most `M` uses only the words through `M`. -/
theorem dampingChain_extend (f : E → F) (u : List MixedLetter → E) {M : ℕ}
    {w : List MixedLetter} (hw : w.length ≤ M) :
    dampingChain f (dampingExtend fun q : DampingWord M ↦ u q) w = dampingChain f u w := by
  unfold dampingChain
  congr 1
  refine List.map_congr_left fun p hp ↦ ?_
  rw [dampingExtend_apply u (Nat.zero_le _)]
  congr 1
  funext i
  refine dampingExtend_apply u (le_trans ?_ hw)
  rw [← (mixedChainTerm_order w hp).1]
  exact Finset.single_le_sum (f := fun q ↦ (p.word q).length) (fun q _ ↦ Nat.zero_le _)
    (Finset.mem_univ i)

variable {U : Set E} {f₀ f₁ : E → F} {f : ℝ → E → F}

/-- The derivatives of a family which is affine in the parameter. -/
theorem iteratedFDeriv_damping_affine (hU : IsOpen U) (h₀ : ContDiffOn ℝ ∞ f₀ U)
    (h₁ : ContDiffOn ℝ ∞ f₁ U) (hf : ∀ δ, ∀ z ∈ U, f δ z = f₀ z + δ • (f₁ z - f₀ z)) (δ : ℝ)
    (n : ℕ) {z : E} (hz : z ∈ U) :
    iteratedFDeriv ℝ n (f δ) z = iteratedFDeriv ℝ n f₀ z +
      δ • (iteratedFDeriv ℝ n f₁ z - iteratedFDeriv ℝ n f₀ z) := by
  have hc₀ : ContDiffAt ℝ n f₀ z := ((h₀ z hz).contDiffAt (hU.mem_nhds hz)).of_le (by simp)
  have hc₁ : ContDiffAt ℝ n f₁ z := ((h₁ z hz).contDiffAt (hU.mem_nhds hz)).of_le (by simp)
  have he : f δ =ᶠ[𝓝 z] f₀ + δ • (f₁ - f₀) := by
    filter_upwards [hU.mem_nhds hz] with y hy
    exact hf δ y hy
  rw [Filter.EventuallyEq.eq_of_nhds (Filter.EventuallyEq.iteratedFDeriv ℝ he n)]
  have hsub : ContDiffAt ℝ n (f₁ - f₀) z := hc₁.sub hc₀
  have hsmul : ContDiffAt ℝ n (δ • (f₁ - f₀)) z := hsub.const_smul δ
  rw [iteratedFDeriv_add_apply hc₀ hsmul, iteratedFDeriv_const_smul_apply hsub,
    iteratedFDeriv_sub_apply hc₁ hc₀]

/-- The composition words depend continuously on the parameter and on the
words of the field. -/
theorem continuousAt_dampingChain (hU : IsOpen U) (h₀ : ContDiffOn ℝ ∞ f₀ U)
    (h₁ : ContDiffOn ℝ ∞ f₁ U) (hf : ∀ δ, ∀ z ∈ U, f δ z = f₀ z + δ • (f₁ z - f₀ z)) {M : ℕ}
    (w : List MixedLetter) (q : ℝ × (DampingWord M → E)) (hq : dampingExtend q.2 [] ∈ U) :
    ContinuousAt (fun z : ℝ × (DampingWord M → E) ↦
      dampingChain (f z.1) (dampingExtend z.2) w) q := by
  have hext (p : List MixedLetter) :
      Continuous fun z : ℝ × (DampingWord M → E) ↦ dampingExtend z.2 p := by
    unfold dampingExtend
    split_ifs with h
    · exact (continuous_apply _).comp continuous_snd
    · exact continuous_const
  have hD {g : E → F} (hg : ContDiffOn ℝ ∞ g U) (n : ℕ) :
      ContinuousAt (fun z : ℝ × (DampingWord M → E) ↦
        iteratedFDeriv ℝ n g (dampingExtend z.2 [])) q := by
    have hc : ContDiffAt ℝ n g (dampingExtend q.2 []) :=
      ((hg _ hq).contDiffAt (hU.mem_nhds hq)).of_le (by simp)
    exact ContinuousAt.comp (g := iteratedFDeriv ℝ n g)
      (hc.iteratedFDeriv_right (m := 0) (by simp)).continuousAt (hext []).continuousAt
  have hterm (p : MixedChainTerm) : ContinuousAt (fun z : ℝ × (DampingWord M → E) ↦
      iteratedFDeriv ℝ p.arity (f z.1) (dampingExtend z.2 [])
        fun i ↦ dampingExtend z.2 (p.word i)) q := by
    have hev : ∀ᶠ z : ℝ × (DampingWord M → E) in 𝓝 q, dampingExtend z.2 [] ∈ U :=
      (hext []).continuousAt.eventually (hU.mem_nhds hq)
    have hA : ContinuousAt (fun z : ℝ × (DampingWord M → E) ↦
        iteratedFDeriv ℝ p.arity f₀ (dampingExtend z.2 []) +
          z.1 • (iteratedFDeriv ℝ p.arity f₁ (dampingExtend z.2 []) -
            iteratedFDeriv ℝ p.arity f₀ (dampingExtend z.2 []))) q :=
      (hD h₀ _).add (continuousAt_fst.smul ((hD h₁ _).sub (hD h₀ _)))
    have hv : ContinuousAt (fun z : ℝ × (DampingWord M → E) ↦
        fun i ↦ dampingExtend z.2 (p.word i)) q :=
      continuousAt_pi.mpr fun i ↦ (hext _).continuousAt
    refine (ContinuousAt.eval hA hv).congr ?_
    filter_upwards [hev] with z hz
    rw [iteratedFDeriv_damping_affine hU h₀ h₁ hf z.1 p.arity hz]
  unfold dampingChain
  induction mixedChainTerms w with
  | nil => exact continuousAt_const
  | cons p l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (hterm p).add ih

/-- Near a compact set of jets the composition words are bounded, uniformly in
the parameter `δ` with `|δ| ≤ 1`. -/
theorem exists_dampingChain_bound (hU : IsOpen U) (h₀ : ContDiffOn ℝ ∞ f₀ U)
    (h₁ : ContDiffOn ℝ ∞ f₁ U) (hf : ∀ δ, ∀ z ∈ U, f δ z = f₀ z + δ • (f₁ z - f₀ z)) {M : ℕ}
    {K : Set (DampingWord M → E)} (hK : IsCompact K) (hKU : ∀ v ∈ K, dampingExtend v [] ∈ U) :
    ∃ η > (0 : ℝ), ∃ D ≥ (0 : ℝ), ∀ v ∈ K, ∀ u, dist u v ≤ η → ∀ δ, |δ| ≤ 1 →
      ∀ w : List MixedLetter, w.length ≤ M → ‖dampingChain (f δ) (dampingExtend u) w‖ ≤ D := by
  let I : Set ℝ := Icc (-1) 1
  have hc (w : List MixedLetter) (q : ℝ × (DampingWord M → E)) (hq : q ∈ I ×ˢ K) :=
    continuousAt_dampingChain hU h₀ h₁ hf w q (hKU q.2 hq.2)
  have hIK : IsCompact (I ×ˢ K) := isCompact_Icc.prod hK
  have hb (w : List MixedLetter) : ∃ D, ∀ q ∈ I ×ˢ K,
      ‖dampingChain (f q.1) (dampingExtend q.2) w‖ ≤ D :=
    hIK.exists_bound_of_continuousOn fun q hq ↦ (hc w q hq).continuousWithinAt
  choose D hD using hb
  have hev (w : List MixedLetter) : ∃ η > (0 : ℝ), ∀ y ∈ I ×ˢ K, ∀ z, dist z y ≤ η →
      ‖dampingChain (f z.1) (dampingExtend z.2) w‖ ≤ D w + 1 :=
    exists_dist_le_of_eventually_nhds hIK fun y hy ↦
      ((hc w y hy).norm.eventually (Iio_mem_nhds
        (lt_of_le_of_lt (hD w y hy) (lt_add_one _)))).mono fun z hz ↦ le_of_lt hz
  choose η hη hηD using hev
  let W := graphWordsThrough MixedLetter M
  have hW : W.Nonempty := ⟨[], mem_graphWordsThrough.mpr (Nat.zero_le _)⟩
  refine ⟨W.inf' hW η, (Finset.lt_inf'_iff hW).mpr fun w _ ↦ hη w, ∑ w ∈ W, (|D w| + 1),
    Finset.sum_nonneg fun w _ ↦ by positivity, ?_⟩
  intro v hv u huv δ hδ w hw
  have hwW : w ∈ W := mem_graphWordsThrough.mpr hw
  have h := hηD w (δ, v) ⟨abs_le.mp hδ, hv⟩ (δ, u)
    (by
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
      exact huv.trans (Finset.inf'_le _ hwW))
  refine h.trans (le_trans ?_ (Finset.single_le_sum (f := fun w ↦ |D w| + 1)
    (fun w _ ↦ by positivity) hwW))
  exact add_le_add (le_abs_self _) le_rfl

/-- If the composition words vanish on a compact set of jets at the parameter
zero, they are small near it for small parameters. -/
theorem exists_dampingChain_small (hU : IsOpen U) (h₀ : ContDiffOn ℝ ∞ f₀ U)
    (h₁ : ContDiffOn ℝ ∞ f₁ U) (hf : ∀ δ, ∀ z ∈ U, f δ z = f₀ z + δ • (f₁ z - f₀ z)) {M : ℕ}
    {K : Set (DampingWord M → E)} (hK : IsCompact K) (hKU : ∀ v ∈ K, dampingExtend v [] ∈ U)
    (hzero : ∀ v ∈ K, ∀ w : List MixedLetter, w.length ≤ M →
      dampingChain (f 0) (dampingExtend v) w = 0) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ η > (0 : ℝ), ∀ v ∈ K, ∀ u, dist u v ≤ η → ∀ δ, |δ| ≤ η →
      ∀ w : List MixedLetter, w.length ≤ M → ‖dampingChain (f δ) (dampingExtend u) w‖ ≤ ρ := by
  have hIK : IsCompact (({0} : Set ℝ) ×ˢ K) := isCompact_singleton.prod hK
  have hev (w : List MixedLetter) (hw : w.length ≤ M) : ∃ η > (0 : ℝ),
      ∀ y ∈ ({0} : Set ℝ) ×ˢ K, ∀ z, dist z y ≤ η →
        ‖dampingChain (f z.1) (dampingExtend z.2) w‖ ≤ ρ := by
    refine exists_dist_le_of_eventually_nhds hIK fun y hy ↦ ?_
    have hy0 : y.1 = 0 := hy.1
    have hval : ‖dampingChain (f y.1) (dampingExtend y.2) w‖ < ρ := by
      rw [hy0, hzero y.2 hy.2 w hw, norm_zero]
      exact hρ
    exact ((continuousAt_dampingChain hU h₀ h₁ hf w y (hKU y.2 hy.2)).norm.eventually
      (Iio_mem_nhds hval)).mono fun z hz ↦ le_of_lt hz
  have hev' (w : DampingWord M) := hev w (mem_graphWordsThrough.mp w.property)
  choose η hη hηρ using hev'
  have hW' : (Finset.univ : Finset (DampingWord M)).Nonempty :=
    ⟨⟨[], mem_graphWordsThrough.mpr (Nat.zero_le _)⟩, Finset.mem_univ _⟩
  refine ⟨Finset.univ.inf' hW' η, (Finset.lt_inf'_iff hW').mpr fun w _ ↦ hη w, ?_⟩
  intro v hv u huv δ hδ w hw
  let w' : DampingWord M := ⟨w, mem_graphWordsThrough.mpr hw⟩
  have hle : Finset.univ.inf' hW' η ≤ η w' := Finset.inf'_le _ (Finset.mem_univ w')
  refine hηρ w' (0, v) ⟨rfl, hv⟩ (δ, u) ?_
  rw [Prod.dist_eq]
  exact max_le (by rw [Real.dist_eq, sub_zero]; exact hδ.trans hle) (huv.trans hle)

omit [NormedSpace ℝ E] in
/-- The words at the points of a slab of a field with continuous words form a
compact set. -/
private theorem isCompact_dampingJets {a D : ℝ} {M : ℕ} {u₀ : Jet E}
    (hcont : ∀ p : List MixedLetter, p.length ≤ M →
      ContinuousOn (fun q : ℝ × X ↦ u₀ p q.1 q.2) (Icc a D ×ˢ univ)) :
    ContinuousOn (fun q : ℝ × X ↦ fun w : DampingWord M ↦ u₀ w q.1 q.2) (Icc a D ×ˢ univ) ∧
      IsCompact ((fun q : ℝ × X ↦ fun w : DampingWord M ↦ u₀ w q.1 q.2) ''
        (Icc a D ×ˢ univ)) := by
  have h : ContinuousOn (fun q : ℝ × X ↦ fun w : DampingWord M ↦ u₀ w q.1 q.2)
      (Icc a D ×ˢ univ) :=
    continuousOn_pi.mpr fun w ↦ hcont w (mem_graphWordsThrough.mp w.property)
  exact ⟨h, (isCompact_Icc.prod isCompact_univ).image_of_continuousOn h⟩

omit [NormedSpace ℝ E] in
private theorem dampingJets_dist_le {M : ℕ} {u u₀ : Jet E} {η : ℝ} (hη : 0 ≤ η) {t : ℝ} {x : X}
    (h : ∀ p : List MixedLetter, p.length ≤ M → ‖u p t x - u₀ p t x‖ ≤ η) :
    dist (fun w : DampingWord M ↦ u w t x) (fun w : DampingWord M ↦ u₀ w t x) ≤ η :=
  (dist_pi_le_iff hη).mpr fun w ↦ by
    rw [dist_eq_norm]
    exact h w (mem_graphWordsThrough.mp w.property)

/-- Composition words are bounded near a field with continuous words, with one
constant for all fields and all parameters `δ` with `|δ| ≤ 1`. -/
theorem exists_compositionJet_bound (hU : IsOpen U) (h₀ : ContDiffOn ℝ ∞ f₀ U)
    (h₁ : ContDiffOn ℝ ∞ f₁ U) (hf : ∀ δ, ∀ z ∈ U, f δ z = f₀ z + δ • (f₁ z - f₀ z))
    {a D : ℝ} {M : ℕ} {u₀ : Jet E}
    (hcont : ∀ p : List MixedLetter, p.length ≤ M →
      ContinuousOn (fun q : ℝ × X ↦ u₀ p q.1 q.2) (Icc a D ×ˢ univ))
    (hdom : ∀ t ∈ Icc a D, ∀ x, u₀ [] t x ∈ U) :
    ∃ η > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ (u : Jet E) {t : ℝ} {x : X}, t ∈ Icc a D →
      (∀ p : List MixedLetter, p.length ≤ M → ‖u p t x - u₀ p t x‖ ≤ η) → ∀ δ, |δ| ≤ 1 →
      ∀ p : List MixedLetter, p.length ≤ M → ‖finiteAcousticCompositionJet (f δ) u p t x‖ ≤ C := by
  obtain ⟨-, hK⟩ := isCompact_dampingJets hcont
  obtain ⟨η, hη, C, hC, h⟩ := exists_dampingChain_bound hU h₀ h₁ hf hK (by
    rintro _ ⟨q, hq, rfl⟩
    rw [dampingExtend_apply (M := M) (fun p ↦ u₀ p q.1 q.2) (Nat.zero_le _)]
    exact hdom q.1 hq.1 q.2)
  refine ⟨η, hη, C, hC, fun u t x ht hu δ hδ p hp ↦ ?_⟩
  rw [finiteAcousticCompositionJet_eq_chain, ← dampingChain_extend _ _ hp]
  exact h _ ⟨(t, x), ⟨ht, mem_univ _⟩, rfl⟩ _ (dampingJets_dist_le hη.le hu) δ hδ p hp

/-- Composition words are small near a field along which the function vanishes
at the parameter zero. -/
theorem exists_compositionJet_small (hU : IsOpen U) (h₀ : ContDiffOn ℝ ∞ f₀ U)
    (h₁ : ContDiffOn ℝ ∞ f₁ U) (hf : ∀ δ, ∀ z ∈ U, f δ z = f₀ z + δ • (f₁ z - f₀ z))
    {J a D : ℝ} (haD : a < D) {M : ℕ} {u₀ : Jet E} (hjet : HasMixedJets 1 J a D M u₀)
    (hcont : ∀ p : List MixedLetter, p.length ≤ M →
      ContinuousOn (fun q : ℝ × X ↦ u₀ p q.1 q.2) (Icc a D ×ˢ univ))
    (hdom : ∀ t ∈ Icc a D, ∀ x, u₀ [] t x ∈ U)
    (hzero : ∀ t ∈ Ioo a D, ∀ x, f₀ (u₀ [] t x) = 0) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ η > (0 : ℝ), ∀ (u : Jet E) {t : ℝ} {x : X}, t ∈ Icc a D →
      (∀ p : List MixedLetter, p.length ≤ M → ‖u p t x - u₀ p t x‖ ≤ η) → ∀ δ, |δ| ≤ η →
      ∀ p : List MixedLetter, p.length ≤ M → ‖finiteAcousticCompositionJet (f δ) u p t x‖ ≤ ρ := by
  obtain ⟨hv, hK⟩ := isCompact_dampingJets hcont
  let v₀ (q : ℝ × X) : DampingWord M → E := fun w ↦ u₀ w q.1 q.2
  have hext (q : ℝ × X) : dampingExtend (v₀ q) [] = u₀ [] q.1 q.2 :=
    dampingExtend_apply (M := M) (fun p ↦ u₀ p q.1 q.2) (Nat.zero_le _)
  have hKU : ∀ v ∈ v₀ '' (Icc a D ×ˢ univ), dampingExtend v [] ∈ U := by
    rintro _ ⟨q, hq, rfl⟩
    rw [hext q]
    exact hdom q.1 hq.1 q.2
  have hf0 (z : E) (hz : z ∈ U) : f 0 z = f₀ z := by rw [hf 0 z hz, zero_smul, add_zero]
  have hzero' : ∀ v ∈ v₀ '' (Icc a D ×ˢ univ), ∀ w : List MixedLetter, w.length ≤ M →
      dampingChain (f 0) (dampingExtend v) w = 0 := by
    rintro _ ⟨q, hq, rfl⟩ w hw
    have hcomp : HasMixedJets 1 J a D M (finiteAcousticCompositionJet (f 0) u₀) :=
      hjet.comp fun t ht x ↦ by
        have hz := hdom t (Ioo_subset_Icc_self ht) x
        refine ((h₀ _ hz).contDiffAt (hU.mem_nhds hz)).congr_of_eventuallyEq ?_
        filter_upwards [hU.mem_nhds hz] with y hy using hf0 y hy
    have hIoo : EqOn (fun q : ℝ × X ↦ dampingChain (f 0) (dampingExtend (v₀ q)) w)
        (fun _ ↦ 0) (Ioo a D ×ˢ (univ : Set X)) := by
      intro z hz
      have h := hcomp.eq_zero (fun t ht x ↦ by
        rw [finiteAcousticCompositionJet_nil, hf0 _ (hdom t (Ioo_subset_Icc_self ht) x)]
        exact hzero t ht x) w hw z.1 hz.1 z.2
      rw [finiteAcousticCompositionJet_eq_chain, ← dampingChain_extend _ _ hw] at h
      exact h
    have hcl : Icc a D ×ˢ (univ : Set X) ⊆ closure (Ioo a D ×ˢ (univ : Set X)) := by
      rw [closure_prod_eq, closure_Ioo haD.ne, closure_univ]
    refine hIoo.of_subset_closure (t := Icc a D ×ˢ univ) (fun z hz ↦ ?_) continuousOn_const
      (prod_mono Ioo_subset_Icc_self subset_rfl) hcl hq
    have hc := continuousAt_dampingChain hU h₀ h₁ hf (M := M) w (0, v₀ z)
      (hKU _ ⟨z, hz, rfl⟩)
    exact ContinuousAt.comp_continuousWithinAt (f := fun z ↦ ((0 : ℝ), v₀ z)) hc
      (continuousWithinAt_const.prodMk (hv z hz))
  obtain ⟨η, hη, h⟩ := exists_dampingChain_small hU h₀ h₁ hf hK hKU hzero' hρ
  refine ⟨η, hη, fun u t x ht hu δ hδ p hp ↦ ?_⟩
  rw [finiteAcousticCompositionJet_eq_chain, ← dampingChain_extend _ _ hp]
  exact h _ ⟨(t, x), ⟨ht, mem_univ _⟩, rfl⟩ _ (dampingJets_dist_le hη.le hu) δ hδ p hp

end Chain

end NLW
