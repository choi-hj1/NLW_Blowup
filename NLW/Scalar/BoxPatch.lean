module

public import NLW.Scalar.BoxClassical
public import NLW.Scalar.BoxCommute
public import Mathlib.MeasureTheory.Measure.OpenPos

/-! # Patching continuous representatives of weak coordinate derivatives

On an open set, continuous representatives agree pointwise on overlaps. A
countable subcover then gives almost-everywhere equality on the entire domain.
-/

public section

namespace NLW

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff Topology

/-- Local continuous representatives patch to a continuous representative on the
open domain, unique pointwise there. The measure is positive on nonempty open
sets, and the domain space is second countable. -/
theorem exists_continuousOn_ae_eq_of_locally_continuousOn
    {X Y : Type*} [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X]
    [OpensMeasurableSpace X]
    [TopologicalSpace Y] [T2Space Y] [Nonempty Y]
    {μ : Measure X} [μ.IsOpenPosMeasure] {Ω : Set X} {u : X → Y} (hΩ : IsOpen Ω)
    (hloc : ∀ x ∈ Ω, ∃ (U : Set X) (r : X → Y),
      IsOpen U ∧ x ∈ U ∧ U ⊆ Ω ∧ ContinuousOn r U ∧ u =ᵐ[μ.restrict U] r) :
    ∃ g : X → Y, ContinuousOn g Ω ∧ u =ᵐ[μ.restrict Ω] g ∧
      ∀ k : X → Y, ContinuousOn k Ω → u =ᵐ[μ.restrict Ω] k → EqOn g k Ω := by
  classical
  choose U r hU hxU hsub hcont hae using fun x : Ω ↦ hloc x x.property
  have hcover : (⋃ x : Ω, U x) = Ω := by
    apply Subset.antisymm (iUnion_subset hsub)
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, hxU ⟨x, hx⟩⟩
  have hoverlap (a b : Ω) : EqOn (r a) (r b) (U a ∩ U b) := by
    have ha : u =ᵐ[μ.restrict (U a ∩ U b)] r a :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_left (hae a)
    have hb : u =ᵐ[μ.restrict (U a ∩ U b)] r b :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_right (hae b)
    exact Measure.eqOn_open_of_ae_eq (ha.symm.trans hb) ((hU a).inter (hU b))
      ((hcont a).mono inter_subset_left) ((hcont b).mono inter_subset_right)
  let g (x : X) : Y := if hx : x ∈ Ω then r ⟨x, hx⟩ x else Classical.choice ‹Nonempty Y›
  have hpatch (a : Ω) : EqOn g (r a) (U a) := by
    intro x hx
    have hxΩ := hsub a hx
    simpa only [g, dite_eq_left hxΩ] using
      (hoverlap ⟨x, hxΩ⟩ a ⟨hxU ⟨x, hxΩ⟩, hx⟩)
  have hgcont : ContinuousOn g Ω := by
    rw [← hcover]
    exact ContinuousOn.iUnion_of_isOpen (fun a ↦ (hcont a).congr (hpatch a)) hU
  obtain ⟨T, hT, hTU⟩ := isOpen_iUnion_countable U hU
  have hgae : u =ᵐ[μ.restrict Ω] g := by
    rw [← hcover, ← hTU]
    apply (ae_eq_restrict_biUnion_iff U hT u g).mpr
    intro a _
    apply (hae a).trans
    filter_upwards [self_mem_ae_restrict (hU a).measurableSet] with x hx
    exact (hpatch a hx).symm
  exact ⟨g, hgcont, hgae, fun _ hk he ↦
    Measure.eqOn_open_of_ae_eq (hgae.symm.trans he) hΩ hgcont hk⟩

local notation "Coordinates" => Fin 4 → ℝ

/-- A continuous weak family indexed in differentiation order gives the
pointwise classical derivatives of its root. The coordinate word acts with its
head outermost, so its word is reversed in the family index. -/
theorem boxPartialWord_eqOn_of_continuous_weak_partial_family
    {Ω : Set Coordinates} (hΩ : IsOpen Ω) {g : List (Fin 4) → Coordinates → ℝ}
    (hc : ∀ w, ContinuousOn (g w) Ω)
    (hw : ∀ w i, HasWeakPartialOn Ω i (g w) (g (w ++ [i]))) (w : List (Fin 4)) :
    EqOn (boxPartialWord w (g [])) (g w.reverse) Ω := by
  induction w with
  | nil => intro x _; rfl
  | cons i w ih =>
    intro x hx
    have he : boxPartialWord w (g []) =ᶠ[𝓝 x] g w.reverse :=
      Filter.Eventually.mono (hΩ.mem_nhds hx) fun _ hy ↦ ih hy
    change boxPartial i (boxPartialWord w (g [])) x = g (i :: w).reverse x
    rw [List.reverse_cons, boxPartial, he.fderiv_eq (𝕜 := ℝ)]
    exact boxPartial_eq_of_continuous_weak_partials hΩ (hc w.reverse)
      (fun j ↦ hc (w.reverse ++ [j])) (hw w.reverse) i hx

/-- An iterated weak family whose members have local continuous representatives
has a smooth representative of its root. All classical coordinate derivatives
agree almost everywhere with the prescribed weak derivatives, and the smooth
representative is unique on the open domain among continuous representatives. -/
theorem exists_smooth_representative_of_locally_continuous_weak_partial_family
    {Ω : Set Coordinates} (hΩ : IsOpen Ω) {f : List (Fin 4) → Coordinates → ℝ}
    (hw : ∀ w i, HasWeakPartialOn Ω i (f w) (f (w ++ [i])))
    (hloc : ∀ w x, x ∈ Ω → ∃ (U : Set Coordinates) (r : Coordinates → ℝ),
      IsOpen U ∧ x ∈ U ∧ U ⊆ Ω ∧ ContinuousOn r U ∧ f w =ᵐ[volume.restrict U] r) :
    ∃ g : Coordinates → ℝ, ContDiffOn ℝ ∞ g Ω ∧ f [] =ᵐ[volume.restrict Ω] g ∧
      (∀ w, boxPartialWord w g =ᵐ[volume.restrict Ω] f w.reverse) ∧
      ∀ k : Coordinates → ℝ, ContinuousOn k Ω → f [] =ᵐ[volume.restrict Ω] k → EqOn g k Ω := by
  choose g hgcont hgae hgunique using fun w ↦
    exists_continuousOn_ae_eq_of_locally_continuousOn hΩ (hloc w)
  have hgw (w : List (Fin 4)) (i : Fin 4) :
      HasWeakPartialOn Ω i (g w) (g (w ++ [i])) :=
    (hw w i).congr (hgae w) (hgae (w ++ [i]))
  refine ⟨g [], contDiffOn_top_of_continuous_weak_partial_family hΩ hgcont hgw,
    hgae [], ?_, hgunique []⟩
  intro w
  have he := boxPartialWord_eqOn_of_continuous_weak_partial_family hΩ hgcont hgw w
  apply Filter.EventuallyEq.trans _ (hgae w.reverse).symm
  filter_upwards [self_mem_ae_restrict hΩ.measurableSet] with x hx using he hx

end NLW
