module

public import NLW.Scalar.ControlIntervals
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import NLW.Scalar.CopySign

/-! # Closed control graphs on the separated copies

Filling the fibers after closing a bounded graph preserves bounds on any open
part of the state space where those bounds are closed and convex in the control.
The signs of the lifted coordinate distinguish the two open copies.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace NLW

variable {X : Type*} [TopologicalSpace X]
variable {S : Set (X × ℝ)} {K U : Set X} {C : ℝ}

/-- Closing a bounded control graph then filling the vertical intervals gives a compact graph. -/
theorem isCompact_controlIntervalGraph_closure [T2Space X] (hK : IsCompact K)
    (hS : S ⊆ K ×ˢ Icc (-C) C) : IsCompact (controlIntervalGraph (closure S)) :=
  isCompact_controlIntervalGraph ((hK.prod isCompact_Icc).closure_of_subset hS)

/-- The closed and filled graph is closed in the ambient state-control product. -/
theorem isClosed_controlIntervalGraph_closure [T2Space X] (hK : IsCompact K)
    (hS : S ⊆ K ×ˢ Icc (-C) C) : IsClosed (controlIntervalGraph (closure S)) :=
  (isCompact_controlIntervalGraph_closure hK hS).isClosed

/-- The closed and filled graph stays within the same state set and control bounds. -/
theorem controlIntervalGraph_closure_subset [T2Space X] (hK : IsCompact K)
    (hS : S ⊆ K ×ˢ Icc (-C) C) : controlIntervalGraph (closure S) ⊆ K ×ˢ Icc (-C) C := by
  have hcl := closure_minimal hS (hK.isClosed.prod isClosed_Icc)
  apply controlIntervalGraph_subset_iff.mpr
  intro x lo hi v hlo hhi hl hv
  exact ⟨(hcl hlo).1, (hcl hlo).2.1.trans hl, hv.trans (hcl hhi).2.2⟩

/-- The projection of the closed and filled graph is precisely the closure of the original
projection. In particular, a graph over a dense set of states yields a fiber at every state. -/
theorem fst_image_controlIntervalGraph_closure [T2Space X] (hK : IsCompact K)
    (hS : S ⊆ K ×ˢ Icc (-C) C) :
    Prod.fst '' controlIntervalGraph (closure S) = closure (Prod.fst '' S) := by
  apply Subset.antisymm
  · rintro _ ⟨⟨x, v⟩, ⟨lo, hi, hlo, _, _, _⟩, rfl⟩
    exact image_closure_subset_closure_image continuous_fst ⟨(x, lo), hlo, rfl⟩
  · exact closure_minimal (image_mono (subset_closure.trans subset_controlIntervalGraph))
      ((isCompact_controlIntervalGraph_closure hK hS).image continuous_fst).isClosed

/-- For a graph carrying an almost-everywhere control, every state in the support has
a control after closing and filling. The support condition is expressed by positive
measure of each open neighborhood. -/
theorem fst_image_controlIntervalGraph_closure_of_ae [T2Space X] [MeasurableSpace X]
    {μ : Measure X} {u : X → ℝ} (hK : IsCompact K) (hS : S ⊆ K ×ˢ Icc (-C) C)
    (hsupp : ∀ x ∈ K, ∀ U, IsOpen U → x ∈ U → 0 < μ U)
    (hu : ∀ᵐ x ∂μ, (x, u x) ∈ S) :
    Prod.fst '' controlIntervalGraph (closure S) = K := by
  rw [fst_image_controlIntervalGraph_closure hK hS]
  apply Subset.antisymm
  · refine closure_minimal ?_ hK.isClosed
    rintro _ ⟨p, hp, rfl⟩
    exact (hS hp).1
  · intro x hx
    apply mem_closure_iff.2
    intro U hU hxU
    by_contra hn
    apply (hsupp x hx U hU hxU).ne'
    refine measure_mono_null ?_ (ae_iff.mp hu)
    intro y hy hgood
    exact hn ⟨y, hy, ⟨(y, u y), hgood, rfl⟩⟩

/-- When the original projection is dense in the state set, every filled fiber is
the interval between two original closure controls. -/
theorem exists_controlInterval_closure_eq_Icc [T2Space X] (hK : IsCompact K)
    (hS : S ⊆ K ×ˢ Icc (-C) C) (hdense : closure (Prod.fst '' S) = K)
    {x : X} (hx : x ∈ K) :
    ∃ lo hi, (x, lo) ∈ closure S ∧ (x, hi) ∈ closure S ∧ lo ≤ hi ∧
      controlInterval (closure S) x = Icc lo hi := by
  have hx' : x ∈ Prod.fst '' controlIntervalGraph (closure S) := by
    rwa [fst_image_controlIntervalGraph_closure hK hS, hdense]
  obtain ⟨⟨y, v⟩, ⟨a, b, ha, _, _, _⟩, hxy⟩ := hx'
  change y = x at hxy
  subst y
  have hne : ({p : X × ℝ | p.1 = x} ∩ closure S).Nonempty :=
    ⟨(x, a), rfl, ha⟩
  have hc : IsCompact ({p : X × ℝ | p.1 = x} ∩ closure S) :=
    ((hK.prod isCompact_Icc).closure_of_subset hS).inter_left
      (isClosed_eq continuous_fst continuous_const)
  obtain ⟨⟨y, lo⟩, ⟨hy, hlo⟩, hmin⟩ := hc.exists_isMinOn hne continuous_snd.continuousOn
  obtain ⟨⟨z, hi⟩, ⟨hz, hhi⟩, hmax⟩ := hc.exists_isMaxOn hne continuous_snd.continuousOn
  change y = x at hy
  change z = x at hz
  subst y
  subst z
  refine ⟨lo, hi, hlo, hhi, hmin (show (x, hi) ∈ _ from ⟨rfl, hhi⟩), ?_⟩
  ext w
  constructor
  · rintro ⟨l, u, hl, hu, hlw, hwu⟩
    exact ⟨(hmin (show (x, l) ∈ _ from ⟨rfl, hl⟩)).trans hlw,
      hwu.trans (hmax (show (x, u) ∈ _ from ⟨rfl, hu⟩))⟩
  · exact fun hw ↦ ⟨lo, hi, hlo, hhi, hw.1, hw.2⟩

/-- A continuous deviation bound with a fixed center passes to the closed and filled
graph at every state in the open region where the original bound holds. -/
theorem abs_sub_le_of_mem_controlInterval_closure {ρ : X → ℝ} {w v : ℝ} {x : X}
    (hU : IsOpen U) (hρ : Continuous ρ)
    (hS : ∀ ⦃y u⦄, (y, u) ∈ S → y ∈ U → |u - w| ≤ ρ y)
    (hx : x ∈ U) (hv : v ∈ controlInterval (closure S) x) : |v - w| ≤ ρ x := by
  have hc : IsClosed {p : X × ℝ | |p.2 - w| ≤ ρ p.1} :=
    isClosed_le (continuous_snd.sub continuous_const).abs (hρ.comp continuous_fst)
  have hsub : closure ((Prod.fst ⁻¹' U) ∩ S) ⊆ {p | |p.2 - w| ≤ ρ p.1} :=
    closure_minimal (fun p hp ↦ hS (y := p.1) (u := p.2) hp.2 hp.1) hc
  obtain ⟨lo, hi, hlo, hhi, hl, hh⟩ := hv
  have hlo' : |lo - w| ≤ ρ x :=
    hsub ((hU.preimage continuous_fst).inter_closure
      (show (x, lo) ∈ (Prod.fst ⁻¹' U) ∩ closure S from ⟨hx, hlo⟩))
  have hhi' : |hi - w| ≤ ρ x :=
    hsub ((hU.preimage continuous_fst).inter_closure
      (show (x, hi) ∈ (Prod.fst ⁻¹' U) ∩ closure S from ⟨hx, hhi⟩))
  exact abs_le.mpr ⟨(abs_le.mp hlo').1.trans (sub_le_sub_right hl _),
    (sub_le_sub_right hh _).trans (abs_le.mp hhi').2⟩

/-- At a positive magnitude, a bound on original controls in the same open region
up through twice that magnitude bounds every control in the filled fiber. -/
theorem abs_sub_le_of_mem_controlInterval_closure_of_le_twice
    {k : X → ℝ} {w v b : ℝ} {x : X} (hU : IsOpen U) (hk : Continuous k)
    (hx : x ∈ U) (hkx : 0 < k x)
    (hS : ∀ ⦃y u⦄, (y, u) ∈ S → y ∈ U → k y ≤ 2 * k x → |u - w| ≤ b)
    (hv : v ∈ controlInterval (closure S) x) : |v - w| ≤ b := by
  apply abs_sub_le_of_mem_controlInterval_closure
    (U := U ∩ {y | k y < 2 * k x}) (ρ := fun _ ↦ b)
    (hU.inter (isOpen_lt hk continuous_const)) continuous_const
    (fun _ _ hy hyU ↦ hS hy hyU.1 hyU.2.le) ?_ hv
  refine ⟨hx, ?_⟩
  change k x < 2 * k x
  simpa only [two_mul] using lt_add_of_pos_right (k x) hkx

private theorem signed_abs_sub_le_on_open
    {z ρ : X → ℝ} {w v : ℝ} {x : X} (hU : IsOpen U)
    (hz : Continuous z) (hρ : Continuous ρ)
    (hS : ∀ ⦃y u⦄, (y, u) ∈ S → y ∈ U → z y ≠ 0 →
      |u - (if 0 < z y then w else -w)| ≤ ρ y)
    (hx : x ∈ U) (hzx : z x ≠ 0) (hv : v ∈ controlInterval (closure S) x) :
    |v - (if 0 < z x then w else -w)| ≤ ρ x := by
  by_cases hpos : 0 < z x
  · rw [ite_eq_left hpos]
    refine abs_sub_le_of_mem_controlInterval_closure
      (hU.inter (isOpen_lt continuous_const hz)) hρ ?_ ⟨hx, hpos⟩ hv
    intro y u hy hyU
    have hp : 0 < z y := hyU.2
    simpa only [ite_eq_left hp] using hS hy hyU.1 hp.ne'
  · have hneg := lt_of_le_of_ne (le_of_not_gt hpos) hzx
    rw [ite_eq_right hpos]
    refine abs_sub_le_of_mem_controlInterval_closure
      (hU.inter (isOpen_lt hz continuous_const)) hρ ?_ ⟨hx, hneg⟩ hv
    intro y u hy hyU
    have hn : z y < 0 := hyU.2
    simpa only [ite_eq_right hn.not_gt] using hS hy hyU.1 hn.ne

/-- On the separated small-magnitude copies, a continuous envelope controls deviations
from the signed center, including the exact value at zero. -/
theorem signed_deviation_of_mem_controlInterval_closure
    {k z : X → ℝ} {ρ : ℝ → ℝ} {ks w v : ℝ} {x : X}
    (hk : Continuous k) (hz : Continuous z) (hρ : Continuous ρ) (hρ₀ : ρ 0 = 0)
    (hS : ∀ ⦃y u⦄, (y, u) ∈ S → k y < ks → z y ≠ 0 →
      |u - (if 0 < z y then w else -w)| ≤ ρ (k y))
    (hx : k x < ks) (hzx : z x ≠ 0) (hv : v ∈ controlInterval (closure S) x) :
    |v - (if 0 < z x then w else -w)| ≤ ρ (k x) ∧
      (k x = 0 → v = if 0 < z x then w else -w) := by
  have hbound : |v - (if 0 < z x then w else -w)| ≤ ρ (k x) :=
    signed_abs_sub_le_on_open (isOpen_lt hk (continuous_const (y := ks))) hz
      (hρ.comp hk) (fun _ _ hy hm hn ↦ hS hy hm hn) hx hzx hv
  refine ⟨hbound, fun hzero ↦ sub_eq_zero.mp (abs_eq_zero.mp ?_)⟩
  rw [hzero, hρ₀] at hbound
  exact le_antisymm hbound (abs_nonneg _)

/-- A fixed sign-specific bound on the small-magnitude copies survives closure and filling. -/
theorem signed_abs_sub_le_of_mem_controlInterval_closure
    {k z : X → ℝ} {ks w v b : ℝ} {x : X} (hk : Continuous k) (hz : Continuous z)
    (hS : ∀ ⦃y u⦄, (y, u) ∈ S → k y < ks → z y ≠ 0 →
      |u - (if 0 < z y then w else -w)| ≤ b)
    (hx : k x < ks) (hzx : z x ≠ 0) (hv : v ∈ controlInterval (closure S) x) :
    |v - (if 0 < z x then w else -w)| ≤ b :=
  signed_abs_sub_le_on_open (isOpen_lt hk continuous_const) hz continuous_const hS hx hzx hv

/-- Below half the joining magnitude, any bound for original controls on the chosen
copy through twice the given positive magnitude also bounds its filled fiber. -/
theorem signed_abs_sub_le_of_mem_controlInterval_closure_of_le_twice
    {k z : X → ℝ} {ks w v b : ℝ} {x : X} (hk : Continuous k) (hz : Continuous z)
    (hkx : 0 < k x) (hsmall : 2 * k x ≤ ks) (hzx : z x ≠ 0)
    (hS : ∀ ⦃y u⦄, (y, u) ∈ S → k y < ks → k y ≤ 2 * k x →
      (0 < z y ↔ 0 < z x) → z y ≠ 0 →
      |u - (if 0 < z x then w else -w)| ≤ b)
    (hv : v ∈ controlInterval (closure S) x) :
    |v - (if 0 < z x then w else -w)| ≤ b := by
  have hx : k x < 2 * k x := by
    simpa only [two_mul] using lt_add_of_pos_right (k x) hkx
  by_cases hp : 0 < z x
  · refine abs_sub_le_of_mem_controlInterval_closure
      ((isOpen_lt continuous_const hz).inter (isOpen_lt hk continuous_const))
      continuous_const ?_ ⟨hp, hx⟩ hv
    intro y u hy hyU
    have hpos : 0 < z y := hyU.1
    exact hS hy (hyU.2.trans_le hsmall) hyU.2.le (iff_of_true hpos hp) hpos.ne'
  · have hn := lt_of_le_of_ne (le_of_not_gt hp) hzx
    refine abs_sub_le_of_mem_controlInterval_closure
      ((isOpen_lt hz continuous_const).inter (isOpen_lt hk continuous_const))
      continuous_const ?_ ⟨hn, hx⟩ hv
    intro y u hy hyU
    have hneg : z y < 0 := hyU.1
    exact hS hy (hyU.2.trans_le hsmall) hyU.2.le (iff_of_false hneg.not_gt hp) hneg.ne

/-- A class (i) graph over the lifted states. Above the threshold each open copy
requires its exact sign. At the threshold the full bounded control interval is available. -/
@[expose] def classOneControlGraph (K : Set X) (k z : X → ℝ) (M C : ℝ) : Set (X × ℝ) :=
  {p | p ∈ K ×ˢ Icc (-C) C ∧
    (M < k p.1 ∧ 0 < z p.1 → p.2 = 1) ∧
    (M < k p.1 ∧ z p.1 < 0 → p.2 = -1)}

/-- The class (i) allowed graph is compact because each signed equality is imposed
on an open region of the lifted states. -/
theorem isCompact_classOneControlGraph {k z : X → ℝ} {M : ℝ}
    (hK : IsCompact K) (hk : Continuous k) (hz : Continuous z) :
    IsCompact (classOneControlGraph K k z M C) := by
  have hpos : IsClosed {p : X × ℝ | M < k p.1 ∧ 0 < z p.1 → p.2 = 1} := by
    classical
    simp only [imp_iff_not_or]
    exact ((isOpen_lt continuous_const (hk.comp continuous_fst)).inter
      (isOpen_lt continuous_const (hz.comp continuous_fst))).isClosed_compl.union
      (isClosed_eq continuous_snd continuous_const)
  have hneg : IsClosed {p : X × ℝ | M < k p.1 ∧ z p.1 < 0 → p.2 = -1} := by
    classical
    simp only [imp_iff_not_or]
    exact ((isOpen_lt continuous_const (hk.comp continuous_fst)).inter
      (isOpen_lt (hz.comp continuous_fst) continuous_const)).isClosed_compl.union
      (isClosed_eq continuous_snd continuous_const)
  exact (hK.prod isCompact_Icc).inter_right (hpos.inter hneg)

/-- The class (i) graph is closed over a compact Hausdorff state set. -/
theorem isClosed_classOneControlGraph [T2Space X] {k z : X → ℝ} {M : ℝ}
    (hK : IsCompact K) (hk : Continuous k) (hz : Continuous z) :
    IsClosed (classOneControlGraph K k z M C) :=
  (isCompact_classOneControlGraph hK hk hz).isClosed

/-- The allowed class (i) graph is already closed and filled. In each fiber the
ambient bounds and every active signed equality hold throughout any endpoint interval. -/
theorem controlIntervalGraph_closure_classOneControlGraph [T2Space X]
    {k z : X → ℝ} {M : ℝ} (hK : IsCompact K) (hk : Continuous k) (hz : Continuous z) :
    controlIntervalGraph (closure (classOneControlGraph K k z M C)) =
      classOneControlGraph K k z M C := by
  rw [(isClosed_classOneControlGraph hK hk hz).closure_eq]
  refine Subset.antisymm (controlIntervalGraph_subset_iff.mpr ?_) subset_controlIntervalGraph
  intro x lo hi v hlo hhi hl hv
  refine ⟨⟨hlo.1.1, hlo.1.2.1.trans hl, hv.trans hhi.1.2.2⟩, ?_, ?_⟩
  · intro hp
    exact le_antisymm (hv.trans_eq (hhi.2.1 hp)) ((hlo.2.1 hp).symm.trans_le hl)
  · intro hn
    exact le_antisymm (hv.trans_eq (hhi.2.2 hn)) ((hlo.2.2 hn).symm.trans_le hl)

omit [TopologicalSpace X] in
/-- Over a separated class (i) state above the threshold the allowed control is its exact
sign. At and below the threshold the fiber is the entire bounded interval. -/
theorem classOneControlGraph_fiber {k z : X → ℝ} {M : ℝ} {x : X}
    (hC : 1 ≤ C) (hx : x ∈ K) (hz : M < k x → z x ≠ 0) :
    {v | (x, v) ∈ classOneControlGraph K k z M C} =
      if M < k x then {if 0 < z x then 1 else -1} else Icc (-C) C := by
  have hc : (0 : ℝ) ≤ C := zero_le_one.trans hC
  have hplus : (1 : ℝ) ∈ Icc (-C) C :=
    ⟨(neg_nonpos.mpr hc).trans zero_le_one, hC⟩
  have hminus : (-1 : ℝ) ∈ Icc (-C) C :=
    ⟨neg_le_neg hC, (neg_nonpos.mpr zero_le_one).trans hc⟩
  by_cases hM : M < k x
  · rw [ite_eq_left hM]
    ext v
    change ((x, v) ∈ K ×ˢ Icc (-C) C ∧
      (M < k x ∧ 0 < z x → v = 1) ∧ (M < k x ∧ z x < 0 → v = -1)) ↔ _
    rcases lt_or_gt_of_ne (hz hM) with hn | hp
    · rw [ite_eq_right hn.not_gt, mem_singleton_iff]
      exact ⟨fun hv ↦ hv.2.2 ⟨hM, hn⟩,
        fun hv ↦ ⟨⟨hx, hv ▸ hminus⟩, fun hp ↦ (hn.not_gt hp.2).elim, fun _ ↦ hv⟩⟩
    · rw [ite_eq_left hp, mem_singleton_iff]
      exact ⟨fun hv ↦ hv.2.1 ⟨hM, hp⟩,
        fun hv ↦ ⟨⟨hx, hv ▸ hplus⟩, fun _ ↦ hv, fun hn ↦ (hp.not_gt hn.2).elim⟩⟩
  · rw [ite_eq_right hM]
    ext v
    exact ⟨fun hv ↦ hv.1.2,
      fun hv ↦ ⟨⟨hx, hv⟩, fun hp ↦ (hM hp.1).elim, fun hn ↦ (hM hn.1).elim⟩⟩

section Paths

variable {x : ℝ → X} {k z : X → ℝ} {g v ρ : ℝ → ℝ} {ks w : ℝ}

/-- Almost-everywhere membership in the class (i) graph supplies the exact signed
control premise of the separated-interval theorem in CopySign. -/
theorem ae_eq_signed_one_of_ae_mem_classOneControlGraph {M : ℝ}
    (hk : Continuous k)
    (hz : ∀ t, M < k (x t) → z (x t) ≠ 0) (hx : Continuous x)
    (hv : ∀ᵐ t ∂volume, (x t, v t) ∈ classOneControlGraph K k z M C) :
    ∀ᵐ t ∂volume.restrict ((k ∘ x) ⁻¹' Ioi M),
      v t = if 0 < z (x t) then 1 else -1 := by
  filter_upwards [ae_restrict_of_ae hv, ae_restrict_mem
    ((hk.comp hx).measurable measurableSet_Ioi)] with t ht hm
  change M < k (x t) at hm
  by_cases hp : 0 < z (x t)
  · rw [ite_eq_left hp]
    exact ht.2.1 ⟨hm, hp⟩
  · rw [ite_eq_right hp]
    exact ht.2.2 ⟨hm, lt_of_le_of_ne (le_of_not_gt hp) (hz t hm)⟩

/-- On a connected class (i) interval above the threshold, the lifted path and
almost-everywhere graph membership force one fixed control sign. -/
theorem ae_eq_one_or_ae_eq_neg_one_of_ae_mem_classOneControlGraph {M : ℝ} {I : Set ℝ}
    (hk : Continuous k) (hz : Continuous z) (hx : Continuous x)
    (hI : IsPreconnected I) (hmag : MapsTo (k ∘ x) I (Ioi M))
    (hg : ∀ r ∈ Ioi M, 0 < g r)
    (hcopy : ∀ t, M < k (x t) →
      z (x t) = g (k (x t)) ∨ z (x t) = -g (k (x t)))
    (hv : ∀ᵐ t ∂volume, (x t, v t) ∈ classOneControlGraph K k z M C) :
    (∀ᵐ t ∂volume.restrict I, v t = 1) ∨ (∀ᵐ t ∂volume.restrict I, v t = -1) := by
  refine ae_eq_signed_one_of_copy hI (hz.comp hx).continuousOn hmag hg
    (fun t ht ↦ hcopy t (hmag ht)) (ae_eq_signed_one_of_ae_mem_classOneControlGraph hk ?_ hx hv)
  intro t ht
  rcases hcopy t ht with h | h
  · rw [h]
    exact (hg _ ht).ne'
  · rw [h]
    exact neg_ne_zero.mpr (hg _ ht).ne'

/-- On a connected class (ii) interval in the separated region, almost-everywhere
graph membership gives the uniform deviation bound with one fixed signed center. -/
theorem exists_ae_signed_deviation_of_ae_mem_controlInterval_closure {I : Set ℝ} {b : ℝ}
    (hk : Continuous k) (hz : Continuous z) (hx : Continuous x)
    (hI : IsPreconnected I) (hmag : MapsTo (k ∘ x) I (Ico 0 ks))
    (hg : ∀ r ∈ Ico 0 ks, 0 < g r)
    (hcopy : ∀ t, k (x t) ∈ Ico 0 ks →
      z (x t) = g (k (x t)) ∨ z (x t) = -g (k (x t)))
    (hS : ∀ ⦃y u⦄, (y, u) ∈ S → k y < ks → z y ≠ 0 →
      |u - (if 0 < z y then w else -w)| ≤ b)
    (hv : ∀ᵐ t ∂volume, v t ∈ controlInterval (closure S) (x t)) :
    ∃ a, (a = w ∨ a = -w) ∧
      EqOn (fun t ↦ if 0 < z (x t) then w else -w) (fun _ ↦ a) I ∧
      ∀ᵐ t ∂volume.restrict I, |v t - a| ≤ b := by
  refine exists_ae_control_of_copy (P := fun t a ↦ |v t - a| ≤ b)
    hI (hz.comp hx).continuousOn hmag hg (fun t ht ↦ hcopy t (hmag ht)) ?_
  filter_upwards [ae_restrict_of_ae hv, ae_restrict_mem
    ((hk.comp hx).measurable measurableSet_Ico)] with t ht hm
  have hn : z (x t) ≠ 0 := by
    rcases hcopy t hm with h | h
    · rw [h]
      exact (hg _ hm).ne'
    · rw [h]
      exact neg_ne_zero.mpr (hg _ hm).ne'
  exact signed_abs_sub_le_of_mem_controlInterval_closure hk hz hS hm.2 hn ht

/-- Almost-everywhere membership in the closed and filled class (ii) graph supplies
the deviation and zero-magnitude premises of the tail theorem in CopySign. -/
theorem ae_signed_deviation_of_ae_mem_controlInterval_closure
    (hk : Continuous k) (hz : Continuous z) (hx : Continuous x)
    (hρ : Continuous ρ) (hρ₀ : ρ 0 = 0)
    (hg : ∀ r ∈ Ico 0 ks, 0 < g r)
    (hcopy : ∀ t, k (x t) ∈ Ico 0 ks →
      z (x t) = g (k (x t)) ∨ z (x t) = -g (k (x t)))
    (hS : ∀ ⦃y u⦄, (y, u) ∈ S → k y < ks → z y ≠ 0 →
      |u - (if 0 < z y then w else -w)| ≤ ρ (k y))
    (hv : ∀ᵐ t ∂volume, v t ∈ controlInterval (closure S) (x t)) :
    ∀ᵐ t ∂volume.restrict ((k ∘ x) ⁻¹' Ico 0 ks),
      |v t - (if 0 < z (x t) then w else -w)| ≤ ρ (k (x t)) ∧
        (k (x t) = 0 → v t = if 0 < z (x t) then w else -w) := by
  filter_upwards [ae_restrict_of_ae hv, ae_restrict_mem
    ((hk.comp hx).measurable measurableSet_Ico)] with t ht hm
  have hn : z (x t) ≠ 0 := by
    rcases hcopy t hm with h | h
    · rw [h]
      exact (hg _ hm).ne'
    · rw [h]
      exact neg_ne_zero.mpr (hg _ hm).ne'
  exact signed_deviation_of_mem_controlInterval_closure hk hz hρ hρ₀ hS hm.2 hn ht

/-- A continuous deviation envelope vanishing at zero has the small-magnitude
modulus required by the almost-everywhere tail theorem. -/
theorem control_modulus_of_continuous (hρ : Continuous ρ) (hρ₀ : ρ 0 = 0) :
    ∀ ε > 0, ∃ δ > 0, ∀ r ∈ Ico 0 δ, ρ r ≤ ε := by
  intro ε hε
  have hn : ρ ⁻¹' Iio ε ∈ 𝓝 (0 : ℝ) :=
    (isOpen_Iio.preimage hρ).mem_nhds (show ρ 0 < ε by rwa [hρ₀])
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hn
  refine ⟨δ, hδ, fun r hr ↦ le_of_lt (hball ?_ : ρ r < ε)⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hr.1]
  exact hr.2

end Paths

end NLW
