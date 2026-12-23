module

public import NLW.Acoustic.FinitePhysicalEnergyGronwall
public import NLW.Acoustic.BaseFamilyOuterPrincipal
import all NLW.Acoustic.FiniteNonlinearLocalSolution
import all NLW.Acoustic.FiniteNonlinearTopOrder
import NLW.Acoustic.FinitePhysicalTimeAgreement

/-! # Propagation of the word order along an outgoing evolution

Lemma B.4(ii), continuation of the solution. An evolution whose top word norm stays bounded keeps
every additional word order of its initial data on the same closed interval. This closes the gap
between the classical order `m - 5` of a competing evolution and the order `m - 1` in which its word
norms are estimated.
-/

public section

namespace NLW

open Set
open scoped BigOperators ContDiff Matrix Topology

local notation "X" => OuterTorus × UnitSphere
local notation "Vec" => Fin 6 → ℝ
local notation "Letter" => ShiftedAcousticTangentialLetter

local instance instCompactSpaceUnitSphereBaseFamilyOuterPrefixRegularity :
    CompactSpace UnitSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)

/-- A local evolution can be read at any lower classical order. -/
theorem FiniteAcousticLocalEvolution.lower_order
    {mode : FiniteGraphNormalization} {ε : ℝ} {hε : ε ≠ 0} {α ℓ δ γ J : ℝ} {Ω : ℝ × ℝ}
    {B : ℝ → C(X, FiniteAcousticBackground)} {a b c : ℝ} {k k' : ℕ}
    {g : C(X, Vec)} {G : List Letter → ℝ → C(X, Vec)} {V : ℝ → C(X, Vec)}
    (h : FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B a b c k g G V) (hk : k' ≤ k) :
    FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B a b c k' g G V :=
  ⟨h.1, h.2.1, fun w hw ↦ h.2.2.1 w (hw.trans hk),
    fun t ht w hw ↦ h.2.2.2.1 t ht w (hw.trans_le hk), h.2.2.2.2⟩

/-- Lemma B.4(ii), continuation of the solution: one more word order of the initial data persists as
long as the current top word norm stays bounded. -/
theorem FiniteAcousticLocalEvolution.exists_raise_order
    {mode : FiniteGraphNormalization} {ε : ℝ} {hε : ε ≠ 0} {α ℓ δ γ J : ℝ} {Ω : ℝ × ℝ}
    {B : ℝ → C(X, FiniteAcousticBackground)} {a b c S Q : ℝ} {m : ℕ}
    {g : C(X, Vec)} {G : List Letter → ℝ → C(X, Vec)} {V : ℝ → C(X, Vec)}
    (h : FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B a b c (m - 5) g G V)
    (hm : 12 ≤ m) (hJ : 4 ≤ J) (hab : a < b) (hc : 0 < c)
    (F : ℝ × ((ℝ × ℝ) × Space) → FiniteAcousticBackground) (hF : ContDiff ℝ ∞ F)
    (hB : ∀ (t : ℝ) (θ : ℝ × ℝ) (y : UnitSphere),
      B t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) = F (t, (θ, y)))
    (hS : ∀ t ∈ Icc a b, FiniteAcousticWordBound J m (shiftedAcousticArrayToL2 (G [] t)) S)
    (hg : FiniteAcousticWordBound J (m + 1) (shiftedAcousticArrayToL2 g) Q) :
    ∃ (S' : ℝ) (G' : List Letter → ℝ → C(X, Vec)) (V' : ℝ → C(X, Vec)),
      FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B a b c (m + 1 - 5) g G' V' ∧
      (∀ t ∈ Icc a b,
        FiniteAcousticWordBound J (m + 1) (shiftedAcousticArrayToL2 (G' [] t)) S') ∧
      EqOn (G' []) (G []) (Icc a b) := by
  have haI : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hS₀ : 0 ≤ S := by
    obtain ⟨d, _, hd⟩ := hS a haI
    exact (Real.sqrt_nonneg _).trans hd
  have hBc : Continuous B := (finiteAcousticBackground_regular_of_ambient J B F hF hB).1.continuous
  have hBj : Continuous (fun q : ℝ × X ↦ B q.1 q.2) :=
    ContinuousEval.continuous_eval.comp (hBc.prodMap continuous_id)
  have hGc : ContinuousOn (fun q : ℝ × X ↦ G [] q.1) (Icc a b ×ˢ (univ : Set X)) :=
    (h.2.2.1 [] (Nat.zero_le _)).comp continuousOn_fst (fun _ hq ↦ (mem_prod.mp hq).1)
  have hGj : ContinuousOn (fun q : ℝ × X ↦ G [] q.1 q.2) (Icc a b ×ˢ (univ : Set X)) :=
    ContinuousEval.continuous_eval.comp_continuousOn (hGc.prodMk continuousOn_snd)
  let K : Set FiniteAcousticPoint :=
    (fun q : ℝ × X ↦ (B q.1 q.2, G [] q.1 q.2)) '' (Icc a b ×ˢ (univ : Set X))
  have hK : IsCompact K :=
    (isCompact_Icc.prod isCompact_univ).image_of_continuousOn (hBj.continuousOn.prodMk hGj)
  have hKU : K ⊆ finiteAcousticPointDomain mode ε α ℓ γ := by
    rintro _ ⟨⟨t, x⟩, ⟨ht, -⟩, rfl⟩
    exact ((h.2.2.2.2 t ht).2 x).1
  have hMass : ∀ p ∈ K, ∀ z : Vec, c * (∑ i, z i ^ 2) ≤
      z ⬝ᵥ (Matrix.of (finiteAcousticPointCoefficients mode ε α ℓ δ γ p).1 *ᵥ z) := by
    rintro _ ⟨⟨t, x⟩, ⟨ht, -⟩, rfl⟩ z
    exact h.pointMass ht x z
  have hInitial (x : X) : (B a x, g x) ∈ K := ⟨(a, x), ⟨haI, mem_univ _⟩, by simp only [h.1]⟩
  have hk : 1 ≤ m - 5 := by omega
  have hagree {b' c' : ℝ} (hab' : a < b') (hb' : b' ≤ b)
      {G' : List Letter → ℝ → C(X, Vec)} {V' : ℝ → C(X, Vec)}
      (h' : FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B a b' c' (m + 1 - 5) g G' V') :
      EqOn (G' []) (G []) (Icc a b') := by
    have he := (FiniteAcousticLocalEvolution.agree_initial mode hε α ℓ δ γ J Ω
      (lt_min hab hab') hc hk F hF hB h (h'.lower_order (by omega))).1 [] (Nat.zero_le _)
    rw [min_eq_right hb'] at he
    exact he.symm
  obtain ⟨S', G', V', h', hS'⟩ := exists_finiteAcousticNonlinearEvolution_of_lowerWordBound
    (m + 1) (by omega) mode hε α ℓ δ γ Ω hJ B F hF hB hab g hg hc hS₀ hK hKU hInitial hMass
    (by
      intro b' hab' hb' G' V' h' _ t ht
      have he := hagree hab' hb' h' ht
      have htI : t ∈ Icc a b := ⟨ht.1, ht.2.trans hb'⟩
      refine ⟨fun x ↦ ⟨(t, x), ⟨htI, mem_univ _⟩, by simp only [he]⟩, ?_⟩
      rw [he, Nat.add_sub_cancel]
      exact hS t htI)
  exact ⟨S', G', V', h', fun t ht ↦ (hS' t ht).1, hagree hab le_rfl h'⟩

/-- Lemma B.4(ii), continuation of the solution: an evolution with a bounded top word norm and
initial data with all word orders bounded agrees with evolutions of every larger classical order on
the same closed interval. -/
theorem FiniteAcousticLocalEvolution.exists_all_orders
    {mode : FiniteGraphNormalization} {ε : ℝ} {hε : ε ≠ 0} {α ℓ δ γ J : ℝ} {Ω : ℝ × ℝ}
    {B : ℝ → C(X, FiniteAcousticBackground)} {a b c S : ℝ} {m : ℕ}
    {g : C(X, Vec)} {G : List Letter → ℝ → C(X, Vec)} {V : ℝ → C(X, Vec)}
    (h : FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B a b c (m - 5) g G V)
    (hm : 12 ≤ m) (hJ : 4 ≤ J) (hab : a < b) (hc : 0 < c)
    (F : ℝ × ((ℝ × ℝ) × Space) → FiniteAcousticBackground) (hF : ContDiff ℝ ∞ F)
    (hB : ∀ (t : ℝ) (θ : ℝ × ℝ) (y : UnitSphere),
      B t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) = F (t, (θ, y)))
    (hS : ∀ t ∈ Icc a b, FiniteAcousticWordBound J m (shiftedAcousticArrayToL2 (G [] t)) S)
    (hg : ∀ M : ℕ, ∃ Q : ℝ, FiniteAcousticWordBound J M (shiftedAcousticArrayToL2 g) Q)
    (n : ℕ) :
    ∃ (S' : ℝ) (G' : List Letter → ℝ → C(X, Vec)) (V' : ℝ → C(X, Vec)),
      FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B a b c (m + n - 5) g G' V' ∧
      (∀ t ∈ Icc a b,
        FiniteAcousticWordBound J (m + n) (shiftedAcousticArrayToL2 (G' [] t)) S') ∧
      EqOn (G' []) (G []) (Icc a b) := by
  induction n with
  | zero => exact ⟨S, G, V, h, hS, fun _ _ ↦ rfl⟩
  | succ n ih =>
    obtain ⟨S₁, G₁, V₁, h₁, hS₁, he₁⟩ := ih
    obtain ⟨Q, hQ⟩ := hg (m + n + 1)
    obtain ⟨S₂, G₂, V₂, h₂, hS₂, he₂⟩ :=
      h₁.exists_raise_order (by omega) hJ hab hc F hF hB hS₁ hQ
    exact ⟨S₂, G₂, V₂, h₂, hS₂, he₂.trans he₁⟩

end NLW
