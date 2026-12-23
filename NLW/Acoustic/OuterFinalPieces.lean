module

public import NLW.Acoustic.OuterFinalRefs
public import NLW.Acoustic.OuterExactPieces
import all NLW.Acoustic.OuterDampingAmbient
import all NLW.Acoustic.OuterExactGraph
import all NLW.Acoustic.FinitePhysicalTensorSolution
import NLW.Acoustic.OuterExactModelClose
import NLW.Acoustic.OuterExactOutgoing
import all NLW.Acoustic.OuterExactPartition
import NLW.Acoustic.OuterExactWords
import NLW.Acoustic.OuterFinalHeight
import NLW.Acoustic.OuterFinalPrimitive
import NLW.Acoustic.OuterFinalWords
import NLW.Acoustic.OuterChartRefHeight
import NLW.Acoustic.OuterExactQuietHeight
import NLW.Acoustic.OuterSlowPieces
import NLW.Acoustic.SeedTaperFamily
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The pieces of the outgoing comparison for the actual histories

Section 6.3 ((6.9) beyond `s₀`). For an actual inward history with its traces and a transition
layer, the chart solutions which start from the layer, a slow solution between the packets and the
graphs of (4.8) have all properties of `OuterExactOutgoingPieces`, apart from the comparison of the
two solutions on the overlaps.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Phys" => AcousticPhysicalSectionPoint
local notation "MixedLetter" => AcousticMixedLetter

/-- The point bounds through a smaller order. -/
private theorem pointBounds_order {mode : FiniteGraphNormalization} {M M' : ℕ} {C m Λ lam tau θ r σ s₀ Ctr ε α ℓ J : ℝ}
    {Ω : Angles} {b : List MixedLetter → FiniteAcousticBackground}
    (h : OuterExactPointBounds mode M C m Λ lam tau θ r σ s₀ Ctr ε α ℓ J Ω b) (hM : M' ≤ M) :
    OuterExactPointBounds mode M' C m Λ lam tau θ r σ s₀ Ctr ε α ℓ J Ω b :=
  { h with
    background_le := fun p hp ↦ h.background_le p (hp.trans hM)
    mass := fun p h₀ hp ↦ h.mass p h₀ (hp.trans hM)
    flux := fun j p h₀ hp ↦ h.flux j p h₀ (hp.trans hM)
    reaction := fun p hp ↦ h.reaction p (hp.trans hM)
    residual := fun p hp ↦ h.residual p (hp.trans hM)
    derivative_le := fun v u hv hu i hi ↦ h.derivative_le v u hv hu i (hi.trans (Nat.succ_le_succ hM)) }

/-- The slow bounds through a smaller order. -/
private theorem slowBounds_order {ε Γ c₀ C R₀ J a b : ℝ} {n n' : ℕ} {D : Set UnitSphere} {V P : ℝ × Space → ℝ}
    (h : OuterSlowBounds ε Γ c₀ C R₀ J a b n D V P) (hn : n' ≤ n) : OuterSlowBounds ε Γ c₀ C R₀ J a b n' D V P :=
  { h with
    velocity_word_le := fun w h₀ hw ↦ h.velocity_word_le w h₀ (hw.trans hn)
    potential_word_le := fun w h₀ hw ↦ h.potential_word_le w h₀ (hw.trans hn)
    mixed_le := fun j w h₀ hw ↦ h.mixed_le j w h₀ (hw.trans hn)
    mass_mixed_le := fun j w h₀ hw ↦ h.mass_mixed_le j w h₀ (hw.trans hn) }

/-- A flat height on the sphere for `0 < s < 3 / 2` is flat up to the end `s = 3 / 2`. The two heights are equal on the sphere. -/
private theorem flat_of_sphere {ε c₀ J : ℝ} {n A : ℕ} {h h' : Phys → ℝ} (hh : ContDiff ℝ ∞ h) (hhp : AcousticPhysicalPeriodic h)
    (hh' : ContDiff ℝ ∞ h') (hhp' : AcousticPhysicalPeriodic h') (heq : ∀ t ∈ Ioo (0 : ℝ) (3 / 2), ∀ (θ : Angles) (y : UnitSphere),
      h (t, (θ, (y : Space))) = h' (t, (θ, (y : Space)))) {θ : Angles} {y : UnitSphere}
    (hflat : ∀ t ∈ Ioo (0 : ℝ) (3 / 2), OuterChartRefFlatHeight ε c₀ J n A h' t θ y) {t : ℝ} (ht₀ : 0 < t) (ht : t ≤ 3 / 2) :
    OuterChartRefFlatHeight ε c₀ J n A h t θ y := by
  intro w hw
  let g : Phys → ℝ := fun z ↦ h z - (1 - z.1 + ε ^ 2 * c₀)
  have hg : ContDiff ℝ ∞ g := hh.sub ((contDiff_const.sub contDiff_fst).add contDiff_const)
  have hg' : ContDiff ℝ ∞ fun z : Phys ↦ h' z - (1 - z.1 + ε ^ 2 * c₀) :=
    hh'.sub ((contDiff_const.sub contDiff_fst).add contDiff_const)
  have hle : ContDiff ℝ (n : ℕ) g := hg.of_le (by exact_mod_cast le_top)
  have hle' : ContDiff ℝ (n : ℕ) fun z : Phys ↦ h' z - (1 - z.1 + ε ^ 2 * c₀) := hg'.of_le (by exact_mod_cast le_top)
  have hsub : Ioo (0 : ℝ) (3 / 2) ⊆ {t | |dampingAmbientWord J g w (t, (θ, (y : Space)))| ≤ ε ^ A} := by
    intro s hs
    have hzero : ∀ᶠ p : ℝ × UnitSphere in 𝓝 (s, y), ∀ θ : Angles, h (p.1, (θ, (p.2 : Space))) - h' (p.1, (θ, (p.2 : Space))) = 0 :=
      (continuous_fst.continuousAt.eventually (Ioo_mem_nhds hs.1 hs.2)).mono fun p hp θ ↦ sub_eq_zero.mpr (heq p.1 hp θ p.2)
    have hper : AcousticPhysicalPeriodic (fun z ↦ h z - h' z) := fun i z ↦ congrArg₂ (· - ·) (hhp i z) (hhp' i z)
    have h₁ := (outerExactWord_eq_zero_of_sphere (J := J) (n := n) ((hh.sub hh').of_le (by exact_mod_cast le_top))
      (outerExact_dampingPeriodic hper) hzero w hw).self_of_nhds θ
    have h₂ : (fun z : Phys ↦ h z - h' z) = fun z ↦ g z - (h' z - (1 - z.1 + ε ^ 2 * c₀)) := funext fun z ↦ by simp only [g]; ring
    rw [h₂, dampingAmbientWord_sub J hle hle' w hw] at h₁
    have h₃ := hflat s hs w hw
    rwa [← sub_eq_zero.mp h₁] at h₃
  have hf : Continuous fun t : ℝ ↦ |dampingAmbientWord J g w (t, (θ, (y : Space)))| :=
    ((contDiff_outerExactWord hg w).continuous.comp (continuous_id.prodMk continuous_const)).abs
  have hcl := closure_minimal hsub (isClosed_le hf continuous_const)
  rw [closure_Ioo (by norm_num)] at hcl
  exact hcl ⟨ht₀.le, ht⟩

/-- The graph height is smooth and periodic if its parts are. -/
private theorem graphHeight_regular (ε c₀ : ℝ) {Q : Phys → ℝ} {Hs : Angles × Space → ℝ} {e : Phys → ℝ} (hQ : ContDiff ℝ ∞ Q)
    (hQp : AcousticPhysicalPeriodic Q) (hH : ContDiff ℝ ∞ Hs) (hHp : AcousticPhysicalPeriodic fun z : Phys ↦ Hs z.2)
    (he : ContDiff ℝ ∞ e) (hep : AcousticPhysicalPeriodic e) :
    ContDiff ℝ ∞ (outerExactGraphHeight ε c₀ Q Hs e) ∧ AcousticPhysicalPeriodic (outerExactGraphHeight ε c₀ Q Hs e) := by
  refine ⟨(contDiff_baseFamilyOuterHeight ε c₀ hQ hH).sub (contDiff_const.mul
    (((contDiff_outerExactGraphCutoff ε).comp contDiff_fst).mul he)), fun i z ↦ ?_⟩
  have h₁ : (z + acousticPhysicalAnglePeriod i).1 = z.1 := add_zero _
  have h₂ : Hs (z + acousticPhysicalAnglePeriod i).2 = Hs z.2 := hHp i z
  simp only [outerExactGraphHeight, baseFamilyOuterHeight, h₁, h₂, hQp i z, hep i z]

/-- Finitely many exponents and thresholds of the flat graphs in the caps of the net. -/
private theorem exists_flatGraph_net {n₀ : ℕ} {pole : Fin n₀ → UnitSphere} {ρ : Fin n₀ → Space → UnitSphere}
    (hnet : OuterExactNet pole ρ) (Ω : Angles) (M N : ℕ) {q : ℕ} (hq : 1 ≤ q) :
    ∃ N' : ℕ, ∃ ε₀ > (0 : ℝ), ∀ {ε c₀ J t : ℝ} {h : Phys → ℝ} {θ : Angles} {y : UnitSphere} (i), 0 < ε → ε < ε₀ → ε ≤ 1 →
      (ε ^ N')⁻¹ ≤ J → |ε ^ 2 * c₀| ≤ 1 → 0 ≤ t → t ≤ 2 → ContDiff ℝ ∞ h →
      (∀ x, fderiv ℝ h x (1, (0, 0), 0) ≠ 0) → OuterChartRefFlatHeight ε c₀ J (M + 2) N' h t θ (ρ i (y : Space)) →
      OuterExactFlatGraph ε J c₀ Ω h M N q (pole i) (ρ i) t θ y := by
  choose N₁ e₁ he₁ h₁ using fun i ↦ exists_outerExactFlatGraph_of_flatHeight (hnet.smooth i) (hnet.mem i) Ω M N hq
  have hle (i) : N₁ i ≤ ∑ j, N₁ j := Finset.single_le_sum (f := N₁) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  obtain ⟨e, he, hee⟩ : ∃ e > (0 : ℝ), ∀ i, e ≤ e₁ i := by
    rcases Nat.eq_zero_or_pos n₀ with rfl | hn
    · exact ⟨1, one_pos, fun i ↦ i.elim0⟩
    · have : Nonempty (Fin n₀) := ⟨⟨0, hn⟩⟩
      obtain ⟨i, hi⟩ := Finite.exists_min e₁
      exact ⟨e₁ i, he₁ i, hi⟩
  refine ⟨∑ j, N₁ j, e, he, fun {ε c₀ J t h θ y} i hε hε₀ hε₁ hJ hc ht₀ ht₂ hh hrate hflat ↦ ?_⟩
  exact h₁ i hε (hε₀.trans_le (hee i)) ((inv_anti₀ (pow_pos hε _) (pow_le_pow_of_le_one hε.le hε₁ (hle i))).trans hJ)
    hc ht₀ ht₂ hh hrate (hflat.mono hε.le hε₁ le_rfl (hle i))

/-- **The pieces of the outgoing comparison for the actual histories.** The order of the constants: `N` and `Λ`; the bound `η₀` of the extension of the outgoing profile; the net of caps, the order `M` of the comparison, the order `m ≥ M + 9` of the
control and the constant `K` of the outgoing solutions; a lower bound for `R₀ = n + 2`; the constants `Cc`, `Cr`, `C₁`, `q₁`, `p₀`; the start `1 ≤ Rs < R₀` and the constant
`C₀` of the slow solution and the constant `c₀` of the graphs; the exponents `q`, `p` of the polynomial bounds; the accuracies `Hr`, `Nf`; and `Nj`. Then follow a history with `d ≥ 600`, its traces
with constant `c₀`, a transition layer from which exact outgoing solutions start with the constant `K`, one family `I` of outgoing data on the charts, and an extension `η ≤ η₀` of the outgoing profile; and then the bound for `ε`.

For every smaller `ε`, every height as in `OuterFinalRefs` and every slow solution on `[ε² Rs, 3 / 2 + ε²]` over the directions `outerFinalWide` with bounds through order `M + 4`, there are
a slow reference `Gs` equal to the slow potential near these directions and chart references `Gl`; and whenever these satisfy `OuterExactOverlapData` on the overlaps, for any
accuracy `A₀`, they have all properties `OuterExactOutgoingPieces` on `[ε² R₀, 3 / 2]`, with the disks of scale `d / 6` about the packets and the lower bound `s / 12` of the time matrix. -/
theorem exists_outerFinal_pieces {N Λ : ℕ} (hN' : 56033280 ≤ N) (hΛ : 4 ≤ Λ) : ∃ η₀ > (0 : ℝ), ∀ {n₀ : ℕ} {pole : Fin n₀ → UnitSphere}
    {ρ : Fin n₀ → Space → UnitSphere}, OuterExactNet pole ρ → ∀ {M m : ℕ}, M + 9 ≤ m → ∀ {K : ℝ}, 0 ≤ K →
    ∃ Rm ≥ (1 : ℝ), ∀ n, Rm ≤ outerChartStart n → ∃ Cc ≥ (0 : ℝ), ∃ Cr ≥ (1 : ℝ), ∃ C₁ ≥ (0 : ℝ), ∃ q₁ p₀ : ℕ,
      ∀ {Rs C₀ : ℝ}, 0 ≤ C₀ → 1 ≤ Rs → Rs < outerChartStart n → ∀ c₀ : ℝ, ∀ q : ℕ, q₁ + 1 ≤ q → 3 * (M + 2) + 7 ≤ q →
      ∀ p ≥ p₀, ∀ Hr Nf : ℕ, ∃ Nj : ℕ,
      ∀ {hN : 0 < N} {aStar d : ℝ} {r : ℕ} {H : SeedTaperHistory hN hΛ aStar d r} {T : SeedTaperTraces H.family.atlas}, 600 ≤ d →
      T.inward = H.potential → T.outgoing = H.family.outgoing → H.OuterChartShiftLE T.shift → T.shift = c₀ → H.OuterExactQuietTraces T 0 →
      ∀ {J₀ : ℕ} (D : OuterChartLayer T J₀ n), OuterChartLayerMatchedInput N Λ (outerChartPacketEnvelope H.family) H.outerChartMean H.outerChartIndex
        H.outerChartRadiusOf (seedTaperEll N Λ aStar) m K D → ∃ ε₂ > (0 : ℝ), ∃ I : H.OuterChartPackets → OuterChartInput,
      OuterChartLayerInput H.family.atlas (outerChartPacketEnvelope H.family) H.outerChartMean H.outerChartIndex H.outerChartRadiusOf
        (seedTaperEll N Λ aStar) ε₂ I ∧ ∀ {η : ℝ} (hη : 0 < η), η ≤ η₀ → ∃ ε₁ > (0 : ℝ), ∀ u : H.Index, u.eps ≤ ε₁ →
      ∀ {J : ℝ} {Hs : Angles × Space → ℝ} {e height : Phys → ℝ}, u.eps * J = u.radius → (u.eps ^ Nj)⁻¹ ≤ J → |u.alpha| ≤ u.eps ^ Nj →
      ContDiff ℝ ∞ Hs → AcousticPhysicalPeriodic (fun z : Phys ↦ Hs z.2) → SeedTaperHistory.OuterExactQuietLink T u Hs → ContDiff ℝ ∞ e → AcousticPhysicalPeriodic e →
      ContDiff ℝ ∞ height → AcousticPhysicalPeriodic height → (∀ x, fderiv ℝ height x (1, (0, 0), 0) < 0) →
      (∀ t ∈ Ioo (0 : ℝ) (3 / 2), ∀ (θ : Angles) (y : UnitSphere), height (t, (θ, (y : Space))) =
        outerExactGraphHeight u.eps T.shift (outerGlobalPrimitive (H.packet u) u.eps η hη) Hs e (t, (θ, (y : Space)))) →
      ∀ {Γ : ℝ} {k : ℕ} {Ds : Set UnitSphere} {Ri Gi : Space → ℝ} {V P : ℝ × Space → ℝ},
      OuterSlowSolution u.eps T.shift (seedTaperEll N Λ aStar) u.radius (u.eps ^ 2 * Rs) (3 / 2 + u.eps ^ 2) k Ds Ri Gi V P →
      OuterSlowBounds u.eps Γ T.shift C₀ Rs u.radius (u.eps ^ 2 * Rs) (3 / 2 + u.eps ^ 2) (M + 4) Ds V P →
      M + 5 ≤ k → IsOpen Ds → (H.packet u).outerFinalWide ⊆ Ds →
      (∀ y ∈ (H.packet u).outerFinalWide, |Gi (y : Space)| ≤ (u.eps ^ (3 * (M + 4)))⁻¹) →
      ∃ (Gs : Phys → ℝ) (Gl : Fin (H.packet u).count → Phys → ℝ),
        H.OuterFinalRefs D I (seedTaperEll N Λ aStar) K C₁ Rs C₀ Γ m (M + 2) q₁ u J height Gs Gl ∧
        (∀ κ, roundSlowPacketTime u.eps T.shift κ ∈ Ioo (u.eps ^ 2 * Rs) (3 / 2 + u.eps ^ 2) → ∀ y ∈ (H.packet u).outerFinalWide,
          ∀ᶠ x : ℝ × Space in 𝓝 (κ, (y : Space)), Gs (x.1, (0, x.2)) = P (roundSlowPacketTime u.eps T.shift x.1, x.2)) ∧
        ∀ {Λo : ℝ} {A₀ : ℕ}, (∀ (i : (H.packet u).OuterFinalIndex) (y : UnitSphere),
          (y : Space) ∈ tsupport (outerExactPartition (u.eps * J) (d / 6) (H.packet u).outerFinalCenter (some i)) →
          (y : Space) ∈ tsupport (outerExactPartition (u.eps * J) (d / 6) (H.packet u).outerFinalCenter none) →
            OuterExactOverlapData u.eps J (u.eps ^ 2 * seedTaperEll N Λ aStar) Λo (u.eps ^ 2 * outerChartStart n) (3 / 2) (u.eps ^ A₀)
              q (M + 4) (outerGlobalClock N) height Gs (Gl i.1) y) →
          OuterExactOutgoingPieces pole ρ M q p Hr Nf A₀ k C₀ Cc Cr (1 / 12) Λo u.eps u.alpha (seedTaperEll N Λ aStar) T.shift J (d / 6)
            (u.eps ^ 2 * Rs) (3 / 2 + u.eps ^ 2) (u.eps ^ 2 * outerChartStart n) (3 / 2) (u.eps ^ 2 * outerChartStart n / 2) Γ Rs
              (outerGlobalClock N) height (H.packet u).outerFinalCenter Ds Ri Gi V P Gs (fun i ↦ Gl i.1) := by
  have hNl : 2457600 ≤ N := by omega
  obtain ⟨η₂, hη₂, hquiet⟩ := exists_outerExactQuiet_flatHeight (N := N) (Λ := Λ) (by omega) hΛ
  obtain ⟨η₁, hη₁, hadm₁⟩ := exists_outerGlobalCapAdmissible hNl (by omega : 0 < Λ)
  refine ⟨min η₁ η₂, lt_min hη₁ hη₂, fun {n₀ pole ρ} hnet {M m} hm {K} hK ↦ ?_⟩
  obtain ⟨Rm, hRm, hchart⟩ := exists_outerChartRef_matched_input hNl hΛ hnet (M := M + 2) (m := m) (by omega) hK
  refine ⟨Rm, hRm, fun n hn ↦ ?_⟩
  obtain ⟨Cc, hCc, Cr, hCr, C₁, hC₁, q₁, p₀, hchart⟩ := hchart n hn
  refine ⟨Cc, hCc, Cr, hCr, C₁, hC₁, q₁, p₀, fun {Rs C₀} hC₀ hRs hRsn c₀ q hq₁ hq₂ p hp Hr Nf ↦ ?_⟩
  obtain ⟨Nc, hchart⟩ := hchart p hp Hr
  obtain ⟨Nf', e₁, he₁, hflat⟩ := exists_flatGraph_net hnet (outerGlobalClock N) M Nf (q := q) (by omega)
  obtain ⟨Kw, hKw, hword⟩ := SeedTaperHistory.exists_outerFinal_height_word hNl (M + 2) C₁
  have hslow := eventually_exists_outerSlow_pieces hnet (outerGlobalClock N) (M + 2) Nf q hq₂ c₀ hC₀ hRs hRsn
  have hR₂ := two_le_outerChartStart n
  have hR₀ : 0 < outerChartStart n := by linarith only [hR₂]
  obtain ⟨e₂, he₂, hslow⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hslow
  have he₂ : (0 : ℝ) < e₂ := he₂
  refine ⟨Nc + Nf' + (Nf + 7), ?_⟩
  intro hN aStar d r H T hd hin hout hshift hc₀ hq D₀ D hmatch
  have hℓ₀ : 0 ≤ |seedTaperEll N Λ aStar| := abs_nonneg _
  obtain ⟨e₃, he₃, I, hI, hchart⟩ := hchart hin hout hshift D hmatch
  refine ⟨e₃, he₃, I, hI, fun {η} hη hηη₀ ↦ ?_⟩
  obtain ⟨e₄, he₄, hquiet⟩ := hquiet H (by linarith only [hd]) 0 T hq (M + 6) (Nf' + (Nf + 7))
  let S := 1 + |c₀| + |seedTaperEll N Λ aStar| + outerChartStart n + Kw
  have hS : 1 ≤ S := by
    have := abs_nonneg c₀
    simp only [S]
    linarith only [this, hℓ₀, hR₀, hKw]
  refine ⟨min (min (e₁ / 2) (e₂ / 2)) (min (min e₃ e₄) S⁻¹), by positivity, ?_⟩
  intro u hu J Hs e height hJ hJN hα hHs hHp hlink he hep hh hhp hrate heq Γ k Ds Ri Gi V P hsol hbd hk hDs hKD hGi
  have hu₁ := hu.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hu₂ := hu.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hu₃ := hu.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hu₄ := hu.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hu₅ := hu.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hε := u.eps_pos
  have hε₁ : u.eps ≤ 1 := (H.scales u).eps_le_one
  have hrate' : ∀ x, fderiv ℝ height x (1, (0, 0), 0) ≠ 0 := fun x ↦ (hrate x).ne
  have hr₁ := (H.packet u).radius_ge_one
  have hr₀ : 0 < u.radius := zero_lt_one.trans_le hr₁
  -- Small numbers.
  have hεS : u.eps * S ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hu₅ (zero_le_one.trans hS)
    rwa [inv_mul_cancel₀ (by linarith only [hS])] at this
  have hsmall {x : ℝ} (hx₀ : 0 ≤ x) (hx : x ≤ S) : u.eps ^ 2 * x ≤ 1 := by
    have h₁ : u.eps ^ 2 ≤ u.eps := pow_le_of_le_one hε.le hε₁ two_ne_zero
    exact (mul_le_mul h₁ hx hx₀ hε.le).trans hεS
  have hab₀ := abs_nonneg c₀
  have hR₀ε : u.eps ^ 2 * outerChartStart n ≤ 1 := hsmall hR₀.le (by simp only [S]; linarith only [hab₀, hℓ₀, hKw])
  have hc₀ε : |u.eps ^ 2 * T.shift| ≤ 1 := by
    rw [abs_mul, abs_of_pos (pow_pos hε 2), hc₀]
    exact hsmall hab₀ (by simp only [S]; linarith only [hℓ₀, hR₀, hKw])
  have hℓε : |u.eps ^ 2 * seedTaperEll N Λ aStar| ≤ 1 := by
    rw [abs_mul, abs_of_pos (pow_pos hε 2)]
    exact hsmall hℓ₀ (by simp only [S]; linarith only [hab₀, hR₀, hKw])
  have hKwε : u.eps * Kw ≤ 1 := (mul_le_mul_of_nonneg_left (by simp only [S]; linarith only [hab₀, hℓ₀, hR₀] : Kw ≤ S) hε.le).trans hεS
  have hpow {i j : ℕ} (h : i ≤ j) : u.eps ^ j ≤ u.eps ^ i := pow_le_pow_of_le_one hε.le hε₁ h
  have hinv {i j : ℕ} (h : i ≤ j) : (u.eps ^ i)⁻¹ ≤ (u.eps ^ j)⁻¹ := inv_anti₀ (pow_pos hε _) (hpow h)
  have hJ₁ : 1 ≤ J := ((one_le_inv₀ (pow_pos hε _)).mpr (pow_le_one₀ hε.le hε₁)).trans hJN
  have hstart₀ : 0 < u.eps ^ 2 * outerChartStart n := mul_pos (pow_pos hε 2) hR₀
  have hadm : OuterGlobalCapAdmissible N Λ η := fun lam hlam hr i κ hκ y φ ↦ hadm₁ lam hlam hr i κ
    (hκ.trans_le (by linarith only [hηη₀.trans (min_le_left η₁ η₂)])) y φ
  have hrc : ∀ y ∈ outerExactSlowSet (u.eps * J) (d / 6) (H.packet u).outerFinalCenter, y ∈ (H.packet u).outerFinalWide := by
    intro y hy
    rw [hJ] at hy
    exact (H.packet u).outerFinal_far_subset_wide ((H.packet u).outerFinal_slowSet_subset (by linarith only [hd]) hy)
  -- The graphs are simple over the wide set.
  obtain ⟨hgh, hghp⟩ := graphHeight_regular u.eps T.shift (contDiff_outerGlobalPrimitive (H.packet u) hη hadm (by omega) (by omega) u.eps)
    (acousticPhysicalPeriodic_outerGlobalPrimitive (H.packet u) hη hadm (by omega) (by omega) u.eps) hHs hHp he hep
  have hfl₀ (t : ℝ) (ht₀ : 0 < t) (ht : t ≤ 3 / 2) (θ : Angles) (y : UnitSphere)
      (hy : y ∈ (H.packet u).outerFinalWide) : OuterChartRefFlatHeight u.eps T.shift J (M + 6) (Nf' + (Nf + 7)) height t θ y :=
    flat_of_sphere hh hhp hgh hghp heq (fun s hs ↦ hquiet u J hu₄ hJ hη (hηη₀.trans (min_le_right _ _)) T.shift hHs hHp hlink he y
      ((H.packet u).outerFinal_wide_dist (by linarith only [hd]) hy) s θ (Or.inl hs.1)) ht₀ ht
  have hfl (t : ℝ) (ht : t ∈ Icc (u.eps ^ 2 * outerChartStart n) (3 / 2)) (θ : Angles) (y : UnitSphere)
      (hy : y ∈ (H.packet u).outerFinalWide) : OuterChartRefFlatHeight u.eps T.shift J (M + 6) (Nf' + (Nf + 7)) height t θ y :=
    hfl₀ t (hstart₀.trans_le ht.1) ht.2 θ y hy
  -- The slow reference.
  rw [← hJ] at hsol hbd
  subst hc₀
  obtain ⟨-, hst, hvone, Gs, hGs, hGsp, hGsa, hGse, hGsw⟩ := hslow ⟨hε, by linarith only [hu₂, he₂]⟩ (K := (H.packet u).outerFinalWide)
    ((hinv (by omega)).trans hJN) hsol hbd (by omega) hDs (H.packet u).outerFinal_isClosed_wide hKD hGi hh hrate'
    (fun t ht θ y hy ↦ (hfl t ht θ y hy).mono hε.le hε₁ (by omega) (by omega))
  -- The chart references.
  have hchart₁ (l : Fin (H.packet u).count) := hchart u hu₃ (α := u.alpha) (J := J) (s₀ := u.eps ^ 2 * outerChartStart n / 2) hη hJ
    ((hinv (by omega)).trans hJN) (hα.trans (hpow (by omega))) hℓε le_rfl hlink hh hhp hrate'
    (fun t ht θ y ↦ heq t ⟨hstart₀.trans ht.1, ht.2⟩ θ y) l
  have hchart₂ (l : Fin (H.packet u).count) : ∃ Gl : Phys → ℝ, H.OuterFinalChart D I (seedTaperEll N Λ aStar) K C₁ J m (M + 2) q₁ u l Gl ∧
      ContDiff ℝ ∞ Gl ∧ AcousticPhysicalPeriodic Gl ∧
      ∀ {κ : Type} [Fintype κ] {R : ℝ} {cen : κ → UnitSphere} {k : κ}, 0 < R →
        u.radius * ‖(cen k : Space) - (H.packet u).centers l‖ + 2 * R ≤ 2 * u.packetScale →
        ∀ i, ∀ t ∈ Icc (u.eps ^ 2 * outerChartStart n) (3 / 2), ∀ (θ : Angles) (y : UnitSphere),
          (ρ i y : Space) ∈ tsupport (outerExactPartition (u.eps * J) R cen (some k)) →
            OuterExactPointBounds .outgoing (M + 2) Cc (1 / 12 * t) (u.eps ^ p)⁻¹ (u.eps ^ (1 / 2 : ℝ))
              (u.eps ^ (9 / 4 : ℝ)) u.eps (u.eps ^ p) (u.eps ^ Hr) (u.eps ^ 2 * outerChartStart n / 2) Cr u.eps u.alpha
                (u.eps ^ 2 * seedTaperEll N Λ aStar) J (outerGlobalClock N)
                (outerExactCapWord .outgoing u.eps J (outerGlobalClock N) height Gl (pole i) (ρ i) (t, (θ, (y : Space)))) := by
    obtain ⟨C, Q, O, G, w₀, g₀, W, w, p, g, hCQ, hsol', hg₀, hg, hgp, hnear, hGl, hGlp, hb⟩ := hchart₁ l
    exact ⟨_, ⟨C, Q, O, G, w₀, g₀, W, w, p, g, hCQ, hsol', hg₀, hg, hgp, hnear, rfl⟩, hGl, hGlp, hb⟩
  choose Gl hGl hGls hGlp hGlb using hchart₂
  refine ⟨Gs, Gl, ?_, hGse, fun {Λo A₀} hover ↦ ?_⟩
  · refine
      { radius := hJ
        height_smooth := hh
        height_periodic := hhp
        height_rate := hrate
        height_eq := ⟨η, hη, Hs, e, hHs, hHp, hlink, he, heq⟩
        height_simple := fun t ht₀ ht θ y hy ↦ (hfl₀ t ht₀ ht θ y hy [] (Nat.zero_le _)).trans (hpow (by omega))
        slow := ?_
        chart := hGl }
    rw [hJ] at hsol hbd
    exact ⟨⟨k, Ds, Ri, Gi, V, P, hsol, hbd, by omega, hDs, hKD, hGi, hGse⟩, hGs, hGsp, hGsa⟩
  -- The words of the height.
  have hd₆ : 0 < d / 6 := by linarith only [hd]
  have hhalf : u.eps * 2 ≤ 1 := (mul_le_mul_of_nonneg_left (by simp only [S]; linarith only [abs_nonneg T.shift, hℓ₀, hR₂, hKw] : (2 : ℝ) ≤ S) hε.le).trans hεS
  have hdisk (i : (H.packet u).OuterFinalIndex) (y : UnitSphere)
      (hy : (y : Space) ∈ tsupport (outerExactPartition u.radius (d / 6) (H.packet u).outerFinalCenter (some i))) :
      u.radius * ‖(y : Space) - (H.packet u).centers i.1‖ ≤ 2 * u.packetScale := by
    have h₁ : u.radius * ‖(y : Space) - (H.packet u).outerFinalCenter i‖ ≤ 2 * (d / 6) := outerExactDisk_support hd₆ hy
    have h₂ := H.outerFinal_disk_le (by linarith only [hd]) u i
    have h₃ := mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub (y : Space) ((H.packet u).outerFinalCenter i : Space)
      ((H.packet u).centers i.1)) hr₀.le
    linarith only [h₁, h₂, h₃]
  have hhw : ∀ v : List MixedLetter, 0 < v.length → v.length ≤ M + 4 → ∀ t ∈ Icc (u.eps ^ 2 * outerChartStart n) (3 / 2), ∀ (θ : Angles)
      (y : UnitSphere), ‖dampingAmbientWord J height v (t, (θ, (y : Space)))‖ ≤ (u.eps ^ q)⁻¹ := by
    intro v hv₀ hv t ht θ y
    rw [Real.norm_eq_abs]
    rcases (H.packet u).outerFinal_cover y with hy | ⟨i, hy⟩
    · have h₁ := outerFinal_height_word_flat (hfl t ht θ y (hrc y (by rwa [hJ]))) hh hε.le hε₁ hv₀ (by omega)
      refine h₁.trans (le_trans ?_ (hinv (by omega : 1 ≤ q)))
      rw [pow_one, le_inv_comm₀ two_pos hε, inv_eq_one_div, le_div_iff₀ two_pos]
      exact hhalf
    · refine (hword H D (hGl i.1) hJ hJ₁ (hR₀ε.trans_lt (by norm_num)) hh hhp hη hlink heq t ht θ y (hdisk i y hy) v hv).trans
        (le_trans ?_ (hinv hq₁))
      rw [pow_succ, mul_inv, mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr (pow_pos hε _)).le
      rwa [le_inv_comm₀ (by linarith only [hKw]) hε, inv_eq_one_div, le_div_iff₀ (by linarith only [hKw])]
  have hsep := ((H.packet u).outerFinal_disks (by linarith only [hd])).separated
  exact
    { disk_ge := by linarith only [hd]
      disk_le := by
        rw [hJ]
        have h₁ := (H.scales u).d_le
        have h₂ := (H.scales u).packet_le
        have h₃ := (H.scales u).loss_le
        linarith only [h₁, h₂, h₃, hd]
      separated := by rw [hJ]; exact hsep
      height_smooth := hh
      height_periodic := hhp
      height_rate := hrate'
      height_word := hhw
      flat := fun i t ht θ y hy ↦ hflat i hε (by linarith only [hu₁, he₁]) hε₁ ((hinv (by omega)).trans hJN) hc₀ε
        (hstart₀.le.trans ht.1) (ht.2.trans (by norm_num)) hh hrate' ((hfl t ht θ _ (hrc _ hy)).mono hε.le hε₁ (by omega) (by omega))
      slow_time := fun t ht θ y hy ↦ hst t ht θ y (hrc y hy)
      slow := hsol
      slow_bounds := slowBounds_order hbd (by omega)
      slow_order := by omega
      slow_open := hDs
      slow_set := fun y hy ↦ hKD (hrc y hy)
      slow_one := fun s hs y hy ↦ hvone s hs y (hrc y hy)
      slow_smooth := hGs.of_le (by exact_mod_cast (by omega : M + 4 ≤ M + 2 + 4))
      slow_periodic := hGsp
      slow_angles := hGsa
      slow_eq := fun κ hκ y hy ↦ hGse κ hκ y (hrc y hy)
      slow_word := fun t ht θ y hy v hv ↦ hGsw t ht θ y (hrc y hy) v (by omega)
      chart_smooth := fun i ↦ hGls i.1
      chart_periodic := fun i ↦ hGlp i.1
      chart_bounds := fun i j t ht θ y hy ↦ pointBounds_order
        (hGlb j.1 hd₆ (H.outerFinal_disk_le (by linarith only [hd]) u j) i t ht θ y hy) (by omega)
      overlap := hover }

end NLW
