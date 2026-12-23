module

public import NLW.Acoustic.OuterExactChartsSmall
public import NLW.Acoustic.OuterExactPartition
public import NLW.Acoustic.OuterExactModelWords
public import NLW.Acoustic.OuterExactJetBound
import all NLW.Acoustic.OuterExactPartition
import all NLW.Acoustic.OuterExactModelCurrent
import all NLW.Acoustic.OuterExactTwoJet
import all NLW.Acoustic.OuterDampingAmbient
import all NLW.Acoustic.OuterExactGerm
import all NLW.Acoustic.FinitePhysicalTensorSolution
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The outgoing comparison from the chart solutions and the slow solution

Section 6.3, the region beyond `s₀`. The chart solutions and the slow solution of the leading
equation are joined with the partition of unity on the sphere of slow radius `ε J`, through smooth
references close to them which are assumed to satisfy the pointwise bounds. On the overlaps the
solutions agree up to a high power of `ε`, since they have the same data and solve the leading
equation up to a high power of `ε`. The joined function satisfies all bounds of the comparison, with
constants independent of `J` and of the number of charts.

The results summarized here hold under the hypotheses of
`eventually_outerExactComparison_outgoing`.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "MixedLetter" => AcousticMixedLetter
local notation "Phys" => AcousticPhysicalSectionPoint

theorem outerExact_dampingPeriodic {f : Phys → ℝ} (hf : AcousticPhysicalPeriodic f) :
    DampingPeriodic f := by
  intro t θ y
  constructor
  · have h : ((t, ((θ.1 + 1, θ.2), y)) : Phys) = (t, (θ, y)) + acousticPhysicalAnglePeriod 0 := by
      refine Prod.ext (add_zero t).symm (Prod.ext (Prod.ext rfl ?_) (add_zero y).symm)
      exact (add_zero θ.2).symm
    rw [h]
    exact hf 0 (t, (θ, y))
  · have h : ((t, ((θ.1, θ.2 + 1), y)) : Phys) = (t, (θ, y)) + acousticPhysicalAnglePeriod 1 := by
      refine Prod.ext (add_zero t).symm (Prod.ext (Prod.ext ?_ rfl) (add_zero y).symm)
      exact (add_zero θ.1).symm
    rw [h]
    exact hf 1 (t, (θ, y))

/-- The data of the two approximate solutions of the leading equation `G₁` (slow) and `G₂` (chart) near a point
`y` of an overlap: the pointwise bounds of the tube over the disk of slow radius `17`, with residuals of the
leading equation at most `σ`; the polynomial bounds of the words through order `m` at the graphs; and closeness up
to `σ` on the initial graph with one derivative. -/
structure OuterExactOverlapData (ε J L Λ a b σ : ℝ) (q m : ℕ) (Ω : Angles) (height G₁ G₂ : Phys → ℝ)
    (y : UnitSphere) : Prop where
  tube : OuterExactModelTube (ε * J) L (ε⁻¹ • Ω) a b 17 Λ σ y height G₁ G₂
  word_le : ∀ w : List MixedLetter, w.length ≤ m → ∀ t ∈ Icc a b, ∀ (θ : Angles) (z : UnitSphere),
    ε * J * ‖(z : Space) - y‖ < 17 →
      ‖dampingAmbientWord J G₁ w (height (t, (θ, (z : Space))), (θ, (z : Space)))‖ ≤ (ε ^ q)⁻¹ ∧
      ‖dampingAmbientWord J G₂ w (height (t, (θ, (z : Space))), (θ, (z : Space)))‖ ≤ (ε ^ q)⁻¹
  initial : ∀ w : List MixedLetter, w.length ≤ 1 → ∀ (θ : Angles) (z : UnitSphere),
    ε * J * ‖(z : Space) - y‖ < 17 →
      ‖dampingAmbientWord J (fun x ↦ G₁ x - G₂ x) w
        (height (a, (θ, (z : Space))), (θ, (z : Space)))‖ ≤ σ

private theorem eventually_le_inv {K : ℝ} (hK : 0 < K) : ∀ᶠ ε : ℝ in 𝓝[>] 0, K ≤ ε⁻¹ := by
  filter_upwards [Ioo_mem_nhdsGT (inv_pos.mpr hK)] with ε hε
  exact (le_inv_comm₀ hK hε.1).mpr hε.2.le

/-- Section 6.3, the outgoing comparison. The net of caps, the order `M`, the accuracy `N`, the
exponent `q` of the polynomial bounds, the constant `C` of (6.9), the bound `Λ` and the bound of the
frequencies are fixed, as is the accuracy `A` of the closeness. For all `p ≥ 3 + q M` there are
exponents `H`, `A₀` such that the following holds for all small `ε`, with constants independent of
`J`, of the number of charts and of the scale `R` of the disks, `17 ≤ R ≤ ε J`. The centers of the
charts are separated by more than `4 R` in the slow distance. The approximate solutions `G` of the
leading equation have `OuterExactOverlapData` at the points where the support of a chart cutoff
meets the support of the slow cutoff, with residuals at most `ε ^ A₀` and with data equal up to `ε ^
A₀`. The smooth references `f` are equal to `G` up to `ε ^ A₀` in the words through order `M + 2` at
the graphs over the supports, and satisfy `OuterExactPointBounds` there with residual `ε ^ H`. Then
the joined reference satisfies `OuterExactComparison .outgoing` with residual `ε ^ N`, and over the
support of every cutoff it is equal to the corresponding solution up to `ε ^ A` in the words through
order `M + 2`. Further hypotheses: `ε² ≤ a`, `2 ε ≤ b - a`, `b ≤ 3 / 2`, a smooth height with
nonzero speed and words at most `ε ^ (-q)`, weights in `[ε ^ p, 1]`, and `G` of class `C ^ (M + 4)`.
-/
theorem eventually_outerExactComparison_outgoing {n : ℕ} {pole : Fin n → UnitSphere}
    {ρ : Fin n → Space → UnitSphere} (hnet : OuterExactNet pole ρ) (M N q A : ℕ) {C Λ ω₀ : ℝ}
    (hC : 0 < C) (hΛ : 0 ≤ Λ) (hω : 0 ≤ ω₀) :
    ∀ p ≥ 3 + q * M, ∃ H A₀ : ℕ, ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ (_ : 0 < ε) {κ : Type} [Fintype κ]
      {α L J R a b c s₀ Ctr lam tau w : ℝ} {m₀ : ℝ → ℝ} {Ω : Angles} {height : Phys → ℝ}
      {cen : κ → UnitSphere} {G f : Option κ → Phys → ℝ},
    17 ≤ R → R ≤ ε * J → ‖Ω‖ ≤ ω₀ → ε ^ 2 ≤ a → 2 * ε ≤ b - a → b ≤ 3 / 2 →
    (Pairwise fun k l ↦ 4 * R < ε * J * ‖(cen k : Space) - cen l‖) →
    ContDiff ℝ ∞ height → AcousticPhysicalPeriodic height →
    (∀ x, fderiv ℝ height x (1, (0, 0), 0) ≠ 0) →
    (∀ v : List MixedLetter, 0 < v.length → v.length ≤ M + 4 → ∀ t ∈ Icc a b, ∀ (θ : Angles)
      (y : UnitSphere), ‖dampingAmbientWord J height v (t, (θ, (y : Space)))‖ ≤ (ε ^ q)⁻¹) →
    ε ^ p ≤ lam → lam ≤ 1 → ε ^ p ≤ tau → tau ≤ 1 → ε ^ p ≤ w → w ≤ 1 →
    (∀ t ∈ Icc a b, c ≤ m₀ t) →
    (∀ k, ContDiff ℝ (M + 4 : ℕ) (G k)) → (∀ k, AcousticPhysicalPeriodic (G k)) →
    (∀ k, ContDiff ℝ ∞ (f k)) → (∀ k, AcousticPhysicalPeriodic (f k)) →
    (∀ (k : κ) (y : UnitSphere), (y : Space) ∈ tsupport (outerExactPartition (ε * J) R cen (some k)) →
      (y : Space) ∈ tsupport (outerExactPartition (ε * J) R cen none) →
        OuterExactOverlapData ε J L Λ a b (ε ^ A₀) q (M + 4) Ω height (G none) (G (some k)) y) →
    (∀ (k : Option κ) (y : UnitSphere), (y : Space) ∈ tsupport (outerExactPartition (ε * J) R cen k) →
      ∀ t ∈ Icc a b, ∀ (θ : Angles) (v : List MixedLetter), v.length ≤ M + 2 →
        ‖dampingAmbientWord J (fun x ↦ f k x - G k x) v
          (height (t, (θ, (y : Space))), (θ, (y : Space)))‖ ≤ ε ^ A₀) →
    (∀ i k, ∀ t ∈ Icc a b, ∀ (θ : Angles) (y : UnitSphere),
      (ρ i y : Space) ∈ tsupport (outerExactPartition (ε * J) R cen k) →
        OuterExactPointBounds .outgoing M C (m₀ t) (ε ^ p)⁻¹ lam tau w (ε ^ p) (ε ^ H) s₀ Ctr ε α L J Ω
          (outerExactCapWord .outgoing ε J Ω height (f k) (pole i) (ρ i) (t, (θ, (y : Space))))) →
    OuterExactComparison .outgoing M (2 * C) m₀ lam tau w (p + 1) (ε ^ N) ε α L J Ω height
      (outerExactJoin (outerExactPartition (ε * J) R cen) f) a b c s₀ Ctr pole ρ ∧
    ∀ (k : Option κ) (y : UnitSphere), (y : Space) ∈ tsupport (outerExactPartition (ε * J) R cen k) →
      ∀ t ∈ Icc a b, ∀ (θ : Angles) (v : List MixedLetter), v.length ≤ M + 2 →
        ‖dampingAmbientWord J (fun x ↦ outerExactJoin (outerExactPartition (ε * J) R cen) f x - G k x) v
          (height (t, (θ, (y : Space))), (θ, (y : Space)))‖ ≤ ε ^ A := by
  choose K hK htwo using fun i : Fin n ↦ exists_outerExactTwoJet_word_le (hnet.smooth i) (hnet.mem i) M
  obtain ⟨Kχ, hKχ, hχword⟩ := exists_outerExactPartition_word_le (M + 2)
  let Kt := 1 + ∑ i, K i
  have hKt (i : Fin n) : K i ≤ Kt := (Finset.single_le_sum (f := K)
    (fun i _ ↦ zero_le_one.trans (hK i)) (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
  have hKt₁ : 1 ≤ Kt := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ zero_le_one.trans (hK i))
  have hKχ₀ : 0 < Kχ := zero_lt_one.trans_le hKχ
  let K' := Kt * (1 + ω₀) ^ 2 * (Kχ + 3) + (2 * (2 ^ (M + 2) * (Kχ * 3)) + 1)
  have hK' : 0 < K' := by positivity
  intro p hp
  obtain ⟨H, hcharts⟩ := eventually_outerExactComparison_of_charts M 2 p N hC
  obtain ⟨A₁, ε₁, hε₁, hdifference⟩ := exists_outerExactModel_difference (M + 2) q Λ hΛ (H + A + 3 + q * M)
  refine ⟨H, max A₁ (H + A + 3 + q * M), ?_⟩
  filter_upwards [hcharts, eventually_le_inv hK', Ioo_mem_nhdsGT hε₁, Ioo_mem_nhdsGT zero_lt_one]
    with ε hcharts hKε hε₁ hε₂
  intro hε κ _ α L J R a b c s₀ Ctr lam tau w m₀ Ω height cen G f hR hRJ hΩ ha hab hb hsep hh hhp hrate
    hheight hlam hlam₁ htau htau₁ hw hw₁ hm₀ hG hGp hf hfp hover hclose hpoint
  have hε' : ε ≤ 1 := hε₂.2.le
  have hQ : 0 < ε * J := by linarith only [hR, hRJ]
  have hJ : 0 < J := pos_of_mul_pos_right hQ hε.le
  have hR₀ : 0 < R := by linarith only [hR]
  have hJ₁ : 1 ≤ J := by
    have h : ε * J ≤ 1 * J := mul_le_mul_of_nonneg_right hε' hJ.le
    linarith only [h, hR, hRJ]
  have hQR : ε * J / R ≤ J := by
    rw [div_le_iff₀ hR₀, mul_comm J R]
    exact mul_le_mul_of_nonneg_right (by linarith only [hε', hR]) hJ.le
  have hqi : 1 ≤ (ε ^ q)⁻¹ := (one_le_inv₀ (pow_pos hε q)).mpr (pow_le_one₀ hε.le hε')
  let χ := outerExactPartition (ε * J) R cen
  -- The two-jet of a function through its words at fixed height.
  have hjet (i : Fin n) {u : Phys → ℝ} (hu : ContDiff ℝ ∞ u) {B : ℝ} (hB : 0 ≤ B) {t : ℝ} (ht : t ∈ Icc a b)
      (θ : Angles) (y : UnitSphere) (hword : ∀ v : List MixedLetter, v.length ≤ M + 2 →
        ‖dampingAmbientWord J u v (outerExactFoot height (ρ i) (t, (θ, (y : Space))))‖ ≤ B)
      (v : List MixedLetter) (hv : v.length ≤ M) :
      ‖dampingAmbientWord J (outerExactTwoJet ε J Ω height (pole i) (ρ i) u) v (t, (θ, (y : Space)))‖ ≤
        Kt * (1 + ω₀) ^ 2 * (ε ^ (2 + q * M))⁻¹ * B := by
    refine (htwo i hε hε' hJ₁ hqi hh hrate hu t θ y
      (fun v h₀ h₁ ↦ hheight v h₀ (by omega) t ht θ (ρ i y)) hword v hv).trans ?_
    calc K i * (1 + ‖Ω‖) ^ 2 * (ε ^ 2)⁻¹ * (ε ^ q)⁻¹ ^ M * B ≤
          Kt * (1 + ω₀) ^ 2 * (ε ^ 2)⁻¹ * (ε ^ q)⁻¹ ^ M * B := by
          have := hKt i
          gcongr
      _ = _ := by
        rw [inv_pow, ← pow_mul, pow_add, mul_inv]
        ring
  -- The words of the difference of two references at fixed height.
  have hfix (j k : Option κ) (y : UnitSphere) (hj : (y : Space) ∈ tsupport (χ j))
      (hk : (y : Space) ∈ tsupport (χ k)) (t : ℝ) (ht : t ∈ Icc a b) (θ : Angles) (v : List MixedLetter)
      (hv : v.length ≤ M + 2) : ‖dampingAmbientWord J (fun x ↦ f k x - f j x) v
        (height (t, (θ, (y : Space))), (θ, (y : Space)))‖ ≤ 3 * ε ^ (H + A + 3 + q * M) := by
    have hpA : ε ^ max A₁ (H + A + 3 + q * M) ≤ ε ^ (H + A + 3 + q * M) :=
      pow_le_pow_of_le_one hε.le hε' (le_max_right _ _)
    have hpos : 0 ≤ ε ^ (H + A + 3 + q * M) := pow_nonneg hε.le _
    have hsub {u₁ u₂ : Phys → ℝ} (h₁ : ContDiff ℝ (M + 2 : ℕ) u₁) (h₂ : ContDiff ℝ (M + 2 : ℕ) u₂) (x : Phys) :
        dampingAmbientWord J (fun x ↦ u₁ x - u₂ x) v x =
          dampingAmbientWord J u₁ v x - dampingAmbientWord J u₂ v x :=
      congrFun (dampingAmbientWord_sub J h₁ h₂ v hv) x
    have hfn (k : Option κ) : ContDiff ℝ (M + 2 : ℕ) (f k) :=
      (hf k).of_le (WithTop.coe_le_coe.mpr le_top)
    have hGn (k : Option κ) : ContDiff ℝ (M + 2 : ℕ) (G k) :=
      (hG k).of_le (by exact_mod_cast (by omega : M + 2 ≤ M + 4))
    have hcl (k : Option κ) (hk : (y : Space) ∈ tsupport (χ k)) :=
      (hclose k y hk t ht θ v hv).trans hpA
    -- The difference of the two solutions of the leading equation.
    have hsol (l : κ) (hl : (y : Space) ∈ tsupport (χ (some l)))
        (hn : (y : Space) ∈ tsupport (χ none)) :
        ‖dampingAmbientWord J (fun x ↦ G none x - G (some l) x) v
          (height (t, (θ, (y : Space))), (θ, (y : Space)))‖ ≤ ε ^ (H + A + 3 + q * M) := by
      have hd := hover l y hl hn
      exact hdifference hε hε₁.2 (by linarith only [hR, hRJ]) hJ ha hab hb
        (hd.tube.mono (pow_le_pow_of_le_one hε.le hε' (le_max_left _ _))) hh hrate (hG none)
        (hG (some l)) (outerExact_dampingPeriodic hhp) (outerExact_dampingPeriodic (hGp none))
        (outerExact_dampingPeriodic (hGp (some l)))
        (fun v h₀ h₁ t ht θ z _ ↦ hheight v h₀ (by omega) t ht θ z)
        (fun v hv t ht θ z hz ↦ hd.word_le v (by omega) t ht θ z hz)
        (fun v hv θ z hz ↦ (hd.initial v hv θ z hz).trans
          (pow_le_pow_of_le_one hε.le hε' (le_max_left _ _))) v hv t ht θ
    set x : Phys := (height (t, (θ, (y : Space))), (θ, (y : Space)))
    rw [hsub (hfn k) (hfn j)]
    have hck := hcl k hk
    have hcj := hcl j hj
    rw [hsub (hfn k) (hGn k)] at hck
    rw [hsub (hfn j) (hGn j)] at hcj
    have hGG : ‖dampingAmbientWord J (G k) v x - dampingAmbientWord J (G j) v x‖ ≤ ε ^ (H + A + 3 + q * M) := by
      rcases k with _ | k <;> rcases j with _ | j
      · rw [sub_self, norm_zero]
        exact hpos
      · rw [← hsub (hGn _) (hGn _)]
        exact hsol j hj hk
      · rw [norm_sub_rev, ← hsub (hGn _) (hGn _)]
        exact hsol k hk hj
      · obtain rfl : k = j := outerExactDisk_unique hR₀ hQ.le hsep hk hj
        rw [sub_self, norm_zero]
        exact hpos
    have h₃ : dampingAmbientWord J (f k) v x - dampingAmbientWord J (f j) v x =
        (dampingAmbientWord J (f k) v x - dampingAmbientWord J (G k) v x) +
          (dampingAmbientWord J (G k) v x - dampingAmbientWord J (G j) v x) -
            (dampingAmbientWord J (f j) v x - dampingAmbientWord J (G j) v x) := by abel
    rw [h₃]
    refine (norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add hck hGG)) hcj).trans_eq ?_)
    ring
  have hE : 0 ≤ ε ^ (H + A + 3 + q * M) := pow_nonneg hε.le _
  refine ⟨hcharts hε hJ₁ hnet hh hhp hrate hlam hlam₁ htau htau₁ hw hw₁ hm₀
    (fun k ↦ contDiff_outerExactPartition k) hf hfp (fun y _ ↦ sum_outerExactPartition y)
    (fun y s hs ↦ outerExactPartition_card_le hR₀ hQ.le hsep y s hs) hpoint ?_ ?_, ?_⟩
  · intro i j k t ht θ y hj hk v hv
    refine (hjet i ((hf k).sub (hf j)) (by positivity) ht θ y
      (fun v hv ↦ hfix j k (ρ i y) hj hk t ht θ v hv) v hv).trans ?_
    have h3 : Kt * (1 + ω₀) ^ 2 * 3 ≤ ε⁻¹ := by
      refine le_trans ?_ hKε
      simp only [K']
      have : 0 ≤ Kt * (1 + ω₀) ^ 2 := by positivity
      have h' : 0 ≤ 2 * (2 ^ (M + 2) * (Kχ * 3)) + 1 := by positivity
      nlinarith only [this, h', mul_nonneg this hKχ₀.le]
    calc _ = (Kt * (1 + ω₀) ^ 2 * 3) * ((ε ^ (2 + q * M))⁻¹ * ε ^ (H + A + 3 + q * M)) := by ring
      _ ≤ ε⁻¹ * ((ε ^ (2 + q * M))⁻¹ * ε ^ (H + A + 3 + q * M)) := mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = ε ^ (H + A) := by
        rw [show H + A + 3 + q * M = H + A + 1 + (2 + q * M) by omega]
        field_simp
        ring
      _ ≤ _ := pow_le_pow_of_le_one hε.le hε' (Nat.le_add_right H A)
  · intro i k t ht θ y _ v hv
    refine (hjet i ((contDiff_outerExactPartition k).comp contDiff_snd.snd) hKχ₀.le ht θ y (fun v hv ↦
      hχword hR₀ hRJ hQR hsep k v hv _ θ (ρ i y)) v hv).trans ?_
    have h3 : Kt * (1 + ω₀) ^ 2 * Kχ ≤ ε⁻¹ := by
      refine le_trans ?_ hKε
      simp only [K']
      have : 0 ≤ Kt * (1 + ω₀) ^ 2 := by positivity
      have h' : 0 ≤ 2 * (2 ^ (M + 2) * (Kχ * 3)) + 1 := by positivity
      nlinarith only [this, h']
    calc _ = (Kt * (1 + ω₀) ^ 2 * Kχ) * (ε ^ (2 + q * M))⁻¹ := by ring
      _ ≤ ε⁻¹ * (ε ^ (2 + q * M))⁻¹ := mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = (ε ^ (3 + q * M))⁻¹ := by
        rw [← mul_inv]
        congr 1
        ring
      _ ≤ _ := inv_anti₀ (pow_pos hε p) (pow_le_pow_of_le_one hε.le hε' hp)
  · -- The joined reference is close to each solution over the support of its cutoff.
    intro k y hk t ht θ v hv
    classical
    set x : Phys := (height (t, (θ, (y : Space))), (θ, (y : Space)))
    let T (j : Option κ) : Phys → ℝ := fun z ↦ χ j z.2.2 * (f j z - f k z)
    have hχs (j : Option κ) : ContDiff ℝ ∞ (fun z : Phys ↦ χ j z.2.2) :=
      (contDiff_outerExactPartition j).comp contDiff_snd.snd
    have hTs (j : Option κ) : ContDiff ℝ ∞ (T j) := (hχs j).mul ((hf j).sub (hf k))
    have hjoin : (fun z ↦ outerExactJoin χ f z - G k z) =
        fun z ↦ (∑ j, T j z) + (f k z - G k z) := by
      funext z
      have h₁ : ∑ j, χ j z.2.2 = 1 := sum_outerExactPartition _
      have h₂ : ∑ j, T j z = outerExactJoin χ f z - f k z := by
        simp only [T, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h₁, one_mul]
        rfl
      rw [h₂]
      ring
    have hTw (j : Option κ) : ‖dampingAmbientWord J (T j) v x‖ ≤
        if (y : Space) ∈ tsupport (χ j) then 2 ^ (M + 2) * (Kχ * (3 * ε ^ (H + A + 3 + q * M))) else 0 := by
      split_ifs with hj
      · have h := norm_outerExactWord_bilin_le (J := J) (ContinuousLinearMap.mul ℝ ℝ) (hχs j)
          ((hf j).sub (hf k)) (q := x) hKχ₀.le (fun p hp ↦ hχword hR₀ hRJ hQR hsep j p hp _ θ y)
          (fun p hp ↦ hfix k j y hk hj t ht θ p hp) v hv
        refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        exact mul_le_of_le_one_left (by positivity) (ContinuousLinearMap.opNorm_mul_le ℝ ℝ)
      · have hc : ContinuousAt (fun z : Phys ↦ z.2.2) x := by fun_prop
        have hz : T j =ᶠ[𝓝 x] fun _ ↦ 0 := by
          filter_upwards [hc.eventually (notMem_tsupport_iff_eventuallyEq.mp hj)] with z hz
          simp only [T, hz, Pi.zero_apply, zero_mul]
        have h (w : List MixedLetter) : dampingAmbientWord J (fun _ : Phys ↦ (0 : ℝ)) w = fun _ ↦ 0 := by
          induction w with
          | nil => rfl
          | cons j w ih => funext z; simp [dampingAmbientWord, ih]
        rw [(outerExactWord_congr hz v).self_of_nhds, h, norm_zero]
    have hfk : ContDiff ℝ (M + 2 : ℕ) (f k) := (hf k).of_le (WithTop.coe_le_coe.mpr le_top)
    have hGk : ContDiff ℝ (M + 2 : ℕ) (G k) := (hG k).of_le (by exact_mod_cast (by omega : M + 2 ≤ M + 4))
    have hdiff : ContDiff ℝ (M + 2 : ℕ) (fun z ↦ f k z - G k z) := hfk.sub hGk
    have hsums : ContDiff ℝ ∞ (fun z ↦ ∑ j, T j z) := ContDiff.sum fun j _ ↦ hTs j
    have hadd := (outerExactWord_add_germ (J := J) (q := x)
      ((hsums.of_le (WithTop.coe_le_coe.mpr le_top) : ContDiff ℝ (M + 2 : ℕ) _).contDiffAt)
        hdiff.contDiffAt v hv).self_of_nhds
    change ‖dampingAmbientWord J (fun z ↦ outerExactJoin χ f z - G k z) v x‖ ≤ _
    rw [hjoin]
    refine (congrArg norm hadd).trans_le ((norm_add_le _ _).trans ?_)
    have hcard : ((Finset.univ.filter fun j ↦ (y : Space) ∈ tsupport (χ j)).card : ℝ) ≤ 2 := by
      exact_mod_cast outerExactPartition_card_le hR₀ hQ.le hsep y _ fun j hj ↦ (Finset.mem_filter.mp hj).2
    have hsumle : ‖dampingAmbientWord J (fun z ↦ ∑ j, T j z) v x‖ ≤
        2 * (2 ^ (M + 2) * (Kχ * (3 * ε ^ (H + A + 3 + q * M)))) := by
      rw [congrFun (outerExactWord_sum Finset.univ (fun j _ ↦ hTs j) v) x]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ ↦ hTw j).trans ?_)
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard (by positivity)
    have hlast := (hclose k y hk t ht θ v hv).trans
      (pow_le_pow_of_le_one hε.le hε' (le_max_right A₁ (H + A + 3 + q * M)))
    have hconst : 2 * (2 ^ (M + 2) * (Kχ * 3)) + 1 ≤ ε⁻¹ := by
      refine le_trans ?_ hKε
      simp only [K']
      exact le_add_of_nonneg_left (by positivity)
    calc _ ≤ 2 * (2 ^ (M + 2) * (Kχ * (3 * ε ^ (H + A + 3 + q * M)))) + ε ^ (H + A + 3 + q * M) :=
          add_le_add hsumle hlast
      _ = (2 * (2 ^ (M + 2) * (Kχ * 3)) + 1) * ε ^ (H + A + 3 + q * M) := by ring
      _ ≤ ε⁻¹ * ε ^ (H + A + 3 + q * M) := mul_le_mul_of_nonneg_right hconst hE
      _ = ε ^ (H + A + 2 + q * M) := by
        rw [show H + A + 3 + q * M = (H + A + 2 + q * M) + 1 by omega, pow_succ]
        field_simp
      _ ≤ _ := pow_le_pow_of_le_one hε.le hε' (by omega)

end NLW
