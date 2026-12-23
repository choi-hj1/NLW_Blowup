module

public import NLW.Acoustic.OuterExactComparisonData
import all NLW.Acoustic.OuterExactComparisonData
import all NLW.Acoustic.OuterExactPieces
import all NLW.Acoustic.OuterExactOutgoing
import NLW.Acoustic.OuterDampingRadius
import NLW.Scalar.RoundedExponentPowerBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The comparison data together with the closeness to the pieces

Section 6.3. The composition of `eventually_nonempty_dampingLaterComparisonData_of_outerExact`, with
the comparison data as an explicit object: its height and its transition reference are the given
ones, its outgoing reference is close to every piece over the support of its cutoff, and it
satisfies the bounds of a comparison with the residual `ε ^ (4 (p + 1) + 40)`, whatever residual `ε
^ N₂` is recorded in the data.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Cover" => Angles × ℝ × Space
local notation "MixedLetter" => AcousticMixedLetter
local notation "Phys" => AcousticPhysicalSectionPoint

/-- Section 6.3 and the limit `δ → 0` in Corollary 6.4: the comparison data of the undamped phase
from the pieces, with the closeness of the outgoing reference to them. The parameters and the order
of the constants are those of `eventually_nonempty_dampingLaterComparisonData_of_outerExact`: the
net of caps, `Ω`, `m`, `q`, the constants `C₀`, `Cc`, `Cr`, `μ`, `Λ` of the pieces, `ℓ`, `R₀`, `R₁`,
`M₁`; then `C₂` and `p₀`; the exponent `p ≥ p₀` and the accuracies `N₁`, `N₂`, `N₃`; the accuracies
`Hr`, `N`, `A₀` of the pieces; and small `ε`. The inner data have a residual exponent `N₁' ≥ N₁`.
The conclusion is `DampingLaterComparisonData` with the given graphs and transition reference. Its
outgoing reference satisfies the comparison bounds with the residual `ε ^ (4 (p + 1) + 40)`, and in
all words through order `4 m + 20` on the graphs it differs from every piece over the support of its
cutoff by at most `ε ^ (N₃ + 8)`. -/
theorem eventually_exists_outerFinal_comparison {n : ℕ} {pole : Fin n → UnitSphere}
    {ρ : Fin n → Space → UnitSphere} (hnet : OuterExactNet pole ρ) (Ω : Angles) (m q : ℕ)
    {C₀ Cc Cr μ Λ ℓ R₀ : ℝ} (hC₀ : 0 ≤ C₀) (hΛ : 0 ≤ Λ) (hμ₀ : 0 < μ) (hμ : μ ≤ 1 / 8) (hCr : 1 ≤ Cr) (hℓ : 0 < ℓ) (hR₀ : 2 ≤ R₀) (M₁ R₁ : ℝ) :
    ∃ C₂ > (0 : ℝ), ∃ p₀ : ℕ, ∀ p ≥ p₀, ∀ N₁ N₂ N₃ : ℕ, ∃ Hr N A₀ : ℕ, ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ p' : ℕ, Odd p' → |(p' : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
      let α : ℝ := 2 / ((p' : ℝ) - 1)
      let L := ε ^ 2 * ℓ
      0 < α → ∀ {κ : Type} [Fintype κ] {k N₁' : ℕ} {C₁ μ₁ H K low cb Cb A J R c₀ a' b' Γ Rs : ℝ}
        {S : Cover → ℝ} {height ref₁ : Phys → ℝ}
        {a a₂ t₀ s₀ later start low₁ level gap margin₁ time₁ speed₁ : ℝ}
        {cen : κ → UnitSphere} {D : Set UnitSphere} {Ri Gi : Space → ℝ} {V P : ℝ × Space → ℝ}
        {Gs : Phys → ℝ} {Gc : κ → Phys → ℝ},
      N₁ ≤ N₁' → ε ^ 2 ≤ a' →
      OuterExactGraphPlacement ε K low R₀ height a a₂ t₀ s₀ later start low₁ level →
      OuterExactInnerData pole ρ m (p + 1) N₁' N₃ C₁ μ₁ M₁ R₀ R₁ H ε α L K cb Cb A J Ω S height ref₁
        a low₁ gap margin₁ time₁ speed₁ →
      OuterExactOutgoingPieces pole ρ (4 * m + 18) q p Hr N A₀ k C₀ Cc Cr μ Λ ε α ℓ c₀ J R a' b' (ε ^ 2 * R₀)
        (3 / 2) (ε ^ 2 * R₀ / 2) Γ Rs Ω height cen D Ri Gi V P Gs Gc →
      OuterExactPieceSigns ε α L J cb Cb A (2 * gap) (ε ^ (N₃ + 1)) R₀ m Ω height ref₁ Gs
        (outerExactSlowSet (ε * J) R cen) →
      (∀ k, OuterExactPieceSigns ε α L J cb Cb A (2 * gap) (ε ^ (N₃ + 1)) R₀ m Ω height ref₁ (Gc k)
        {y | (y : Space) ∈ tsupport (outerExactPartition (ε * J) R cen (some k))}) →
      ∃ T : DampingLaterComparisonData pole ρ m (p + 1) N₁ N₂ N₃ C₁ C₂ μ₁ μ M₁ R₀ R₁ H ε α L K low cb Cb A Ω S,
        (T.J = J ∧ T.height = height ∧ T.ref₁ = ref₁ ∧ T.a = a ∧ T.s₀ = s₀ ∧ T.low₁ = low₁) ∧
        (∃ c₂ : ℝ, ε ^ (p + 1) ≤ c₂ ∧ OuterExactComparison .outgoing (2 * (m - 1)) C₂ (fun s ↦ μ * s) (ε ^ (1 / 2 : ℝ))
          (ε ^ (9 / 4 : ℝ)) ε (p + 1) (ε ^ (4 * (p + 1) + 40)) ε α L J Ω height T.ref₂ (ε ^ 2 * R₀) (3 / 2) c₂ (ε ^ 2 * R₀ / 2) Cr pole ρ) ∧
        (∀ y ∈ outerExactSlowSet (ε * J) R cen, ∀ t ∈ Icc (ε ^ 2 * R₀) (3 / 2), ∀ (θ : Angles) (v : List MixedLetter),
          v.length ≤ 4 * m + 20 → ‖dampingAmbientWord J (fun x ↦ T.ref₂ x - Gs x) v
            (height (t, (θ, (y : Space))), (θ, (y : Space)))‖ ≤ ε ^ (N₃ + 8)) ∧
        ∀ (k : κ) (y : UnitSphere), (y : Space) ∈ tsupport (outerExactPartition (ε * J) R cen (some k)) →
          ∀ t ∈ Icc (ε ^ 2 * R₀) (3 / 2), ∀ (θ : Angles) (v : List MixedLetter), v.length ≤ 4 * m + 20 →
            ‖dampingAmbientWord J (fun x ↦ T.ref₂ x - Gc k x) v
              (height (t, (θ, (y : Space))), (θ, (y : Space)))‖ ≤ ε ^ (N₃ + 8) := by
  obtain ⟨C₂, hC₂, p₁, hmain⟩ :=
    eventually_exists_outerExact_outgoing_reference hnet Ω (4 * m + 18) q (Cc := Cc) hC₀ hΛ hμ hμ₀.le hCr
  refine ⟨C₂, hC₂, p₁ + 4, fun p hp N₁ N₂ N₃ ↦ ?_⟩
  obtain ⟨Hr, N, A₀, hmain⟩ := hmain p (by omega) (max N₂ (4 * (p + 1) + 40)) (N₃ + 1 + (p + 3))
  refine ⟨Hr, N, A₀, ?_⟩
  have hR₀₀ : 0 < R₀ := two_pos.trans_le hR₀
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ^ 2 * R₀ ≤ 1 / 4 ∧ |ε ^ 2 * ℓ| ≤ 1 := by
    have h₁ : Tendsto (fun ε : ℝ ↦ ε ^ 2 * R₀) (𝓝[>] 0) (𝓝 (0 ^ 2 * R₀)) :=
      ((continuous_id.pow 2).mul continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have h₂ : Tendsto (fun ε : ℝ ↦ |ε ^ 2 * ℓ|) (𝓝[>] 0) (𝓝 |0 ^ 2 * ℓ|) :=
      ((continuous_id.pow 2).mul continuous_const).abs.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine (h₁.eventually (ge_mem_nhds (by norm_num))).and (h₂.eventually (ge_mem_nhds (by norm_num)))
  filter_upwards [hmain, hsmall, eventually_reach (p + 1), eventually_log_le M₁ R₁,
    eventually_roundedOddExponent_le_pow_div_hundred hℓ N,
    eventually_roundedOddExponent_le_pow_div_hundred hℓ 0,
    eventually_pow_inv_le_dampingRadius hℓ (2 * (p + 1) + 4),
    eventually_le_inv (by positivity : 0 < 24 * (1 + ‖Ω‖)),
    eventually_le_inv (zero_lt_one.trans_le hCr), Ioo_mem_nhdsGT hμ₀,
    Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 16)] with ε hmain hsmall hreach hlog hαN hα1 hJε hΩε hCrε hμε hε16
  intro p' hodd hp' α L hα κ _ k N₁' C₁ μ₁ H K low cb Cb A J R c₀ a' b' Γ Rs S height ref₁ a a₂ t₀ s₀ later start
    low₁ level gap margin₁ time₁ speed₁ cen D Ri Gi V P Gs Gc hN₁' ha' T I Pc Ss Sc
  have hε := hε16.1
  have hε₁ : ε ≤ 1 := hε16.2.le.trans (by norm_num)
  have hpow {m n : ℕ} (h : m ≤ n) : ε ^ n ≤ ε ^ m := pow_le_pow_of_le_one hε.le hε₁ h
  have hinvp (m : ℕ) : 1 ≤ (ε ^ m)⁻¹ := (one_le_inv₀ (pow_pos hε m)).mpr (pow_le_one₀ hε.le hε₁)
  have hαle : |α| ≤ ε ^ N := by
    rw [abs_of_pos hα]
    exact (hαN p' hodd hp').trans (div_le_self (by positivity) (by norm_num))
  have hα₁ : α ≤ 1 := (hα1 p' hodd hp').trans (by rw [pow_zero]; norm_num)
  have hJ := hJε p' hodd hp' J I.radius_eq hα
  have hJε' : ε⁻¹ ≤ J := by
    refine le_trans ?_ hJ
    refine inv_anti₀ (pow_pos hε _) ((hpow (by omega : 1 ≤ 2 * (p + 1) + 4)).trans_eq (pow_one ε))
  have hε2 : 0 < ε ^ 2 := pow_pos hε 2
  have hεR : 2 * ε ^ 2 ≤ ε ^ 2 * R₀ := by
    have := mul_le_mul_of_nonneg_left hR₀ hε2.le
    linarith only [this]
  have hε16' : ε ≤ 1 / 16 := hε16.2.le
  have hle32 : ε ^ 2 * R₀ ≤ 3 / 2 := hsmall.1.trans (by norm_num)
  obtain ⟨ref, hcomp, hnearS, hnearC⟩ := hmain hε hαle hsmall.2 hJε' ha' hεR
    (by linarith only [hsmall.1, hε16']) le_rfl le_rfl Pc
  let U (o : Option κ) : Set UnitSphere := {y | (y : Space) ∈ tsupport (outerExactPartition (ε * J) R cen o)}
  let G (o : Option κ) : Phys → ℝ := o.elim Gs Gc
  have hG (o : Option κ) : ContDiff ℝ (4 * m + 20 : ℕ) (G o) := by
    cases o with
    | none => exact Pc.slow_smooth.of_le (by exact_mod_cast (by omega : 4 * m + 20 ≤ 4 * m + 18 + 4))
    | some k => exact (Pc.chart_smooth k).of_le (WithTop.coe_le_coe.mpr le_top)
  have hsigns (o : Option κ) :
      OuterExactPieceSigns ε α L J cb Cb A (2 * gap) (ε ^ (N₃ + 1)) R₀ m Ω height ref₁ (G o) (U o) := by
    cases o with
    | none => exact Ss
    | some k => exact Sc k
  have hnear (o : Option κ) (y : UnitSphere) (hy : y ∈ U o) (t : ℝ) (ht : t ∈ Icc (ε ^ 2 * R₀) (3 / 2)) (θ : Angles)
      (v : List MixedLetter) (hv : v.length ≤ 4 * m + 20) :
      ‖dampingAmbientWord J (fun x ↦ ref x - G o x) v (height (t, (θ, (y : Space))), (θ, (y : Space)))‖ ≤
        ε ^ (N₃ + 1 + (p + 3)) := by
    cases o with
    | none => exact hnearS y hy t ht θ v hv
    | some k => exact hnearC k y hy t ht θ v hv
  -- Every direction is in the support of some cutoff.
  have hcover (y : UnitSphere) : ∃ o, y ∈ U o := by
    by_contra h
    push Not at h
    have h₀ : ∑ o, outerExactPartition (ε * J) R cen o (y : Space) = 0 :=
      Finset.sum_eq_zero fun o _ ↦ image_eq_zero_of_notMem_tsupport (h o)
    rw [sum_outerExactPartition] at h₀
    exact one_ne_zero h₀
  have hr₁ : ContDiff ℝ (4 * m + 20 : ℕ) ref₁ :=
    I.transition.reference_smooth.of_le (WithTop.coe_le_coe.mpr le_top)
  have hr₂ : ContDiff ℝ (4 * m + 20 : ℕ) ref := hcomp.reference_smooth.of_le (WithTop.coe_le_coe.mpr le_top)
  have hstart : ε ^ 2 * R₀ ∈ Icc (ε ^ 2 * R₀) (3 / 2) := ⟨le_rfl, hle32⟩
  have hhalf : 0 < ε ^ 2 * R₀ / 2 := by positivity
  have hmargin₀ : ε ^ (p + 1) ≤ ε ^ 2 * R₀ / 2 := by
    have h₁ : ε ^ (p + 1) ≤ ε ^ 2 := hpow (by omega)
    linarith only [h₁, hεR]
  have hmargin : ε ^ (p + 1) ≤ μ * (ε ^ 2 * R₀) := by
    have h₁ : ε ^ (p + 1) ≤ ε ^ 3 := hpow (by omega)
    have h₂ : ε ^ 3 ≤ μ * ε ^ 2 := by
      rw [pow_succ, mul_comm]
      exact mul_le_mul_of_nonneg_right hμε.2.le hε2.le
    have h₃ : μ * ε ^ 2 ≤ μ * (ε ^ 2 * R₀) := mul_le_mul_of_nonneg_left (by linarith only [hεR, hε2]) hμ₀.le
    exact h₁.trans (h₂.trans h₃)
  have hreach₁ := hreach (s := time₁) (v := speed₁) (l := R₁ - a) (J := J) I.time₁_ge I.speed₁_nonneg I.speed₁_le
    (sub_nonneg.mpr I.start_lt) (by linarith only [hlog, I.start_log]) hJ
  have hεi : 16 ≤ ε⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hε]
    exact hε16'.trans (by norm_num)
  have hreach₂ := hreach (s := ε ^ 2 * R₀ / 2) (v := Cr) (l := 3 / 2 - ε ^ 2 * R₀) (J := J)
    hmargin₀ (zero_le_one.trans hCr) (hCrε.trans (by
      rw [← pow_one ε⁻¹, inv_pow]
      exact inv_anti₀ (pow_pos hε _) (hpow (by omega)))) (sub_nonneg.mpr hle32)
    (by linarith only [hεi, hεR, hε2]) hJ
  have hrpow {x : ℝ} (hx : x ≤ (p + 1 : ℕ)) : ε ^ (p + 1) ≤ ε ^ x := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hε hε₁ hx
  have hp4 : (4 : ℝ) ≤ (p + 1 : ℕ) := by exact_mod_cast (by omega : 4 ≤ p + 1)
  have hout (σ : ℕ) (hσ : σ ≤ max N₂ (4 * (p + 1) + 40)) :
      OuterExactComparison .outgoing (2 * (m - 1)) C₂ (fun s ↦ μ * s) (ε ^ (1 / 2 : ℝ))
        (ε ^ (9 / 4 : ℝ)) ε (p + 1) (ε ^ σ) ε α L J Ω height ref (ε ^ 2 * R₀) (3 / 2) (μ * (ε ^ 2 * R₀))
          (ε ^ 2 * R₀ / 2) Cr pole ρ :=
    hcomp.outerExact_mono (M' := 2 * (m - 1)) (C' := C₂) (p' := p + 1) (σ' := ε ^ σ)
      (c' := μ * (ε ^ 2 * R₀)) hε hε₁ (by omega) le_rfl le_rfl (hpow hσ) le_rfl (Real.rpow_nonneg hε.le _)
        (Real.rpow_nonneg hε.le _)
  have hgap : 0 < gap := (pow_pos hε _).trans_le I.gap_ge
  refine ⟨{
    J := J
    height := height
    ref₁ := ref₁
    ref₂ := ref
    a := a
    a₂ := a₂
    t₀ := t₀
    s₀ := s₀
    low₁ := low₁
    gap := gap
    margin₁ := margin₁
    margin₂ := μ * (ε ^ 2 * R₀)
    lam := ε ^ (1 / 2 : ℝ)
    tau := ε ^ (9 / 4 : ℝ)
    weight := ε
    time₁ := time₁
    time₂ := ε ^ 2 * R₀ / 2
    speed₁ := speed₁
    speed₂ := Cr
    reach₁ := (16 + 3 * speed₁) / ε
    reach₂ := (16 + 3 * Cr) / ε
    radius_eq := I.radius_eq
    height_rate := T.height_rate
    start_le := T.start_le
    start_log := I.start_log
    exact_le := T.exact_le
    slab_start := T.slab_start
    height_first := T.height_first
    height_exact := T.height_exact
    height_level := T.height_level
    height_slab := T.height_slab
    height_slab_lt := T.height_slab_lt
    height_stop := T.height_stop
    margin₁_ge := I.margin₁_ge
    margin₂_ge := hmargin
    lam_mem := ⟨hrpow (by linarith only [hp4]), Real.rpow_le_one hε.le hε₁ (by norm_num)⟩
    tau_mem := ⟨hrpow (by linarith only [hp4]), Real.rpow_le_one hε.le hε₁ (by norm_num)⟩
    weight_mem := ⟨(hpow (by omega : 1 ≤ p + 1)).trans_eq (pow_one ε), hε₁⟩
    gap_ge := I.gap_ge
    transition := I.transition.outerExact_mono hε hε₁ le_rfl le_rfl le_rfl (hpow hN₁') le_rfl zero_le_one hε.le
    outgoing := hout N₂ (le_max_left _ _)
    time₁_pos := (pow_pos hε _).trans_le I.time₁_ge
    time₂_pos := hhalf
    speed₁_nonneg := I.speed₁_nonneg
    speed₂_nonneg := zero_le_one.trans hCr
    reach₁_ge := hreach₁.1
    speed₁_le := hreach₁.2.1
    reach₂_ge := hreach₂.1
    speed₂_le := hreach₂.2.1
    reach₁_lt := hreach₁.2.2
    reach₂_lt := hreach₂.2.2
    height_words := I.height_words
    seed_close := I.seed_close
    handover := fun θ y w hw ↦ ?_
    budget_transition := I.budget_transition
    budget_outgoing := fun t ht θ y hκ ↦ ?_
    budget_seed := I.budget_seed
    later := later
    start := start
    level := level
    lt_later := T.lt_later
    later_lt := T.later_lt
    start_lt := T.start_lt
    height_start := T.height_start
    height_start_le := T.height_start_le
    height_later := T.height_later }, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
    ⟨μ * (ε ^ 2 * R₀), hmargin, hout _ (le_max_right _ _)⟩,
    fun y hy t ht θ v hv ↦ (hnearS y hy t ht θ v hv).trans (hpow (by omega)),
    fun k y hy t ht θ v hv ↦ (hnearC k y hy t ht θ v hv).trans (hpow (by omega))⟩
  · obtain ⟨o, ho⟩ := hcover y
    have h₁ := (hsigns o).handover y ho θ w hw
    have h₂ := (hnear o y ho (ε ^ 2 * R₀) hstart θ w hw).trans (hpow (Nat.le_add_right (N₃ + 1) (p + 3)))
    rw [congrFun (dampingAmbientWord_sub J hr₁ (hG o) w hw) _] at h₁
    rw [congrFun (dampingAmbientWord_sub J hr₂ (hG o) w hw) _] at h₂
    rw [congrFun (dampingAmbientWord_sub J hr₁ hr₂ w hw) _]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (dampingAmbientWord J (G o) w
      (height (ε ^ 2 * R₀, θ, (y : Space)), (θ, (y : Space)))) _).trans ?_
    rw [norm_sub_rev] at h₂
    have hpN : 0 ≤ ε ^ N₃ := by positivity
    calc _ ≤ ε ^ (N₃ + 1) + ε ^ (N₃ + 1) := add_le_add h₁ h₂
      _ = (2 * ε) * ε ^ N₃ := by ring
      _ ≤ 1 * ε ^ N₃ := mul_le_mul_of_nonneg_right (by linarith only [hε16']) hpN
      _ = _ := one_mul _
  · obtain ⟨o, ho⟩ := hcover y
    have hb := (hsigns o).budget y ho t ht θ hκ
    refine hb.outerExact_of_words (σ := ε ^ (p + 3)) hα.le hα₁ hε hε₁ I.radius_eq
      (hcomp.reference_smooth.of_le (by simp)) ((hG o).of_le (by exact_mod_cast (by omega : 1 ≤ 4 * m + 20)))
      (fun v hv ↦ (hnear o y ho t (Ioo_subset_Icc_self ht) θ v (by omega)).trans
        (hpow (Nat.le_add_left (p + 3) (N₃ + 1)))) ?_
    have h₁ : 24 * (ε⁻¹ * (1 + ‖Ω‖) * ε ^ (p + 3)) ≤ ε ^ (p + 1) := by
      calc 24 * (ε⁻¹ * (1 + ‖Ω‖) * ε ^ (p + 3)) = (24 * (1 + ‖Ω‖)) * (ε⁻¹ * ε ^ (p + 3)) := by ring
        _ ≤ ε⁻¹ * (ε⁻¹ * ε ^ (p + 3)) := mul_le_mul_of_nonneg_right hΩε (by positivity)
        _ = _ := by
          field_simp
          ring
    linarith only [h₁, I.gap_ge]

end NLW
