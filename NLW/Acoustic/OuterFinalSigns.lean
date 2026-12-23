module

public import NLW.Acoustic.OuterFinalRefs
public import NLW.Acoustic.OuterExactComparisonData
public import NLW.Acoustic.OuterChartBudgetPoint
public import NLW.Acoustic.SeedInnerBounds
import all NLW.Acoustic.OuterDampingAmbient
import all NLW.Acoustic.OuterExactModelCurrent
import all NLW.Acoustic.OuterExactPartition
import NLW.Acoustic.OuterChartBudgetMain
import NLW.Acoustic.OuterOverlapHandover
import NLW.Acoustic.OuterSlowBudget
import NLW.Acoustic.SeedTaperFamily
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The signs and the handover of the pieces for the actual histories

Sections 6.3 and 6.4 (Theorem 2, (2.7) and (2.10), and Proposition 4.3 at `s = ε² R₀`). The slow
reference and the chart references of a history have the signs and sizes of the first derivatives
used in the composition, `OuterExactPieceSigns`, and the chart references are close to the
transition reference on the graph `s = ε² R₀`. For the slow reference this closeness is a
hypothesis; `OuterSlowStartHandover` (`exists_outerSlowStart_handover`) proves it.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Phys" => AcousticPhysicalSectionPoint
local notation "MixedLetter" => AcousticMixedLetter

/-- The signs of the slow piece. For fixed constants `C₀ ≥ 0`, `Rs ≥ 1` of the slow solution and `c₀`, and all small `ε`: if the pieces `OuterExactOutgoingPieces` contain a slow solution on `[ε² Rs, 3 / 2 + ε²]` with these
constants, and if the words of `ref₁ - Gs` on the graph `s = ε² R₀` over the slow set are at most `σ`, then the slow piece satisfies `OuterExactPieceSigns` with every gap
`ς ≤ 1 / 8`, `cb ≤ 3 / 4`, `Cb ≥ 3` and `A ≥ ε + ς`. -/
theorem eventually_outerFinal_slow_signs {C₀ Rs : ℝ} (c₀ : ℝ) (hC₀ : 0 ≤ C₀) (hRs : 1 ≤ Rs) : ∀ᶠ ε : ℝ in 𝓝[>] 0,
    ∀ {κ : Type} [Fintype κ] {n₀ : ℕ} {pole : Fin n₀ → UnitSphere} {ρ : Fin n₀ → Space → UnitSphere} {M q p Hr N A₀ k m : ℕ}
      {Cc Cr μ Λ α ℓ J R s₀ Γ R₀ L cb Cb A ς σ : ℝ} {Ω : Angles} {height ref₁ : Phys → ℝ} {cen : κ → UnitSphere} {D : Set UnitSphere}
      {Ri Gi : Space → ℝ} {V P : ℝ × Space → ℝ} {Gs : Phys → ℝ} {Gc : κ → Phys → ℝ},
      OuterExactOutgoingPieces pole ρ M q p Hr N A₀ k C₀ Cc Cr μ Λ ε α ℓ c₀ J R (ε ^ 2 * Rs) (3 / 2 + ε ^ 2) (ε ^ 2 * R₀) (3 / 2) s₀ Γ Rs Ω height
        cen D Ri Gi V P Gs Gc → nullSphereRadius (α * L) = ε * J → 0 < J → cb ≤ 3 / 4 → 3 ≤ Cb → ς ≤ 1 / 8 → ε + ς ≤ A →
      (∀ y ∈ outerExactSlowSet (ε * J) R cen, ∀ (θ : Angles) (w : List MixedLetter), w.length ≤ 4 * m + 20 →
        ‖dampingAmbientWord J (fun z ↦ ref₁ z - Gs z) w (height (ε ^ 2 * R₀, θ, (y : Space)), (θ, (y : Space)))‖ ≤ σ) →
      OuterExactPieceSigns ε α L J cb Cb A ς σ R₀ m Ω height ref₁ Gs (outerExactSlowSet (ε * J) R cen) := by
  filter_upwards [eventually_outerSlow_budget c₀ hC₀ hRs] with ε hbud
  intro κ _ n₀ pole ρ M q p Hr N A₀ k m Cc Cr μ Λ α ℓ J R s₀ Γ R₀ L cb Cb A ς σ Ω height ref₁ cen D Ri Gi V P Gs Gc Pc hrad hJ hcb hCb hς hA hhand
  refine ⟨hhand, fun y hy t ht θ _ ↦ ?_⟩
  have htI := Ioo_subset_Icc_self ht
  have hst := Pc.slow_time t htI θ y hy
  refine hbud hrad hJ Pc.slow Pc.slow_bounds Pc.slow_order (by omega) Pc.slow_open (Pc.slow_set hy) hst (Pc.slow_one _ hst y hy) ?_ hcb hCb hς hA
  have h₁ := Pc.slow_eq _ hst y hy
  have hc : Continuous fun z : Phys ↦ ((z.1, z.2.2) : ℝ × Space) := continuous_fst.prodMk continuous_snd.snd
  refine (hc.continuousAt.eventually h₁).mono fun z hz ↦ ?_
  exact (Pc.slow_angles z.1 z.2.1 0 z.2.2).trans hz

/-- `OuterChartRefSolution` with a larger exponent of the polynomial bounds. -/
private theorem refSolution_exponent {ε C s : ℝ} {M q q' : ℕ} {O : OuterProfile} {F : OuterFrame} {g w : OuterChartPoint → ℝ} {p : Fin 2 → OuterChartPoint → ℝ}
    {ζ : OuterChartPoint} (h : OuterChartRefSolution ε C s M q O F g w p ζ) (hε : 0 < ε) (hε₁ : ε ≤ 1) (hq : q ≤ q') :
    OuterChartRefSolution ε C s M q' O F g w p ζ := by
  have h₁ : (ε ^ q)⁻¹ ≤ (ε ^ q')⁻¹ := inv_anti₀ (pow_pos hε _) (pow_le_pow_of_le_one hε.le hε₁ hq)
  exact { h with
    height_word := h.height_word.mono h₁
    potential_word := h.potential_word.mono h₁ }

/-- **The signs and the handover of the chart pieces for the actual histories.** The order of the constants: the order `m` of the comparison, the order `mc ≥ 6` of the control and the constant `K` of the outgoing solutions; a lower
bound `Rm` for `R₀ = n + 2`; the bounds `B`, `c > 0` of the traces and the right end `hi ≥ R₀ + 4`; the constant `C₁` of the chart bounds; the exponents `q₁ ≤ q` and the accuracy `N₃`; then `Nj` and the order `A₁` of the residuals. Then
follow a history with `d ≥ 600`, its traces with an inward residual of order `m' ≥ A₁`, a layer with right end `hi` and residual of order at least `m' - 2`, a family of outgoing data; and the bound for `ε`. For references `OuterFinalRefs` of order
`4 m + 20` whose height has positive words through order `4 m + 22` at most `ε ^ (-q)` after `s = ε² R₀`, every chart reference satisfies `OuterExactPieceSigns` relative to the transition reference of the layer, with closeness `ε ^ (N₃ + 1)`, over
the support of the cutoff of its disk, for every gap `ς` with `8 C ς ≤ 1`, `C = outerChartBudgetConst`, and every `A ≥ 1`. -/
theorem SeedTaperHistory.exists_outerFinal_chart_signs {N Λ : ℕ} (hN' : 2457600 ≤ N) {hN : 0 < N} {hΛ : 4 ≤ Λ} (m : ℕ) {mc : ℕ} (hmc : 6 ≤ mc) {K : ℝ} (hK : 0 ≤ K) :
    ∃ Rm ≥ (1 : ℝ), ∀ n, Rm ≤ outerChartStart n → ∀ (B : ℕ → ℝ) {c : ℝ}, 0 < c → ∀ hi, outerChartStart n + 4 ≤ hi → ∀ {C₁ : ℝ}, 0 ≤ C₁ →
      ∀ q₁ q N₃ : ℕ, q₁ ≤ q → ∃ Nj A₁ : ℕ,
      ∀ {aStar d : ℝ} {r : ℕ} {H : SeedTaperHistory hN hΛ aStar d r}, 0 < seedTaperEll N Λ aStar → 600 ≤ d →
      ∀ {T : SeedTaperTraces H.family.atlas}, T.inward = H.potential → T.outgoing = H.family.outgoing → T.SeedInnerBounds B c →
      ∀ {m' : ℕ}, A₁ ≤ m' → OuterChartInwardResidual T (seedTaperEll N Λ aStar) m' →
      ∀ {J₀ : ℕ} (D : OuterChartLayer T J₀ n), D.hi = hi → m' ≤ J₀ + 2 → ∀ {ε₂ : ℝ} {I : H.OuterChartPackets → OuterChartInput}, 0 < ε₂ →
      OuterChartLayerInput H.family.atlas (outerChartPacketEnvelope H.family) H.outerChartMean H.outerChartIndex H.outerChartRadiusOf
        (seedTaperEll N Λ aStar) ε₂ I → ∀ {η : ℝ} (hη : 0 < η), ∃ ε₀ > (0 : ℝ), ∀ (u : H.Index) (hu : H.family.atlas.eps u ≤ D.ε₀), u.eps < ε₀ →
      ∀ {Rs C₀ Γ J : ℝ} {height Gs : Phys → ℝ} {Gl : Fin (H.packet u).count → Phys → ℝ} {Hs : Angles × Space → ℝ} {e : Phys → ℝ},
      H.OuterFinalRefs D I (seedTaperEll N Λ aStar) K C₁ Rs C₀ Γ mc (4 * m + 20) q₁ u J height Gs Gl → (u.eps ^ Nj)⁻¹ ≤ J →
      SeedTaperHistory.OuterExactQuietLink T u Hs →
      (∀ t ∈ Ioo (0 : ℝ) (3 / 2), ∀ (θ : Angles) (y : UnitSphere), height (t, (θ, (y : Space))) =
        outerExactGraphHeight u.eps T.shift (outerGlobalPrimitive (H.packet u) u.eps η hη) Hs e (t, (θ, (y : Space)))) →
      (∀ v : List MixedLetter, 0 < v.length → v.length ≤ 4 * m + 22 → ∀ t ∈ Icc (u.eps ^ 2 * outerChartStart n) (3 / 2), ∀ (θ : Angles)
        (y : UnitSphere), ‖dampingAmbientWord J height v (t, (θ, (y : Space)))‖ ≤ (u.eps ^ q)⁻¹) →
      ∀ {ς A : ℝ}, 0 ≤ ς → 8 * outerChartBudgetConst * ς ≤ 1 → 1 ≤ A → ∀ k : (H.packet u).OuterFinalIndex,
        OuterExactPieceSigns u.eps u.alpha (u.eps ^ 2 * seedTaperEll N Λ aStar) J (1 / (2 * outerChartBudgetConst)) (4 * outerChartBudgetConst) A ς
          (u.eps ^ (N₃ + 1)) (outerChartStart n) m (outerGlobalClock N) height (H.seedInnerReference D.small D.good ⟨u, hu⟩) (Gl k.1)
            {y | (y : Space) ∈ tsupport (outerExactPartition (u.eps * J) (d / 6) (H.packet u).outerFinalCenter (some k))} := by
  obtain ⟨Rb, hRb, hbud⟩ := exists_outerChartBudget_packet hN' (hN := hN) (hΛ := hΛ) hmc hK
  obtain ⟨Rh, hRh, hhand⟩ := exists_outerOverlap_handover hN' (hΛ := hΛ) (4 * m + 20) mc K
  refine ⟨max Rb Rh, hRb.trans (le_max_left _ _), fun n hn B {c} hc hi hhi {C₁} hC₁ q₁ q N₃ hq ↦ ?_⟩
  obtain ⟨Nj, A₁, hhand⟩ := hhand n ((le_max_right _ _).trans hn) B hc hi hhi hC₁ q (N₃ + 1)
  refine ⟨Nj, A₁, ?_⟩
  intro aStar d r H hℓ hd T hin hout hT m' hm' hres J₀ D hDhi hJ₀ ε₂ I hε₂ hI η hη
  obtain ⟨δ₁, hδ₁, hbud⟩ := hbud H D hε₂ hI ((le_max_left _ _).trans hn)
  obtain ⟨δ₂, hδ₂, hhand⟩ := hhand hℓ hin hout hT hm' hres D hDhi hJ₀ hη
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
  intro u hu huδ Rs C₀ Γ J height Gs Gl Hs e R hJN hlink heq hword ς A hς₀ hς hA k
  have hε := u.eps_pos
  have hS := H.scales u
  have hε₁ := hS.eps_le_one
  have hr₀ : 0 < u.radius := zero_lt_one.trans_le (H.packet u).radius_ge_one
  have hR₂ := two_le_outerChartStart n
  have hstart₀ : 0 < u.eps ^ 2 * outerChartStart n := mul_pos (pow_pos hε 2) (by linarith only [hR₂])
  have hdD : d ≤ u.packetScale := hS.d_le
  obtain ⟨C, Q, O, G, w₀, g₀, W, w, p, g, ⟨hC, hCK, -, hQK⟩, hsol, hg₀, hg, hgp, hnear, hGl⟩ := R.chart k.1
  have hdisk := H.outerFinal_disk_le (by linarith only [hd]) u k
  refine ⟨fun y hy θ v hv ↦ ?_, fun y hy t ht θ hκ ↦ ?_⟩
  · have hy₁ : u.radius * ‖(y : Space) - (H.packet u).outerFinalCenter k‖ ≤ 2 * (d / 6) := by
      have hy' : (y : Space) ∈ tsupport (outerExactPartition (u.eps * J) (d / 6) (H.packet u).outerFinalCenter (some k)) := hy
      rw [R.radius] at hy'
      exact outerExactDisk_support (by linarith only [hd]) hy'
    have hy₂ : u.radius * ‖(y : Space) - (H.packet u).centers k.1‖ + 17 ≤ 2 * u.packetScale := by
      have h₁ := mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub (y : Space) ((H.packet u).outerFinalCenter k : Space)
        ((H.packet u).centers k.1)) hr₀.le
      have h₂ : dist ((H.packet u).outerFinalCenter k) ((H.packet u).centers k.1) < u.packetScale / u.radius :=
        (H.packet u).geometry.inner_subset k.1 k.2.2
      have h₃ := (mul_lt_mul_of_pos_left h₂ hr₀).le
      rw [mul_div_cancel₀ _ hr₀.ne'] at h₃
      change u.radius * ‖((H.packet u).outerFinalCenter k : Space) - (H.packet u).centers k.1‖ ≤ _ at h₃
      linarith only [h₁, h₃, hy₁, hdD, hd]
    have h₁ := hhand u hu k.1 (huδ.trans_le (min_le_right _ _)) R.radius hJN hlink R.height_smooth R.height_periodic (fun z ↦ (R.height_rate z).ne)
      (fun v hv₀ hv t ht θ y _ ↦ (hword v hv₀ (by omega) t ht θ y).trans
        (inv_anti₀ (pow_pos hε _) (pow_le_pow_of_le_one hε.le hε₁ (Nat.le_succ q)))) heq hC hCK hsol hg hgp
      (fun ζ hζ hζ' ↦ ⟨(hnear ζ hζ hζ').1, refSolution_exponent (hnear ζ hζ hζ').2 hε hε₁ hq⟩) y hy₂ (u.eps ^ 2 * outerChartStart n)
      ⟨le_rfl, mul_le_mul_of_nonneg_left (by linarith only) (sq_nonneg _)⟩ θ v hv
    rw [hGl]
    exact h₁
  · have h₁ := hbud u (huδ.trans_le (min_le_left _ _)) (α := u.alpha) (L := u.eps ^ 2 * seedTaperEll N Λ aStar) (J := J) (height := height) hη hS.alpha_pos.le
      (hS.alpha_lt.le.trans (by norm_num)) rfl R.radius hlink (fun t ht θ y ↦ heq t ⟨hstart₀.trans ht.1, ht.2⟩ θ y) k.1 hC hCK hQK hsol hg₀ hg
      (fun ζ hζ hζ' ↦ (hnear ζ hζ hζ').1) (R := d / 6) (cen := (H.packet u).outerFinalCenter) (k := k) (by linarith only [hd]) hdisk hς₀ hς hA y hy t ht θ hκ
    rw [hGl]
    exact h₁

end NLW
