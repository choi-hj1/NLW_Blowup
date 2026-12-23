module

public import NLW.Acoustic.OuterChartDataLayerUniform
public import NLW.Acoustic.OuterPhaseExpandMatched
import NLW.Acoustic.OuterChartBootClose
import NLW.Acoustic.OuterChartDataInitial
import NLW.Acoustic.OuterPhaseExpandSlowInt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The exact outgoing solutions which start from the layer

Section 4.4, (4.23) and the proof of Theorem 2. An exact solution on a chart which starts from the
transition layer has all properties which the expansion of the phase uses, if the outgoing potential
is smooth and if the difference of the potentials on the initial graph has small slow derivatives.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

variable {ε : ℝ}

/-- The spatial words of a function which is smooth near a point of a section are the words of its restriction
to the section, if the restriction is equal to `g` near the point. -/
private theorem word_section {f : OuterChartPoint → ℝ} {g : InwardTraceParameters → ℝ} {s : ℝ}
    {Y : InwardTraceParameters} (hf : ∀ᶠ z in 𝓝 ((s, Y) : OuterChartPoint), ContDiffAt ℝ ∞ f z)
    (hg : ∀ᶠ y in 𝓝 Y, f (s, y) = g y) (v : List BootLetter) :
    outerChartWord (outerChartLetter ε) (v.map some) f (s, Y) = outerChartWord outerChartDirection v g Y := by
  obtain ⟨h, hh, he⟩ := outerChart_exists_germ_of_eventually hf
  obtain ⟨V, hV, hVo, hzV⟩ := eventually_nhds_iff.mp he
  have h₁ : outerChartWord (outerChartLetter ε) (v.map some) h (s, Y) =
      outerChartWord (outerChartLetter ε) (v.map some) f (s, Y) :=
    outerChartWord_congr_of_isOpen hVo (fun x hx ↦ hV x hx) _ hzV
  have hc : ContinuousAt (fun y : InwardTraceParameters ↦ ((s, y) : OuterChartPoint)) Y := by fun_prop
  obtain ⟨U, hU, hUo, hYU⟩ := eventually_nhds_iff.mp ((hc.eventually he).and hg)
  have h₂ : outerChartWord outerChartDirection v (fun y ↦ h (s, y)) Y = outerChartWord outerChartDirection v g Y :=
    outerChartWord_congr_of_isOpen hUo (fun y hy ↦ (hU y hy).1.trans (hU y hy).2) _ hYU
  rw [← h₁, ← h₂]
  exact outerChartWord_slice ε hh v s Y

/-- The spatial words of the speed `d_B = 1 - ε² ∂ₛ Q` of the graphs, from the scaled words of `Q`. -/
private theorem speed_word_le {O : OuterProfile} (hQ : ContDiff ℝ ∞ O.Q) {B : ℝ} {z : OuterChartPoint} (hε : 0 < ε)
    (hε₁ : ε ≤ 1) (h : ∀ u : List (Option BootLetter), u.length ≤ 3 →
      |outerChartWord (outerScaledLetter ε) u O.Q z| ≤ B) {v : List BootLetter} (hv : v.length ≤ 2) :
    |outerChartWord (outerChartLetter ε) (v.map some) (O.d ε) z| ≤ 1 + B ∧
      |outerChartWord (outerChartLetter ε) (v.map some) (fun q ↦ O.d ε q - 1) z| ≤ ε * B := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (h [] (by simp))
  have hT : ContDiff ℝ ∞ (inwardTraceDirectional (outerScaledLetter ε none) O.Q) :=
    contDiff_inwardTraceDirectional hQ _
  -- `d_B - 1` is `-ε` times one scaled radial derivative of `Q`.
  have hd (q : OuterChartPoint) : O.d ε q - 1 = -ε * inwardTraceDirectional (outerScaledLetter ε none) O.Q q := by
    have h₁ : inwardTraceDirectional (outerScaledLetter ε none) O.Q q = ε * outerChartTime O.Q q := by
      change fderiv ℝ O.Q q (ε, 0) = ε * fderiv ℝ O.Q q (1, 0)
      have h₂ : ((ε, 0) : OuterChartPoint) = ε • ((1, 0) : OuterChartPoint) := by simp
      rw [h₂, map_smul, smul_eq_mul]
    rw [h₁]
    unfold OuterProfile.d OuterProfile.d₁
    ring
  have hletters (f : OuterChartPoint → ℝ) : outerChartWord (outerChartLetter ε) (v.map some) f =
      outerChartWord (outerScaledLetter ε) (v.map some) f := by
    unfold outerChartWord
    rw [List.map_map, List.map_map]
    rfl
  have hword : |outerChartWord (outerChartLetter ε) (v.map some) (fun q ↦ O.d ε q - 1) z| ≤ ε * B := by
    have h₁ : (fun q ↦ O.d ε q - 1) = fun q ↦ -ε * inwardTraceDirectional (outerScaledLetter ε none) O.Q q :=
      funext hd
    rw [h₁, hletters, outerChartWord_const_mul _ hT, abs_mul, abs_neg, abs_of_pos hε]
    refine mul_le_mul_of_nonneg_left ?_ hε.le
    have h₂ : outerChartWord (outerScaledLetter ε) (v.map some)
        (inwardTraceDirectional (outerScaledLetter ε none) O.Q) =
          outerChartWord (outerScaledLetter ε) (none :: v.map some) O.Q := by
      rw [outerChartWord_cons]
      exact outerChartWord_directional hQ _ _
    rw [h₂]
    exact h _ (by simp only [List.length_cons, List.length_map]; omega)
  refine ⟨?_, hword⟩
  -- The word of the constant one.
  have hdiff : ContDiff ℝ ∞ fun q ↦ O.d ε q - 1 := by
    have h₁ : (fun q ↦ O.d ε q - 1) = fun q ↦ -ε * inwardTraceDirectional (outerScaledLetter ε none) O.Q q :=
      funext hd
    rw [h₁]
    exact contDiff_const.mul hT
  have hsum : outerChartWord (outerChartLetter ε) (v.map some) (O.d ε) z =
      outerChartWord (outerChartLetter ε) (v.map some) (fun _ ↦ (1 : ℝ)) z +
        outerChartWord (outerChartLetter ε) (v.map some) (fun q ↦ O.d ε q - 1) z := by
    have h₁ : O.d ε = fun q ↦ 1 + (O.d ε q - 1) := funext fun q ↦ (add_sub_cancel _ _).symm
    conv_lhs => rw [h₁]
    rw [outerChartWord_add contDiff_const hdiff]
  have hone : |outerChartWord (outerChartLetter ε) (v.map some) (fun _ ↦ (1 : ℝ)) z| ≤ 1 := by
    cases v with
    | nil =>
      change |(1 : ℝ)| ≤ 1
      rw [abs_one]
    | cons j v =>
      have h₁ : outerChartWord (outerChartLetter ε) ((j :: v).map some) (fun _ ↦ (1 : ℝ)) z = 0 := by
        have h₂ := congrFun (outerChartWord_directional (δ := outerChartLetter ε)
          (contDiff_const (c := (1 : ℝ))) (v.map some) (outerChartLetter ε (some j))) z
        rw [List.map_cons, outerChartWord_cons, ← h₂]
        have h₃ : inwardTraceDirectional (outerChartLetter ε (some j)) (fun _ : OuterChartPoint ↦ (1 : ℝ)) =
            fun _ ↦ (0 : ℝ) * 0 := by
          funext q
          simp [inwardTraceDirectional]
        rw [h₃, outerChartWord_const_mul _ contDiff_const]
        exact zero_mul _
      rw [h₁, abs_zero]
      exact zero_le_one
  rw [hsum]
  refine (abs_add_le _ _).trans (add_le_add hone (hword.trans ?_))
  exact mul_le_of_le_one_left hB hε₁

variable {ι K : Type*} {S : SeedTaperAtlas ι K} {T : SeedTaperTraces S} {N Λ : ℕ} {lam : K → ℝ × ℝ → ℝ}

/-- **The solutions of the chart construction have the properties of `OuterPhaseExpandMatched`.** Let `G` be an exact solution
on the chart `k` which starts from the transition layer, in the sense of `OuterChartLayerSolution` of an order `m`, with a
nonnegative reach constant `C` and with constants at most `B ≥ 0`. Let `R₀ ≥ B + 1`, `ε² R₀ ≤ 3/2` and
`ε (B + 1) ≤ 1/2`. Two properties are assumed which the structure does not contain: the outgoing potential `Gout` is smooth
for heights between `-1` and `1`, and the words of length one and two of the initial difference `g₀` of the potentials are
at most `X₀`. Then `OuterPhaseExpandMatched` holds with the constant `B` for the control and `1 + B` for the graphs, over
the points of the initial disk with `ε² < s < 13/8` whose graph has a height between `-1` and `1`. -/
theorem OuterChartLayerSolution.finalPhaseBounds_matched {ℓ B C Q b ρ X₀ : ℝ} {m J n : ℕ} {D : OuterChartLayer T J n}
    {k : K} {o : ℝ × ℝ} {O : OuterProfile} {Gout G : OuterChartPoint → ℝ} {w₀ g₀ : InwardTraceParameters → ℝ}
    {W : Set OuterChartPoint} {w : OuterChartPoint → ℝ} {p : Fin 2 → OuterChartPoint → ℝ}
    (h : OuterChartLayerSolution N Λ lam ℓ m D k b B C Q ρ o O Gout G w₀ g₀ W w p) (hC : 0 ≤ C) (hQB : Q ≤ B)
    (hB : 0 ≤ B) (hR : B + 1 ≤ outerChartStart n) (hε : outerChartScale S k * (B + 1) ≤ 1 / 2)
    (hs₁ : outerChartScale S k ^ 2 * outerChartStart n ≤ 3 / 2)
    (hout : ContDiffOn ℝ ∞ Gout outerChartPhysicalDomain)
    (hg₀ : ∀ Y : InwardTraceParameters, bootRadius o Y.1 < ρ → ∀ v : List BootLetter, 1 ≤ v.length → v.length ≤ 2 →
      |outerChartWord outerChartDirection v g₀ Y| ≤ X₀) :
    OuterPhaseExpandMatched O (outerChartActualFrame N Λ) (outerChartScale S k) ((Λ : ℝ) / ((10 * N : ℕ) : ℝ)) C
      (outerChartStart n) ρ B (1 + B) X₀ o m (10 * N) G Gout w p
      {z | outerChartSlowPoint z ∈ slowCylinder o ρ (outerChartScale S k ^ 2) (13 / 8) ∧
        O.graphPoint (outerChartScale S k) z ∈ outerChartPhysicalDomain} := by
  obtain ⟨hε₀, hε₁⟩ := outerChartScale_mem S k
  set ε := outerChartScale S k with hεdef
  have hR₁ : 1 < outerChartStart n := one_lt_two.trans_le (two_le_outerChartStart n)
  have hR₀ : 0 < outerChartStart n := zero_lt_one.trans hR₁
  have hε₂ : 0 < ε ^ 2 := pow_pos hε₀ 2
  have hs₀ : ε ^ 2 < ε ^ 2 * outerChartStart n := lt_mul_of_one_lt_right hε₂ hR₁
  have hEB : ε * B ≤ 1 / 2 := by
    have : ε * (B + 1) = ε * B + ε := by ring
    linarith only [this, hε, hε₀]
  -- Heights strictly above `-1` need a little more than `ε² B ≤ 1/2`.
  have hεB : ε ^ 2 * B < 1 / 2 := by
    have h₁ : ε * (ε * B) ≤ 1 * (ε * B) := mul_le_mul_of_nonneg_right hε₁ (mul_nonneg hε₀.le hB)
    have h₂ : ε * B < 1 / 2 := by
      have : ε * (B + 1) = ε * B + ε := by ring
      linarith only [this, hε, hε₀]
    calc ε ^ 2 * B = ε * (ε * B) := by ring
      _ ≤ 1 * (ε * B) := h₁
      _ < 1 / 2 := by rwa [one_mul]
  -- The shrinking disks lie in the initial one.
  have hdisk {t : ℝ} (ht : ε ^ 2 * outerChartStart n ≤ t) {y : ℝ × ℝ}
      (hy : y ∈ slowDisk C ε (outerChartStart n) ρ o t) : bootRadius o y < ρ := by
    have h₁ := outgoingReach_mono hC hε₀ hR₀ le_rfl ht
    rw [outgoingReach_initial] at h₁
    have h₂ : bootRadius o y < ρ - outgoingReach C ε (outerChartStart n) t := hy
    linarith only [h₁, h₂]
  have hregion {t : ℝ} (ht : t ∈ Icc (ε ^ 2 * outerChartStart n) (3 / 2)) (Y : InwardTraceParameters) :
      ((t, Y) : OuterChartPoint) ∈ outerChartGraphRegion (ε ^ 2) :=
    ⟨hs₀.trans_le ht.1, ht.2.trans_lt (by norm_num)⟩
  have hQabs {t : ℝ} (ht : t ∈ Icc (ε ^ 2 * outerChartStart n) (3 / 2)) (Y : InwardTraceParameters) :
      |O.Q (t, Y)| ≤ B := h.profile.Q [] (Nat.zero_le _) _ (hregion ht Y)
  -- The graphs have heights between `-1` and `1`.
  have hheight {t : ℝ} (ht : t ∈ Icc (ε ^ 2 * outerChartStart n) (3 / 2)) (Y : InwardTraceParameters) :
      O.graphPoint ε (t, Y) ∈ outerChartPhysicalDomain := by
    obtain ⟨h₁, h₂⟩ := abs_le.mp (hQabs ht Y)
    have h₃ := mul_le_mul_of_nonneg_left h₁ hε₂.le
    have h₄ := mul_le_mul_of_nonneg_left h₂ hε₂.le
    have h₅ := mul_le_mul_of_nonneg_left hR hε₂.le
    change 1 - t + ε ^ 2 * O.Q (t, Y) ∈ Ioo (-1 : ℝ) 1
    constructor
    · linarith only [h₃, hεB, ht.2]
    · linarith only [h₄, h₅, ht.1, hε₂]
  have hmem {t : ℝ} (ht : t ∈ Icc (ε ^ 2 * outerChartStart n) (3 / 2)) (Y : InwardTraceParameters)
      (hY : bootRadius o Y.1 < ρ) : ((t, Y) : OuterChartPoint) ∈
        {z | outerChartSlowPoint z ∈ slowCylinder o ρ (ε ^ 2) (13 / 8) ∧
          O.graphPoint ε z ∈ outerChartPhysicalDomain} :=
    ⟨⟨⟨hs₀.trans_le ht.1, ht.2.trans_lt (by norm_num)⟩, hY⟩, hheight ht Y⟩
  have hopen : IsOpen {z : OuterChartPoint | outerChartSlowPoint z ∈ slowCylinder o ρ (ε ^ 2) (13 / 8) ∧
      O.graphPoint ε z ∈ outerChartPhysicalDomain} := by
    refine ((isOpen_slowCylinder _ _ _ _).preimage ?_).inter (isOpen_outerChartPhysicalDomain.preimage
      (OuterProfile.contDiff_graphPoint h.profile.smooth.Q).continuous)
    exact continuous_fst.prodMk continuous_snd.fst
  have hG {z : OuterChartPoint} (hz : outerChartSlowPoint z ∈ slowCylinder o ρ (ε ^ 2) (13 / 8)) :
      ContDiffAt ℝ ∞ G (O.graphPoint ε z) :=
    h.exact.exact.smooth.contDiffAt (h.exact.exact.isOpen.mem_nhds (h.exact.mem z hz))
  have hGout {z : OuterChartPoint} (hz : O.graphPoint ε z ∈ outerChartPhysicalDomain) :
      ContDiffAt ℝ ∞ Gout (O.graphPoint ε z) :=
    hout.contDiffAt (isOpen_outerChartPhysicalDomain.mem_nhds hz)
  have hwords {t : ℝ} (ht : t ∈ Icc (ε ^ 2 * outerChartStart n) (3 / 2)) (Y : InwardTraceParameters)
      (u : List (Option BootLetter)) (hu : u.length ≤ 3) :
      |outerChartWord (outerScaledLetter ε) u O.Q (t, Y)| ≤ B :=
    h.profile.Q u (by omega) _ (hregion ht Y)
  refine
    { profile := h.profile.smooth
      frame := fun v ↦ ?_
      isOpen := hopen
      mem := fun t ht Y hY ↦ hmem ht Y (hdisk ht.1 hY)
      smooth_exact := fun z hz ↦ hG hz.1
      smooth_out := fun z hz ↦ hGout hz.2
      smooth_w := h.exact.smooth_w
      periodic_w := h.exact.periodic_w
      smooth_p := h.exact.smooth_p
      periodic_p := h.exact.periodic_p
      velocity := fun z hz ↦ h.exact.velocity z hz.1
      gradient := fun z hz v ↦ h.exact.gradient z hz.1 v
      control := fun t ht ↦ (h.control t ht).outerChart_mono hQB hε₀.le hR₀.le
      initial := fun Y hY v hv₁ hv₂ ↦ ?_
      height := fun t ht Y _ ↦ ⟨?_, fun v hv ↦ ⟨?_, (speed_word_le h.profile.smooth.Q hε₀ hε₁ (hwords ht Y) hv).1⟩⟩ }
  · fin_cases v <;> simp [outerChartActualFrame, outgoingFlatAngular]
  · -- The initial difference of the potentials is `g₀`.
    have ht : ε ^ 2 * outerChartStart n ∈ Icc (ε ^ 2 * outerChartStart n) (3 / 2) := ⟨le_rfl, hs₁⟩
    have hY' := hdisk le_rfl hY
    have hev : ∀ᶠ z in 𝓝 ((ε ^ 2 * outerChartStart n, Y) : OuterChartPoint),
        ContDiffAt ℝ ∞ (O.graphDifference ε G Gout) z := by
      filter_upwards [hopen.mem_nhds (hmem ht Y hY')] with z hz
      have hgr := (OuterProfile.contDiff_graphPoint (ε := ε) h.profile.smooth.Q).contDiffAt (x := z)
      exact ((hG hz.1).comp z hgr).sub ((hGout hz.2).comp z hgr)
    have hstart : ∀ᶠ y in 𝓝 Y, O.graphDifference ε G Gout (ε ^ 2 * outerChartStart n, y) = g₀ y := by
      have h₁ : ∀ᶠ y : InwardTraceParameters in 𝓝 Y, bootRadius o y.1 < ρ :=
        ((continuous_bootRadius o).comp continuous_fst).continuousAt.eventually (gt_mem_nhds hY')
      exact h₁.mono fun y hy ↦ h.exact.start_potential y hy
    rw [word_section (ε := ε) hev hstart (v.map Sum.inr)]
    exact hg₀ Y hY' _ (by rwa [List.length_map]) (by rwa [List.length_map])
  · have h₁ := (speed_word_le h.profile.smooth.Q hε₀ hε₁ (hwords ht Y) (v := []) (by simp)).2
    have h₂ : |O.d ε (t, Y) - 1| ≤ ε * B := h₁
    linarith only [(abs_le.mp h₂).1, hEB]
  · refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
    have h₁ : outerChartWord (outerChartLetter ε) (v.map some) O.Q =
        outerChartWord (outerScaledLetter ε) (v.map some) O.Q := by
      unfold outerChartWord
      rw [List.map_map, List.map_map]
      rfl
    rw [h₁]
    exact hwords ht Y _ (by rw [List.length_map]; omega)

end NLW
