module

public import NLW.Acoustic.LogFaceRayCoordinates

/-! # The actual logarithmic ray field is not globally continuous

Steps 1 and 2 of the proof of Proposition 8.1.

At zero control the position velocity of `logFaceRayField k m Ω δ c` is the
covector gradient of the magnitude `k` at the unit direction. For the limiting
joined-graph magnitude this gradient is homogeneous of degree zero in the
direction, and its pairing with a direction `e` equals `k` on `e` by Euler's
identity. Approaching zero direction along `e` and along `-e` gives two limits
of opposite sign. Hence, if `b` is `C^1` and positive on some direction, the limiting
joined-graph field is discontinuous on the full ambient domain
`(Fin 11 → ℝ) × ℝ`. Nothing is claimed about its restriction to a support.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "Ray" => (Fin 11 → ℝ)

/-- Euler's identity for the covector gradient of a positively homogeneous symbol. -/
theorem torusRay_inner_fiberGrad_self_of_homogeneous {f : TorusRayPhase Space → ℝ}
    (hh : torus_ray_pos_homogeneous f) {q : TorusRayPhase Space}
    (hd : DifferentiableAt ℝ f q) :
    ⟪torusRayFiberGrad f q, q.2.2⟫_ℝ = f q := by
  rw [torus_ray_inner_fiberGrad]
  let L := ContinuousLinearMap.toSpanSingleton ℝ ((0, 0, q.2.2) : TorusRayPhase Space)
  have hL : HasDerivAt (fun s : ℝ ↦ torusRayFiberScale s q) (0, 0, q.2.2) 1 := by
    have h := (L.hasFDerivAt (x := (1 : ℝ))).hasDerivAt.const_add
      ((q.1, q.2.1, 0) : TorusRayPhase Space)
    convert h using 1
    · ext s <;> simp [L]
    · simp [L]
  have hh' : HasFDerivAt f (fderiv ℝ f q) (torusRayFiberScale 1 q) := by
    simpa only [torusRayFiberScale_apply, one_smul, Prod.eta] using hd.hasFDerivAt
  have h := hh'.comp_hasDerivAt (1 : ℝ) hL
  have he : (fun s : ℝ ↦ f (torusRayFiberScale s q)) =ᶠ[𝓝 1] fun s ↦ s * f q := by
    filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 from zero_lt_one)] with t ht
    exact hh t ht q
  exact (h.congr_of_eventuallyEq he.symm).unique
    (by simpa only [one_mul] using (hasDerivAt_id' (1 : ℝ)).mul_const (f q))

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {b : P × (TorusPhase × Space) → Space →L[ℝ] Space}

/-- The position velocity of the ray field at zero control is the covector
gradient of the magnitude at the unit direction. -/
theorem logFaceRayField_zero_position (k m : TorusRayPhase Space → ℝ) (Ω : ℝ × ℝ)
    (δ c : ℝ) (r : Ray) :
    (logFaceRayToResolved (logFaceRayField k m Ω δ c r 0).1).2.1 =
      torusRayFiberGrad k (resolvedRayUnit (logFaceRayToResolved r)) := by
  rw [logFaceRayField_apply]
  simp only [logFaceRayToResolved_resolvedToRay]
  rw [resolved_rayVelocity_apply, resolved_raySplit_apply, torusRayVelocity_apply]
  simp

/-- The pairing of the zero-control position velocity with a direction `e` along
the ray `t • e`, `t > 0`, is the magnitude on `e`. -/
theorem inner_logFaceRayField_zero_position_graphJoin (B : P × (TorusPhase × Space) → Space)
    (p₀ : P) (Ω : ℝ × ℝ) (δ c : ℝ) (hb : ContDiff ℝ 1 b) {p : TorusPhase} {x e : Space}
    (he : 0 < ⟪b (p₀, p, x) e, e⟫_ℝ) (l : ℝ) {t : ℝ} (ht : 0 < t) :
    ⟪(logFaceRayToResolved (logFaceRayField (graphJoinLimitMagnitude b p₀)
        (graphJoinLimitMomentum B p₀) Ω δ c (logFaceResolvedToRay (p, x, l, t • e)) 0).1).2.1,
      e⟫_ℝ = graphJoinLimitMagnitude b p₀ (p, x, e) := by
  set k := graphJoinLimitMagnitude b p₀
  rw [logFaceRayField_zero_position, logFaceRayToResolved_resolvedToRay]
  have hU : resolvedRayUnit ((p, x, l, t • e) : ResolvedRayPhase Space) = (p, x, t • e) := rfl
  rw [hU]
  have hb₀ : ContDiff ℝ 1 (fun u : TorusPhase × Space ↦ b (p₀, u)) :=
    hb.comp (contDiff_const.prodMk contDiff_id)
  have hpos : 0 < ⟪b (p₀, p, x) (t • e), t • e⟫_ℝ := by
    rw [map_smul, real_inner_smul_left, real_inner_smul_right, ← mul_assoc]
    exact mul_pos (mul_pos ht ht) he
  have hd : DifferentiableAt ℝ k (p, x, t • e) :=
    (contDiffAt_graph_hamiltonianK (q := (p, x, t • e)) hb₀.contDiffAt hpos).differentiableAt
      one_ne_zero
  have hE := torusRay_inner_fiberGrad_self_of_homogeneous
    (graph_hamiltonianK_pos_homogeneous _) hd
  have hs : k (p, x, t • e) = t * k (p, x, e) :=
    graph_hamiltonianK_pos_homogeneous _ t ht (p, x, e)
  change ⟪torusRayFiberGrad k (p, x, t • e), t • e⟫_ℝ = k (p, x, t • e) at hE
  rw [real_inner_smul_right, hs] at hE
  exact mul_left_cancel₀ ht.ne' hE

/-- The fields (8.9): the ray field of the limiting joined-graph symbols is not continuous on the
full domain `(Fin 11 → ℝ) × ℝ` when `b` is `C^1` and positive on one direction `e`. No claim is made
for restrictions to a support. -/
theorem not_continuous_logFaceRayField_graphJoin (B : P × (TorusPhase × Space) → Space)
    (p₀ : P) (Ω : ℝ × ℝ) (δ c : ℝ) (hb : ContDiff ℝ 1 b) {p : TorusPhase} {x e : Space}
    (he : 0 < ⟪b (p₀, p, x) e, e⟫_ℝ) :
    ¬ Continuous (fun z : Ray × ℝ ↦ logFaceRayField (graphJoinLimitMagnitude b p₀)
      (graphJoinLimitMomentum B p₀) Ω δ c z.1 z.2) := by
  intro hA
  let g : Ray → Space := fun r ↦ (logFaceRayToResolved (logFaceRayField
    (graphJoinLimitMagnitude b p₀) (graphJoinLimitMomentum B p₀) Ω δ c r 0).1).2.1
  have h0 : Continuous fun r : Ray ↦ ((r, (0 : ℝ)) : Ray × ℝ) :=
    continuous_id.prodMk continuous_const
  have h1 : Continuous fun r : Ray ↦ (logFaceRayField (graphJoinLimitMagnitude b p₀)
      (graphJoinLimitMomentum B p₀) Ω δ c r 0).1 := by
    have h := (continuous_fst.comp hA).comp h0
    exact h
  have hg : Continuous g :=
    (continuous_fst.comp (continuous_snd.comp logFaceRayToResolved.continuous)).comp h1
  have hk : 0 < graphJoinLimitMagnitude b p₀ (p, x, e) := graph_hamiltonianK_pos he
  have hlim (f : Space) (hf : 0 < ⟪b (p₀, p, x) f, f⟫_ℝ) :
      ⟪g (logFaceResolvedToRay (p, x, 0, 0)), f⟫_ℝ = graphJoinLimitMagnitude b p₀ (p, x, f) := by
    let s : ℝ → Ray := fun t ↦ logFaceResolvedToRay (p, x, 0, t • f)
    have hs : Continuous s := logFaceResolvedToRay.continuous.comp
      (continuous_const.prodMk (continuous_const.prodMk
        (continuous_const.prodMk (continuous_id.smul continuous_const))))
    have hF : Continuous fun t ↦ ⟪g (s t), f⟫_ℝ := (hg.comp hs).inner continuous_const
    have hT : Tendsto (fun t ↦ ⟪g (s t), f⟫_ℝ) (𝓝[>] 0) (𝓝 ⟪g (s 0), f⟫_ℝ) :=
      hF.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hEq : (fun t ↦ ⟪g (s t), f⟫_ℝ) =ᶠ[𝓝[>] 0] fun _ ↦ graphJoinLimitMagnitude b p₀ (p, x, f) :=
      eventually_nhdsWithin_of_forall fun t ht ↦
        inner_logFaceRayField_zero_position_graphJoin B p₀ Ω δ c hb hf 0 ht
    have h0 : s 0 = logFaceResolvedToRay (p, x, 0, 0) := by simp [s]
    rw [← h0]
    exact tendsto_nhds_unique hT (tendsto_const_nhds.congr' hEq.symm)
  have hneg : 0 < ⟪b (p₀, p, x) (-e), -e⟫_ℝ := by
    rw [map_neg, inner_neg_left, inner_neg_right, neg_neg]
    exact he
  have h₁ := hlim e he
  have h₂ := hlim (-e) hneg
  have hk' : graphJoinLimitMagnitude b p₀ (p, x, -e) = graphJoinLimitMagnitude b p₀ (p, x, e) := by
    change Real.sqrt _ = Real.sqrt _
    simp only [map_neg, inner_neg_left, inner_neg_right, neg_neg]
  rw [inner_neg_right, hk', ← h₁] at h₂
  linarith only [h₂, h₁, hk]

end NLW
