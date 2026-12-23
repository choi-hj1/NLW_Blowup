# Map of the proof

The theorem: for every sufficiently large odd integer $p$ there are smooth, compactly supported real data for which the solution of
$$u_{tt}-\Delta u+u^p=0\quad\text{in }\mathbb R^3$$
becomes unbounded in finite time. This page shows how the proof is put together. The numbers are those of the paper.

Words and letters used below:

* The solution is close to an oscillation $A\,P(\theta)$, where $P$ is the periodic solution of $P''+P^p=0$. The amplitude $A$ is determined by the *phase* $\theta$, and $\theta$ solves a quasilinear equation of its own, the *phase equation*.
* The solution is constructed near a backward light cone, whose vertex is the prospective blowup point. $\kappa$ is a rescaled distance from this cone: $\kappa=0$ on the cone and $\kappa>0$ inside. $R$ is the slope of the phase surfaces in the variable $\kappa$.
* $\varepsilon$ is a small number tied to $p$, comparable to $1/\log p$. $h$ is constant on the phase surfaces and tends to zero at the vertex.
* The *adjoint* is that of the wave operator linearized at the approximate wave.

## Diagram

An arrow from A to B means that the proof of B uses A, directly or through a statement which is not shown. Some arrows which also follow along a longer path are left out.

```mermaid
flowchart TD
  subgraph P["Phase and approximate wave"]
    %% radial = lem:center, lem:radial-expansion, lem:radial-bounds
    radial["Lemma 3.3, Lemma 3.4, Lemma 3.5<br/>Radial phase: slope 1/κ, never crosses the light cone"]
    %% triples = lem:triples
    triples["Lemma 3.6<br/>Many triples of small waves: negative cubic mean"]
    %% packets = lem:envelopes, lem:heat
    packets["Lemma 3.7, Lemma 3.8<br/>Waves live in separated packets, a slow mean in between"]
    %% inner = prop:incident
    inner["Proposition 3.9<br/>Approximate phase with waves, damped toward the center"]
    %% sign = lem:sign
    sign["Lemma 3.10<br/>The normal coefficient is negative near κ = 1"]
    %% layer = lem:layer
    layer["Proposition 4.3<br/>A thin layer changes the radial slope of the phase"]
    %% outgoing = prop:outgoing, lem:slow
    outgoing["Proposition 4.6, Lemma 4.7<br/>Leading equation solved outward, beyond the light cone"]
    %% interior = prop:linear
    interior["Proposition 5.3<br/>Linearized phase equation inverted inside, with polynomial loss"]
    %% inside = prop:seed
    inside["Proposition 6.1<br/>Exact phase from the center to the layer"]
    %% across = cor:references
    across["Corollary 6.4<br/>Exact phase continued across the light cone"]
    %% phase = prop:phase-geometry
    phase["Theorem 2<br/>Exact phases with signs and bounds, past the cone"]
    %% linphase = lem:torus-inverse
    linphase["Theorem 3<br/>Linearized phase equation solved, on torus and time line"]
    %% wave = prop:approx-wave
    wave["Proposition 2.1<br/>Approximate wave with an error of order h^199"]
  end
  subgraph A["Adjoint estimate"]
    %% hill = prop:gaps
    hill["Theorem 4<br/>Hill's equation: instability intervals, widths and quotients"]
    %% paths = prop:paths
    paths["Proposition 7.1<br/>Toward one of its ends, every trajectory moves in one time direction on average"]
    %% nomeasure = cor:ray-measure
    nomeasure["Corollary 7.2<br/>Trajectories transport no finite measure"]
    %% low = cor:low
    low["Corollary 8.4<br/>Functions violating the estimate tend to zero in L²"]
    %% transport = prop:transport
    transport["Proposition 8.6<br/>Limit measure of the gradients is transported along trajectories"]
    %% high = prop:high
    high["Proposition 8.1<br/>The gradients of these functions also tend to zero"]
    %% adjoint = prop:scalar
    adjoint["Theorem 5<br/>Compactly supported functions bounded by their adjoint image"]
  end
  subgraph S["Exact solution"]
    %% weights = prop:weights, cor:weighted-inverse
    weights["Proposition 9.1, Corollary 9.2<br/>One inverse whose solutions decay faster at higher frequencies"]
    %% backward = lem:backward
    backward["Lemma 9.8<br/>Backward evolution gains one derivative at high frequencies"]
    %% regular = prop:regular
    regular["Theorem 6<br/>One right inverse that serves at every order of smoothness"]
    %% near = prop:near-cone
    near["Proposition 2.2<br/>Exact smooth solution near the cone, by a contraction"]
    %% cauchy = prop:cauchy
    cauchy["Proposition 2.3<br/>Cauchy problem: local existence, finite speed, continuation criterion"]
    %% main = thm:main
    main["Theorem 1<br/>Finite-time blowup for every large odd power p"]
  end
  radial --> inner
  radial --> interior
  triples --> packets
  triples --> interior
  packets --> inner
  packets --> sign
  inner --> sign
  sign --> layer
  layer --> outgoing
  layer --> inside
  outgoing --> across
  interior --> inside
  interior --> linphase
  inside --> across
  across --> phase
  across --> linphase
  phase --> wave
  phase --> paths
  linphase --> wave
  linphase --> low
  wave --> low
  wave --> backward
  wave --> near
  hill --> transport
  hill --> weights
  paths --> nomeasure
  nomeasure --> high
  low --> transport
  low --> adjoint
  transport --> high
  high --> adjoint
  adjoint --> weights
  weights --> regular
  backward --> regular
  regular --> near
  near --> main
  cauchy --> main
```

## The statements

The last column gives the main Lean theorems behind each statement. All of them belong to the proof of the final theorem. How exactly they are related to the printed statement is said in [CORRESPONDENCE.md](CORRESPONDENCE.md).

| Statement | What it states and why it is needed | Lean |
|---|---|---|
| Lemma 3.3<!-- lem:center -->, Lemma 3.4<!-- lem:radial-expansion -->, Lemma 3.5<!-- lem:radial-bounds --> | The phase equation has exactly one radial solution which is smooth at the center. Its slope follows $R=1/\kappa$ and becomes singular at the cone, so another mechanism must carry the phase across. | [`exists_regular_radial_slope`](../NLW/Radial/Center.lean#L24)<br>[`exists_common_radial_series`](../NLW/Radial/CommonSeries.lean#L20) |
| Lemma 3.6<!-- lem:triples --> | One can choose $4N-1$ plane waves whose $N^2$ triples have a negative cubic mean, although the slope of each single wave is only $O(1/N)$. This is the source of the sign that the radial solution lacks. | [`angular_coherent_triples`](../NLW/Angular/Coherent.lean#L66) |
| Lemma 3.7<!-- lem:envelopes -->, Lemma 3.8<!-- lem:heat --> | The waves are placed in separated disks on the sphere. Between the disks a slowly varying mean, a solution of a heat equation, supplies the sign. The free region is needed again for the trajectories. | [`exists_angular_envelope`](../NLW/Angular/EnvelopeTheorem.lean#L26)<br>[`exists_angularHeatAdjusted_trace_bound`](../NLW/Angular/HeatTraceTheorem.lean#L21) |
| Proposition 3.9<!-- prop:incident --> | An approximate solution of any accuracy which is radial near the center and carries the waves near $\kappa=1$. Its construction is possible because the waves are damped toward the center. | [`exists_seedStageHistories`](../NLW/Acoustic/SeedStageCore.lean#L83)<br>[`SeedTaperHistory.exists_seedSource_source`](../NLW/Acoustic/SeedSourceActualMain.lean#L238) |
| Lemma 3.10<!-- lem:sign --> | On a suitable surface near $\kappa=1$, which moves with the waves, the coefficient of $\partial_\kappa R$ is negative. From this surface the phase equation can be solved outward as an initial value problem. | [`exists_seedStage_traces`](../NLW/Acoustic/SeedStageBounds.lean#L272) |
| Proposition 4.3<!-- lem:layer --> | In a layer of width about $\varepsilon^2$ the mean of $\partial_\kappa R$ changes from $-1$ to nearly $0$, while $R$ changes by $O(\varepsilon^2)$. This is where the phase leaves the radial solution. | [`SeedTaperCoeff.exists_res_eq`](../NLW/Acoustic/SeedTaperExpansion.lean#L226)<br>[`SeedTaperTraces.Small.exists_seedInner_model`](../NLW/Acoustic/SeedInnerActual.lean#L47) |
| Proposition 4.6<!-- prop:outgoing -->, Lemma 4.7<!-- lem:slow --> | The leading part of the phase equation is solved from the layer to beyond the cone, on the disks with waves and between them. Between them $\partial_\kappa R$ is negative, which is property (P4) of Theorem 2<!-- prop:phase-geometry -->. | [`exists_outerChart_matchedInput_of_bounds`](../NLW/Acoustic/OuterChartDataHistoryMatched.lean#L45)<br>[`SeedTaperHistory.exists_outerSlowStart_solution`](../NLW/Acoustic/OuterSlowStartSolution.lean#L66) |
| Proposition 5.3<!-- prop:linear --> | The linearized phase equation can be solved from the center to the layer, with a loss of a power of $\varepsilon$. The waves enter through a coefficient which is not small, and a special multiplier removes it. | [`exists_joinedLinearAt`](../NLW/Radial/JoinedLinearMainExists.lean#L70)<br>[`directionalJoinedLinearStatement`](../NLW/Radial/DirectionalLinearExists.lean#L66) |
| Proposition 6.1<!-- prop:seed --> | A contraction with the inverse of Proposition 5.3<!-- prop:linear --> turns the approximation into an exact solution of the phase equation, for every small damping $\delta\ge0$. | [`exists_eventually_finalAssembly_seedTheory`](../NLW/Acoustic/FinalAssemblySolver.lean#L72)<br>[`SeedCoreEstimatesOrder.exists_fixedFamily`](../NLW/Acoustic/OuterDampingFixed.lean#L88) |
| Corollary 6.4<!-- cor:references --> | One energy estimate for a symmetric system shows that the exact phase stays close to the approximate solutions in the layer and beyond. So it exists on a neighborhood of the closed cone. | [`exists_outerExact_apriori`](../NLW/Acoustic/OuterExactApriori.lean#L112)<br>[`exists_outerFinal_layer`](../NLW/Acoustic/OuterFinalLayer.lean#L48) |
| Theorem 2<!-- prop:phase-geometry --> | The result of the first part: exact phases $\psi_\delta$ on a neighborhood of the closed cone, with bounds for their derivatives and with the sign of $\partial_\kappa R$ between the packets. The later sections use the phase mainly through this statement. | [`SeedTaperHistory.exists_finalPhaseBounds_assembly`](../NLW/Acoustic/FinalPhaseBoundsMain.lean#L62)<br>[`SeedTaperHistory.exists_finalPhasePrimitive_of_refs`](../NLW/Acoustic/FinalPhasePrimitiveActual.lean#L82) |
| Theorem 3<!-- lem:torus-inverse --> | The linearized phase equation is solved on the whole neighborhood of the cone. Part (i) removes errors of the approximate wave by moving the phase surfaces, part (ii) treats bounded frequencies in the adjoint estimate. | [`exists_eventually_graphJoinShiftedSolves`](../NLW/Acoustic/ShiftedSolvesActual.lean#L98)<br>[`FinalAssemblyFamily.timeLineRightInverse`](../NLW/Acoustic/FinalAssemblyLine.lean#L71) |
| Proposition 2.1<!-- prop:approx-wave --> | Finitely many corrections of the waveform and of the phase give a wave $u_{\rm app}$ which solves the equation up to $O(h^{199})$, where $h\to0$ at the vertex. | [`exists_graph_trial_join_residual_jets`](../NLW/Acoustic/GraphTrialJoinResidualJets.lean#L38)<br>[`exists_graphTrialBall_recursion_normalized`](../NLW/Acoustic/GraphTrialNormalizedRecursion.lean#L34) |
| Theorem 4<!-- prop:gaps --> | At a fixed spatial frequency the main part of the linearized operator is Hill's operator. There are instability intervals at $k_j\to\infty$ with quotients bounded independently of $p$ and with a lower bound for their widths. Inside them the growth itself gives the adjoint estimate. | [`exists_oscillator_gaps`](../NLW/Oscillator/Gaps.lean#L42)<br>[`exists_oscillator_regular_hill_frame_band`](../NLW/Oscillator/RegularAssembly.lean#L197) |
| Proposition 7.1<!-- prop:paths --> | The trajectories describe the propagation of high frequencies. The signs and bounds of the phase show that each complete trajectory in the closed ball has, toward one of its ends, a mean motion in one direction of time. | [`exists_eventually_finalAssembly_geometry`](../NLW/Acoustic/FinalAssemblyGeometry.lean#L111) |
| Corollary 7.2<!-- cor:ray-measure --> | A finite measure which is transported along such trajectories, with the growth that belongs to the equation, vanishes. This is the contradiction at the end of the proof of Proposition 8.1<!-- prop:high -->. | [`exists_trajectory_of_ambient_weak_stationarity`](../NLW/Scalar/MeasureTrajectory.lean#L33)<br>[`measures_eq_zero_of_classTwo_sign_stationarity`](../NLW/Scalar/ClassTwoExclusion.lean#L267) |
| Corollary 8.4<!-- cor:low --> | If the adjoint estimate failed, there would be normalized functions $w$ with small image. They are almost orthogonal to all perturbations which come from moving the phase surfaces, and therefore tend to zero in $L^2$. | [`exists_graph_join_realized_enlarged_displacement_of_family_timeLineRightInverse`](../NLW/Acoustic/GraphJoinDampingFamily.lean#L222)<br>[`lowActual_carrier_escape`](../NLW/Acoustic/VanishCloseLowActualEscape.lean#L45) |
| Proposition 8.6<!-- prop:transport --> | The gradients of these functions have a limit measure on positions and frequencies. At every frequency it satisfies a transport equation along the trajectories, and it vanishes in the instability intervals. | [`exists_measureTransport_law`](../NLW/Acoustic/VanishCloseMeasureTransportLaw.lean#L97)<br>[`exists_vanishCloseLowFast_laws`](../NLW/Acoustic/VanishCloseLowCopyFast.lean#L75)<br>[`exists_infiniteBalances_oscillator`](../NLW/Acoustic/VanishCloseBandSumInfinite.lean#L69) |
| Proposition 8.1<!-- prop:high --> | Since the trajectories transport no finite measure, the limit measure is zero. The frequencies are cut in the instability intervals, where the measure is already known to vanish. | [`eventually_graphJoinPlateauLimitMeasuresVanish_of_assembleInputs`](../NLW/Acoustic/VanishCloseAssembleFaceEndpoint.lean#L40) |
| Theorem 5<!-- prop:scalar --> | The two inequalities for the adjoint of the linearized wave operator. By duality the first one solves the linearized equation with decay, without prescribing initial data. The second one admits faster decay rates, at the price of a term at low frequencies. | [`exists_graph_join_plateau_endpoint_clauses_of_family_inverse`](../NLW/Acoustic/GraphJoinDampingFamily.lean#L358) |
| Proposition 9.1<!-- prop:weights -->, Corollary 9.2<!-- cor:weighted-inverse --> | A single weight which increases at the instability intervals. It gives one solution of the linearized equation with decay that improves with the frequency, instead of a different solution for each rate. | [`AdjointProfiles.exists_graph_join_closed_tested_inverse_of_restricted_source`](../NLW/Acoustic/GraphJoinRebasedInverse.lean#L1403) |
| Lemma 9.8<!-- lem:backward --> | At the highest frequencies the equation is solved backward from the blowup time. This gains one derivative at every order, with one starting time. | [`exists_joinWaveSolution_terminal_delays`](../NLW/Scalar/JoinWaveSolution.lean#L158)<br>[`backwardWavePhysicalOutputs_all_order_gain_of_physical_jets`](../NLW/Scalar/BackwardGainPhysicalData.lean#L195) |
| Theorem 6<!-- prop:regular --> | The two solutions are joined at a high frequency. The result is one linear right inverse which serves at every order of differentiation, so that the nonlinear solution can be smooth. | [`RegularGraphTrial.exists_joinGeometry_signed_selection_with_witnesses`](../NLW/Acoustic/GraphJoinSelectionWitnesses.lean#L46)<br>[`RegularGraphTrial.exists_join_on_joinPlateau_of_finite_branches`](../NLW/Acoustic/GraphJoinPhysicalAssembly.lean#L94) |
| Proposition 2.2<!-- prop:near-cone --> | A contraction with this inverse corrects $u_{\rm app}$ to an exact smooth solution on a neighborhood of the cone, close to the vertex. The correction is small there, so the solution is unbounded on the axis. | [`exists_late_real_source_fixedPoint_of_regular_selection`](../NLW/Scalar/RealRegularSelection.lean#L58)<br>[`exists_forward_blowup_of_joined_sourceDecode_nonproduct_fixedPoint`](../NLW/Acoustic/GraphJoinedSolution.lean#L96) |
| Proposition 2.3<!-- prop:cauchy --> | The classical local theory. Finite speed of propagation allows us to cut off the data outside the cone, and the continuation criterion turns a finite lifespan into an unbounded maximum norm. | [`forward_solution_or_finite_time_blowup`](../NLW/Cauchy/Alternative.lean#L56)<br>[`finite_propagation`](../NLW/Physical/Propagation.lean#L34) |
| Theorem 1<!-- thm:main --> | For every sufficiently large odd $p$ there are smooth compactly supported data whose solution becomes unbounded in finite time. | [`finite_time_blowup`](../NLW/MainTheorem.lean#L24) |

## The proof in ten lines

1. Insert $u=A\,P(\theta)$. At leading order the equation fixes $A$ by $\theta$ and leaves the phase equation, so blowup becomes a question about phase surfaces that contract to a point and are regular in the whole closed light cone.
2. No phase which is stationary in similarity variables and smooth at the center extends to the cone. For the radial phase the obstruction is the sign of one coefficient of the phase equation.
3. We add many small angular waves. The cubic interaction of their triples has a negative mean, and this changes the sign on a surface close to the cone (Lemma 3.6<!-- lem:triples -->, Lemma 3.10<!-- lem:sign -->).
4. From this surface the equation is solved outward, through a thin layer and across the cone. A contraction inside and an energy estimate outside turn the approximation into an exact phase (Theorem 2<!-- prop:phase-geometry -->).
5. Finitely many corrections give an approximate wave with a very small error. This error could still grow over infinitely many oscillations (Proposition 2.1<!-- prop:approx-wave -->).
6. We therefore do not solve forward from given data. By duality it suffices to bound compactly supported functions by their image under the adjoint of the linearized operator (Theorem 5<!-- prop:scalar -->).
7. In the instability intervals of Hill's equation this bound follows from the exponential growth, since a function with compact support has to return to zero (Theorem 4<!-- prop:gaps -->).
8. Between the intervals a failure of the bound would produce a finite measure transported along trajectories. The angular waves are placed such that each trajectory moves, toward one of its ends, in one direction of time on average, and no such measure exists (Corollary 7.2<!-- cor:ray-measure -->).
9. One weight which increases from one instability interval to the next, joined with a backward evolution at the highest frequencies, gives a single right inverse for all orders of smoothness. A contraction gives an exact smooth solution near the cone (Theorem 6<!-- prop:regular -->, Proposition 2.2<!-- prop:near-cone -->).
10. This solution is unbounded on the axis. By finite speed of propagation we may cut off its data outside the cone, and the solution with the new data has a finite lifespan and becomes unbounded (Theorem 1<!-- thm:main -->).
