import Foliation.Curves.GlobalStep.ModelNormalizedBlowup

namespace Foliation.Curves.GlobalStep
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Compat.Patching Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Submodule GlobalStep
universe u
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {j : ℕ} {F : GradedVarietyWithBoundary k K j}

theorem triv_centre_ring (w : SeminormPoint k K) : (trivialWithSupport w).HasCenter w.R :=
  ⟨le_rfl, fun f hf => ⟨(trivialWithSupport_toFun_le_one_and_lt_one_iff w f).1, (trivialWithSupport_toFun_le_one_and_lt_one_iff w f).2.trans (w.supp f hf)⟩⟩

theorem inorm_pos_of_isCosupportedIn_pull (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) (hN : NormalizedBlowupChartDescription k) (hN2 : NormalizedBlowupHypotheses k) (hPt : SeminormPointProperties k)
    {W V : Model k K} {J : IdealSheaf k K} {w : SeminormPoint k K} (hW : F.IsModel W) (hVW : IsOpenSubspace V W) (hJ : IsCoherentIdeal V J)
    (hc : IsCosupportedIn V J (pullback F.space F.π)) (hw : w ∈ F.tube V) : 0 < idealNorm V J w := by
  obtain ⟨J0, hJ0, rfl⟩ := hW
  obtain ⟨v1, -, -, -, -, iff⟩ := nbl_of_isAdmissibleIdeal_isVariety_modif_tube_eq hB hV hI hN hN2 hJ0
  obtain ⟨h1, h2, R, hR, c⟩ := hw
  have wW : w.R ∈ normalizedBlowup F.space J0 := ((iff w.R).2 ⟨h1, h2⟩).1
  have RW := hVW.1 hR
  have ws : w.R ∈ spec R := (hV.gen v1 RW).2 ⟨wW, c.1⟩
  obtain ⟨A, -, hA, sA⟩ := hVW.2 R hR
  have wV : w.R ∈ V := sA (hB.trans hA ws)
  have Vv : IsNormalVariety V := hV.openVar K V _ v1 hVW ⟨R, hR⟩
  have o : (1 : K) ∈ J w.R := one_mem_of_one_mem_rad (isCoherentIdeal_spanIn_eq_of_isOpenIn (isOpenIn_self_of_isVariety' Vv) hJ wV) (hc _ wV (one_mem_pull_of_one_mem h1 h2))
  rw [hI.gen Vv hJ hR wV c.1] at o
  have ex : ∃ f ∈ J R, 0 < w.v f := by
    by_contra hn
    push Not at hn
    have := (toFun_le_of_mem_span (triv_centre_ring w) (fun x hx => c.1 (isCoherentIdeal_subset_of_isOpenIn (isOpenIn_self_of_isVariety' Vv) hJ hR hx)) le_rfl (fun f hf => by
      have : w.v f = 0 := le_antisymm (hn f hf) (w.nonneg f)
      simp [trivialWithSupport, Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.trivialWithSupport, SeminormPoint.v, this]) 1 o).2
    rw [(trivialWithSupport w).one] at this
    norm_num at this
  obtain ⟨f, hf, fp⟩ := ex
  obtain ⟨T, tf, tsub, ⟨t, ht, -⟩, e⟩ := isCoherentIdeal_finite_spanIn_of_isOpenIn (isOpenIn_self_of_isVariety' Vv) hJ hR
  exact lt_of_lt_of_le fp ((hPt.norm Vv hR c tf ⟨t, ht⟩ tsub e).2 f hf)

theorem isAdmissibleIdeal_closed_under_operations (hI : CoherentIdealProperties k) (hIc : IntegralClosureProperties k) (hII : IntegralClosureInvariant k) {V : Model k K} {I J : IdealSheaf k K}
    (hVo : IsOpenSubspace V V) (hIq : F.IsAdmissibleIdeal V I) (hJq : F.IsAdmissibleIdeal V J) :
    F.IsAdmissibleIdeal V (mulIdeal I J) ∧ F.IsAdmissibleIdeal V (addIdeal I J) ∧ (∀ n, F.IsAdmissibleIdeal V (powIdeal I n)) ∧ F.IsAdmissibleIdeal V (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal I) ∧
      F.IsAdmissibleIdeal V (radicalIdeal I) := by
  obtain ⟨o1, o2, o3, o4, -⟩ := hI.ops hIq.1 hJq.1
  obtain ⟨i1, i2, i3, i4, -⟩ := hI.ops_inv hIq.1 hIq.2.1 hJq.2.1
  obtain ⟨c1, c2, -, c3, c4, -⟩ := hI.ops_cos hVo hIq.1 hJq.1 hIq.2.2
  refine ⟨⟨o1, i1, c1 hJq.2.2⟩, ⟨o2, i2, c2⟩, fun n => ⟨o3 n, i3 n, c3 n⟩,
    ⟨hIc.idl hIq.1, hII hIq.1 hIq.2.1, ?_⟩, ⟨o4, i4, c4⟩⟩
  intro R hR f hf
  obtain ⟨fR, n, hn⟩ := hIq.2.2 R hR hf
  exact ⟨fR, n, span_mono (subset_integralClosureIdeal R (I R)) hn⟩

theorem existsPowBoundaryIdealLe_of_idls (hI : CoherentIdealProperties k) : ExistsPowBoundaryIdealLe k := by
  intro K _ _ j F J hJ
  exact hI.pow_le F.isVariety hJ.1 F.isCoherentIdeal_boundaryIdeal (isAdmissibleIdeal_isCosupportedIn_frameIdeal hI hJ)

theorem pullbackIsAdmissible_of_normalizedBlowupHypotheses (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) (hN : NormalizedBlowupChartDescription k) (hN2 : NormalizedBlowupHypotheses k) : PullbackIsAdmissible k := by
  intro K _ _ j F W V J hW hVW hJ
  obtain ⟨J0, hJ0, rfl⟩ := hW
  obtain ⟨v1, v2, md, -⟩ := nbl_of_isAdmissibleIdeal_isVariety_modif_tube_eq hB hV hI hN hN2 hJ0
  have pq := hI.pull_idl (W := F.space) (W' := normalizedBlowup F.space J0) (J := J) F.isVariety (isOpenIn_self_of_isVariety' v1) md.1 hJ.1
  exact isAdmissibleIdeal_of_subset ⟨pq.1, pq.2.2 F.grading F.grading_isCoveredByInvariantCharts v2 hJ.2.1, pq.2.1 F.π (isAdmissibleIdeal_isCosupportedIn_frameIdeal hI hJ)⟩ hVW.1

theorem admissibleIdealExtendsByClosure_of_closeGen (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) (hN : NormalizedBlowupChartDescription k) (hN2 : NormalizedBlowupHypotheses k) (hCG : ClosureExtensionProperties k) :
    AdmissibleIdealExtendsByClosure k := by
  intro K _ _ j F W V J hW hVW hne hinv hJ
  obtain ⟨J0, hJ0, rfl⟩ := hW
  obtain ⟨v1, v2, -, pq, -⟩ := nbl_of_isAdmissibleIdeal_isVariety_modif_tube_eq hB hV hI hN hN2 hJ0
  have Vv := hV.openVar K V _ v1 hVW hne
  obtain ⟨a, b, c, d⟩ := hCG v1 Vv hJ.1
  refine ⟨⟨a, d F.grading v2 hinv hJ.2.1, c _ pq.1 fun R hR => ?_⟩, b⟩
  rw [show Desingularization.LogRegularModels.pullback _ _ R = _ from hI.pull_self v1 pq.1 (hVW.1 hR)]; exact hJ.2.2 R hR

end Foliation.Curves.GlobalStep
