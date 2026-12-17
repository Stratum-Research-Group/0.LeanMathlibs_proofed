import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupCenters.PrincipalIdealProducts
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.NormalizedBlowupUniversalProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses Submodule
open scoped Pointwise
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem isPrincipalAt_congr {X Y : IdealSheaf k K} {R : Subalgebra k K} (h : X R = Y R) : IsPrincipalAt X R ↔ IsPrincipalAt Y R := by
  unfold IsPrincipalAt; rw [h]

theorem isPrincipalAt_pullback_of_dominates (hB : SpecAxioms k) (hV : NormalVarietyAxioms k) (hI : IdealSheafAxioms k) {W W'' : PointSpace k K} {J : IdealSheaf k K} (hW : IsNormalVariety W)
    (hW'' : IsNormalVariety W'') (hO : LiesOver W'' W) {R'' R' : Subalgebra k K} (hR'' : R'' ∈ W'') (hL : IsLocalSubalgebra R')
    (d : Dominates R' R'') (hp : IsPrincipalAt (pullback W J) R'') : IsPrincipalAt (pullback W J) R' := by
  obtain ⟨g, hg⟩ := hp
  obtain ⟨R0, hR0, d0⟩ := hO R'' hR''
  rw [hI.pull_at hW hR0 (isLocalSubalgebra_of_isNormalVariety hB hV hW'' hR'') d0] at hg
  refine ⟨g, ?_⟩
  rw [hI.pull_at hW hR0 hL (dominates_trans d d0)]
  unfold spanIn at hg ⊢
  rw [← span_span_of_le d.1 (J R0), hg, span_span_of_le d.1]

theorem isPrincipalAt_pullback_iff_liesOver_normalizedBlowup (hB : SpecAxioms k) (hV : NormalVarietyAxioms k) (hI : IdealSheafAxioms k) (hN : NormalizedBlowupProperties k) {W W' : PointSpace k K} {I : IdealSheaf k K}
    (hW : IsNormalVariety W) (hIi : IsCoherentIdeal W I) (hP : ∀ R ∈ W', IsChartPoint R) (hO : LiesOver W' W) :
    (∀ R ∈ W', IsPrincipalAt (pullback W I) R) ↔ LiesOver W' (normalizedBlowup W I) := by
  have hv := hN.var hW hIi
  constructor
  · intro h R' hR'
    obtain ⟨R0, hR0, d0⟩ := hO R' hR'
    have pt := hB.pt (hP R' hR')
    obtain ⟨g, hg⟩ := h R' hR'
    rw [hI.pull_at hW hR0 pt.1 d0] at hg
    exact hN.up hW hIi hR0 pt.1 pt.2.1 d0 ⟨g, hg⟩
  · intro h R' hR'
    obtain ⟨R'', hR'', d⟩ := h R' hR'
    exact isPrincipalAt_pullback_of_dominates hB hV hI hW hv.1 hv.2.1.1 hR'' (hB.pt (hP R' hR')).1 d (hv.2.2.1 R'' hR'')

theorem normalizedBlowup_eq_of_isPrincipalAt_pullback (hB : SpecAxioms k) (hV : NormalVarietyAxioms k) (hI : IdealSheafAxioms k) (hN : NormalizedBlowupProperties k) {W : PointSpace k K} {I J : IdealSheaf k K}
    (hW : IsNormalVariety W) (hIi : IsCoherentIdeal W I) (hJi : IsCoherentIdeal W J) (h1 : ∀ R ∈ normalizedBlowup W J, IsPrincipalAt (pullback W I) R)
    (h2 : ∀ R ∈ normalizedBlowup W I, IsPrincipalAt (pullback W J) R) : normalizedBlowup W I = normalizedBlowup W J := by
  have vI := hN.var hW hIi
  have vJ := hN.var hW hJi
  apply hV.eq_of_over vI.1 vJ.1
  · exact (isPrincipalAt_pullback_iff_liesOver_normalizedBlowup hB hV hI hN hW hJi (fun R hR => isChartPoint_of_isNormalVariety hV vI.1 hR) vI.2.1.1).1 h2
  · exact (isPrincipalAt_pullback_iff_liesOver_normalizedBlowup hB hV hI hN hW hIi (fun R hR => isChartPoint_of_isNormalVariety hV vJ.1 hR) vJ.2.1.1).1 h1

theorem normalizedBlowup_idealMul_eq_normalizedBlowup_pullback (hB : SpecAxioms k) (hV : NormalVarietyAxioms k) (hI : IdealSheafAxioms k) (hN : NormalizedBlowupProperties k) {W : PointSpace k K} {I J : IdealSheaf k K}
    (hW : IsNormalVariety W) (hIi : IsCoherentIdeal W I) (hJi : IsCoherentIdeal W J) :
    normalizedBlowup W (idealMul I J) = normalizedBlowup (normalizedBlowup W I) (pullback W J) := by
  have vM := hN.var hW hIi
  have hJM : IsCoherentIdeal (normalizedBlowup W I) (pullback W J) := (hI.pull_idl hW (isOpenSubspace_self hV vM.1) vM.2.1.1 hJi).1
  have vV := hN.var vM.1 hJM
  have hMulCoherent : IsCoherentIdeal W (idealMul I J) := (hI.ops hIi hJi).1
  have vN := hN.var hW hMulCoherent
  have oVW : LiesOver (normalizedBlowup (normalizedBlowup W I) (pullback W J)) W := liesOver_trans vV.2.1.1 vM.2.1.1
  apply hV.eq_of_over vN.1 vV.1
  · have pIJ : ∀ R ∈ normalizedBlowup W (idealMul I J), IsPrincipalAt (pullback W I) R ∧ IsPrincipalAt (pullback W J) R := by
      intro R hR
      obtain ⟨R0, hR0, d0⟩ := vN.2.1.1 R hR
      have hL := isLocalSubalgebra_of_isNormalVariety hB hV vN.1 hR
      obtain ⟨g, hg⟩ := vN.2.2.1 R hR
      have g0 := ne_zero_of_eq_spanIn_singleton hV hI vN.1 (hI.pull_idl hW (isOpenSubspace_self hV vN.1) vN.2.1.1 hMulCoherent).1 hR hg
      rw [(hI.pull_ops hW hL ⟨R0, hR0, d0⟩).1] at hg
      obtain ⟨a, ha⟩ := exists_span_eq_singleton_of_idealMul_eq hB hL g0 hg
      rw [idealMul_comm] at hg
      obtain ⟨b, hb⟩ := exists_span_eq_singleton_of_idealMul_eq hB hL g0 hg
      exact ⟨isPrincipalAt_of_span_eq_span_singleton rfl ha, isPrincipalAt_of_span_eq_span_singleton rfl hb⟩
    have oNM := (isPrincipalAt_pullback_iff_liesOver_normalizedBlowup hB hV hI hN hW hIi (fun R hR => isChartPoint_of_isNormalVariety hV vN.1 hR) vN.2.1.1).1
      (fun R hR => (pIJ R hR).1)
    refine (isPrincipalAt_pullback_iff_liesOver_normalizedBlowup hB hV hI hN vM.1 hJM (fun R hR => isChartPoint_of_isNormalVariety hV vN.1 hR) oNM).1 fun R hR => ?_
    rw [isPrincipalAt_congr (hI.pull_pull hW vM.1 vM.2.1.1 (isLocalSubalgebra_of_isNormalVariety hB hV vN.1 hR) (oNM R hR))]
    exact (pIJ R hR).2
  · refine (isPrincipalAt_pullback_iff_liesOver_normalizedBlowup hB hV hI hN hW hMulCoherent (fun R hR => isChartPoint_of_isNormalVariety hV vV.1 hR) oVW).1 fun R hR => ?_
    obtain ⟨R0, hR0, d0⟩ := oVW R hR
    have hL := isLocalSubalgebra_of_isNormalVariety hB hV vV.1 hR
    rw [isPrincipalAt_congr (hI.pull_ops hW hL ⟨R0, hR0, d0⟩).1]
    refine isPrincipalAt_idealMul ((isPrincipalAt_pullback_iff_liesOver_normalizedBlowup hB hV hI hN hW hIi (fun R hR => isChartPoint_of_isNormalVariety hV vV.1 hR) oVW).2 vV.2.1.1 R hR) ?_
    have := vV.2.2.1 R hR
    rwa [isPrincipalAt_congr (hI.pull_pull hW vM.1 vM.2.1.1 hL (vV.2.1.1 R hR))] at this

theorem normalizedBlowup_idealPow_of_pos (hB : SpecAxioms k) (hV : NormalVarietyAxioms k) (hI : IdealSheafAxioms k) (hN : NormalizedBlowupProperties k) {W : PointSpace k K} {I : IdealSheaf k K} {n : ℕ}
    (hW : IsNormalVariety W) (hIi : IsCoherentIdeal W I) (hn : 0 < n) : normalizedBlowup W (idealPow I n) = normalizedBlowup W I := by
  have hP : IsCoherentIdeal W (idealPow I n) := (hI.ops hIi hIi).2.2.1 n
  have vP := hN.var hW hP
  have vI := hN.var hW hIi
  apply normalizedBlowup_eq_of_isPrincipalAt_pullback hB hV hI hN hW hP hIi
  · intro R hR
    obtain ⟨R0, hR0, d0⟩ := vI.2.1.1 R hR
    rw [isPrincipalAt_congr ((hI.pull_ops (J := I) hW (isLocalSubalgebra_of_isNormalVariety hB hV vI.1 hR) ⟨R0, hR0, d0⟩).2.2 n)]
    exact isPrincipalAt_idealPow (vI.2.2.1 R hR) n
  · intro R hR
    obtain ⟨R0, hR0, d0⟩ := vP.2.1.1 R hR
    have hL := isLocalSubalgebra_of_isNormalVariety hB hV vP.1 hR
    obtain ⟨g, hg⟩ := vP.2.2.1 R hR
    have g0 := ne_zero_of_eq_spanIn_singleton hV hI vP.1 (hI.pull_idl hW (isOpenSubspace_self hV vP.1) vP.2.1.1 hP).1 hR hg
    rw [(hI.pull_ops (J := I) hW hL ⟨R0, hR0, d0⟩).2.2 n] at hg
    obtain ⟨a, ha⟩ := exists_span_eq_singleton_of_idealPow_eq hB hL g0 hn hg
    exact isPrincipalAt_of_span_eq_span_singleton rfl ha

theorem isPrincipalAt_pullback_of_idealIntegralClosure_eq (hB : SpecAxioms k) (hV : NormalVarietyAxioms k) (hI : IdealSheafAxioms k) (hC : IntegralClosureAxioms k) (hN : NormalizedBlowupProperties k) {W : PointSpace k K}
    {I J : IdealSheaf k K} (hW : IsNormalVariety W) (hJi : IsCoherentIdeal W J)
    (h : ∀ R ∈ W, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealIntegralClosure R (I R) = Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealIntegralClosure R (J R)) : ∀ R ∈ normalizedBlowup W J, IsPrincipalAt (pullback W I) R := by
  intro R hR
  have vJ := hN.var hW hJi
  obtain ⟨R0, hR0, d⟩ := vJ.2.1.1 R hR
  have hL := isLocalSubalgebra_of_isNormalVariety hB hV vJ.1 hR
  have hn := isNormal_of_isNormalVariety hB hV vJ.1 hR
  obtain ⟨g, hg⟩ := vJ.2.2.1 R hR
  rw [hI.pull_at hW hR0 hL d] at hg
  refine ⟨g, ?_⟩
  rw [hI.pull_at hW hR0 hL d]
  have e1 : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealIntegralClosure R (J R0) = spanIn R {g} := by
    rw [← (hC.span (R := R) (I := J R0)).2.1, hg, (hC.span (R := R) (I := {g})).2.1, hC.princ hn]
  have hJI : J R0 ⊆ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealIntegralClosure R (I R0) := by
    intro y hy
    have := subset_idealIntegralClosure hC (R := R0) hy
    rw [← h R0 hR0] at this
    exact hC.mono d.1 (subset_idealIntegralClosure hC) this
  apply spanIn_eq_spanIn_singleton_of_mem_idealIntegralClosure hB hC hL
  · intro x hx
    have := subset_idealIntegralClosure hC (R := R0) hx
    rw [h R0 hR0] at this
    rw [← e1]
    exact hC.mono d.1 (subset_idealIntegralClosure hC) this
  · have hgs : g ∈ spanIn R (J R0) := by rw [hg]; exact subset_span rfl
    exact hC.mono le_rfl hJI ((hC.span (R := R) (I := J R0)).2.2.1 hgs)

theorem normalizedBlowup_eq_of_idealIntegralClosure_eq (hB : SpecAxioms k) (hV : NormalVarietyAxioms k) (hI : IdealSheafAxioms k) (hC : IntegralClosureAxioms k) (hN : NormalizedBlowupProperties k) {W : PointSpace k K}
    {I J : IdealSheaf k K} (hW : IsNormalVariety W) (hIi : IsCoherentIdeal W I) (hJi : IsCoherentIdeal W J)
    (h : ∀ R ∈ W, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealIntegralClosure R (I R) = Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealIntegralClosure R (J R)) : normalizedBlowup W I = normalizedBlowup W J :=
  normalizedBlowup_eq_of_isPrincipalAt_pullback hB hV hI hN hW hIi hJi (isPrincipalAt_pullback_of_idealIntegralClosure_eq hB hV hI hC hN hW hJi h)
    (isPrincipalAt_pullback_of_idealIntegralClosure_eq hB hV hI hC hN hW hIi fun R hR => (h R hR).symm)

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.NormalizedBlowupUniversalProperties
