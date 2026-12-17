import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodesAndSteps
import Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.LeafColumns
import Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.LeafDivisorCondition
import Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.LeafRegularity
import Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.LeafZeroPartEquiv
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.LeafNodes
universe u

section

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.exists_leaf_column_generators : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ExistsLeafColumnGenerators.{u} := by
  intro k _ A _ _ _ r _hkA Sj IW pw _ CI Dom cidx N hInv
  have hZ := hInv.2.1
  have hI := hInv.2.2.1
  have hoff := hInv.2.2.2.2.2.2.1
  have hminp := hInv.2.2.2.2.2.2.2.1
  have hoth := hInv.2.2.2.2.2.2.2.2.1
  have hnear := hInv.2.2.2.2.2.2.2.2.2
  have hgr := hI.1
  have hwt := hI.2.2.2.2.2.2.2.2.2.2.1
  have hGood := hI.2.2.1
  have hNR : IsNoetherianRing N.chart := hI.2.1
  let e := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.constantsEquiv N hZ hgr hwt
  have hN : IsNoetherianRing N.constants := isNoetherianRing_of_ringEquiv N.chart e.symm
  refine hInv.2.2.2.2.2.1.elim fun π₀ hπ0 => ?_
  refine ⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.columnGenerators N hN cidx, ?_⟩
  intro NC colId
  have hcolD : ∀ D : Fin r, colId (Sum.inl (cidx D)) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.constantContraction N (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet N.chart (N.divisorGenerators D)) := fun D =>
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.span_columnGenerators_inl N hN cidx D
  have hcolI : ∀ i : Fin N.numGeneratorSets, colId (Sum.inr i.val) = (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet N.chart (N.generatorSets i)).comap e := fun i => by
    show Ideal.span {x : N.constants | (x : FractionRing A) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.columnGenerators N hN cidx (Sum.inr i.val)} = _
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.span_columnGenerators_inr, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.constantContraction_eq_comap]
  have hinl : ∀ D : Fin r, Sum.inl (cidx D) ∈ NC := fun D =>
    Finset.mem_union_left _ (Finset.mem_image.mpr ⟨D, Finset.mem_univ D, rfl⟩)
  have hinr : ∀ i : Fin N.numGeneratorSets, Sum.inr i.val ∈ NC := fun i =>
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i.val, Finset.mem_range.mpr i.2, rfl⟩)
  have h8 : ∀ (Q : Ideal N.constants) [Q.IsPrime],
      (Sj.map (algebraMap A N.constants) ≤ Q ↔ ∃ m, Sum.inr m ∈ NC ∧ colId (Sum.inr m) ≤ Q) := by
    intro Q _
    rw [hπ0.2 Q, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.pi_clause N hZ hI π₀ hπ0.1 Q]
    constructor
    · intro h
      refine h.elim fun i hi => ⟨i.val, hinr i, ?_⟩
      rw [hcolI i]; exact hi
    · intro h
      refine h.elim fun m hm => ?_
      rcases Finset.mem_union.mp hm.1 with h1 | h1
      · refine (Finset.mem_image.mp h1).elim fun D hD => ?_
        exact absurd hD.2 (by simp)
      · refine (Finset.mem_image.mp h1).elim fun i hi => ?_
        have hi' : i < N.numGeneratorSets := Finset.mem_range.mp hi.1
        refine ⟨⟨i, hi'⟩, ?_⟩
        rw [← hcolI ⟨i, hi'⟩]
        show colId (Sum.inr i) ≤ Q
        rw [hi.2]; exact hm.2
  have hoffD : ∀ (D : Fin r) (Q : Ideal N.constants) [Q.IsPrime], ¬ Sj.map (algebraMap A N.constants) ≤ Q →
      (CI N.constants (cidx D) ≤ Q ↔ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.constantContraction N (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet N.chart (N.divisorGenerators D)) ≤ Q) := by
    intro D Q _ hS
    have h := hoff D Q hS
    simpa using h
  refine ⟨fun c _ g hg => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.mem_constants_of_mem_columnGenerators N hN cidx c hg, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hcolD
  · intro i
    exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.span_columnGenerators_inr N hN cidx i
  · intro Q _ hQ
    have hr := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.regular_clause N hZ hgr hwt hGood hN cidx Q
    have hn := hnear Q hQ
    refine ⟨hr.1, hr.2, hn.1, hn.2.1, ?_⟩
    intro hIW
    by_cases hS : Sj.map (algebraMap A N.constants) ≤ Q
    · refine ((h8 Q).1 hS).elim fun m hm => ⟨Sum.inr m, hm.1, hm.2⟩
    · rcases hn.2.2 hIW with h | h
      · exact absurd h hS
      · refine h.elim fun D hD => ⟨Sum.inl (cidx D), hinl D, ?_⟩
        rw [hcolD D]
        exact (hoffD D Q hS).1 hD
  · intro m hm
    rcases Finset.mem_union.mp hm with h1 | h1
    · refine (Finset.mem_image.mp h1).elim fun D hD => ?_
      have hmD : m = cidx D := by
        have := hD.2
        simp only [Sum.inl.injEq] at this
        exact this.symm
      subst hmD
      refine ⟨fun Q _ hS => ?_, fun Q hQ => ?_⟩
      · rw [hcolD D]; exact (hoffD D Q hS).symm
      · rw [hcolD D] at hQ
        exact hminp D (Finset.notMem_empty D) Q hQ
    · refine (Finset.mem_image.mp h1).elim fun i hi => ?_
      exact absurd hi.2 (by simp)
  · intro m hm Q _ hQ
    refine hoth m (fun hr => hm ?_) Q hQ
    refine hr.elim fun D hD => ?_
    rw [← hD]; exact hinl D
  · intro Q _ _
    exact h8 Q

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.LeafNodes
