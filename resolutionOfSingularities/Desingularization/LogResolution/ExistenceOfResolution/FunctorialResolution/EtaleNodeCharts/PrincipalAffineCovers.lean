import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartNormality.LocalGenerators
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.ChartConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.NoetherianNormalCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.HorizontalAndVerticalParts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.SingularLocusAndCenters
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.PrincipalAffineCovers
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.exists_principal_affine_cover_off_vertical (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.ExistsPrincipalAffineCover.{u} p := by
  intro j R W w hS XX q hC
  have : IsNoetherian XX := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.chart_isNoetherian p j R W w hS XX q hC
  have hd : ∀ x : XX, IsDomain (XX.presheaf.stalk x) := fun x => (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartNormality.isNormalScheme_of_canonicalNormalizedBlowup hC x).1
  have hV := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.vertical_locus_isClopen p j R W w hS XX q hC
  let O : XX.Opens := ⟨(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.fiberOverPrime XX p)ᶜ, hV.1.isClosed.isOpen_compl⟩
  have hloc : ∀ x : ↥((((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.singularLocusIdeal R W).comap q).support : Set XX) \ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.fiberOverPrime XX p),
      ∃ (U : XX.affineOpens) (t : Γ(XX, U.1)), x.1 ∈ U.1 ∧ U.1 ≤ O ∧ IsDomain Γ(XX, U.1) ∧
        ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.singularLocusIdeal R W).comap q).ideal U = Ideal.span {t} ∧ t ∈ nonZeroDivisors Γ(XX, U.1) :=
    fun x => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartNormality.exists_affine_local_generator hd _ hC.2.2.1 O x.1 x.2.2
  choose U t hxU hUO hdom hgen hnzd using hloc
  obtain ⟨s, hs⟩ := hV.2.isCompact.elim_finite_subcover (fun x => ((U x).1 : Set XX))
    (fun x => (U x).1.isOpen) (fun y hy => Set.mem_iUnion.2 ⟨⟨y, hy⟩, hxU _⟩)
  let e := s.equivFin
  refine ⟨s.card, fun i => U (e.symm i), fun i => t (e.symm i), fun i => hdom _, ?_,
    fun i => hgen _, fun i => hnzd _, ?_, ?_, ?_⟩
  · intro i
    refine Set.eq_empty_iff_forall_notMem.2 fun y hy => ?_
    exact hUO (e.symm i).1 hy.1 hy.2
  · intro i
    rw [← hgen]
    exact hC.2.2.2.1 (U (e.symm i).1)
  · intro i
    exact ⟨(e.symm i).1.1, hxU _, (e.symm i).1.2⟩
  · intro y hy
    obtain ⟨x, hxs, hyx⟩ := Set.mem_iUnion₂.1 (hs hy)
    exact Set.mem_iUnion.2 ⟨e ⟨x, hxs⟩, by simpa using hyx⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.PrincipalAffineCovers
