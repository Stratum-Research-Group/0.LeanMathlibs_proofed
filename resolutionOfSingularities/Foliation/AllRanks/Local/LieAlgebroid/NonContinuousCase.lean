import Foliation.AllRanks.Local.LieAlgebroid.TangentCaseOverLocalData

universe u

namespace Foliation.AllRanks.Local.LieAlgebroid

open Statement.RationalCharts

theorem nonContinuousCase_of_choiceExists (hCh : Assembly.FrameAndHomogeneousBasesExist.{u})
    (hb : ∀ {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
      [Algebra k E], ExistsUniformUnitChartOfTangent (k := k) (Ω := Ω) (E := E)) : ExistsUnitChartOfImageNotContinuous.{u} := by
  intro k Ω E _ _ _ _ _ _ _ n ρ D hV hC hIm
  obtain ⟨ch, hch⟩ := hCh k Ω E n ρ D hV hC
  obtain ⟨j, hj⟩ := exists_basis_elem_not_continuous_of_not_imageLiesInContinuous hV.1.toIsValidWithoutGoodOrDensity hch.isHomogeneousBasis hIm
  by_cases hT : PreservesMaxIdeal D (ch.basis j)
  · obtain ⟨C, cg, p0, h⟩ := existsUnitChartOfTangentNotContinuous_of_uniform hCh hb k Ω E n ρ D hV hC (ch.basis j) (ch.basisDegree j) (hch.isHomogeneousBasis.inTTxi j)
      (hch.isHomogeneousBasis.isHomogeneous j) hT (fun h => hj ⟨hT, h⟩)
    exact ⟨C, ch.basis j, ch.basisDegree j, cg, p0, h⟩
  · obtain ⟨C, cg, p0, h⟩ := existsUnitChartOfNotTangent_of_frameAndHomogeneousBasesExist hCh k Ω E n ρ D hV hC (ch.basis j) (ch.basisDegree j) (hch.isHomogeneousBasis.inTTxi j)
      (hch.isHomogeneousBasis.isHomogeneous j) hT
    exact ⟨C, ch.basis j, ch.basisDegree j, cg, p0, h⟩

end Foliation.AllRanks.Local.LieAlgebroid
