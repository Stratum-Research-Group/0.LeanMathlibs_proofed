import Desingularization.SemistableReduction.FamilyLocalUniformization.FamiliesOverCurves.Normalization.SemistableModelDefs
open AlgebraicGeometry CategoryTheory
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.NormalizationStalkRegularDimLeOne

theorem isRegularLocalRing_of_isDedekindDomain (O : Type u) [CommRing O] [IsLocalRing O] [IsDedekindDomain O] :
    IsRegularLocalRing O ∧ ringKrullDim O ≤ 1 :=
  ⟨inferInstance, Ring.krullDimLE_iff.mp inferInstance⟩

theorem dimensionLEOne_of_ringKrullDim_le_one (A : Type u) [CommRing A] [IsDomain A] (h : ringKrullDim A ≤ 1) :
    Ring.DimensionLEOne A :=
  haveI : Ring.KrullDimLE 1 A := Ring.krullDimLE_iff.mpr (by exact_mod_cast h)
  ⟨fun hp hP => hP.isMaximal_of_ne_bot hp⟩

theorem isDedekindDomain_integralClosure (hIC : Desingularization.SemistableReduction.SemistableModelsOverDvr.FiniteIntegralClosure.{u}) (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [IsAlgClosed k]
    [CharP k p] (A F E : Type u) [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A]
    [Field F] [Algebra A F] [IsFractionRing A F] [Field E] [Algebra F E] [Algebra A E]
    [IsScalarTower A F E] [FiniteDimensional F E] [Ring.DimensionLEOne A] :
    IsDedekindDomain (integralClosure A E) := by
  have hfin := hIC p k A F E
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have : IsNoetherianRing (integralClosure A E) := IsNoetherianRing.of_finite A _
  have : IsIntegrallyClosed (integralClosure A E) :=
    integralClosure.isIntegrallyClosedOfFiniteExtension F
  exact { }

theorem isRegularLocalRing_localization_of_isDedekindDomain (C O : Type u) [CommRing C] [IsDedekindDomain C] [CommRing O] [IsDomain O]
    [Algebra C O] (P : Ideal C) [P.IsPrime] [IsLocalization.AtPrime O P] :
    IsRegularLocalRing O ∧ ringKrullDim O ≤ 1 := by
  have := IsLocalization.AtPrime.isLocalRing O P
  have := IsLocalization.AtPrime.isDedekindDomain C P O
  exact Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.NormalizationStalkRegularDimLeOne.isRegularLocalRing_of_isDedekindDomain O

end Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.NormalizationStalkRegularDimLeOne
