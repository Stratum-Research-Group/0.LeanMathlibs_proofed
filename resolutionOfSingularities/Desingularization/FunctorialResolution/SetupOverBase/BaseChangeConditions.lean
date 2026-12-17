import Desingularization.FunctorialResolution.SetupOverBase.ReesTubeSetupCondition
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
universe u

namespace Desingularization.FunctorialResolution.SetupOverBase

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees

def RelDimOverZeroLocalization : Prop :=
  ∀ (k : Type u) [Field k] (A K : Type u) [CommRing A] [CommRing K] [Algebra A K] [Algebra k A]
    (Qe : BigradedData A (Localization.Away (0 : K))) (D : ℕ), HasRelativeDimension k Qe D

def ReesDataMapsGraded : Prop :=
  ∀ (A C : Type u) [CommRing A] [CommRing C] [Algebra A C] (𝔠 IS : Ideal A) (Q : BigradedData A (FractionRing A))
    (QC : BigradedData C (FractionRing C)), IsReesData Q 𝔠 IS →
    IsReesData QC (𝔠.map (algebraMap A C)) (IS.map (algebraMap A C)) →
    ∀ φ : FractionRing A →+* FractionRing C,
      φ.comp (algebraMap A (FractionRing A)) = (algebraMap C (FractionRing C)).comp (algebraMap A C) →
    ∀ (ν : ℕ × ℕ) (x : FractionRing A), x ∈ Q.piece ν → φ x ∈ QC.piece ν

def FlatInducesFractionRingMap : Prop :=
  ∀ (A C : Type u) [CommRing A] [CommRing C] [Algebra A C] [Module.Flat A C],
    ∃ φ : FractionRing A →+* FractionRing C,
      φ.comp (algebraMap A (FractionRing A)) = (algebraMap C (FractionRing C)).comp (algebraMap A C)

end Desingularization.FunctorialResolution.SetupOverBase
