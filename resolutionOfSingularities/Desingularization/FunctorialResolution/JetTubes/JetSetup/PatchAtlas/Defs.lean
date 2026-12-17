import Desingularization.FunctorialResolution.JetTubes.JetSetup.FormalPoints
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupProperties
import Desingularization.Statements
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.SemistableReduction.SeriesFamilies.DeformationDefs
import Desingularization.StatementDefinitionsSupplement
universe u

namespace Desingularization.FunctorialResolution.JetTubes

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra
open scoped Pointwise

noncomputable section

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m)

abbrev tCoordinate : S.AmbientFunctionField := S.ambientCoordinate (Sum.inr (Sum.inl ()))

def baseEmbedding : MvPolynomial (Fin S.L) k →ₐ[k] S.AmbientFunctionField :=
  (IsScalarTower.toAlgHom k (MvPolynomial (Fin S.L ⊕ Unit ⊕ Fin S.jetData.rank) k) S.AmbientFunctionField).comp
    (MvPolynomial.rename Sum.inl)

def baseIdealGenerators : Finset (MvPolynomial (Fin S.L) k) := Classical.choose (IsNoetherian.noetherian S.quotientIdealI)

def baseAlgebra : Subalgebra k S.AmbientFunctionField :=
  Algebra.adjoin k (Set.range S.ambientCoordinate ∪ (fun p => S.baseEmbedding p / S.tCoordinate ^ S.M) '' (S.baseIdealGenerators : Set _))

def normalizedBaseAlgebra : Subalgebra k S.AmbientFunctionField := Desingularization.LogRegularModels.normalization S.baseAlgebra

structure PatchAtlas where
  numPatches : ℕ
  firstDenominator : Fin numPatches → S.AmbientFunctionField
  secondDenominator : Fin numPatches → S.AmbientFunctionField
  numCenterGenerators : Fin numPatches → ℕ
  centerGenerator : (a : Fin numPatches) → Fin (numCenterGenerators a) → S.AmbientFunctionField
  numFittingGenerators : Fin numPatches → ℕ
  fittingGenerator : (a : Fin numPatches) → Fin (numFittingGenerators a) → S.AmbientFunctionField
  numWeightedFittingGenerators : Fin numPatches → ℕ
  weightedFittingGenerator : (a : Fin numPatches) → Fin (numWeightedFittingGenerators a) → S.AmbientFunctionField

namespace PatchAtlas

variable {S : JetSetup k A K Q q m} (D : S.PatchAtlas)

def patchRing (a : Fin D.numPatches) : Subalgebra k S.AmbientFunctionField := Desingularization.SemistableReduction.BirationalAlgebra.away (Desingularization.SemistableReduction.BirationalAlgebra.away S.normalizedBaseAlgebra (D.firstDenominator a)) (D.secondDenominator a)

def centerSet (a : Fin D.numPatches) : Set S.AmbientFunctionField := insert (S.tCoordinate ^ S.innerBound) (Set.range (D.centerGenerator a))

def blowupChart (a : Fin D.numPatches) : Subalgebra k S.AmbientFunctionField := Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart (D.patchRing a) (D.centerSet a) (S.tCoordinate ^ S.innerBound)

def fittingSet (a : Fin D.numPatches) : Set S.AmbientFunctionField := Set.range (D.fittingGenerator a)

def weightedFittingSet (a : Fin D.numPatches) : Set S.AmbientFunctionField := Set.range (D.weightedFittingGenerator a)

def mixedSet (a : Fin D.numPatches) : Set S.AmbientFunctionField := D.weightedFittingSet a ∪ ({S.tCoordinate ^ S.M} : Set S.AmbientFunctionField) * D.fittingSet a

def productSet (a : Fin D.numPatches) : Set S.AmbientFunctionField := D.fittingSet a * D.mixedSet a

def mixedGenerator (a : Fin D.numPatches) : Fin (D.numWeightedFittingGenerators a) ⊕ Fin (D.numFittingGenerators a) → S.AmbientFunctionField :=
  Sum.elim (D.weightedFittingGenerator a) (fun j => S.tCoordinate ^ S.M * D.fittingGenerator a j)

def ChartIndex : Type := Σ a : Fin D.numPatches, Fin (D.numFittingGenerators a) × (Fin (D.numWeightedFittingGenerators a) ⊕ Fin (D.numFittingGenerators a))

instance instFintypeChartIndex : Fintype D.ChartIndex := by unfold ChartIndex; infer_instance

def secondBlowupChart (i : D.ChartIndex) : Subalgebra k S.AmbientFunctionField := Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart (D.blowupChart i.1) (D.productSet i.1) (D.fittingGenerator i.1 i.2.1 * D.mixedGenerator i.1 i.2.2)

def chartRatio (i : D.ChartIndex) : S.AmbientFunctionField := S.tCoordinate ^ S.M * D.fittingGenerator i.1 i.2.1 / D.mixedGenerator i.1 i.2.2

def affineChart (i : D.ChartIndex) : Subalgebra k S.AmbientFunctionField := Desingularization.SemistableReduction.BirationalAlgebra.away (D.secondBlowupChart i) (D.chartRatio i)

def resolvedSpace : _root_.Desingularization.LogRegularModels.Model k S.AmbientFunctionField := ⋃ i, _root_.Desingularization.LogRegularModels.spec (D.affineChart i)

def patchSpace : _root_.Desingularization.LogRegularModels.Model k S.AmbientFunctionField := ⋃ a, _root_.Desingularization.LogRegularModels.spec (D.patchRing a)
def blowupSpace : _root_.Desingularization.LogRegularModels.Model k S.AmbientFunctionField := ⋃ a, _root_.Desingularization.LogRegularModels.spec (D.blowupChart a)

structure IsAdmissible : Prop where
  numPatches_pos : 0 < D.numPatches
  firstDenominator_mem : ∀ a, D.firstDenominator a ∈ S.normalizedBaseAlgebra
  firstDenominator_ne_zero : ∀ a, D.firstDenominator a ≠ 0
  secondDenominator_mem : ∀ a, D.secondDenominator a ∈ Desingularization.SemistableReduction.BirationalAlgebra.away S.normalizedBaseAlgebra (D.firstDenominator a)
  secondDenominator_ne_zero : ∀ a, D.secondDenominator a ≠ 0
  centerGenerator_mem : ∀ a i, D.centerGenerator a i ∈ D.patchRing a
  numFittingGenerators_pos : ∀ a, 0 < D.numFittingGenerators a
  fittingGenerator_mem : ∀ a j, D.fittingGenerator a j ∈ D.blowupChart a
  fittingGenerator_ne_zero : ∀ a j, D.fittingGenerator a j ≠ 0
  weightedFittingGenerator_mem : ∀ a e, D.weightedFittingGenerator a e ∈ D.blowupChart a
  weightedFittingGenerator_ne_zero : ∀ a e, D.weightedFittingGenerator a e ≠ 0
  centerSet_glue : ∀ a a' R, R ∈ _root_.Desingularization.LogRegularModels.spec (D.patchRing a) → R ∈ _root_.Desingularization.LogRegularModels.spec (D.patchRing a') → _root_.Desingularization.LogRegularModels.spanIn R (D.centerSet a) = _root_.Desingularization.LogRegularModels.spanIn R (D.centerSet a')
  fittingSet_glue : ∀ a a' R, R ∈ _root_.Desingularization.LogRegularModels.spec (D.blowupChart a) → R ∈ _root_.Desingularization.LogRegularModels.spec (D.blowupChart a') → _root_.Desingularization.LogRegularModels.spanIn R (D.fittingSet a) = _root_.Desingularization.LogRegularModels.spanIn R (D.fittingSet a')
  weightedFittingSet_glue : ∀ a a' R, R ∈ _root_.Desingularization.LogRegularModels.spec (D.blowupChart a) → R ∈ _root_.Desingularization.LogRegularModels.spec (D.blowupChart a') → _root_.Desingularization.LogRegularModels.spanIn R (D.weightedFittingSet a) = _root_.Desingularization.LogRegularModels.spanIn R (D.weightedFittingSet a')

end PatchAtlas

end JetSetup

open Classical in
def patchIdeal {k K : Type u} [Field k] [Field K] [Algebra k K] {ι : Type} (C : ι → Subalgebra k K)
    (G : ι → Set K) : _root_.Desingularization.LogRegularModels.IdealSheaf k K :=
  fun R => if h : ∃ a, R ∈ _root_.Desingularization.LogRegularModels.spec (C a) then _root_.Desingularization.LogRegularModels.spanIn R (G h.choose) else ∅

end

end Desingularization.FunctorialResolution.JetTubes
