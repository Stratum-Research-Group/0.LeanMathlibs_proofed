import Desingularization.FunctorialResolution.ChainConstruction.GoodChainConditions
import Desingularization.FunctorialResolution.ChartChainConditions
import Desingularization.FunctorialResolution.EquivariantResolution.Defs
import Desingularization.FunctorialResolution.FormalTubes.EtaleCoordinateChart.FamilyData
import Desingularization.FunctorialResolution.GoodSetups.Definitions
import Desingularization.FunctorialResolution.GroupoidQuotient.QuotientConditions
import Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation.BigradedDataAndJets
import Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation.JetBasisChangeIdeal
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ReesData
import Desingularization.FunctorialResolution.IntegralClosureOfBlowupAlgebra
import Desingularization.FunctorialResolution.JetCoversAndArcLifts
import Desingularization.FunctorialResolution.JetTubes.JetSetup.BlowupChartsAndJetPoints
import Desingularization.FunctorialResolution.JetTubes.JetSetup.Defs
import Desingularization.FunctorialResolution.JetTubes.JetSetup.FormalPoints
import Desingularization.FunctorialResolution.JetTubes.JetSetup.TubeChart.TubeCovers
import Desingularization.FunctorialResolution.LocalCanonicalChains
import Desingularization.FunctorialResolution.NormalizedChartConditions
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
import Desingularization.FunctorialResolution.SmoothPairIndependence.SmoothMapPair.SmoothMapPair
import Desingularization.FunctorialResolution.VectorExtensionGroup.VectorExtensionGroup
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.NormalizedBlowupModels.ToricLogRegularity
namespace Desingularization.FunctorialResolution.FiberPointConstruction.ChainData
universe u

section

noncomputable section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

structure _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData (A K : Type u) where
  chartCount : ℕ
  chartGenerator : Fin chartCount → K
  centerCount : Fin chartCount → ℕ
  centerGenerator : ∀ i, Fin (centerCount i) → K
  jetCount : ∀ i, Fin (centerCount i) → ℕ
  jetGenerator : ∀ i l, Fin (jetCount i l) → K

section

variable (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData A K)

def _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData.chartAlgebra (i : Fin C.chartCount) : Subalgebra A K := _root_.Desingularization.FunctorialResolution.integralClosureOfBlowupAlgebra (Set.range (algebraMap A K)) (Set.range C.chartGenerator) (C.chartGenerator i)

def _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData.secondChartAlgebra (i : Fin C.chartCount) (l : Fin (C.centerCount i)) : Subalgebra A K := _root_.Desingularization.FunctorialResolution.integralClosureOfBlowupAlgebra (C.chartAlgebra i) (Set.range (C.centerGenerator i)) (C.centerGenerator i l)

def _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData.thirdChartAlgebra (i : Fin C.chartCount) (l : Fin (C.centerCount i)) (l' : Fin (C.jetCount i l)) : Subalgebra A K :=
  _root_.Desingularization.FunctorialResolution.integralClosureOfBlowupAlgebra (C.secondChartAlgebra i l) (Set.range (C.jetGenerator i l)) (C.jetGenerator i l l')

end

def _root_.Desingularization.FunctorialResolution.FiberPointConstruction.IsCompatibleChain (𝔈 : Submodule A K) (IS : Ideal A) (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData A K) : Prop :=
  let ι : A → K := algebraMap A K
  Submodule.span A (Set.range C.chartGenerator) = 𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS) ∧
  (∀ i, IsUnit (C.chartGenerator i)) ∧
  (∀ i l, C.centerGenerator i l ∈ C.chartAlgebra i ∧ C.centerGenerator i l ∈ nonZeroDivisors K) ∧
  (∀ i l l', C.jetGenerator i l l' ∈ C.secondChartAlgebra i l ∧ C.jetGenerator i l l' ∈ nonZeroDivisors K) ∧
  (∀ i l, C.centerGenerator i l ∈ Submodule.span (C.chartAlgebra i) (ι '' (IS : Set A))) ∧
  (∃ e : ℕ, ∀ i, ∀ s ∈ IS ^ e, ι s ∈ Submodule.span (C.chartAlgebra i) (Set.range (C.centerGenerator i))) ∧
  (∃ e : ℕ, ∀ i l, ∀ s ∈ IS ^ e, ι s ∈ Submodule.span (C.secondChartAlgebra i l) (Set.range (C.jetGenerator i l))) ∧
  (∀ i i', Submodule.span (Algebra.adjoin A ((C.chartAlgebra i : Set K) ∪ C.chartAlgebra i')) (Set.range (C.centerGenerator i)) =
    Submodule.span (Algebra.adjoin A ((C.chartAlgebra i : Set K) ∪ C.chartAlgebra i')) (Set.range (C.centerGenerator i'))) ∧
  (∀ i l i' l', Submodule.span (Algebra.adjoin A ((C.secondChartAlgebra i l : Set K) ∪ C.secondChartAlgebra i' l')) (Set.range (C.jetGenerator i l)) =
    Submodule.span (Algebra.adjoin A ((C.secondChartAlgebra i l : Set K) ∪ C.secondChartAlgebra i' l')) (Set.range (C.jetGenerator i' l')))

def _root_.Desingularization.FunctorialResolution.FiberPointConstruction.IsRegularOverCenter (IS : Ideal A) (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData A K) : Prop :=
  ∀ i l l' (P : Ideal (C.thirdChartAlgebra i l l')) [P.IsPrime], IS.map (algebraMap A (C.thirdChartAlgebra i l l')) ≤ P →
    IsRegularLocalRing (Localization.AtPrime P) ∧
    ∃ t ∈ nonZeroDivisors (Localization.AtPrime P), IS.map (algebraMap A (Localization.AtPrime P)) = Ideal.span {t}

def _root_.Desingularization.FunctorialResolution.FiberPointConstruction.IsRegularChain (𝔞 : Ideal A) (𝔈 : Submodule A K) (IS : Ideal A) (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData A K) : Prop :=
  _root_.Desingularization.FunctorialResolution.FiberPointConstruction.IsCompatibleChain 𝔈 IS C ∧
  ∀ i l l' (P : Ideal (C.thirdChartAlgebra i l l')) [P.IsPrime], P.comap (algebraMap A (C.thirdChartAlgebra i l l')) ≤ IS →
    IsRegularLocalRing (Localization.AtPrime P) ∧
    (∃ t ∈ nonZeroDivisors (Localization.AtPrime P),
      𝔞.map (algebraMap A (Localization.AtPrime P)) = Ideal.span {t}) ∧
    (∃ t ∈ nonZeroDivisors (Localization.AtPrime P),
      IS.map (algebraMap A (Localization.AtPrime P)) = Ideal.span {t})

def _root_.Desingularization.FunctorialResolution.FiberPointConstruction.IsPrincipalOnCharts (𝔞 : Ideal A) (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData A K) : Prop :=
  ∀ i, ∃ t ∈ C.chartAlgebra i, IsUnit t ∧
    Submodule.span (C.chartAlgebra i) (algebraMap A K '' (𝔞 : Set A)) = Submodule.span (C.chartAlgebra i) {t}

def _root_.Desingularization.FunctorialResolution.FiberPointConstruction.JetGeneratorsCutOutBound {k : Type u} [Field k] [Algebra k A] {Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K} {q m : ℕ} [IsDomain (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k Q.baseIdeal q)]
    (S : _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup k A K Q q m) {ι : Type} (Ach : ι → Subalgebra k S.AmbientFunctionField) (J : _root_.Desingularization.LogRegularModels.IdealSheaf k S.AmbientFunctionField) (d : ℕ)
    (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData A K) : Prop :=
  ∀ i l, ∀ f (hf : f ∈ C.secondChartAlgebra i l), (f ∈ Submodule.span (C.secondChartAlgebra i l) (Set.range (C.jetGenerator i l)) ↔
    ∀ (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ → ∀ (P : Q.FibrePoint (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ)) (t : _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ)
      (P₀ : C.secondChartAlgebra i l →+* _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ), S.IsGoodPoint P t → _root_.Desingularization.FunctorialResolution.PointLiesOver P P₀ →
      ∀ (i₀ : ι) (y : Ach i₀ →ₐ[k] _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ), (∀ v (hv : S.ambientCoordinate v ∈ Ach i₀), y ⟨_, hv⟩ = S.basePointCoordinates P t v) →
        _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (P₀ ⟨f, hf⟩) ≤ _root_.Desingularization.FunctorialResolution.setNorm y {a : Ach i₀ | (a : S.AmbientFunctionField) ∈ _root_.Desingularization.FunctorialResolution.EquivariantResolution.globalSections J (Ach i₀)} ^ d)

def _root_.Desingularization.FunctorialResolution.FiberPointConstruction.reesDiagonalSet (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K) (c c' : K) : Set K :=
  {z | ∃ (j : ℕ) (x : K), x ∈ Q.piece (j, j) ∧ z = x * Ring.inverse (c * c') ^ j}

def _root_.Desingularization.FunctorialResolution.FiberPointConstruction.centerSet (k : Type u) [Field k] [Algebra k A] (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K) (c c' : K) (hc : c ∈ Q.piece (0 + 1, 0))
    (hc' : c' ∈ Q.piece (0, 0 + 1)) : Set K :=
  {z | ∃ (j : ℕ) (x : K) (hx : x ∈ Q.piece (j, j)), z = x * Ring.inverse (c * c') ^ j ∧
    algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hx) * IsLocalization.Away.invSelf (Q.generator hc * Q.generator hc') ^ j ∈
      _root_.Desingularization.FunctorialResolution.normalizedChartIdeal k Q hc hc'}

def _root_.Desingularization.FunctorialResolution.FiberPointConstruction.CenterGeneratorsMatchFitting (k : Type u) [Field k] [Algebra k A] (𝔈 : Submodule A K) (IS : Ideal A) (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K) {ι : Type*}
    (X : ι → Subalgebra A K) (nn : ι → Set K) : Prop :=
  ∀ i (c c' : K) (hc : c ∈ Q.piece (0 + 1, 0)) (hc' : c' ∈ Q.piece (0, 0 + 1)),
    c ∈ 𝔈 → c' ∈ 𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS → IsUnit (c * c') →
    Submodule.span (Algebra.adjoin A ((X i : Set K) ∪ _root_.Desingularization.FunctorialResolution.FiberPointConstruction.reesDiagonalSet Q c c')) (nn i) =
      Submodule.span (Algebra.adjoin A ((X i : Set K) ∪ _root_.Desingularization.FunctorialResolution.FiberPointConstruction.reesDiagonalSet Q c c')) (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.centerSet k Q c c' hc hc')

def _root_.Desingularization.FunctorialResolution.FiberPointConstruction.CenterGeneratorsAgreeNear {B KB : Type u} [CommRing B] [CommRing KB] [Algebra B KB]
    (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData A K) (p : Ideal B) (φ₁ φ₂ : K →+* KB) : Prop :=
  ∀ i i', _root_.Desingularization.FunctorialResolution.SubmodulesAgreeAtPrime p
    ((Submodule.span (Algebra.adjoin B ((φ₁ '' (C.chartAlgebra i : Set K)) ∪ φ₂ '' (C.chartAlgebra i' : Set K))) (φ₁ '' Set.range (C.centerGenerator i))).restrictScalars B)
    ((Submodule.span (Algebra.adjoin B ((φ₁ '' (C.chartAlgebra i : Set K)) ∪ φ₂ '' (C.chartAlgebra i' : Set K))) (φ₂ '' Set.range (C.centerGenerator i'))).restrictScalars B)

def _root_.Desingularization.FunctorialResolution.FiberPointConstruction.JetGeneratorsAgreeNear {B KB : Type u} [CommRing B] [CommRing KB] [Algebra B KB]
    (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData A K) (p : Ideal B) (φ₁ φ₂ : K →+* KB) : Prop :=
  ∀ i l i' l', _root_.Desingularization.FunctorialResolution.SubmodulesAgreeAtPrime p
    ((Submodule.span (Algebra.adjoin B ((φ₁ '' (C.secondChartAlgebra i l : Set K)) ∪ φ₂ '' (C.secondChartAlgebra i' l' : Set K))) (φ₁ '' Set.range (C.jetGenerator i l))).restrictScalars B)
    ((Submodule.span (Algebra.adjoin B ((φ₁ '' (C.secondChartAlgebra i l : Set K)) ∪ φ₂ '' (C.secondChartAlgebra i' l' : Set K))) (φ₂ '' Set.range (C.jetGenerator i' l'))).restrictScalars B)

abbrev _root_.Desingularization.FunctorialResolution.FiberPointConstruction.algebraOfRingHom {B : Type u} [CommRing B] (f : A →+* B) : Algebra A B := f.toAlgebra

structure _root_.Desingularization.FunctorialResolution.FiberPointConstruction.SmoothPair (k : Type u) [Field k] (A K : Type u) [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
    (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K) (𝔞 IS : Ideal A) (B KB : Type u) [CommRing B] [Algebra k B] [CommRing KB] [Algebra B KB] where
  firstMap : A →ₐ[k] B
  secondMap : A →ₐ[k] B
  smooth_first : (firstMap : A →+* B).Smooth
  smooth_second : (secondMap : A →+* B).Smooth
  relativeDimension : ℕ
  free_kaehler_first : letI := _root_.Desingularization.FunctorialResolution.FiberPointConstruction.algebraOfRingHom (firstMap : A →+* B); Module.Free B (KaehlerDifferential A B) ∧
    Module.finrank B (KaehlerDifferential A B) = relativeDimension
  free_kaehler_second : letI := _root_.Desingularization.FunctorialResolution.FiberPointConstruction.algebraOfRingHom (secondMap : A →+* B); Module.Free B (KaehlerDifferential A B) ∧
    Module.finrank B (KaehlerDifferential A B) = relativeDimension
  map_ideal_eq : 𝔞.map firstMap = 𝔞.map secondMap
  map_center_eq : IS.map firstMap = IS.map secondMap
  firstFractionMap : K →+* KB
  secondFractionMap : K →+* KB
  baseData : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData B KB
  isBaseChange_first : letI := _root_.Desingularization.FunctorialResolution.FiberPointConstruction.algebraOfRingHom (firstMap : A →+* B); _root_.Desingularization.FunctorialResolution.GoodSetups.IsBaseChangeData firstFractionMap Q baseData
  isBaseChange_second : letI := _root_.Desingularization.FunctorialResolution.FiberPointConstruction.algebraOfRingHom (secondMap : A →+* B); _root_.Desingularization.FunctorialResolution.GoodSetups.IsBaseChangeData secondFractionMap Q baseData

def _root_.Desingularization.FunctorialResolution.FiberPointConstruction.CenterGeneratorsAgreeUnderSmoothPairs : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] [_root_.Desingularization.PerfectBaseField k] (p : ℕ) [Fact p.Prime] [CharP k p] (A K : Type u)
    [CommRing A] [Algebra k A] [CommRing K] [Algebra A K] [Algebra.FiniteType k A] [IsReduced A] (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K)
    (𝔈 : Submodule A K) (𝔞 IS : Ideal A), _root_.Desingularization.FunctorialResolution.GoodSetups.IsReesDatum Q 𝔈 IS →
    Submodule.span A {x | x ∈ 𝔈 ∧ IsUnit x} = 𝔈 →
    Submodule.span A {x | x ∈ 𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS ∧ IsUnit x} = 𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS →
    ∀ C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData A K, _root_.Desingularization.FunctorialResolution.FiberPointConstruction.IsRegularChain 𝔞 𝔈 IS C →
    _root_.Desingularization.FunctorialResolution.FiberPointConstruction.CenterGeneratorsMatchFitting k 𝔈 IS Q C.chartAlgebra (fun i => Set.range (C.centerGenerator i)) →
    ∀ (B KB : Type u) [CommRing B] [Algebra k B] [Algebra.FiniteType k B] [IsReduced B] [CommRing KB] [Algebra B KB]
      (P : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.SmoothPair k A K Q 𝔞 IS B KB) (𝔈B : Submodule B KB), _root_.Desingularization.FunctorialResolution.GoodSetups.IsReesDatum P.baseData 𝔈B (IS.map P.firstMap) →
      ∀ (y : Ideal B) [y.IsPrime], _root_.Desingularization.FunctorialResolution.FiberPointConstruction.CenterGeneratorsAgreeNear C y P.firstFractionMap P.secondFractionMap

def _root_.Desingularization.FunctorialResolution.FiberPointConstruction.JetGeneratorsAgreeUnderSmoothPairs : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] [_root_.Desingularization.PerfectBaseField k] (p : ℕ) [Fact p.Prime] [CharP k p] (A K : Type u)
    [CommRing A] [Algebra k A] [CommRing K] [Algebra A K] [Algebra.FiniteType k A] [IsReduced A] (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K)
    (𝔈 : Submodule A K) (𝔞 IS : Ideal A), _root_.Desingularization.FunctorialResolution.GoodSetups.IsReesDatum Q 𝔈 IS →
    ∀ (q m : ℕ) [IsDomain (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k Q.baseIdeal q)] (S : _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup k A K Q q m) (T6 : S.TubeCover) (hρ : _root_.Desingularization.FunctorialResolution.GroupoidQuotient.IsRepresentation S.ρ)
      (F : _root_.Desingularization.LogRegularModels.TorusInvariantPair k S.AmbientFunctionField (S.jetData.rank + 2)) (ι Λ : Type) [Fintype ι] [Fintype Λ] (Ach : ι → Subalgebra k S.AmbientFunctionField)
      (ci cj : Λ → ι) (hh : Λ → _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField) (J : _root_.Desingularization.LogRegularModels.IdealSheaf k S.AmbientFunctionField) (k₀ d : ℕ)
      (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData A K),
    S.groupoidIdeal ≤ S.jetData.basisChangeIdeal k →
    _root_.Desingularization.FunctorialResolution.NormInvariantUnderGroupoid S Ach J → _root_.Desingularization.FunctorialResolution.JetCoverConditions S T6 hρ F Ach ci cj hh J k₀ d → _root_.Desingularization.FunctorialResolution.FiberPointConstruction.IsRegularChain 𝔞 𝔈 IS C → _root_.Desingularization.FunctorialResolution.FiberPointConstruction.JetGeneratorsCutOutBound S Ach J d C →
    _root_.Desingularization.FunctorialResolution.FiberPointConstruction.CenterGeneratorsMatchFitting k 𝔈 IS Q C.chartAlgebra (fun i => Set.range (C.centerGenerator i)) →
    _root_.Desingularization.FunctorialResolution.GeneratorNormsMatchSections S Ach J d (fun i : (Σ i, Fin (C.centerCount i)) => C.secondChartAlgebra i.1 i.2) (fun i => Set.range (C.jetGenerator i.1 i.2)) →
    _root_.Desingularization.FunctorialResolution.GeneratorIdealsIntegrallyClosed (fun i : (Σ i, Fin (C.centerCount i)) => C.secondChartAlgebra i.1 i.2) (fun i => Set.range (C.jetGenerator i.1 i.2)) →
    ∀ (B KB : Type u) [CommRing B] [Algebra k B] [Algebra.FiniteType k B] [IsReduced B] [CommRing KB] [Algebra B KB]
      (P : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.SmoothPair k A K Q 𝔞 IS B KB) (𝔈B : Submodule B KB), _root_.Desingularization.FunctorialResolution.GoodSetups.IsReesDatum P.baseData 𝔈B (IS.map P.firstMap) →
      ∀ (y : Ideal B) [y.IsPrime], (P.relativeDimension = 0 ∨ Infinite y.ResidueField) → _root_.Desingularization.FunctorialResolution.FiberPointConstruction.CenterGeneratorsAgreeNear C y P.firstFractionMap P.secondFractionMap →
        _root_.Desingularization.FunctorialResolution.FiberPointConstruction.JetGeneratorsAgreeNear C y P.firstFractionMap P.secondFractionMap

end

end

end Desingularization.FunctorialResolution.FiberPointConstruction.ChainData
