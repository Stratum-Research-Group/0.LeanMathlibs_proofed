import Desingularization.FunctorialResolution.ChainConstruction.Definitions
import Desingularization.FunctorialResolution.ChartChainConditions
import Desingularization.FunctorialResolution.NormalizedChartConditions
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

universe u

namespace Desingularization.FunctorialResolution.ChainConstruction

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution.JetTubes Desingularization.FunctorialResolution Desingularization.FunctorialResolution.GroupoidQuotient

noncomputable section

def ExistsGoodChain : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] [Desingularization.PerfectBaseField k] (p : ℕ) [Fact p.Prime] [CharP k p] (A K : Type u)
    [CommRing A] [Algebra k A] [CommRing K] [Algebra A K] [IsLocalization (nonZeroDivisors A) K],
    Algebra.FiniteType k A → IsReduced A → ∀ (𝔠 IS : Ideal A) (Q : BigradedData A K) (q m : ℕ) [IsDomain (powerSubalgebra k Q.baseIdeal q)]
    (S : JetSetup k A K Q q m) (T6 : S.TubeCover) (hρ : IsRepresentation S.ρ) (F : Desingularization.LogRegularModels.TorusInvariantPair k S.AmbientFunctionField (S.jetData.rank + 2)) (ι Λ : Type)
    [Fintype ι] [Fintype Λ] (Ach : ι → Subalgebra k S.AmbientFunctionField) (ci cj : Λ → ι)
    (hh : Λ → Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField) (J : Desingularization.LogRegularModels.IdealSheaf k S.AmbientFunctionField) (k₀ d : ℕ) (s : Finset ℕ) (e : ℕ → K),
    IsReesData Q 𝔠 IS → IsDimensionDecomposition k Q s e → ArcsLiftToCharts.{u} → JetCoverConditions S T6 hρ F Ach ci cj hh J k₀ d →
    ∀ (mc : ℕ) (cc : Fin mc → A), Ideal.span (Set.range cc) = 𝔠 * (𝔠 * IS) → (∀ i, cc i ∈ nonZeroDivisors A) →
    ∃ (mn : Fin mc → ℕ) (nnG : ∀ i, Fin (mn i) → K) (mJ : ∀ i, Fin (mn i) → ℕ) (JG : ∀ i l, Fin (mJ i l) → K),
      IsChartChainOfCenter 𝔠 IS ⟨mc, cc, mn, nnG, mJ, JG⟩ ∧ ThirdGeneratorsValuative S Ach J d ⟨mc, cc, mn, nnG, mJ, JG⟩ ∧
        RegularOverSingularIdeal IS ⟨mc, cc, mn, nnG, mJ, JG⟩ ∧ SecondGeneratorsMatchCharts k Q 𝔠 IS s e cc nnG ∧
        GeneratorSpansMatchChartSets k 𝔠 Q (ChartChain.firstChart ⟨mc, cc, mn, nnG, mJ, JG⟩) (fun i => Set.range (nnG i)) ∧
        GeneratorNormsMatchSections S Ach J d (fun il : (Σ i : Fin mc, Fin (mn i)) => ChartChain.secondChart ⟨mc, cc, mn, nnG, mJ, JG⟩ il.1 il.2)
          (fun il => Set.range (JG il.1 il.2)) ∧
        GeneratorIdealsIntegrallyClosed (fun il : (Σ i : Fin mc, Fin (mn i)) => ChartChain.secondChart ⟨mc, cc, mn, nnG, mJ, JG⟩ il.1 il.2)
          (fun il => Set.range (JG il.1 il.2))

def ExistsBlowupCenterGenerators : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] [Desingularization.PerfectBaseField k] (p : ℕ) [Fact p.Prime] [CharP k p] (A K : Type u)
    [CommRing A] [Algebra k A] [CommRing K] [Algebra A K] [IsLocalization (nonZeroDivisors A) K],
    Algebra.FiniteType k A → IsReduced A → ∀ (𝔠 IS : Ideal A) (Q : BigradedData A K) (q m : ℕ) [IsDomain (powerSubalgebra k Q.baseIdeal q)]
    (S : JetSetup k A K Q q m) (T6 : S.TubeCover) (hρ : IsRepresentation S.ρ) (F : Desingularization.LogRegularModels.TorusInvariantPair k S.AmbientFunctionField (S.jetData.rank + 2)) (ι Λ : Type)
    [Fintype ι] [Fintype Λ] (Ach : ι → Subalgebra k S.AmbientFunctionField) (ci cj : Λ → ι)
    (hh : Λ → Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField) (J : Desingularization.LogRegularModels.IdealSheaf k S.AmbientFunctionField) (k₀ d : ℕ) (s : Finset ℕ) (e : ℕ → K),
    IsReesData Q 𝔠 IS → IsDimensionDecomposition k Q s e → ArcsLiftToCharts.{u} → JetCoverConditions S T6 hρ F Ach ci cj hh J k₀ d →
    ∀ (mc : ℕ) (cc : Fin mc → A), Ideal.span (Set.range cc) = 𝔠 * (𝔠 * IS) → (∀ i, cc i ∈ nonZeroDivisors A) →
    ∃ (mn : Fin mc → ℕ) (nnG : ∀ i, Fin (mn i) → K), SecondGeneratorsCover IS cc nnG ∧ SecondGeneratorsMatchCharts k Q 𝔠 IS s e cc nnG ∧
      GeneratorSpansMatchChartSets k 𝔠 Q (fun i => centerChart (K := K) cc (cc i)) (fun i => Set.range (nnG i))

def RefinedChartLocality : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] [Desingularization.PerfectBaseField k] (p : ℕ) [Fact p.Prime] [CharP k p] (A K : Type u)
    [CommRing A] [Algebra k A] [CommRing K] [Algebra A K] [IsLocalization (nonZeroDivisors A) K],
    Algebra.FiniteType k A → IsReduced A → ∀ (𝔠 IS : Ideal A) (Q : BigradedData A K) (q m : ℕ) [IsDomain (powerSubalgebra k Q.baseIdeal q)]
    (S : JetSetup k A K Q q m) (T6 : S.TubeCover) (hρ : IsRepresentation S.ρ) (F : Desingularization.LogRegularModels.TorusInvariantPair k S.AmbientFunctionField (S.jetData.rank + 2)) (ι Λ : Type)
    [Fintype ι] [Fintype Λ] (Ach : ι → Subalgebra k S.AmbientFunctionField) (ci cj : Λ → ι)
    (hh : Λ → Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField) (J : Desingularization.LogRegularModels.IdealSheaf k S.AmbientFunctionField) (k₀ d : ℕ) (s : Finset ℕ) (e : ℕ → K),
    IsReesData Q 𝔠 IS → IsDimensionDecomposition k Q s e → ArcsLiftToCharts.{u} → JetCoverConditions S T6 hρ F Ach ci cj hh J k₀ d →
    ∀ (mc : ℕ) (cc : Fin mc → A), Ideal.span (Set.range cc) = 𝔠 * (𝔠 * IS) → (∀ i, cc i ∈ nonZeroDivisors A) →
    ∀ (mn : Fin mc → ℕ) (nnG : ∀ i, Fin (mn i) → K), SecondGeneratorsCover IS cc nnG → SecondGeneratorsMatchCharts k Q 𝔠 IS s e cc nnG →
      SecondChartsLocalizeDoubleCharts k Q 𝔠 IS s e cc nnG

def ExistsSecondCenterGenerators : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] [Desingularization.PerfectBaseField k] (p : ℕ) [Fact p.Prime] [CharP k p] (A K : Type u)
    [CommRing A] [Algebra k A] [CommRing K] [Algebra A K] [IsLocalization (nonZeroDivisors A) K],
    Algebra.FiniteType k A → IsReduced A → ∀ (𝔠 IS : Ideal A) (Q : BigradedData A K) (q m : ℕ) [IsDomain (powerSubalgebra k Q.baseIdeal q)]
    (S : JetSetup k A K Q q m) (T6 : S.TubeCover) (hρ : IsRepresentation S.ρ) (F : Desingularization.LogRegularModels.TorusInvariantPair k S.AmbientFunctionField (S.jetData.rank + 2)) (ι Λ : Type)
    [Fintype ι] [Fintype Λ] (Ach : ι → Subalgebra k S.AmbientFunctionField) (ci cj : Λ → ι)
    (hh : Λ → Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField) (J : Desingularization.LogRegularModels.IdealSheaf k S.AmbientFunctionField) (k₀ d : ℕ) (s : Finset ℕ) (e : ℕ → K),
    IsReesData Q 𝔠 IS → IsDimensionDecomposition k Q s e → ArcsLiftToCharts.{u} → JetCoverConditions S T6 hρ F Ach ci cj hh J k₀ d →
    ∀ (mc : ℕ) (cc : Fin mc → A), Ideal.span (Set.range cc) = 𝔠 * (𝔠 * IS) → (∀ i, cc i ∈ nonZeroDivisors A) →
    ∀ (mn : Fin mc → ℕ) (nnG : ∀ i, Fin (mn i) → K), SecondGeneratorsCover IS cc nnG → SecondChartsLocalizeDoubleCharts k Q 𝔠 IS s e cc nnG →
      ∃ (mJ : ∀ i, Fin (mn i) → ℕ) (JG : ∀ i l, Fin (mJ i l) → K),
        ThirdGeneratorsCover IS cc nnG JG ∧ ThirdGeneratorsValuative S Ach J d ⟨mc, cc, mn, nnG, mJ, JG⟩ ∧
        GeneratorNormsMatchSections S Ach J d (fun il : (Σ i : Fin mc, Fin (mn i)) => secondChart (K := K) cc nnG il.1 il.2)
          (fun il => Set.range (JG il.1 il.2)) ∧
        GeneratorIdealsIntegrallyClosed (fun il : (Σ i : Fin mc, Fin (mn i)) => secondChart (K := K) cc nnG il.1 il.2) (fun il => Set.range (JG il.1 il.2))

def ChainRegularOverIdeal : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] [Desingularization.PerfectBaseField k] (p : ℕ) [Fact p.Prime] [CharP k p] (A K : Type u)
    [CommRing A] [Algebra k A] [CommRing K] [Algebra A K] [IsLocalization (nonZeroDivisors A) K],
    Algebra.FiniteType k A → IsReduced A → ∀ (𝔠 IS : Ideal A) (Q : BigradedData A K) (q m : ℕ) [IsDomain (powerSubalgebra k Q.baseIdeal q)]
    (S : JetSetup k A K Q q m) (T6 : S.TubeCover) (hρ : IsRepresentation S.ρ) (F : Desingularization.LogRegularModels.TorusInvariantPair k S.AmbientFunctionField (S.jetData.rank + 2)) (ι Λ : Type)
    [Fintype ι] [Fintype Λ] (Ach : ι → Subalgebra k S.AmbientFunctionField) (ci cj : Λ → ι)
    (hh : Λ → Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField) (J : Desingularization.LogRegularModels.IdealSheaf k S.AmbientFunctionField) (k₀ d : ℕ) (s : Finset ℕ) (e : ℕ → K),
    IsReesData Q 𝔠 IS → IsDimensionDecomposition k Q s e → ArcsLiftToCharts.{u} → JetCoverConditions S T6 hρ F Ach ci cj hh J k₀ d →
    ∀ (mc : ℕ) (cc : Fin mc → A), Ideal.span (Set.range cc) = 𝔠 * (𝔠 * IS) → (∀ i, cc i ∈ nonZeroDivisors A) →
    ∀ (mn : Fin mc → ℕ) (nnG : ∀ i, Fin (mn i) → K) (mJ : ∀ i, Fin (mn i) → ℕ) (JG : ∀ i l, Fin (mJ i l) → K),
      SecondGeneratorsCover IS cc nnG → SecondChartsLocalizeDoubleCharts k Q 𝔠 IS s e cc nnG →
      (∀ i l l', JG i l l' ∈ secondChart cc nnG i l ∧ JG i l l' ∈ nonZeroDivisors K) →
      ThirdGeneratorsValuative S Ach J d ⟨mc, cc, mn, nnG, mJ, JG⟩ → RegularOverSingularIdeal IS ⟨mc, cc, mn, nnG, mJ, JG⟩

def NormalizedChartRegularity : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] [Desingularization.PerfectBaseField k] (p : ℕ) [Fact p.Prime] [CharP k p] (A K : Type u)
    [CommRing A] [Algebra k A] [CommRing K] [Algebra A K] [IsLocalization (nonZeroDivisors A) K],
    Algebra.FiniteType k A → IsReduced A → ∀ (𝔠 IS : Ideal A) (Q : BigradedData A K) (q m : ℕ) [IsDomain (powerSubalgebra k Q.baseIdeal q)]
    (S : JetSetup k A K Q q m) (T6 : S.TubeCover) (hρ : IsRepresentation S.ρ) (F : Desingularization.LogRegularModels.TorusInvariantPair k S.AmbientFunctionField (S.jetData.rank + 2)) (ι Λ : Type)
    [Fintype ι] [Fintype Λ] (Ach : ι → Subalgebra k S.AmbientFunctionField) (ci cj : Λ → ι)
    (hh : Λ → Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField) (J : Desingularization.LogRegularModels.IdealSheaf k S.AmbientFunctionField) (k₀ d : ℕ) (s : Finset ℕ) (e : ℕ → K),
    IsReesData Q 𝔠 IS → IsDimensionDecomposition k Q s e → ArcsLiftToCharts.{u} → JetCoverConditions S T6 hρ F Ach ci cj hh J k₀ d →
    ∀ (mc : ℕ) (cc : Fin mc → A), Ideal.span (Set.range cc) = 𝔠 * (𝔠 * IS) → (∀ i, cc i ∈ nonZeroDivisors A) →
    ∀ (c c' : A) (hc : algebraMap A K c ∈ Q.piece (0 + 1, 0)) (hc' : algebraMap A K c' ∈ Q.piece (0, 0 + 1)), c ∈ 𝔠 →
      c' ∈ 𝔠 * IS → ∀ (ρ : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) (𝔠 * (𝔠 * IS)) (c * c') →+* Q.Chart hc hc'),
      IsInvariantChartEmbedding Q 𝔠 IS c c' hc hc' ρ → ∀ g ∈ Ideal.comap ρ (weightedFittingIdeal k Q hc hc' s e),
        letI : Algebra k (Q.Chart hc hc') := JetSetup.chartAlgebra hc hc'
        letI : Algebra k (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart (weightedFittingIdeal k Q hc hc' s e) (ρ g)) :=
          ((algebraMap (Q.Chart hc hc') (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart (weightedFittingIdeal k Q hc hc' s e) (ρ g))).comp
            (algebraMap k (Q.Chart hc hc'))).toAlgebra
        let toR : Q.bigradedAlgebra →+* _root_.Desingularization.FunctorialResolution.normalizedBlowupChart (weightedFittingIdeal k Q hc hc' s e) (ρ g) :=
          (algebraMap (Q.Chart hc hc') (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart (weightedFittingIdeal k Q hc hc' s e) (ρ g))).comp (algebraMap Q.bigradedAlgebra (Q.Chart hc hc'))
        let Tch : _root_.Desingularization.FunctorialResolution.normalizedBlowupChart (weightedFittingIdeal k Q hc hc' s e) (ρ g) :=
          algebraMap (Q.Chart hc hc') (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart (weightedFittingIdeal k Q hc hc' s e) (ρ g)) (Q.chartParameter hc hc')
        NormalizedBlowupRegularOver (Ideal.span (jetIdealSet S Ach J d toR Tch)) Tch ∧
        ∀ (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ →
          ∀ η : _root_.Desingularization.FunctorialResolution.normalizedBlowupChart (weightedFittingIdeal k Q hc hc' s e) (ρ g) →ₐ[k] HahnRing κ, 0 < hahnNorm (η Tch) → hahnNorm (η Tch) < 1 →
          ∀ P : Q.FibrePoint (HahnRing κ), (∀ x, P.eval x = η (toR x)) →
            ∃ (i₀ : ι) (y : Ach i₀ →ₐ[k] HahnRing κ), (∀ v (hv : S.ambientCoordinate v ∈ Ach i₀), y ⟨_, hv⟩ = S.basePointCoordinates P (η Tch) v) ∧
              setNorm η (jetIdealSet S Ach J d toR Tch) =
                setNorm y {a : Ach i₀ | (a : S.AmbientFunctionField) ∈ Desingularization.FunctorialResolution.EquivariantResolution.globalSections J (Ach i₀)} ^ d

theorem exists_good_chain_of_generators_and_regularity (h2 : ExistsBlowupCenterGenerators.{u}) (h3 : RefinedChartLocality.{u}) (h6 : ExistsSecondCenterGenerators.{u}) (h5 : ChainRegularOverIdeal.{u}) : ExistsGoodChain.{u} := by
  intro k _ _ _ p _ _ A K _ _ _ _ _ hft hred 𝔠 IS Q q m _ S T6 hρ F ι Λ _ _ Ach ci cj hh J k₀ d s e hR hD hFF hP mc cc
    hspan hnzd
  obtain ⟨mn, nnG, hN, hT, hOK⟩ := h2 k p A K hft hred 𝔠 IS Q q m S T6 hρ F ι Λ Ach ci cj hh J k₀ d s e hR hD hFF hP mc cc
    hspan hnzd
  have hX := h3 k p A K hft hred 𝔠 IS Q q m S T6 hρ F ι Λ Ach ci cj hh J k₀ d s e hR hD hFF hP mc cc hspan hnzd mn nnG
    hN hT
  obtain ⟨mJ, JG, hJ, hV, hNorm, hIcl⟩ := h6 k p A K hft hred 𝔠 IS Q q m S T6 hρ F ι Λ Ach ci cj hh J k₀ d s e hR hD hFF hP mc cc
    hspan hnzd mn nnG hN hX
  have hReg := h5 k p A K hft hred 𝔠 IS Q q m S T6 hρ F ι Λ Ach ci cj hh J k₀ d s e hR hD hFF hP mc cc hspan hnzd mn
    nnG mJ JG hN hX hJ.1 hV
  exact ⟨mn, nnG, mJ, JG, ⟨hspan, hnzd, hN.1, hJ.1, hN.2.1, hN.2.2.1, hJ.2.1, hN.2.2.2, hJ.2.2⟩, hV, hReg, hT, hOK,
    hNorm, hIcl⟩

end

end Desingularization.FunctorialResolution.ChainConstruction
