import Desingularization.FunctorialResolution.ChainConstruction.ValuationBoundedSets
import Desingularization.FunctorialResolution.ChainConstruction.SubalgebraLocalization.AdjoinInverse
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

universe u

namespace Desingularization.FunctorialResolution.ChainConstruction

open Desingularization.Functorial Desingularization.FunctorialResolution Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.JetTubes Desingularization.FunctorialResolution

noncomputable section

def awayToFractions {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] [IsLocalization (nonZeroDivisors A) K]
    (𝔠 IS : Ideal A) (c c' : A) (hnz : c * c' ∈ nonZeroDivisors A) (g : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) (𝔠 * (𝔠 * IS)) (c * c'))
    (hgu : IsUnit (awayToFraction (c * c') hnz (g : Localization.Away (algebraMap A K (c * c'))))) :
    Localization.Away g →+* K :=
  IsLocalization.Away.lift (S := Localization.Away g) g
    (g := (awayToFraction (c * c') hnz).comp (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) (𝔠 * (𝔠 * IS)) (c * c')).val.toRingHom) hgu

def NormalizedChartIsoFractions : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] [Desingularization.PerfectBaseField k] (p : ℕ) [Fact p.Prime] [CharP k p] (A K : Type u)
    [CommRing A] [Algebra k A] [CommRing K] [Algebra A K] [IsLocalization (nonZeroDivisors A) K],
    Algebra.FiniteType k A → IsReduced A → ∀ (𝔠 IS : Ideal A) (Q : BigradedData A K) (q m : ℕ) [IsDomain (powerSubalgebra k Q.baseIdeal q)]
    (S : JetSetup k A K Q q m) (T6 : S.TubeCover) (hρ : IsRepresentation S.ρ) (F : Desingularization.LogRegularModels.TorusInvariantPair k S.AmbientFunctionField (S.jetData.rank + 2)) (ι Λ : Type)
    [Fintype ι] [Fintype Λ] (Ach : ι → Subalgebra k S.AmbientFunctionField) (ci cj : Λ → ι)
    (hh : Λ → Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField) (J : Desingularization.LogRegularModels.IdealSheaf k S.AmbientFunctionField) (k₀ d : ℕ) (s : Finset ℕ) (e : ℕ → K),
    IsReesData Q 𝔠 IS → IsDimensionDecomposition k Q s e → ArcsLiftToCharts.{u} → JetCoverConditions S T6 hρ F Ach ci cj hh J k₀ d →
    ∀ (mc : ℕ) (cc : Fin mc → A), Ideal.span (Set.range cc) = 𝔠 * (𝔠 * IS) → (∀ i, cc i ∈ nonZeroDivisors A) →
    ∀ (c c' : A) (hc : algebraMap A K c ∈ Q.piece (0 + 1, 0)) (hc' : algebraMap A K c' ∈ Q.piece (0, 0 + 1)), c ∈ 𝔠 →
      c' ∈ 𝔠 * IS → ∀ (hnz : c * c' ∈ nonZeroDivisors A)
      (ρ : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) (𝔠 * (𝔠 * IS)) (c * c') →+* Q.Chart hc hc'), IsInvariantChartEmbedding Q 𝔠 IS c c' hc hc' ρ →
      ∀ g ∈ Ideal.comap ρ (weightedFittingIdeal k Q hc hc' s e),
        ∀ (hgnz : awayToFraction (c * c') hnz (g : Localization.Away (algebraMap A K (c * c'))) ∈ nonZeroDivisors K),
        ∃ φ : Desingularization.FunctorialResolution.normalizedBlowupChart (Ideal.comap ρ (weightedFittingIdeal k Q hc hc' s e)) g ≃+* normalizedChartSubalgebra k Q 𝔠 IS s e cc c c' hc hc' hnz ρ g,
          ∀ y : Desingularization.FunctorialResolution.normalizedBlowupChart (Ideal.comap ρ (weightedFittingIdeal k Q hc hc' s e)) g, (φ y : K) = awayToFractions 𝔠 IS c c' hnz g (SubalgebraLocalization.isUnit_of_mem_nonZeroDivisors (A := A) hgnz) (y : Localization.Away g)

def RegularChartAtParameter : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] [Desingularization.PerfectBaseField k] (p : ℕ) [Fact p.Prime] [CharP k p] (A K : Type u)
    [CommRing A] [Algebra k A] [CommRing K] [Algebra A K] [IsLocalization (nonZeroDivisors A) K],
    Algebra.FiniteType k A → IsReduced A → ∀ (𝔠 IS : Ideal A) (Q : BigradedData A K) (q m : ℕ) [IsDomain (powerSubalgebra k Q.baseIdeal q)]
    (S : JetSetup k A K Q q m) (T6 : S.TubeCover) (hρ : IsRepresentation S.ρ) (F : Desingularization.LogRegularModels.TorusInvariantPair k S.AmbientFunctionField (S.jetData.rank + 2)) (ι Λ : Type)
    [Fintype ι] [Fintype Λ] (Ach : ι → Subalgebra k S.AmbientFunctionField) (ci cj : Λ → ι)
    (hh : Λ → Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField) (J : Desingularization.LogRegularModels.IdealSheaf k S.AmbientFunctionField) (k₀ d : ℕ) (s : Finset ℕ) (e : ℕ → K),
    IsReesData Q 𝔠 IS → IsDimensionDecomposition k Q s e → ArcsLiftToCharts.{u} → JetCoverConditions S T6 hρ F Ach ci cj hh J k₀ d →
    ∀ (mc : ℕ) (cc : Fin mc → A), Ideal.span (Set.range cc) = 𝔠 * (𝔠 * IS) → (∀ i, cc i ∈ nonZeroDivisors A) →
    ∀ (c c' : A) (hc : algebraMap A K c ∈ Q.piece (0 + 1, 0)) (hc' : algebraMap A K c' ∈ Q.piece (0, 0 + 1)), c ∈ 𝔠 →
      c' ∈ 𝔠 * IS → ∀ (hnz : c * c' ∈ nonZeroDivisors A)
      (ρ : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) (𝔠 * (𝔠 * IS)) (c * c') →+* Q.Chart hc hc'), IsInvariantChartEmbedding Q 𝔠 IS c c' hc hc' ρ →
      ∀ g ∈ Ideal.comap ρ (weightedFittingIdeal k Q hc hc' s e),
        ∀ (hgnz : awayToFraction (c * c') hnz (g : Localization.Away (algebraMap A K (c * c'))) ∈ nonZeroDivisors K),
        ∀ t₀ : Desingularization.FunctorialResolution.normalizedBlowupChart (Ideal.comap ρ (weightedFittingIdeal k Q hc hc' s e)) g, awayToFractions 𝔠 IS c c' hnz g (SubalgebraLocalization.isUnit_of_mem_nonZeroDivisors (A := A) hgnz) (t₀ : Localization.Away g) = algebraMap A K c' * Ring.inverse (algebraMap A K c) →
          NormalizedBlowupRegularOver (Ideal.span {y : Desingularization.FunctorialResolution.normalizedBlowupChart (Ideal.comap ρ (weightedFittingIdeal k Q hc hc' s e)) g |
            awayToFractions 𝔠 IS c c' hnz g (SubalgebraLocalization.isUnit_of_mem_nonZeroDivisors (A := A) hgnz) (y : Localization.Away g) ∈ valuationBoundedSet S Ach J d (normalizedChartSubalgebra k Q 𝔠 IS s e cc c c' hc hc' hnz ρ g)}) t₀

def RegularNormalizedChart : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] [Desingularization.PerfectBaseField k] (p : ℕ) [Fact p.Prime] [CharP k p] (A K : Type u)
    [CommRing A] [Algebra k A] [CommRing K] [Algebra A K] [IsLocalization (nonZeroDivisors A) K],
    Algebra.FiniteType k A → IsReduced A → ∀ (𝔠 IS : Ideal A) (Q : BigradedData A K) (q m : ℕ) [IsDomain (powerSubalgebra k Q.baseIdeal q)]
    (S : JetSetup k A K Q q m) (T6 : S.TubeCover) (hρ : IsRepresentation S.ρ) (F : Desingularization.LogRegularModels.TorusInvariantPair k S.AmbientFunctionField (S.jetData.rank + 2)) (ι Λ : Type)
    [Fintype ι] [Fintype Λ] (Ach : ι → Subalgebra k S.AmbientFunctionField) (ci cj : Λ → ι)
    (hh : Λ → Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField) (J : Desingularization.LogRegularModels.IdealSheaf k S.AmbientFunctionField) (k₀ d : ℕ) (s : Finset ℕ) (e : ℕ → K),
    IsReesData Q 𝔠 IS → IsDimensionDecomposition k Q s e → ArcsLiftToCharts.{u} → JetCoverConditions S T6 hρ F Ach ci cj hh J k₀ d →
    ∀ (mc : ℕ) (cc : Fin mc → A), Ideal.span (Set.range cc) = 𝔠 * (𝔠 * IS) → (∀ i, cc i ∈ nonZeroDivisors A) →
    ∀ (c c' : A) (hc : algebraMap A K c ∈ Q.piece (0 + 1, 0)) (hc' : algebraMap A K c' ∈ Q.piece (0, 0 + 1)), c ∈ 𝔠 →
      c' ∈ 𝔠 * IS → ∀ (hnz : c * c' ∈ nonZeroDivisors A)
      (ρ : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) (𝔠 * (𝔠 * IS)) (c * c') →+* Q.Chart hc hc'), IsInvariantChartEmbedding Q 𝔠 IS c c' hc hc' ρ →
      ∀ g ∈ Ideal.comap ρ (weightedFittingIdeal k Q hc hc' s e),
        awayToFraction (c * c') hnz (g : Localization.Away (algebraMap A K (c * c'))) ∈ nonZeroDivisors K →
        ∀ x ∈ normalizedChartSubalgebra k Q 𝔠 IS s e cc c c' hc hc' hnz ρ g, x ∈ nonZeroDivisors K →
          ∀ j ∈ Submodule.span (adjoinInverse (normalizedChartSubalgebra k Q 𝔠 IS s e cc c c' hc hc' hnz ρ g) x) (valuationBoundedSet S Ach J d (normalizedChartSubalgebra k Q 𝔠 IS s e cc c c' hc hc' hnz ρ g)), j ∈ nonZeroDivisors K →
            ∀ (Pp : Ideal (_root_.Desingularization.FunctorialResolution.ChainConstruction.normalizedBlowupSubalgebra (A := A) (adjoinInverse (normalizedChartSubalgebra k Q 𝔠 IS s e cc c c' hc hc' hnz ρ g) x) (valuationBoundedSet S Ach J d (normalizedChartSubalgebra k Q 𝔠 IS s e cc c c' hc hc' hnz ρ g)) j)) [Pp.IsPrime],
              IS.map (algebraMap A _) ≤ Pp → IsRegularLocalRing (Localization.AtPrime Pp)

end

end Desingularization.FunctorialResolution.ChainConstruction
