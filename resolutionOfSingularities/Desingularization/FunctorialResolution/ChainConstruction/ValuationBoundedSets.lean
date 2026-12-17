import Desingularization.FunctorialResolution.ChainConstruction.GoodChainConditions
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

universe u

namespace Desingularization.FunctorialResolution.ChainConstruction

open Desingularization.Functorial Desingularization.FunctorialResolution Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.JetTubes Desingularization.FunctorialResolution

noncomputable section

def valuationBoundedSet {k A K : Type u} [Field k] [CommRing A] [Algebra k A] [CommRing K] [Algebra A K] {Q : BigradedData A K}
    {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m) {ι : Type} (Ach : ι → Subalgebra k S.AmbientFunctionField)
    (J : Desingularization.LogRegularModels.IdealSheaf k S.AmbientFunctionField) (d : ℕ) (R : Subalgebra A K) : Set K :=
  {f | ∃ hf : f ∈ R, ∀ (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ → ∀ (P : Q.FibrePoint (HahnRing κ)) (t : HahnRing κ)
      (P₀ : R →+* HahnRing κ), S.IsGoodPoint P t → PointLiesOver P P₀ →
      ∀ (i₀ : ι) (y : Ach i₀ →ₐ[k] HahnRing κ), (∀ v (hv : S.ambientCoordinate v ∈ Ach i₀), y ⟨_, hv⟩ = S.basePointCoordinates P t v) →
        hahnNorm (P₀ ⟨f, hf⟩) ≤ setNorm y {a : Ach i₀ | (a : S.AmbientFunctionField) ∈ Desingularization.FunctorialResolution.EquivariantResolution.globalSections J (Ach i₀)} ^ d}

theorem mem_span_iff_mem_valuationBoundedSet {k A K : Type u} [Field k] [CommRing A] [Algebra k A] [CommRing K] [Algebra A K] {Q : BigradedData A K}
    {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m) {ι : Type} (Ach : ι → Subalgebra k S.AmbientFunctionField)
    (J : Desingularization.LogRegularModels.IdealSheaf k S.AmbientFunctionField) (d : ℕ) (C : ChartChain A K) (h : ThirdGeneratorsValuative S Ach J d C) (i : Fin C.numFirstCharts) (l : Fin (C.numSecondCharts i))
    (f : K) (hf : f ∈ C.secondChart i l) :
    f ∈ Submodule.span (C.secondChart i l) (Set.range (C.thirdGenerator i l)) ↔ f ∈ valuationBoundedSet S Ach J d (C.secondChart i l) := by
  constructor
  · intro hmem
    exact ⟨hf, (h i l f hf).1 hmem⟩
  · rintro ⟨hf', hb⟩
    exact (h i l f hf').2 hb

def normalizedChartSubalgebra {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] [IsLocalization (nonZeroDivisors A) K]
    (k : Type u) [Field k] [Algebra k A] (Q : BigradedData A K) (𝔠 IS : Ideal A) (s : Finset ℕ) (e : ℕ → K) {mc : ℕ}
    (cc : Fin mc → A) (c c' : A) (hc : algebraMap A K c ∈ Q.piece (0 + 1, 0)) (hc' : algebraMap A K c' ∈ Q.piece (0, 0 + 1))
    (hnz : c * c' ∈ nonZeroDivisors A) (ρ : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) (𝔠 * (𝔠 * IS)) (c * c') →+* Q.Chart hc hc')
    (g : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) (𝔠 * (𝔠 * IS)) (c * c')) : Subalgebra A K :=
  _root_.Desingularization.FunctorialResolution.ChainConstruction.normalizedBlowupSubalgebra (centerChart (K := K) cc (c * c') : Set K)
    ((fun y : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) (𝔠 * (𝔠 * IS)) (c * c') =>
        awayToFraction (c * c') hnz (y : Localization.Away (algebraMap A K (c * c')))) ''
      (Ideal.comap ρ (weightedFittingIdeal k Q hc hc' s e) : Set (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) (𝔠 * (𝔠 * IS)) (c * c'))))
    (awayToFraction (c * c') hnz (g : Localization.Away (algebraMap A K (c * c'))))

def RegularityDescends : Prop :=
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
          valuationBoundedSet S Ach J d (adjoinInverse (normalizedChartSubalgebra k Q 𝔠 IS s e cc c c' hc hc' hnz ρ g) x) =
            (Submodule.span (adjoinInverse (normalizedChartSubalgebra k Q 𝔠 IS s e cc c c' hc hc' hnz ρ g) x)
              (valuationBoundedSet S Ach J d (normalizedChartSubalgebra k Q 𝔠 IS s e cc c c' hc hc' hnz ρ g)) : Set K) ∧
          ∀ j ∈ Submodule.span (adjoinInverse (normalizedChartSubalgebra k Q 𝔠 IS s e cc c c' hc hc' hnz ρ g) x)
              (valuationBoundedSet S Ach J d (normalizedChartSubalgebra k Q 𝔠 IS s e cc c c' hc hc' hnz ρ g)), j ∈ nonZeroDivisors K →
            ∀ (Pp : Ideal (_root_.Desingularization.FunctorialResolution.ChainConstruction.normalizedBlowupSubalgebra (A := A) (adjoinInverse (normalizedChartSubalgebra k Q 𝔠 IS s e cc c c' hc hc' hnz ρ g) x)
                (valuationBoundedSet S Ach J d (normalizedChartSubalgebra k Q 𝔠 IS s e cc c c' hc hc' hnz ρ g)) j)) [Pp.IsPrime],
              IS.map (algebraMap A _) ≤ Pp → IsRegularLocalRing (Localization.AtPrime Pp)

def RegularIdealSpans : Prop :=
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
      ThirdGeneratorsValuative S Ach J d ⟨mc, cc, mn, nnG, mJ, JG⟩ →
      ∀ i l, ∀ x ∈ secondChart cc nnG i l, x ∈ nonZeroDivisors K →
        valuationBoundedSet S Ach J d (adjoinInverse (secondChart cc nnG i l) x) =
          (Submodule.span (adjoinInverse (secondChart cc nnG i l) x) (Set.range (JG i l)) : Set K)

end

end Desingularization.FunctorialResolution.ChainConstruction
