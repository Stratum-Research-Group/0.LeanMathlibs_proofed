import Desingularization.FunctorialResolution.SmoothPairIndependence.SmoothMapPair.SmoothMapPair
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
universe u

namespace Desingularization.FunctorialResolution.SmoothPairIndependence

open Desingularization.FunctorialResolution Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution

noncomputable section

def OverlapNormality : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (A : Type u) [CommRing A] [Algebra k A] [Algebra.FiniteType k A]
    [IsReduced A] (𝔞 IS : Ideal A) (ea eb : ℕ), 1 ≤ ea → 1 ≤ eb →
    ∀ (C : ChartChain A (FractionRing A)), IsRegularChartChain 𝔞 (𝔞 ^ ea * IS ^ eb) IS C →
    GeneratorIdealsIntegrallyClosed (fun i : (Σ i, Fin (C.numSecondCharts i)) => C.secondChart i.1 i.2) (fun i => Set.range (C.thirdGenerator i.1 i.2)) →
    ∀ (B : Type u) [CommRing B] [Algebra k B] [Algebra.FiniteType k B] [IsReduced B]
      (P : SmoothMapPair k A (FractionRing A) 𝔞 IS B (FractionRing B))
      (i : Fin C.numFirstCharts) (l : Fin (C.numSecondCharts i)) (i' : Fin C.numFirstCharts) (l' : Fin (C.numSecondCharts i')),
      Submodule.span (Algebra.adjoin B ((P.φ₁ '' (C.firstChart i : Set (FractionRing A))) ∪ P.φ₂ '' (C.firstChart i' : Set (FractionRing A))))
          (P.φ₁ '' Set.range (C.secondGenerator i)) =
        Submodule.span (Algebra.adjoin B ((P.φ₁ '' (C.firstChart i : Set (FractionRing A))) ∪ P.φ₂ '' (C.firstChart i' : Set (FractionRing A))))
          (P.φ₂ '' Set.range (C.secondGenerator i')) →
      let Dv := Algebra.adjoin B ((P.φ₁ '' (C.secondChart i l : Set (FractionRing A))) ∪ P.φ₂ '' (C.secondChart i' l' : Set (FractionRing A)))
      (∀ z : FractionRing B, IsIntegral Dv z → z ∈ Dv) ∧ IsNoetherianRing Dv ∧
        (letI : Algebra k Dv := ((algebraMap B Dv).comp (algebraMap k B)).toAlgebra; Algebra.FiniteType k Dv) ∧
        IsIntegrallyClosed Dv ∧
        integralClosureOfIdeal (Ideal.span {z : Dv | (z : FractionRing B) ∈ P.φ₁ '' Set.range (C.thirdGenerator i l)}) =
          (Ideal.span {z : Dv | (z : FractionRing B) ∈ P.φ₁ '' Set.range (C.thirdGenerator i l)} : Set Dv) ∧
        integralClosureOfIdeal (Ideal.span {z : Dv | (z : FractionRing B) ∈ P.φ₂ '' Set.range (C.thirdGenerator i' l')}) =
          (Ideal.span {z : Dv | (z : FractionRing B) ∈ P.φ₂ '' Set.range (C.thirdGenerator i' l')} : Set Dv)

end

end Desingularization.FunctorialResolution.SmoothPairIndependence
