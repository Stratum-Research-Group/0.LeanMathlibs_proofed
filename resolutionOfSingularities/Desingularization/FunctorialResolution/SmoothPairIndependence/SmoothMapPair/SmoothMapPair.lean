import Desingularization.FunctorialResolution.ChartChainConditions
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
universe u

namespace Desingularization.FunctorialResolution.SmoothPairIndependence

open AlgebraicGeometry Desingularization.Functorial Desingularization.FunctorialResolution Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.JetTubes Desingularization.FunctorialResolution

noncomputable section

attribute [local instance] globalSectionsAlgebra

def GeneratorSpansAgreeNear {A K B KB : Type u} [CommRing A] [CommRing K] [Algebra A K] [CommRing B] [CommRing KB] [Algebra B KB]
    (C : ChartChain A K) (p : Ideal B) (φ₁ φ₂ : K →+* KB) : Prop :=
  ∀ i i', SubmodulesAgreeAtPrime p
    ((Submodule.span (Algebra.adjoin B ((φ₁ '' (C.firstChart i : Set K)) ∪ φ₂ '' (C.firstChart i' : Set K))) (φ₁ '' Set.range (C.secondGenerator i))).restrictScalars B)
    ((Submodule.span (Algebra.adjoin B ((φ₁ '' (C.firstChart i : Set K)) ∪ φ₂ '' (C.firstChart i' : Set K))) (φ₂ '' Set.range (C.secondGenerator i'))).restrictScalars B)

def RefinedGeneratorSpansAgreeNear {A K B KB : Type u} [CommRing A] [CommRing K] [Algebra A K] [CommRing B] [CommRing KB] [Algebra B KB]
    (C : ChartChain A K) (p : Ideal B) (φ₁ φ₂ : K →+* KB) : Prop :=
  ∀ i l i' l', SubmodulesAgreeAtPrime p
    ((Submodule.span (Algebra.adjoin B ((φ₁ '' (C.secondChart i l : Set K)) ∪ φ₂ '' (C.secondChart i' l' : Set K))) (φ₁ '' Set.range (C.thirdGenerator i l))).restrictScalars B)
    ((Submodule.span (Algebra.adjoin B ((φ₁ '' (C.secondChart i l : Set K)) ∪ φ₂ '' (C.secondChart i' l' : Set K))) (φ₂ '' Set.range (C.thirdGenerator i' l'))).restrictScalars B)

structure SmoothMapPair (k : Type u) [Field k] (A K : Type u) [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
    (𝔞 IS : Ideal A) (B KB : Type u) [CommRing B] [Algebra k B] [CommRing KB] [Algebra B KB] where
  a₁ : A →ₐ[k] B
  a₂ : A →ₐ[k] B
  smooth₁ : (a₁ : A →+* B).Smooth
  smooth₂ : (a₂ : A →+* B).Smooth
  relativeDimension : ℕ
  free₁ : letI := (a₁ : A →+* B).toAlgebra; Module.Free B (KaehlerDifferential A B) ∧ Module.finrank B (KaehlerDifferential A B) = relativeDimension
  free₂ : letI := (a₂ : A →+* B).toAlgebra; Module.Free B (KaehlerDifferential A B) ∧ Module.finrank B (KaehlerDifferential A B) = relativeDimension
  map_first_ideal_eq : 𝔞.map a₁ = 𝔞.map a₂
  map_second_ideal_eq : IS.map a₁ = IS.map a₂
  φ₁ : K →+* KB
  φ₂ : K →+* KB
  comp_algebraMap₁ : φ₁.comp (algebraMap A K) = (algebraMap B KB).comp a₁
  comp_algebraMap₂ : φ₂.comp (algebraMap A K) = (algebraMap B KB).comp a₂

def GeneratorSpansAgreeForSmoothPairs : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] [Desingularization.PerfectBaseField k] (p : ℕ) [Fact p.Prime] [CharP k p] (j : ℕ)
    (R : FunctorialBlowupTower k j) (W : Desingularization.Functorial.Variety k) (w : W.scheme) (G : TowerSetup R W w) (C : ChartChain Γ(W.scheme, ⊤) (FractionRing Γ(W.scheme, ⊤))),
    IsRegularChartChain G.towerIdeal (G.towerIdeal ^ G.idealExponent * singularLocusIdeal R W ^ G.singularExponent) (singularLocusIdeal R W) C →
    GeneratorSpansMatchChartSets k (G.towerIdeal ^ G.idealExponent * singularLocusIdeal R W ^ G.singularExponent) G.reesData C.firstChart (fun i => Set.range (C.secondGenerator i)) →
    ∀ (B : Type u) [CommRing B] [Algebra k B] [Algebra.FiniteType k B] [IsReduced B]
      (P : SmoothMapPair k Γ(W.scheme, ⊤) (FractionRing Γ(W.scheme, ⊤)) G.towerIdeal (singularLocusIdeal R W) B (FractionRing B)) (y : Ideal B) [y.IsPrime],
      GeneratorSpansAgreeNear C y P.φ₁ P.φ₂

def RefinedSpansAgreeForSmoothPairs : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] [Desingularization.PerfectBaseField k] (p : ℕ) [Fact p.Prime] [CharP k p] (j : ℕ)
    (R : FunctorialBlowupTower k j) (W : Desingularization.Functorial.Variety k) (w : W.scheme) (G : TowerSetup R W w),
    letI : IsDomain (powerSubalgebra k G.reesData.baseIdeal G.frobeniusPower) := G.isDomain_powerSubring
    ∀ (hρ : IsRepresentation G.jetSetup.ρ)
    (F : Desingularization.LogRegularModels.TorusInvariantPair k G.jetSetup.AmbientFunctionField (G.jetSetup.jetData.rank + 2)) (ι Λ : Type) [Fintype ι] [Fintype Λ]
    (Ach : ι → Subalgebra k G.jetSetup.AmbientFunctionField) (ci cj : Λ → ι) (hh : Λ → Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField G.jetSetup.jetData.rank (G.jetSetup.L + G.jetSetup.jetData.rank) G.jetSetup.AmbientFunctionField)
    (J : Desingularization.LogRegularModels.IdealSheaf k G.jetSetup.AmbientFunctionField) (k₀ d : ℕ) (C : ChartChain Γ(W.scheme, ⊤) (FractionRing Γ(W.scheme, ⊤))),
    NormInvariantUnderGroupoid G.jetSetup Ach J → JetCoverConditions G.jetSetup G.jetTube hρ F Ach ci cj hh J k₀ d →
    IsRegularChartChain G.towerIdeal (G.towerIdeal ^ G.idealExponent * singularLocusIdeal R W ^ G.singularExponent) (singularLocusIdeal R W) C → ThirdGeneratorsValuative G.jetSetup Ach J d C →
    GeneratorSpansMatchChartSets k (G.towerIdeal ^ G.idealExponent * singularLocusIdeal R W ^ G.singularExponent) G.reesData C.firstChart (fun i => Set.range (C.secondGenerator i)) →
    GeneratorNormsMatchSections G.jetSetup Ach J d (fun i : (Σ i, Fin (C.numSecondCharts i)) => C.secondChart i.1 i.2) (fun i => Set.range (C.thirdGenerator i.1 i.2)) →
    GeneratorIdealsIntegrallyClosed (fun i : (Σ i, Fin (C.numSecondCharts i)) => C.secondChart i.1 i.2) (fun i => Set.range (C.thirdGenerator i.1 i.2)) →
    ∀ (B : Type u) [CommRing B] [Algebra k B] [Algebra.FiniteType k B] [IsReduced B]
      (P : SmoothMapPair k Γ(W.scheme, ⊤) (FractionRing Γ(W.scheme, ⊤)) G.towerIdeal (singularLocusIdeal R W) B (FractionRing B)) (y : Ideal B) [y.IsPrime],
      (P.relativeDimension = 0 ∨ Infinite y.ResidueField) → GeneratorSpansAgreeNear C y P.φ₁ P.φ₂ → RefinedGeneratorSpansAgreeNear C y P.φ₁ P.φ₂

def CommonSmoothChartOfSmoothPair : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (j : ℕ) (R : FunctorialBlowupTower k j)
    (W : Desingularization.Functorial.Variety k) (w : W.scheme) (hW : IsAffine W.scheme), R.IsGenericSingularPoint W w → singularLocusIdeal R W = (primeOfPoint W hW w).asIdeal →
    ∀ (Y : Desingularization.Functorial.Variety k) (hY : IsAffine Y.scheme) (y : Y.scheme), R.IsGenericSingularPoint Y y → ∀ b₁ b₂ : SmoothMorphism Y W, b₁.f y = w → b₂.f y = w →
    Algebra.FiniteType k Γ(Y.scheme, ⊤) ∧ IsReduced Γ(Y.scheme, ⊤) ∧
    (∃ a₁ a₂ : Γ(W.scheme, ⊤) →ₐ[k] Γ(Y.scheme, ⊤), (a₁ : Γ(W.scheme, ⊤) →+* Γ(Y.scheme, ⊤)) = b₁.f.appTop.hom ∧
      (a₂ : Γ(W.scheme, ⊤) →+* Γ(Y.scheme, ⊤)) = b₂.f.appTop.hom) ∧
    ∃ (s : Γ(Y.scheme, ⊤)) (l : ℕ), s ∉ (primeOfPoint Y hY y).asIdeal ∧
      (l = 0 ∨ Infinite (primeOfPoint Y hY y).asIdeal.ResidueField) ∧
      ∀ b ∈ ({b₁, b₂} : Set (SmoothMorphism Y W)),
        letI : Algebra Γ(W.scheme, ⊤) (Localization.Away s) :=
          ((algebraMap Γ(Y.scheme, ⊤) (Localization.Away s)).comp b.f.appTop.hom).toAlgebra
        Algebra.Smooth Γ(W.scheme, ⊤) (Localization.Away s) ∧
          Module.Free (Localization.Away s) (KaehlerDifferential Γ(W.scheme, ⊤) (Localization.Away s)) ∧
          Module.finrank (Localization.Away s) (KaehlerDifferential Γ(W.scheme, ⊤) (Localization.Away s)) = l

end

end Desingularization.FunctorialResolution.SmoothPairIndependence
