import Desingularization.FunctorialResolution.TowerSetup.TowerSetup
import Desingularization.FunctorialResolution.NormalizedChartConditions
import Desingularization.FunctorialResolution.IntegralClosureOfBlowupAlgebra
import Desingularization.FunctorialResolution.JetTubes.JetSetup.BlowupChartsAndJetPoints
import Desingularization.FunctorialResolution.FormalTubes.TubeChartConditions
import Desingularization.FunctorialResolution.FunctorialBlowupTower.SmoothMorphismsAndTowerMaps
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

universe u

namespace Desingularization.FunctorialResolution

open AlgebraicGeometry Desingularization.Functorial Desingularization.FunctorialResolution Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.JetTubes

noncomputable section

def jetIdealSet {k A K : Type u} [Field k] [CommRing A] [Algebra k A] [CommRing K] [Algebra A K] {Q : BigradedData A K} {q m : ℕ}
    [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m) {ι : Type} (Ach : ι → Subalgebra k S.AmbientFunctionField)
    (J : Desingularization.LogRegularModels.IdealSheaf k S.AmbientFunctionField) (d : ℕ) {R : Type u} [CommRing R] [Algebra k R] (toR : Q.bigradedAlgebra →+* R) (Tch : R) :
    Set R :=
  {f | ∀ (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ → ∀ η : R →ₐ[k] HahnRing κ,
      0 < hahnNorm (η Tch) → hahnNorm (η Tch) < 1 → ∀ P : Q.FibrePoint (HahnRing κ), (∀ s, P.eval s = η (toR s)) →
      ∀ (i₀ : ι) (y : Ach i₀ →ₐ[k] HahnRing κ),
        (∀ v (hv : S.ambientCoordinate v ∈ Ach i₀), y ⟨_, hv⟩ = S.basePointCoordinates P (η Tch) v) →
        hahnNorm (η f) ≤ setNorm y {a : Ach i₀ | (a : S.AmbientFunctionField) ∈ Desingularization.FunctorialResolution.EquivariantResolution.globalSections J (Ach i₀)} ^ d}

structure ChartChain (A K : Type u) where
  numFirstCharts : ℕ
  firstGenerator : Fin numFirstCharts → A
  numSecondCharts : Fin numFirstCharts → ℕ
  secondGenerator : ∀ i, Fin (numSecondCharts i) → K
  numThirdCharts : ∀ i, Fin (numSecondCharts i) → ℕ
  thirdGenerator : ∀ i l, Fin (numThirdCharts i l) → K

namespace ChartChain

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] (C : ChartChain A K)

def firstChart (i : Fin C.numFirstCharts) : Subalgebra A K :=
  integralClosureOfBlowupAlgebra (Set.range (algebraMap A K)) (Set.range (algebraMap A K ∘ C.firstGenerator)) (algebraMap A K (C.firstGenerator i))

def secondChart (i : Fin C.numFirstCharts) (l : Fin (C.numSecondCharts i)) : Subalgebra A K := integralClosureOfBlowupAlgebra (C.firstChart i) (Set.range (C.secondGenerator i)) (C.secondGenerator i l)

def thirdChart (i : Fin C.numFirstCharts) (l : Fin (C.numSecondCharts i)) (l' : Fin (C.numThirdCharts i l)) : Subalgebra A K :=
  integralClosureOfBlowupAlgebra (C.secondChart i l) (Set.range (C.thirdGenerator i l)) (C.thirdGenerator i l l')

end ChartChain

def IsRegularChartChain {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] (𝔞 𝔠 IS : Ideal A) (C : ChartChain A K) :
    Prop :=
  let ι : A → K := algebraMap A K
  Ideal.span (Set.range C.firstGenerator) = 𝔠 * (𝔠 * IS) ∧
  (∀ i, C.firstGenerator i ∈ nonZeroDivisors A) ∧
  (∀ i l, C.secondGenerator i l ∈ C.firstChart i ∧ C.secondGenerator i l ∈ nonZeroDivisors K) ∧
  (∀ i l l', C.thirdGenerator i l l' ∈ C.secondChart i l ∧ C.thirdGenerator i l l' ∈ nonZeroDivisors K) ∧
  (∀ i l, C.secondGenerator i l ∈ Submodule.span (C.firstChart i) (ι '' (IS : Set A))) ∧
  (∃ e : ℕ, ∀ i, ∀ s ∈ IS ^ e, ι s ∈ Submodule.span (C.firstChart i) (Set.range (C.secondGenerator i))) ∧
  (∃ e : ℕ, ∀ i l, ∀ s ∈ IS ^ e, ι s ∈ Submodule.span (C.secondChart i l) (Set.range (C.thirdGenerator i l))) ∧
  (∀ i i', Submodule.span (Algebra.adjoin A ((C.firstChart i : Set K) ∪ C.firstChart i')) (Set.range (C.secondGenerator i)) =
    Submodule.span (Algebra.adjoin A ((C.firstChart i : Set K) ∪ C.firstChart i')) (Set.range (C.secondGenerator i'))) ∧
  (∀ i l i' l', Submodule.span (Algebra.adjoin A ((C.secondChart i l : Set K) ∪ C.secondChart i' l')) (Set.range (C.thirdGenerator i l)) =
    Submodule.span (Algebra.adjoin A ((C.secondChart i l : Set K) ∪ C.secondChart i' l')) (Set.range (C.thirdGenerator i' l'))) ∧
  (∀ i l l' (P : Ideal (C.thirdChart i l l')) [P.IsPrime], P.comap (algebraMap A (C.thirdChart i l l')) ≤ IS →
    IsRegularLocalRing (Localization.AtPrime P) ∧
    (∃ t ∈ nonZeroDivisors (Localization.AtPrime P),
      𝔞.map (algebraMap A (Localization.AtPrime P)) = Ideal.span {t}) ∧
    (∃ t ∈ nonZeroDivisors (Localization.AtPrime P),
      IS.map (algebraMap A (Localization.AtPrime P)) = Ideal.span {t}))

end

noncomputable section

def ChartChainCanonical {k : Type u} [Field k] {j : ℕ} (R : FunctorialBlowupTower k j) (W : Desingularization.Functorial.Variety k) (w : W.scheme)
    (C : ChartChain Γ(W.scheme, ⊤) (FractionRing Γ(W.scheme, ⊤))) : Prop :=
  ∀ (Y : Desingularization.Functorial.Variety k) (hY : IsAffine Y.scheme) (y : Y.scheme), R.IsGenericSingularPoint Y y → ∀ b₁ b₂ : SmoothMorphism Y W, b₁.f y = w → b₂.f y = w →
    ∀ (φ₁ φ₂ : FractionRing Γ(W.scheme, ⊤) →+* FractionRing Γ(Y.scheme, ⊤)),
      (∀ x, φ₁ (algebraMap _ _ x) = algebraMap _ _ (b₁.f.appTop.hom x)) →
      (∀ x, φ₂ (algebraMap _ _ x) = algebraMap _ _ (b₂.f.appTop.hom x)) →
      (∀ i i', SubmodulesAgreeAtPrime (primeOfPoint Y hY y).asIdeal
        ((Submodule.span (Algebra.adjoin Γ(Y.scheme, ⊤) ((φ₁ '' (C.firstChart i : Set (FractionRing Γ(W.scheme, ⊤)))) ∪
            φ₂ '' (C.firstChart i' : Set (FractionRing Γ(W.scheme, ⊤))))) (φ₁ '' Set.range (C.secondGenerator i))).restrictScalars Γ(Y.scheme, ⊤))
        ((Submodule.span (Algebra.adjoin Γ(Y.scheme, ⊤) ((φ₁ '' (C.firstChart i : Set (FractionRing Γ(W.scheme, ⊤)))) ∪
            φ₂ '' (C.firstChart i' : Set (FractionRing Γ(W.scheme, ⊤))))) (φ₂ '' Set.range (C.secondGenerator i'))).restrictScalars Γ(Y.scheme, ⊤))) ∧
      (∀ i l i' l', SubmodulesAgreeAtPrime (primeOfPoint Y hY y).asIdeal
        ((Submodule.span (Algebra.adjoin Γ(Y.scheme, ⊤) ((φ₁ '' (C.secondChart i l : Set (FractionRing Γ(W.scheme, ⊤)))) ∪
            φ₂ '' (C.secondChart i' l' : Set (FractionRing Γ(W.scheme, ⊤))))) (φ₁ '' Set.range (C.thirdGenerator i l))).restrictScalars Γ(Y.scheme, ⊤))
        ((Submodule.span (Algebra.adjoin Γ(Y.scheme, ⊤) ((φ₁ '' (C.secondChart i l : Set (FractionRing Γ(W.scheme, ⊤)))) ∪
            φ₂ '' (C.secondChart i' l' : Set (FractionRing Γ(W.scheme, ⊤))))) (φ₂ '' Set.range (C.thirdGenerator i' l'))).restrictScalars Γ(Y.scheme, ⊤)))

def ChainOfCanonicalChartChain : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (j : ℕ) (R : FunctorialBlowupTower k j)
    (W : Desingularization.Functorial.Variety k) (w : W.scheme) (G : TowerSetup R W w) (C : ChartChain Γ(W.scheme, ⊤) (FractionRing Γ(W.scheme, ⊤))),
    Desingularization.FunctorialResolution.Ingredients.SingularLocusIdealSmoothStable.{u} → singularLocusIdeal R W = (primeOfPoint W G.isAffine w).asIdeal →
    IsRegularChartChain G.towerIdeal (G.towerIdeal ^ G.idealExponent * singularLocusIdeal R W ^ G.singularExponent) (singularLocusIdeal R W) C →
    (∀ i, ∃ t ∈ C.firstChart i, t ∈ nonZeroDivisors (FractionRing Γ(W.scheme, ⊤)) ∧
      Submodule.span (C.firstChart i) (algebraMap Γ(W.scheme, ⊤) (FractionRing Γ(W.scheme, ⊤)) '' (G.towerIdeal : Set Γ(W.scheme, ⊤))) =
        Submodule.span (C.firstChart i) {t}) →
    ChartChainCanonical R W w C → IsCanonicalChainAt R W G.isAffine w G.towerIdeal

def JetCoverExists : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] [Desingularization.PerfectBaseField k] (p : ℕ) [Fact p.Prime] [CharP k p] (A K : Type u)
    [CommRing A] [Algebra k A] [CommRing K] [Algebra A K] (Q : BigradedData A K) (q m : ℕ) [IsDomain (powerSubalgebra k Q.baseIdeal q)]
    (S : JetSetup k A K Q q m) (T6 : S.TubeCover) (hρ : IsRepresentation S.ρ),
    Desingularization.FunctorialResolution.FormalTubes.TubeChartIdealOfLift.{u} → S.EquivariantResolutionData T6 (extendedGammaData S.ρ hρ S.M) (extendedCoaction S.ρ hρ S.M) →
    ∃ (F : Desingularization.LogRegularModels.TorusInvariantPair k S.AmbientFunctionField (S.jetData.rank + 2)) (ι Λ : Type) (_ : Fintype ι) (_ : Fintype Λ)
      (Ach : ι → Subalgebra k S.AmbientFunctionField) (ci cj : Λ → ι) (hh : Λ → Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField)
      (J : Desingularization.LogRegularModels.IdealSheaf k S.AmbientFunctionField) (k₀ d : ℕ), JetCoverConditions S T6 hρ F Ach ci cj hh J k₀ d ∧
        (∀ R, F.π R = Desingularization.LogRegularModels.spanIn R {S.ambientCoordinate (Sum.inr (Sum.inl ()))}) ∧
        (∀ hco : ∀ i v, S.ambientCoordinate v ∈ Ach i, S.TubeChartsMapSmoothly T6 Ach hco)

end

noncomputable section

def ThirdGeneratorsValuative {k A K : Type u} [Field k] [CommRing A] [Algebra k A] [CommRing K] [Algebra A K] {Q : BigradedData A K}
    {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m) {ι : Type} (Ach : ι → Subalgebra k S.AmbientFunctionField)
    (J : Desingularization.LogRegularModels.IdealSheaf k S.AmbientFunctionField) (d : ℕ) (C : ChartChain A K) : Prop :=
  ∀ i l, ∀ f (hf : f ∈ C.secondChart i l), (f ∈ Submodule.span (C.secondChart i l) (Set.range (C.thirdGenerator i l)) ↔
    ∀ (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ → ∀ (P : Q.FibrePoint (HahnRing κ)) (t : HahnRing κ)
      (P₀ : C.secondChart i l →+* HahnRing κ), S.IsGoodPoint P t → PointLiesOver P P₀ →
      ∀ (i₀ : ι) (y : Ach i₀ →ₐ[k] HahnRing κ), (∀ v (hv : S.ambientCoordinate v ∈ Ach i₀), y ⟨_, hv⟩ = S.basePointCoordinates P t v) →
        hahnNorm (P₀ ⟨f, hf⟩) ≤ setNorm y {a : Ach i₀ | (a : S.AmbientFunctionField) ∈ Desingularization.FunctorialResolution.EquivariantResolution.globalSections J (Ach i₀)} ^ d)

attribute [local instance] globalSectionsAlgebra

def RegularChartChainExists : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] [Desingularization.PerfectBaseField k] (p : ℕ) [Fact p.Prime] [CharP k p] (j : ℕ)
    (R : FunctorialBlowupTower k j) (W : Desingularization.Functorial.Variety k) (w : W.scheme) (G : TowerSetup R W w),
    letI : IsDomain (powerSubalgebra k G.reesData.baseIdeal G.frobeniusPower) := G.isDomain_powerSubring
    ∀ (hρ : IsRepresentation G.jetSetup.ρ)
    (F : Desingularization.LogRegularModels.TorusInvariantPair k G.jetSetup.AmbientFunctionField (G.jetSetup.jetData.rank + 2)) (ι Λ : Type) [Fintype ι] [Fintype Λ]
    (Ach : ι → Subalgebra k G.jetSetup.AmbientFunctionField) (ci cj : Λ → ι) (hh : Λ → Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField G.jetSetup.jetData.rank (G.jetSetup.L + G.jetSetup.jetData.rank) G.jetSetup.AmbientFunctionField)
    (J : Desingularization.LogRegularModels.IdealSheaf k G.jetSetup.AmbientFunctionField) (k₀ d : ℕ),
    ArcsLiftToCharts.{u} → JetCoverConditions G.jetSetup G.jetTube hρ F Ach ci cj hh J k₀ d →
    ∃ C : ChartChain Γ(W.scheme, ⊤) (FractionRing Γ(W.scheme, ⊤)),
      IsRegularChartChain G.towerIdeal (G.towerIdeal ^ G.idealExponent * singularLocusIdeal R W ^ G.singularExponent) (singularLocusIdeal R W) C ∧
      (∀ i, ∃ t ∈ C.firstChart i, t ∈ nonZeroDivisors (FractionRing Γ(W.scheme, ⊤)) ∧
        Submodule.span (C.firstChart i) (algebraMap Γ(W.scheme, ⊤) (FractionRing Γ(W.scheme, ⊤)) '' (G.towerIdeal : Set Γ(W.scheme, ⊤))) =
          Submodule.span (C.firstChart i) {t}) ∧
      ThirdGeneratorsValuative G.jetSetup Ach J d C ∧ GeneratorSpansMatchChartSets k (G.towerIdeal ^ G.idealExponent * singularLocusIdeal R W ^ G.singularExponent) G.reesData C.firstChart (fun i => Set.range (C.secondGenerator i)) ∧
      GeneratorNormsMatchSections G.jetSetup Ach J d (fun i : (Σ i, Fin (C.numSecondCharts i)) => C.secondChart i.1 i.2) (fun i => Set.range (C.thirdGenerator i.1 i.2)) ∧
      GeneratorIdealsIntegrallyClosed (fun i : (Σ i, Fin (C.numSecondCharts i)) => C.secondChart i.1 i.2) (fun i => Set.range (C.thirdGenerator i.1 i.2))

def ChartChainCanonicalOfCover : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] [Desingularization.PerfectBaseField k] (p : ℕ) [Fact p.Prime] [CharP k p] (j : ℕ)
    (R : FunctorialBlowupTower k j) (W : Desingularization.Functorial.Variety k) (w : W.scheme) (G : TowerSetup R W w),
    letI : IsDomain (powerSubalgebra k G.reesData.baseIdeal G.frobeniusPower) := G.isDomain_powerSubring
    ∀ (hρ : IsRepresentation G.jetSetup.ρ)
    (F : Desingularization.LogRegularModels.TorusInvariantPair k G.jetSetup.AmbientFunctionField (G.jetSetup.jetData.rank + 2)) (ι Λ : Type) [Fintype ι] [Fintype Λ]
    (Ach : ι → Subalgebra k G.jetSetup.AmbientFunctionField) (ci cj : Λ → ι) (hh : Λ → Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField G.jetSetup.jetData.rank (G.jetSetup.L + G.jetSetup.jetData.rank) G.jetSetup.AmbientFunctionField)
    (J : Desingularization.LogRegularModels.IdealSheaf k G.jetSetup.AmbientFunctionField) (k₀ d : ℕ) (C : ChartChain Γ(W.scheme, ⊤) (FractionRing Γ(W.scheme, ⊤))),
    JetCoverConditions G.jetSetup G.jetTube hρ F Ach ci cj hh J k₀ d →
    IsRegularChartChain G.towerIdeal (G.towerIdeal ^ G.idealExponent * singularLocusIdeal R W ^ G.singularExponent) (singularLocusIdeal R W) C → ThirdGeneratorsValuative G.jetSetup Ach J d C →
    GeneratorSpansMatchChartSets k (G.towerIdeal ^ G.idealExponent * singularLocusIdeal R W ^ G.singularExponent) G.reesData C.firstChart (fun i => Set.range (C.secondGenerator i)) →
    GeneratorNormsMatchSections G.jetSetup Ach J d (fun i : (Σ i, Fin (C.numSecondCharts i)) => C.secondChart i.1 i.2) (fun i => Set.range (C.thirdGenerator i.1 i.2)) →
    GeneratorIdealsIntegrallyClosed (fun i : (Σ i, Fin (C.numSecondCharts i)) => C.secondChart i.1 i.2) (fun i => Set.range (C.thirdGenerator i.1 i.2)) →
    ChartChainCanonical R W w C

def FullTubeOfPrincipalCharts : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (A K : Type u) [CommRing A]
    [Algebra k A] [CommRing K] [Algebra A K] (Q : BigradedData A K) (q m : ℕ) [IsDomain (powerSubalgebra k Q.baseIdeal q)]
    (S : JetSetup k A K Q q m) (T6 : S.TubeCover) (hρ : IsRepresentation S.ρ),
    (∀ (n n' : ℕ) (m₁ m₂ : K) (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1)),
      Ideal.map (algebraMap A (Q.Chart h₁ h₂)) Q.baseIdeal = Ideal.span {Q.chartParameter h₁ h₂}) →
    S.EquivariantResolutionData T6 (extendedGammaData S.ρ hρ S.M) (extendedCoaction S.ρ hρ S.M)

end

noncomputable section

attribute [local instance] globalSectionsAlgebra

def SingularIdealPrincipalOnCharts : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (j : ℕ) (R : FunctorialBlowupTower k j) (W : Desingularization.Functorial.Variety k)
    (w : W.scheme) (G : TowerSetup R W w) (n n' : ℕ) (m₁ m₂ : FractionRing Γ(W.scheme, ⊤)) (h₁ : m₁ ∈ G.reesData.piece (n + 1, 0))
    (h₂ : m₂ ∈ G.reesData.piece (0, n' + 1)),
    Ideal.map (algebraMap Γ(W.scheme, ⊤) (G.reesData.Chart h₁ h₂)) G.reesData.baseIdeal = Ideal.span {G.reesData.chartParameter h₁ h₂}

theorem chainExistsOfTowerSetup_of_steps (hch : SingularIdealPrincipalOnCharts.{u}) (hY : FullTubeOfPrincipalCharts.{u}) (h1 : JetCoverExists.{u}) (hFF : ArcsLiftToCharts.{u}) (h3 : RegularChartChainExists.{u})
    (h6 : ChartChainCanonicalOfCover.{u}) (h45 : ChainOfCanonicalChartChain.{u}) (hISj : Desingularization.FunctorialResolution.Ingredients.SingularLocusIdealSmoothStable.{u}) (hY3 : Desingularization.FunctorialResolution.FormalTubes.TubeChartIdealOfLift.{u}) :
    ChainExistsOfTowerSetup.{u} := by
  intro k _ _ p _ _ j R W w G
  letI : IsDomain (powerSubalgebra k G.reesData.baseIdeal G.frobeniusPower) := G.isDomain_powerSubring
  haveI : Desingularization.PerfectBaseField k := Desingularization.PerfectBaseField.of_perfectField k
  have hρ : IsRepresentation G.jetSetup.ρ := G.jetSetup.quotient.2.2.1
  have hE := hY k p Γ(W.scheme, ⊤) (FractionRing Γ(W.scheme, ⊤)) G.reesData G.frobeniusPower G.jetOrder G.jetSetup G.jetTube hρ
    (fun n n' m₁ m₂ h₁ h₂ => hch k p j R W w G n n' m₁ m₂ h₁ h₂)
  obtain ⟨F, ι, Λ, _, _, Ach, ci, cj, hh, J, k₀, d, hJ, -, -⟩ :=
    h1 k p Γ(W.scheme, ⊤) (FractionRing Γ(W.scheme, ⊤)) G.reesData G.frobeniusPower G.jetOrder G.jetSetup G.jetTube hρ hY3 hE
  obtain ⟨C, hreg, hpr, hval, hsp, hno, hcl⟩ := h3 k p j R W w G hρ F ι Λ Ach ci cj hh J k₀ d hFF hJ
  exact h45 k p j R W w G C hISj G.singularIdeal_eq_prime hreg hpr
    (h6 k p j R W w G hρ F ι Λ Ach ci cj hh J k₀ d C hJ hreg hval hsp hno hcl)

end

noncomputable section

attribute [local instance] globalSectionsAlgebra

structure TowerBase {k : Type u} [Field k] {j : ℕ} (R : FunctorialBlowupTower k j) (W : Desingularization.Functorial.Variety k) (w : W.scheme) where
  isAffine : IsAffine W.scheme
  isGeneric : R.IsGenericSingularPoint W w
  singularIdeal_eq_prime : singularLocusIdeal R W = (primeOfPoint W isAffine w).asIdeal
  towerIdeal : Ideal Γ(W.scheme, ⊤)
  towerIdeal_normalizes : IsNormalizedTowerCenter R W towerIdeal
  towerIdeal_canonical : ∀ Y : Desingularization.Functorial.Variety k, IsAffine Y.scheme → ∀ b₁ b₂ : SmoothMorphism Y W, towerIdeal.map b₁.f.appTop.hom = towerIdeal.map b₂.f.appTop.hom

def TowerBaseExists : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (j : ℕ) (R : FunctorialBlowupTower k j)
    (V : Desingularization.Functorial.Variety k) (ξ : V.scheme), R.IsGenericSingularPoint V ξ →
    ∃ (W : Desingularization.Functorial.Variety k) (a : SmoothMorphism W V) (w : W.scheme) (_ : a.f w = ξ), Nonempty (TowerBase R W w)

def TowerSetupOverBase : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (j : ℕ) (R : FunctorialBlowupTower k j)
    (W : Desingularization.Functorial.Variety k) (w : W.scheme), TowerBase R W w →
    ∃ (W' : Desingularization.Functorial.Variety k) (b : SmoothMorphism W' W) (w' : W'.scheme) (_ : b.f w' = w), Nonempty (TowerSetup R W' w')

theorem towerSetupExists_of_steps (h1 : TowerBaseExists.{u}) (h2 : TowerSetupOverBase.{u}) : TowerSetupExists.{u} := by
  intro k _ _ p _ _ j R V ξ hξ
  obtain ⟨W, a, w, haw, ⟨B⟩⟩ := h1 k p j R V ξ hξ
  obtain ⟨W', b, w', hbw, ⟨G⟩⟩ := h2 k p j R W w B
  refine ⟨W', b.comp a, w', ?_, ⟨G⟩⟩
  rw [SmoothMorphism.comp_f, Scheme.Hom.comp_apply, hbw, haw]

theorem chains_from_ingredients_of_steps (hch : SingularIdealPrincipalOnCharts.{u}) (h1 : Desingularization.FunctorialResolution.ProofSteps.LocalChainIngredients.{u} → TowerBaseExists.{u}) (h2 : Desingularization.FunctorialResolution.ProofSteps.LocalChainIngredients.{u} → TowerSetupOverBase.{u})
    (hY : Desingularization.FunctorialResolution.ProofSteps.LocalChainIngredients.{u} → FullTubeOfPrincipalCharts.{u}) (hC1 : JetCoverExists.{u}) (hFF : Desingularization.FunctorialResolution.ProofSteps.LocalChainIngredients.{u} → ArcsLiftToCharts.{u})
    (h3 : Desingularization.FunctorialResolution.ProofSteps.LocalChainIngredients.{u} → RegularChartChainExists.{u}) (h6 : Desingularization.FunctorialResolution.ProofSteps.LocalChainIngredients.{u} → ChartChainCanonicalOfCover.{u}) (h45 : ChainOfCanonicalChartChain.{u})
    (hISj : Desingularization.FunctorialResolution.Ingredients.SingularLocusIdealSmoothStable.{u}) (hY3 : Desingularization.FunctorialResolution.FormalTubes.TubeChartIdealOfLift.{u}) : Desingularization.FunctorialResolution.ProofSteps.LocalCanonicalChainsOfIngredients.{u} := by
  exact chains_from_ingredients_of_setup_and_chain (fun hI => towerSetupExists_of_steps (h1 hI) (h2 hI))
    (fun hI => chainExistsOfTowerSetup_of_steps hch (hY hI) hC1 (hFF hI) (h3 hI) (h6 hI) h45 hISj hY3)

end

noncomputable section

def IsChartChainOfCenter {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] (𝔠 IS : Ideal A) (C : ChartChain A K) : Prop :=
  let ι : A → K := algebraMap A K
  Ideal.span (Set.range C.firstGenerator) = 𝔠 * (𝔠 * IS) ∧
  (∀ i, C.firstGenerator i ∈ nonZeroDivisors A) ∧
  (∀ i l, C.secondGenerator i l ∈ C.firstChart i ∧ C.secondGenerator i l ∈ nonZeroDivisors K) ∧
  (∀ i l l', C.thirdGenerator i l l' ∈ C.secondChart i l ∧ C.thirdGenerator i l l' ∈ nonZeroDivisors K) ∧
  (∀ i l, C.secondGenerator i l ∈ Submodule.span (C.firstChart i) (ι '' (IS : Set A))) ∧
  (∃ e : ℕ, ∀ i, ∀ s ∈ IS ^ e, ι s ∈ Submodule.span (C.firstChart i) (Set.range (C.secondGenerator i))) ∧
  (∃ e : ℕ, ∀ i l, ∀ s ∈ IS ^ e, ι s ∈ Submodule.span (C.secondChart i l) (Set.range (C.thirdGenerator i l))) ∧
  (∀ i i', Submodule.span (Algebra.adjoin A ((C.firstChart i : Set K) ∪ C.firstChart i')) (Set.range (C.secondGenerator i)) =
    Submodule.span (Algebra.adjoin A ((C.firstChart i : Set K) ∪ C.firstChart i')) (Set.range (C.secondGenerator i'))) ∧
  (∀ i l i' l', Submodule.span (Algebra.adjoin A ((C.secondChart i l : Set K) ∪ C.secondChart i' l')) (Set.range (C.thirdGenerator i l)) =
    Submodule.span (Algebra.adjoin A ((C.secondChart i l : Set K) ∪ C.secondChart i' l')) (Set.range (C.thirdGenerator i' l')))

def RegularOverSingularIdeal {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] (IS : Ideal A) (C : ChartChain A K) : Prop :=
  ∀ i l l' (P : Ideal (C.thirdChart i l l')) [P.IsPrime], IS.map (algebraMap A (C.thirdChart i l l')) ≤ P →
    IsRegularLocalRing (Localization.AtPrime P) ∧
    ∃ t ∈ nonZeroDivisors (Localization.AtPrime P), IS.map (algebraMap A (Localization.AtPrime P)) = Ideal.span {t}

attribute [local instance] globalSectionsAlgebra

def ChartChainRegularOfCenter : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (j : ℕ) (R : FunctorialBlowupTower k j)
    (W : Desingularization.Functorial.Variety k) (w : W.scheme) (G : TowerSetup R W w),
    Algebra.FiniteType k Γ(W.scheme, ⊤) ∧ IsReduced Γ(W.scheme, ⊤) ∧
    ∃ (mc : ℕ) (cc : Fin mc → Γ(W.scheme, ⊤)),
      Ideal.span (Set.range cc) = (G.towerIdeal ^ G.idealExponent * singularLocusIdeal R W ^ G.singularExponent) * ((G.towerIdeal ^ G.idealExponent * singularLocusIdeal R W ^ G.singularExponent) * singularLocusIdeal R W) ∧
      (∀ i, cc i ∈ nonZeroDivisors Γ(W.scheme, ⊤)) ∧
      ∀ (mn : Fin mc → ℕ) (nnG : ∀ i, Fin (mn i) → FractionRing Γ(W.scheme, ⊤)) (mJ : ∀ i, Fin (mn i) → ℕ)
        (JG : ∀ i l, Fin (mJ i l) → FractionRing Γ(W.scheme, ⊤)),
        IsChartChainOfCenter (G.towerIdeal ^ G.idealExponent * singularLocusIdeal R W ^ G.singularExponent) (singularLocusIdeal R W) ⟨mc, cc, mn, nnG, mJ, JG⟩ →
        RegularOverSingularIdeal (singularLocusIdeal R W) ⟨mc, cc, mn, nnG, mJ, JG⟩ →
        IsRegularChartChain G.towerIdeal (G.towerIdeal ^ G.idealExponent * singularLocusIdeal R W ^ G.singularExponent) (singularLocusIdeal R W) ⟨mc, cc, mn, nnG, mJ, JG⟩ ∧
        (∀ i, ∃ t ∈ (⟨mc, cc, mn, nnG, mJ, JG⟩ : ChartChain _ _).firstChart i, t ∈ nonZeroDivisors (FractionRing Γ(W.scheme, ⊤)) ∧
          Submodule.span ((⟨mc, cc, mn, nnG, mJ, JG⟩ : ChartChain _ _).firstChart i)
              (algebraMap Γ(W.scheme, ⊤) (FractionRing Γ(W.scheme, ⊤)) '' (G.towerIdeal : Set Γ(W.scheme, ⊤))) =
            Submodule.span ((⟨mc, cc, mn, nnG, mJ, JG⟩ : ChartChain _ _).firstChart i) {t})

end

noncomputable section

def NormInvariantUnderGroupoid {k A K : Type u} [Field k] [CommRing A] [Algebra k A] [CommRing K] [Algebra A K] {Q : BigradedData A K}
    {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m) {ι : Type} (Ach : ι → Subalgebra k S.AmbientFunctionField)
    (J : Desingularization.LogRegularModels.IdealSheaf k S.AmbientFunctionField) : Prop :=
  ∀ (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ → ∀ (P P' : Q.FibrePoint (HahnRing κ)) (t : HahnRing κ)
    (ε : FrameGroupoidRing k (powerSubalgebra k Q.baseIdeal q) S.jetData.rank →+* HahnRing κ), S.IsGoodPoint P t → S.IsGoodPoint P' t →
    IsPointOf (separablePart k (powerSubalgebra k Q.baseIdeal q) S.jetData.rank S.groupoidIdeal) ε → pointSource ε = S.sectionAt P → IsUnit (pointTarget ε S.f) →
    (∀ c, pointTarget ε c - S.sectionAt P' c ∈ Ideal.span {t ^ m}) →
    (∀ j, S.jetVectorAt P j - ∑ s, S.jetVectorAt P' s * pointMatrix ε s j ∈ Ideal.span {t ^ m}) →
    ∀ (i₀ : ι) (y : Ach i₀ →ₐ[k] HahnRing κ) (i₁ : ι) (y' : Ach i₁ →ₐ[k] HahnRing κ),
      (∀ v (hv : S.ambientCoordinate v ∈ Ach i₀), y ⟨_, hv⟩ = S.basePointCoordinates P t v) →
      (∀ v (hv : S.ambientCoordinate v ∈ Ach i₁), y' ⟨_, hv⟩ = S.basePointCoordinates P' t v) →
      setNorm y {a : Ach i₀ | (a : S.AmbientFunctionField) ∈ Desingularization.FunctorialResolution.EquivariantResolution.globalSections J (Ach i₀)} =
        setNorm y' {a : Ach i₁ | (a : S.AmbientFunctionField) ∈ Desingularization.FunctorialResolution.EquivariantResolution.globalSections J (Ach i₁)}

def JetCoverNormInvariant : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] [Desingularization.PerfectBaseField k] (p : ℕ) [Fact p.Prime] [CharP k p] (A K : Type u)
    [CommRing A] [Algebra k A] [CommRing K] [Algebra A K] (Q : BigradedData A K) (q m : ℕ) [IsDomain (powerSubalgebra k Q.baseIdeal q)]
    (S : JetSetup k A K Q q m) (T6 : S.TubeCover) (hρ : IsRepresentation S.ρ) (F : Desingularization.LogRegularModels.TorusInvariantPair k S.AmbientFunctionField (S.jetData.rank + 2)) (ι Λ : Type)
    [Fintype ι] [Fintype Λ] (Ach : ι → Subalgebra k S.AmbientFunctionField) (ci cj : Λ → ι)
    (hh : Λ → Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField) (J : Desingularization.LogRegularModels.IdealSheaf k S.AmbientFunctionField) (k₀ d : ℕ),
    JetCoverConditions S T6 hρ F Ach ci cj hh J k₀ d → NormInvariantUnderGroupoid S Ach J

attribute [local instance] globalSectionsAlgebra

def ChartChainCanonicalOfInvariantCover : Prop :=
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
    ChartChainCanonical R W w C

theorem chartChainCanonicalOfCover_of_steps (ha : JetCoverNormInvariant.{u}) (hb : ChartChainCanonicalOfInvariantCover.{u}) : ChartChainCanonicalOfCover.{u} := by
  intro k _ _ _ p _ _ j R W w G
  letI : IsDomain (powerSubalgebra k G.reesData.baseIdeal G.frobeniusPower) := G.isDomain_powerSubring
  intro hρ F ι Λ _ _ Ach ci cj hh J k₀ d C hJ
  exact hb k p j R W w G hρ F ι Λ Ach ci cj hh J k₀ d C
    (ha k p _ _ G.reesData G.frobeniusPower G.jetOrder G.jetSetup G.jetTube hρ F ι Λ Ach ci cj hh J k₀ d hJ) hJ

end

end Desingularization.FunctorialResolution
