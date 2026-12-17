import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.AmbientToricChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.InvertibleBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FrobeniusLiftBase
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (prodAffineSpace FrameOverBase toricChart)
universe u

variable (Λ : Type u) [CommRing Λ]

def ExistsLocalizedToricChartOfBlowupOverBase [IsLocalRing Λ] : Prop := ∀ (K K' : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field K']
  [Algebra Λ K'] [FaithfulSMul Λ K'] [Algebra K K'] [IsScalarTower Λ K K'] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ]
  [CharP κ p] (red : Λ →+* κ) (e m : ℕ) (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K 0 p t) (l : ℕ) (X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K'), (∀ R ∈ F₀.X, IsStrictNormalCrossingsPrincipal F₀.π R) →
  ∀ R' ∈ X'.F.X, (1 : K') ∉ X'.F.π R' →
    ∃ (I : IdealSheaf Λ K') (c : ZariskiChart p F₀.π F₀.X) (E : Finset K') (f : K'),
      IsOpenSubspace X'.F.X (normalizedBlowup (prodAffineSpace F₀.X X'.v) I) ∧ IsNormalVariety (normalizedBlowup (prodAffineSpace F₀.X X'.v) I) ∧
      (∀ χ ∈ E, IsLaurentMonomial c X'.v χ) ∧
      Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart (toricChart c.A (E : Set K')) ∧ X'.F.G.IsHomogeneous (toricChart c.A (E : Set K')) ∧
      R' ∈ spec (toricChart c.A (E : Set K')) ∧
      spec (toricChart c.A (E : Set K')) ⊆ normalizedBlowup (prodAffineSpace F₀.X X'.v) I ∧
      (∀ R'' ∈ normalizedBlowup (prodAffineSpace F₀.X X'.v) I, R'' ∈ spec (toricChart c.A (E : Set K')) ↔
        (mapToExtensionField (K' := K') c.A ≤ R'' ∧ ∀ χ ∈ E, χ ∈ R'')) ∧
      True ∧
      f ∈ toricChart c.A (E : Set K') ∧ IsHomogeneous X'.F.G f ∧ IsUnitIn R' f ∧
      Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart (away (toricChart c.A (E : Set K')) f) ∧ X'.F.G.IsHomogeneous (away (toricChart c.A (E : Set K')) f) ∧
      R' ∈ spec (away (toricChart c.A (E : Set K')) f) ∧ spec (away (toricChart c.A (E : Set K')) f) ⊆ X'.F.X ∧
      ∀ R'' ∈ X'.F.X, R'' ∈ spec (away (toricChart c.A (E : Set K')) f) ↔
        (mapToExtensionField (K' := K') c.A ≤ R'' ∧ (∀ χ ∈ E, χ ∈ R'') ∧ IsUnitIn R'' f)

def ChartPointExtendsAlongChartMap : Prop := ∀ {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] (p : ℕ) [Fact p.Prime] (π : IdealSheaf Λ K)
  (U : PointSpace Λ K) (c : ZariskiChart p π U) (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (V : PerfectCompleteValuation p O),
  MonicPolynomialsHaveRoots V → UntiltFieldIsValued V → ∀ (ξ : WittVector p O), IsDistinguished V ξ →
  ∀ g : c.A →+* UntiltRing V ξ, untiltRingNorm V ξ (g (∏ i, c.xA i ^ c.C.α i)) < 1 →
    ∃ η : c.S →+* UntiltRing V ξ, ∀ (a : c.A) (s : c.S), Ideal.Quotient.mk _ s = c.fch.ι a → η s = g a

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
