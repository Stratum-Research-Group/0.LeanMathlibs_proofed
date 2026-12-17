import Desingularization.IdealPrincipalization
import Desingularization.LogResolution.RegularSystemMonomials.EmbeddedResolution
import Desingularization.LogResolution.RegularSystemMonomials.EmbeddedResolution.EmbeddedResolutionAndPrincipalization
import Desingularization.WeakFactorization.FactorizationWithBoundary
import Desingularization.WeakFactorization.RegularSchemesAndFans
import Desingularization.WeakFactorization.WeakFactorizationTheorem
import Desingularization.WeakFactorization.WeakFactorizationTheorems

universe u

namespace Desingularization.WeakFactorizationAndEmbedded

open AlgebraicGeometry CategoryTheory Desingularization.LogResolution.RegularSystemMonomials.EmbeddedResolution Desingularization.SingleBlowup.BlowupResolutions in
theorem principalization :
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (Y : Scheme.{u}) (f : Y ⟶ Spec (CommRingCat.of k))
    [IsIntegral Y] [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f],
    (∀ y : Y, IsRegularLocalRing (Y.presheaf.stalk y)) →
    ∀ I : Y.IdealSheafData, I ≠ ⊥ →
    ∃ (a : Y.IdealSheafData) (W : Scheme.{u}) (π : W ⟶ Y),
      Desingularization.SingleBlowup.BlowupResolutions.IsBlowupAlong π a ∧ (a.support : Set Y) ⊆ I.support ∧
      IsIntegral W ∧ (∀ w : W, IsRegularLocalRing (W.presheaf.stalk w)) ∧ IsProper π ∧
      IsIso (π ∣_ I.support.compl) ∧ Desingularization.LogResolution.RegularSystemMonomials.EmbeddedResolution.IsMonomialIdeal W (I.comap π) :=
  Desingularization.existsPrincipalization.{u}

open AlgebraicGeometry CategoryTheory Desingularization.LogResolution.RegularSystemMonomials.EmbeddedResolution Desingularization.SingleBlowup.BlowupResolutions in
theorem embeddedResolution :
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (Y : Scheme.{u}) (f : Y ⟶ Spec (CommRingCat.of k))
    [IsIntegral Y] [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f],
    (∀ y : Y, IsRegularLocalRing (Y.presheaf.stalk y)) →
    ∀ (I : Y.IdealSheafData) [IsReduced I.subscheme],
    ∃ (a : Y.IdealSheafData) (W : Scheme.{u}) (π : W ⟶ Y) (U : Y.Opens),
      Desingularization.SingleBlowup.BlowupResolutions.IsBlowupAlong π a ∧ (a.support : Set Y) ⊆ Desingularization.LogResolution.RegularSystemMonomials.EmbeddedResolution.singularLocus I ∧
      IsIntegral W ∧ (∀ w : W, IsRegularLocalRing (W.presheaf.stalk w)) ∧ IsProper π ∧
      (∀ y : Y, y ∈ U ↔ y ∉ Desingularization.LogResolution.RegularSystemMonomials.EmbeddedResolution.singularLocus I) ∧ IsIso (π ∣_ U) ∧
      ∀ w : W, ∃ (m : ℕ) (z : Fin m → W.presheaf.stalk w) (S S' : Finset (Fin m)),
        Ideal.span (Set.range z) = IsLocalRing.maximalIdeal _ ∧ ringKrullDim (W.presheaf.stalk w) = m ∧
        Disjoint S S' ∧
        (∀ (w' : W) (h : w' ⤳ w), w' ∈ π ⁻¹ᵁ U ↔ IsUnit (W.presheaf.stalkSpecializes h (∏ i ∈ S, z i))) ∧
        (w ∈ closure (π.base ⁻¹' ((I.support : Set Y) \ Desingularization.LogResolution.RegularSystemMonomials.EmbeddedResolution.singularLocus I)) →
          ∀ (w' : W) (h : w' ⤳ w), w' ∈ closure (π.base ⁻¹' ((I.support : Set Y) \ Desingularization.LogResolution.RegularSystemMonomials.EmbeddedResolution.singularLocus I)) ↔
            ∀ i ∈ S', W.presheaf.stalkSpecializes h (z i) ∈ IsLocalRing.maximalIdeal _) :=
  Desingularization.existsEmbeddedResolution.{u}

open AlgebraicGeometry CategoryTheory Desingularization.SingleBlowup.BlowupResolutions Desingularization.WeakFactorization in
theorem weakFactorization :
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (Y : Scheme.{u}) (f : Y ⟶ Spec (CommRingCat.of k))
    [IsIntegral Y] [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f], IsRegularScheme Y →
    ∀ (I : Y.IdealSheafData) (X : Scheme.{u}) (φ : X ⟶ Y), I ≠ ⊥ → Desingularization.SingleBlowup.BlowupResolutions.IsBlowupAlong φ I → IsRegularScheme X →
      HasWeakFactorization φ (I.support : Set Y) :=
  Desingularization.WeakFactorization.weak_factorization.{u}

open AlgebraicGeometry CategoryTheory Desingularization.SingleBlowup.BlowupResolutions Desingularization.WeakFactorization in
theorem weakFactorizationWithBoundary :
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (Y : Scheme.{u}) (f : Y ⟶ Spec (CommRingCat.of k))
    [IsIntegral Y] [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f], IsRegularScheme Y →
    ∀ (V₂ : Y.Opens), Desingularization.SingleBlowup.BlowupResolutions.IsSimpleNormalCrossingsComplement Y V₂ →
    ∀ (I : Y.IdealSheafData) (X : Scheme.{u}) (φ : X ⟶ Y), I ≠ ⊥ →
      Desingularization.SingleBlowup.BlowupResolutions.IsBlowupAlong φ I → IsRegularScheme X → Desingularization.SingleBlowup.BlowupResolutions.IsSimpleNormalCrossingsComplement X (φ ⁻¹ᵁ V₂) →
      HasWeakFactorizationWithBoundary φ ((I.support : Set Y) ∪ (V₂ : Set Y)ᶜ) V₂ :=
  Desingularization.WeakFactorization.weak_factorization_with_boundary.{u}

end Desingularization.WeakFactorizationAndEmbedded
