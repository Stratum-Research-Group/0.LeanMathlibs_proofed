import Mathlib
import Desingularization.ResolutionByOneBlowup.ResolutionByOneBlowup
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory

universe u

namespace Desingularization.LogResolution.RegularSystemMonomials.EmbeddedResolution

open Desingularization.SingleBlowup.BlowupResolutions

def IsMonomialIdeal (W : Scheme.{u}) (J : W.IdealSheafData) : Prop :=
  ∀ w : W, ∃ (_ : IsRegularLocalRing (W.presheaf.stalk w)) (m : ℕ) (z : Fin m → W.presheaf.stalk w) (e : Fin m → ℕ)
    (U : W.affineOpens) (hw : w ∈ U.1) (f : Γ(W, U.1)),
    Ideal.span (Set.range z) = IsLocalRing.maximalIdeal _ ∧ ringKrullDim (W.presheaf.stalk w) = m ∧
    J.ideal U = Ideal.span {f} ∧
    ∃ c : (W.presheaf.stalk w)ˣ, W.presheaf.germ U.1 w hw f = c * ∏ i, z i ^ e i

def ExistsPrincipalization : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (Y : Scheme.{u}) (f : Y ⟶ Spec (CommRingCat.of k))
    [IsIntegral Y] [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f],
    (∀ y : Y, IsRegularLocalRing (Y.presheaf.stalk y)) →
    ∀ I : Y.IdealSheafData, I ≠ ⊥ →
    ∃ (a : Y.IdealSheafData) (W : Scheme.{u}) (π : W ⟶ Y),
      Desingularization.SingleBlowup.BlowupResolutions.IsBlowupAlong π a ∧ (a.support : Set Y) ⊆ I.support ∧
      IsIntegral W ∧ (∀ w : W, IsRegularLocalRing (W.presheaf.stalk w)) ∧ IsProper π ∧
      IsIso (π ∣_ I.support.compl) ∧ Desingularization.LogResolution.RegularSystemMonomials.EmbeddedResolution.IsMonomialIdeal W (I.comap π)

noncomputable def singularLocus {Y : Scheme.{u}} (I : Y.IdealSheafData) : Set Y :=
  I.subschemeι.base '' Desingularization.SingleBlowup.BlowupResolutions.nonRegularLocus I.subscheme

def ExistsEmbeddedResolution : Prop :=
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
            ∀ i ∈ S', W.presheaf.stalkSpecializes h (z i) ∈ IsLocalRing.maximalIdeal _)

end Desingularization.LogResolution.RegularSystemMonomials.EmbeddedResolution
