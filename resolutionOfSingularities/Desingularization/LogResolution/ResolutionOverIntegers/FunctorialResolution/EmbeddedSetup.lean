import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverInt
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution

def IsNormalScheme (X : Scheme.{u}) : Prop :=
  ∀ x : X, IsDomain (X.presheaf.stalk x) ∧ IsIntegrallyClosed (X.presheaf.stalk x)

structure EmbeddedSetup (p : ℕ) [Fact p.Prime] where
  EE : Scheme.{u}
  s : EE ⟶ Spec (CommRingCat.of (intLocalizationAtPrime.{u} p))
  sep : IsSeparated s
  lft : LocallyOfFiniteType s
  qc : QuasiCompact s
  flat : Flat s
  reg : ∀ x : EE, IsRegularLocalRing (EE.presheaf.stalk x)
  T : Γ(EE, ⊤)
  p_mem : ((p : ℕ) : Γ(EE, ⊤)) ∈ Ideal.span {T}
  T_param : ∀ x : EE, x ∈ EE.zeroLocus (U := ⊤) {T} →
    EE.presheaf.germ ⊤ x trivial T ∉ (IsLocalRing.maximalIdeal (EE.presheaf.stalk x)) ^ 2
  I : EE.IdealSheafData
  c : ℕ
  c_pos : 1 ≤ c
  red : IsReduced I.subscheme
  normal : IsNormalScheme I.subscheme
  torsionFree : ∀ (U : EE.affineOpens) (g : Γ(EE, U.1)),
    EE.presheaf.map (homOfLE le_top).op T * g ∈ I.ideal U → g ∈ I.ideal U
  pure : ∀ x ∈ (I.support : Set EE), (∀ y ∈ (I.support : Set EE), y ⤳ x → y = x) →
    ringKrullDim (EE.presheaf.stalk x) = c
  regOff : ∀ z : I.subscheme, I.subschemeι z ∉ EE.zeroLocus (U := ⊤) {T} →
    IsRegularLocalRing (I.subscheme.presheaf.stalk z)

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution
