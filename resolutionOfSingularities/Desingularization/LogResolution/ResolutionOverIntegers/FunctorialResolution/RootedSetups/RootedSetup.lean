import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower

def RootTorsorRing (p : ℕ) [Fact p.Prime] : Type u :=
  MvPolynomial (Fin 3) (intLocalizationAtPrime.{u} p) ⧸ Ideal.span {(MvPolynomial.X 1 * MvPolynomial.X 2 - 1 : MvPolynomial (Fin 3) (intLocalizationAtPrime.{u} p))}

noncomputable instance instCommRingRootTorsorRing (p : ℕ) [Fact p.Prime] : CommRing (RootTorsorRing.{u} p) :=
  Ideal.Quotient.commRing _

noncomputable instance instAlgebraIntLocalizationAtPrimeRootTorsorRing (p : ℕ) [Fact p.Prime] : Algebra (intLocalizationAtPrime.{u} p) (RootTorsorRing.{u} p) :=
  Ideal.Quotient.algebra _

structure RootedSetup (p : ℕ) [Fact p.Prime] where
  EE : Scheme.{u}
  s : EE ⟶ Spec (CommRingCat.of (intLocalizationAtPrime.{u} p))
  sep : IsSeparated s
  lft : LocallyOfFiniteType s
  qc : QuasiCompact s
  flat : Flat s
  reg : ∀ x : EE, IsRegularLocalRing (EE.presheaf.stalk x)
  T' : Γ(EE, ⊤)
  w : Γ(EE, ⊤)
  w_unit : IsUnit w
  r0 : ℕ
  r0_pos : 1 ≤ r0
  p_mem : ((p : ℕ) : Γ(EE, ⊤)) ∈ Ideal.span {T' ^ r0 * w}
  T'_param : ∀ x : EE, x ∈ EE.zeroLocus (U := ⊤) {T'} →
    EE.presheaf.germ ⊤ x trivial T' ∉ (IsLocalRing.maximalIdeal (EE.presheaf.stalk x)) ^ 2
  I : EE.IdealSheafData
  c : ℕ
  c_pos : 1 ≤ c
  red : IsReduced I.subscheme
  torsionFree : ∀ (U : EE.affineOpens) (g : Γ(EE, U.1)),
    EE.presheaf.map (homOfLE le_top).op T' * g ∈ I.ideal U → g ∈ I.ideal U
  pure : ∀ x ∈ (I.support : Set EE), (∀ y ∈ (I.support : Set EE), y ⤳ x → y = x) →
    ringKrullDim (EE.presheaf.stalk x) = c
  regOff : ∀ z : I.subscheme, I.subschemeι z ∉ EE.zeroLocus (U := ⊤) {T'} →
    IsRegularLocalRing (I.subscheme.presheaf.stalk z)

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower
