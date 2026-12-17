import Mathlib
import Desingularization.ResolutionByOneBlowup.ResolutionByOneBlowup
import Desingularization.SemistableReduction.LocalUniformization.PosCharLocalUniformization
import Desingularization.SemistableReduction.StrictSemistability.KnudsenMumfordWaterman
open AlgebraicGeometry CategoryTheory

universe u

namespace Desingularization.SemistableReduction.KnudsenMumfordWaterman

def IsStrictlySemistable {W S : Scheme.{u}} (g : W ⟶ S) : Prop :=
  ∀ w : W, IsRegularLocalRing (W.presheaf.stalk w) ∧
    ∀ ϖ : S.presheaf.stalk (g w), Irreducible ϖ →
      ∃ (m : ℕ) (z : Fin m → W.presheaf.stalk w) (I : Finset (Fin m)) (e : (W.presheaf.stalk w)ˣ),
        I.Nonempty ∧ Ideal.span (Set.range z) = IsLocalRing.maximalIdeal (W.presheaf.stalk w) ∧
        ringKrullDim (W.presheaf.stalk w) = m ∧
        (g.stalkMap w).hom ϖ = (e : W.presheaf.stalk w) * ∏ i ∈ I, z i

def HasSemistableReduction (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] : Prop :=
  ∀ (X₀ : Scheme.{u}) (f : X₀ ⟶ Spec (CommRingCat.of O))
    [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f] [Flat f],
    Smooth (Limits.pullback.snd f
      (Spec.map (CommRingCat.ofHom (algebraMap O (FractionRing O))))) →
    ∃ (E' : Type u) (_ : Field E') (_ : Algebra O E') (_ : Algebra (FractionRing O) E')
      (_ : IsScalarTower O (FractionRing O) E') (_ : FiniteDimensional (FractionRing O) E')
      (M : Ideal (integralClosure O E')) (_ : M.IsMaximal)
      (_ : IsDiscreteValuationRing (Localization.AtPrime M))
      (a : (Limits.pullback f (Spec.map (CommRingCat.ofHom
        (algebraMap O (Localization.AtPrime M))))).IdealSheafData)
      (W : Scheme.{u})
      (π : W ⟶ Limits.pullback f (Spec.map (CommRingCat.ofHom
        (algebraMap O (Localization.AtPrime M)))))
      (U : (Limits.pullback f (Spec.map (CommRingCat.ofHom
        (algebraMap O (Localization.AtPrime M))))).Opens),
      (∀ x, x ∈ U ↔ Limits.pullback.snd f (Spec.map (CommRingCat.ofHom
        (algebraMap O (Localization.AtPrime M)))) x ≠
          IsLocalRing.closedPoint (Localization.AtPrime M)) ∧
      Desingularization.SingleBlowup.BlowupResolutions.IsBlowupAlong π a ∧ (∀ x ∈ a.support, x ∉ U) ∧ IsProper π ∧ IsIso (π ∣_ U) ∧
      IsStrictlySemistable (π ≫ Limits.pullback.snd f (Spec.map (CommRingCat.ofHom
        (algebraMap O (Localization.AtPrime M)))))

def SemistableReductionLocalRingOfCurve : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [IsAlgClosed k] [CharP k p]
    (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra k O],
    Algebra.EssFiniteType k O →
    Function.Surjective (algebraMap k (IsLocalRing.ResidueField O)) → HasSemistableReduction O

def SemistableReductionFamilyOverCurve : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [IsAlgClosed k] [CharP k p]
    (S X : Scheme.{u}) (σ : S ⟶ Spec (CommRingCat.of k)) (f : X ⟶ S)
    [IsIntegral S] [IsSeparated σ] [LocallyOfFiniteType σ] [QuasiCompact σ]
    [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f] [Flat f],
    (∀ s : S, IsRegularLocalRing (S.presheaf.stalk s) ∧ ringKrullDim (S.presheaf.stalk s) ≤ 1) →
    (∃ U₀ : S.Opens, (U₀ : Set S).Nonempty ∧ Smooth (f ∣_ U₀)) →
    ∃ (S' : Scheme.{u}) (q : S' ⟶ S) (a : (Limits.pullback f q).IdealSheafData) (W : Scheme.{u})
      (π : W ⟶ Limits.pullback f q) (U : S'.Opens),
      IsIntegral S' ∧ IsFinite q ∧ Surjective q ∧
      (∀ s : S', IsRegularLocalRing (S'.presheaf.stalk s)) ∧ (U : Set S').Nonempty ∧
      Desingularization.SingleBlowup.BlowupResolutions.IsBlowupAlong π a ∧ IsProper π ∧ IsIso (π ∣_ (Limits.pullback.snd f q ⁻¹ᵁ U)) ∧
      IsStrictlySemistable (π ≫ Limits.pullback.snd f q)

def HasSemistableReductionPowerSeries : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [IsAlgClosed k] [CharP k p], HasSemistableReduction (PowerSeries k)

def SemistableReductionHenselian : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [CharP O p] [HenselianLocalRing O], IsAlgClosed (IsLocalRing.ResidueField O) →
    (∀ (E' : Type u) [Field E'] [Algebra O E'] [Algebra (FractionRing O) E']
      [IsScalarTower O (FractionRing O) E'] [FiniteDimensional (FractionRing O) E'],
      Module.Finite O (integralClosure O E')) → HasSemistableReduction O

def SemistableReductionEveryDvrCharP : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [CharP O p], HasSemistableReduction O

end Desingularization.SemistableReduction.KnudsenMumfordWaterman
