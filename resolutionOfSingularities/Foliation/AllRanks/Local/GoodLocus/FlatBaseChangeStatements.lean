import Mathlib
import Foliation.Statement.RationalCharts
import Foliation.Algebra.EssentiallyEtaleDefs

universe w u v

namespace Foliation.AllRanks.Local.GoodLocus

open IsLocalRing Statement.RationalCharts

section Defs

variable {k : Type*} [Field k] {O O' : Type*} [CommRing O] [CommRing O'] [Algebra k O] [Algebra k O']
  [Algebra O O']

structure IsDerivationExtension (TT : Submodule O (Derivation k O O)) (ext : Derivation k O O → Derivation k O' O') : Prop where
  map_add : ∀ X ∈ TT, ∀ Y ∈ TT, ext (X + Y) = ext X + ext Y
  map_smul : ∀ (a : O), ∀ X ∈ TT, ext (a • X) = algebraMap O O' a • ext X
  apply_algebraMap : ∀ X ∈ TT, ∀ f : O, ext X (algebraMap O O' f) = algebraMap O O' (X f)
  map_lie : ∀ X ∈ TT, ∀ Y ∈ TT, ext ⁅X, Y⁆ = ⁅ext X, ext Y⁆

def extendedDerivations (TT : Submodule O (Derivation k O O)) (ext : Derivation k O O → Derivation k O' O') :
    Submodule O' (Derivation k O' O') :=
  Submodule.span O' (ext '' (TT : Set (Derivation k O O)))

def ExtensionMapsIntoMaximalIdeal [IsLocalRing O] (TT : Submodule O (Derivation k O O)) (ext : Derivation k O O → Derivation k O' O') :
    Prop :=
  ∀ X ∈ TT, (∀ f, X f ∈ maximalIdeal O) → ∀ g, ext X g ∈ (maximalIdeal O).map (algebraMap O O')

end Defs

def FlatExtensionFreeInvolutive : Prop :=
  ∀ (k : Type w) [Field k] (O : Type u) (O' : Type v) [CommRing O] [CommRing O'] [Algebra k O] [Algebra k O']
    [Algebra O O'] [IsScalarTower k O O'] [IsRegularLocalRing O] [IsRegularLocalRing O']
    [IsLocalHom (algebraMap O O')] [Module.Flat O O']
    (TT : Submodule O (Derivation k O O)) (ρ : ℕ) (Z : Module.Basis (Fin ρ) O TT)
    (ext : Derivation k O O → Derivation k O' O'), IsDerivationExtension TT ext → (∀ X ∈ TT, ∀ Y ∈ TT, ⁅X, Y⁆ ∈ TT) →
      LinearIndependent O' (fun i => ext (Z i : Derivation k O O)) ∧
      Submodule.span O' (Set.range fun i => ext (Z i : Derivation k O O)) = extendedDerivations TT ext ∧
      ∀ X ∈ extendedDerivations TT ext, ∀ Y ∈ extendedDerivations TT ext, ⁅X, Y⁆ ∈ extendedDerivations TT ext

def FlatExtensionStronglyGoodIff : Prop :=
  ∀ (k : Type w) [Field k] (O : Type u) (O' : Type v) [CommRing O] [CommRing O'] [Algebra k O] [Algebra k O']
    [Algebra O O'] [IsScalarTower k O O'] [IsRegularLocalRing O] [IsRegularLocalRing O']
    [IsLocalHom (algebraMap O O')] [Module.Flat O O'],
    IsRegularLocalRing (O' ⧸ (maximalIdeal O).map (algebraMap O O')) →
    ∀ (TT : Submodule O (Derivation k O O)), Module.Free O TT → Module.Finite O TT → (∀ X ∈ TT, ∀ Y ∈ TT, ⁅X, Y⁆ ∈ TT) →
    ∀ (ext : Derivation k O O → Derivation k O' O'), IsDerivationExtension TT ext → ExtensionMapsIntoMaximalIdeal TT ext →
      (IsStronglyGood (extendedDerivations TT ext) ↔ IsStronglyGood TT)

def UnramifiedExtensionStronglyGoodIff : Prop :=
  ∀ (k : Type w) [Field k] (O : Type u) (O' : Type v) [CommRing O] [CommRing O'] [Algebra k O] [Algebra k O']
    [Algebra O O'] [IsScalarTower k O O'] [IsRegularLocalRing O] [IsRegularLocalRing O']
    [IsLocalHom (algebraMap O O')] [Module.Flat O O'],
    (maximalIdeal O).map (algebraMap O O') = maximalIdeal O' →
    Algebra.IsSeparable (ResidueField O) (ResidueField O') →
    ∀ (TT : Submodule O (Derivation k O O)), Module.Free O TT → Module.Finite O TT → (∀ X ∈ TT, ∀ Y ∈ TT, ⁅X, Y⁆ ∈ TT) →
    ∀ (ext : Derivation k O O → Derivation k O' O'), IsDerivationExtension TT ext →
      ExtensionMapsIntoMaximalIdeal TT ext ∧ (IsStronglyGood (extendedDerivations TT ext) ↔ IsStronglyGood TT)

def IndEtaleExtensionStronglyGoodIff : Prop :=
  ∀ (k : Type w) [Field k] (O : Type u) (O' : Type v) [CommRing O] [CommRing O'] [Algebra k O] [Algebra k O']
    [Algebra O O'] [IsScalarTower k O O'] [IsRegularLocalRing O] [IsRegularLocalRing O'],
    Algebra.LocalIndEtale O O' →
    ∀ (TT : Submodule O (Derivation k O O)), Module.Free O TT → Module.Finite O TT → (∀ X ∈ TT, ∀ Y ∈ TT, ⁅X, Y⁆ ∈ TT) →
    ∀ (ext : Derivation k O O → Derivation k O' O'), IsDerivationExtension TT ext →
      ExtensionMapsIntoMaximalIdeal TT ext ∧ (IsStronglyGood (extendedDerivations TT ext) ↔ IsStronglyGood TT)

def EssEtaleExtensionStronglyGoodIff : Prop :=
  ∀ (k : Type w) [Field k] (O : Type u) (O' : Type v) [CommRing O] [CommRing O'] [Algebra k O] [Algebra k O']
    [Algebra O O'] [IsScalarTower k O O'] [IsRegularLocalRing O] [IsRegularLocalRing O']
    [IsLocalHom (algebraMap O O')],
    Algebra.EssentiallyEtale O O' →
    ∀ (TT : Submodule O (Derivation k O O)), Module.Free O TT → Module.Finite O TT → (∀ X ∈ TT, ∀ Y ∈ TT, ⁅X, Y⁆ ∈ TT) →
    ∀ (ext : Derivation k O O → Derivation k O' O'), IsDerivationExtension TT ext →
      ExtensionMapsIntoMaximalIdeal TT ext ∧ (IsStronglyGood (extendedDerivations TT ext) ↔ IsStronglyGood TT)

def IndEtaleLocalExtensionStronglyGoodIff : Prop :=
  ∀ (k : Type w) [Field k] (O O' : Type u) [CommRing O] [CommRing O'] [Algebra k O] [Algebra k O']
    [Algebra O O'] [IsScalarTower k O O'] [IsRegularLocalRing O] [IsLocalRing O'],
    Algebra.LocalIndEtale O O' →
    ∀ (TT : Submodule O (Derivation k O O)), Module.Free O TT → Module.Finite O TT → (∀ X ∈ TT, ∀ Y ∈ TT, ⁅X, Y⁆ ∈ TT) →
    ∀ (ext : Derivation k O O → Derivation k O' O'), IsDerivationExtension TT ext →
      ExtensionMapsIntoMaximalIdeal TT ext ∧ (IsStronglyGood (extendedDerivations TT ext) ↔ IsStronglyGood TT)

end Foliation.AllRanks.Local.GoodLocus
