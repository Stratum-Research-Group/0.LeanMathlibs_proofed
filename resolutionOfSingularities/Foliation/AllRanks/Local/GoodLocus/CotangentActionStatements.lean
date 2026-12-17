import Mathlib
import Foliation.Statement.RationalCharts
import Foliation.CodimOne.PowerSeries.LogFormsAndFrames
import Foliation.CodimOne.ClosedForms.NormalFormStatements

universe u v w

namespace Foliation.AllRanks.Local.GoodLocus

open IsLocalRing Statement.RationalCharts

def IsInvolutive {k : Type*} [Field k] {O : Type*} [CommRing O] [Algebra k O]
    (TT : Submodule O (Derivation k O O)) : Prop :=
  ∀ X ∈ TT, ∀ Y ∈ TT, ⁅X, Y⁆ ∈ TT

def InvariantCotangentContainsSqAndBoundary : Prop :=
  ∀ (k : Type u) [Field k] (O : Type v) [CommRing O] [Algebra k O] [IsLocalRing O]
    (TT : Submodule O (Derivation k O O)),
    (∀ f ∈ maximalIdeal O ^ 2, IsInvariantCotangentElt TT f) ∧
    ∀ {ι : Type w} (x : ι → O), TT ≤ CodimOne.PowerSeries.logDerivations k O x → ∀ i, x i ∈ maximalIdeal O → IsInvariantCotangentElt TT (x i)

def SingularDerivationActsOnInvariantCotangent : Prop :=
  ∀ (k : Type u) [Field k] (O : Type v) [CommRing O] [Algebra k O] [IsLocalRing O]
    (TT : Submodule O (Derivation k O O)), IsInvolutive TT →
    ∀ X ∈ TT, (∀ g, X g ∈ maximalIdeal O) →
      (∀ f, IsInvariantCotangentElt TT f → IsInvariantCotangentElt TT (X f)) ∧ (∀ f ∈ maximalIdeal O ^ 2, X f ∈ maximalIdeal O ^ 2) ∧
      ∀ c f, f ∈ maximalIdeal O → X (c * f) - c * X f ∈ maximalIdeal O ^ 2

def MaximalIdealSmulActsTriviallyOnCotangent : Prop :=
  ∀ (k : Type u) [Field k] (O : Type v) [CommRing O] [Algebra k O] [IsLocalRing O]
    (TT : Submodule O (Derivation k O O)),
    ∀ Z ∈ maximalIdeal O • TT, ∀ f, IsInvariantCotangentElt TT f → Z f ∈ maximalIdeal O ^ 2

def SingularActionIsLieHom : Prop :=
  ∀ (k : Type u) [Field k] (O : Type v) [CommRing O] [Algebra k O] [IsLocalRing O]
    (TT : Submodule O (Derivation k O O)), IsInvolutive TT →
    (∀ X Y, IsSingularDerivationIn TT X → IsSingularDerivationIn TT Y → IsSingularDerivationIn TT ⁅X, Y⁆) ∧
    (∀ X, IsSingularDerivationIn TT X → ∀ Z ∈ maximalIdeal O • TT, ⁅X, Z⁆ ∈ maximalIdeal O • TT) ∧
    (∀ (c : O) X Y, IsSingularDerivationIn TT X → IsSingularDerivationIn TT Y → ⁅c • X, Y⁆ - c • ⁅X, Y⁆ ∈ maximalIdeal O • TT) ∧
    (∀ X Y : Derivation k O O, ∀ f, ⁅X, Y⁆ f = X (Y f) - Y (X f))

def NilpotentPencilIndependentOfAlgClosedField : Prop :=
  ∀ (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L] [IsAlgClosed L] (s c : ℕ)
    (A : Fin s → Matrix (Fin c) (Fin c) K),
    (∃ v : Fin s → AlgebraicClosure K, v ≠ 0 ∧
        IsNilpotent (∑ j, v j • (A j).map (algebraMap K (AlgebraicClosure K)))) ↔
      (∃ v : Fin s → L, v ≠ 0 ∧ IsNilpotent (∑ j, v j • (A j).map (algebraMap K L)))

def StronglyGoodIffAfterTransversalDerivation : Prop :=
  ∀ (k : Type u) [Field k] (O' : Type v) [CommRing O'] [Algebra k O'] [IsLocalRing O'] [IsNoetherianRing O']
    [IsRegularLocalRing O'] (w : O') (V : Derivation k O' O') (Mo : Submodule O' (Derivation k O' O'))
    {ι : Type} [Finite ι] (Y : Module.Basis ι O' Mo),
    V w = 1 → IsInvolutive Mo → (∀ j, (Y j : Derivation k O' O') w = 0) →
    (∀ j, ⁅V, (Y j : Derivation k O' O')⁆ = 0) →
    let TT := Submodule.span O' {V} ⊔ Mo
    Module.Free O' TT ∧ Module.Finite O' TT ∧ IsInvolutive TT ∧
    (∀ X, IsSingularDerivationIn TT X → ∃ X' : Derivation k O' O', IsSingularDerivationIn Mo X' ∧ X - X' ∈ maximalIdeal O' • TT) ∧
    (∀ X, IsSingularDerivationIn Mo X → IsSingularDerivationIn TT X) ∧
    (∀ X ∈ Mo, X ∈ maximalIdeal O' • TT → X ∈ maximalIdeal O' • Mo) ∧
    (∀ f, IsInvariantCotangentElt TT f → IsInvariantCotangentElt Mo f) ∧
    (∀ X f, IsSingularDerivationIn TT X → IsInvariantCotangentElt TT f → IsInvariantCotangentElt TT (X f)) ∧
    (∀ X f, IsSingularDerivationIn Mo X → IsInvariantCotangentElt Mo f → IsInvariantCotangentElt TT (X f)) ∧
    (IsStronglyGood TT ↔ IsStronglyGood Mo)

def StronglyGoodActionFaithfulAbelian : Prop :=
  ∀ (k : Type u) [Field k] (O : Type v) [CommRing O] [Algebra k O] [IsLocalRing O]
    [IsAlgClosed (ResidueField O)] [CharZero (ResidueField O)]
    (TT : Submodule O (Derivation k O O)), IsInvolutive TT →
    ∀ (s c : ℕ) (X : Fin s → Derivation k O O) (f : Fin c → O) (a : Fin s → Fin c → Fin c → O),
      IsSingularDerivationBasis TT X → IsInvariantCotangentBasis TT f → (∀ j i, X j (f i) - ∑ l, a j i l * f l ∈ maximalIdeal O ^ 2) →
      (∀ cv : Fin s → AlgebraicClosure (ResidueField O), cv ≠ 0 →
        ¬ IsNilpotent (∑ j, cv j • Matrix.of (fun i l : Fin c =>
          algebraMap (ResidueField O) (AlgebraicClosure (ResidueField O)) (residue O (a j i l))))) →
      let Ab : Fin s → Matrix (Fin c) (Fin c) (ResidueField O) := fun j => Matrix.of fun i l => residue O (a j i l)
      LinearIndependent (ResidueField O) Ab ∧
      (∀ j j', ⁅X j, X j'⁆ ∈ maximalIdeal O • TT) ∧ (∀ j j', Commute (Ab j) (Ab j')) ∧
      (∀ Ss : Fin s → Matrix (Fin c) (Fin c) (ResidueField O), (∀ j, CodimOne.ClosedForms.IsSemisimplePartMatrix _ (Ab j) (Ss j)) →
        LinearIndependent (ResidueField O) Ss) ∧
      ∃ Ss : Fin s → Matrix (Fin c) (Fin c) (ResidueField O), ∀ j, CodimOne.ClosedForms.IsSemisimplePartMatrix _ (Ab j) (Ss j)

end Foliation.AllRanks.Local.GoodLocus
