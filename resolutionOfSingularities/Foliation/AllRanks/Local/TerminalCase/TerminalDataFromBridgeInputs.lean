import Foliation.AllRanks.Local.Splitting.AlgebroidModules
import Foliation.Statement.CodimOneInputsLocalStep

universe u

namespace Foliation.AllRanks.Local.TerminalCase

open Curves.Local.Derivations Local.Statement Splitting

def DerivationFreeDataExist : Prop :=
  ∀ (k Ω : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
    (K : IntermediateField k Ω) (F : MonomialFrame K), IsStandardFramedSetup K F →
    ∃ (T : BlockTower Ω) (c2 : ℕ) (z : Fin c2 → Ω) (Rf : TowerChart F T),
      Statement.IsStandardDenseData (⟨0, T, c2, z, Rf⟩ : Curves.Local.NormalModule.DenseBlockData F)

def StructureConstantsHomogeneous : Prop :=
  ∀ (k Ω : Type u) [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
    (K : IntermediateField k Ω) (F : MonomialFrame K) (A : AlgebroidData k Ω) (N₁ N₂ : AlgebroidModule A) (Ξ : Type) [AddCommGroup Ξ]
    (deg : Fin A.ρ → Ξ), IsAlgClosed Ω → Finite Ξ →
    (∀ chr : Multiplicative Ξ →* Ωˣ, ∃ S : AlgebroidSymmetry N₁ N₂, S.IsSymmetry F ∧ S.fieldAut = AlgEquiv.refl ∧
      S.algebroidMatrix = Matrix.diagonal (fun j => ((chr (Multiplicative.ofAdd (deg j)) : Ωˣ) : Ω))) →
    ∀ a b m, A.structConst a b m ≠ 0 → deg m = deg a + deg b

end Foliation.AllRanks.Local.TerminalCase
