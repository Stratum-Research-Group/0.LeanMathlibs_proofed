import Foliation.Curves.LocalToGlobal.NormalizationState
import Foliation.Algebra.EssentiallyEtaleDefs

universe u

namespace Foliation.Curves.LocalToGlobal

open IsLocalRing

def KummerIntegralClosureRegular : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] (O : Subalgebra k K) [IsLocalRing O]
    [IsNoetherianRing O] [IsIntegrallyClosed O], (∀ x : K, ∃ a ∈ O, ∃ b ∈ O, b ≠ 0 ∧ x = a / b) →
    ∀ (D : Derivation k K K) (l fπ : K) (L : Type u) [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L]
      (P : KummerCoverData k K O D l fπ L),
      ∃ (_ : IsRegularLocalRing (kummerIntegralClosure K (O.map (IsScalarTower.toAlgHom k K L)) P.roots)),
        ringKrullDim (kummerIntegralClosure K (O.map (IsScalarTower.toAlgHom k K L)) P.roots) = ringKrullDim O ∧
        IsIntegrallyClosed (kummerIntegralClosure K (O.map (IsScalarTower.toAlgHom k K L)) P.roots) ∧
        ∃ hle : kummerIntegralClosure K (O.map (IsScalarTower.toAlgHom k K L)) P.roots ≤ P.normalization,
          IsLocalHom (Subalgebra.inclusion hle).toRingHom ∧
          @Algebra.EssentiallyEtale (kummerIntegralClosure K (O.map (IsScalarTower.toAlgHom k K L)) P.roots) P.normalization _ _
            (Subalgebra.inclusion hle).toRingHom.toAlgebra ∧
          (∀ x ∈ P.normalization, x ∈ IntermediateField.adjoin K (Set.range P.roots) →
            x ∈ kummerIntegralClosure K (O.map (IsScalarTower.toAlgHom k K L)) P.roots) ∧
          ∃ hn : ∀ i, P.roots i ∈ kummerIntegralClosure K (O.map (IsScalarTower.toAlgHom k K L)) P.roots,
            (∀ i, (⟨P.roots i, hn i⟩ : kummerIntegralClosure K (O.map (IsScalarTower.toAlgHom k K L)) P.roots) ∈
              maximalIdeal (kummerIntegralClosure K (O.map (IsScalarTower.toAlgHom k K L)) P.roots)) ∧
            ∀ c : Fin P.numRoots → kummerIntegralClosure K (O.map (IsScalarTower.toAlgHom k K L)) P.roots,
              (∑ i, c i * ⟨P.roots i, hn i⟩) ∈ maximalIdeal (kummerIntegralClosure K (O.map (IsScalarTower.toAlgHom k K L)) P.roots) ^ 2 →
              ∀ i, c i ∈ maximalIdeal (kummerIntegralClosure K (O.map (IsScalarTower.toAlgHom k K L)) P.roots)

end Foliation.Curves.LocalToGlobal
