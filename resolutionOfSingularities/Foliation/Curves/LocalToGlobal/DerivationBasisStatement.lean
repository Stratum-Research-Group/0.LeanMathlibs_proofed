import Foliation.Curves.LocalToGlobal.StrictHenselianSetting

universe u

namespace Foliation.Curves.LocalToGlobal

open Local.Derivations Local.ThickTowers Local.BoundedCase

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

def DualDerivationsExist (S : StrictHenselianSetting k Ω E) : Prop :=
  (∀ p : S.CoordIndex, S.IsCoordDerivation p (S.coordDerivation p)) ∧
  (∀ M : Fin S.dim → ℝ, (∀ i, M i ∈ divisibleValueGroup S.residueField) →
    (∀ p : S.CoordIndex, ∃ θ : Derivation k E E, S.ActsViaResidueEval θ (S.coordDerivation p) ∧ ∀ i, θ (S.scaledParam M i) = 0) ∧
    (∀ i : Fin S.dim, ∃ θ : Derivation k E E, S.ActsViaResidueEval θ 0 ∧
      ∀ j, θ (S.scaledParam M j) = if i = j then 1 else 0) ∧
    (∀ θ : Derivation k E E, (∀ p : S.CoordIndex, θ (S.residueCoordLift p) = 0) → (∀ i, θ (S.scaledParam M i) = 0) → θ = 0)) ∧
  ∀ p : S.CoordIndex, S.residueEvalInv (S.residueCoord p) = S.residueCoordLift p

end Foliation.Curves.LocalToGlobal
