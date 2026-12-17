import Foliation.Curves.Local.Derivations.LocalDerivationStatements
import Foliation.Statement.LocalUniformizationAfterFiniteGaloisExtensionRankOne

universe u

namespace Foliation.Curves.Local.Uniformization

open Derivations

def NegLogNormIsAddValuation : Prop :=
  ∀ (Ω : Type u) [NormedField Ω] [IsUltrametricDist Ω],
    ∃ v : AddValuation Ω (WithTop ℝ),
      ∀ x : Ω, (x = 0 → v x = ⊤) ∧ (x ≠ 0 → v x = ((-Real.log ‖x‖ : ℝ) : WithTop ℝ))

def ExistsUltrametricEmbeddingSetup : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K]
    (D : Derivation k K K), D ≠ 0 →
    ∀ (ν : AddValuation K (WithTop ℝ)),
      (∀ c : k, c ≠ 0 → ν (algebraMap k K c) = 0) →
      (∃ f : K, f ≠ 0 ∧ ν f ≠ 0) →
    ∀ (mX : ℕ) (yX : Fin (mX + 1) → K), Statement.RankOne.IsProjectiveModel k yX →
    ∃ (Ω : Type u) (_ : NormedField Ω) (_ : IsUltrametricDist Ω) (_ : Algebra k Ω)
      (ι : K →ₐ[k] Ω) (F : MonomialFrame ι.fieldRange),
      IsStandardFramedSetup ι.fieldRange F ∧
      (∀ a : K, a ≠ 0 → ν a = ((-Real.log ‖ι a‖ : ℝ) : WithTop ℝ)) ∧
      ∃ D' : Derivation k (algClosureInCompletion ι.fieldRange) (algClosureInCompletion ι.fieldRange),
        ∀ a : K, derivationToFun D' (ι a) = ι (D a)

end Foliation.Curves.Local.Uniformization
