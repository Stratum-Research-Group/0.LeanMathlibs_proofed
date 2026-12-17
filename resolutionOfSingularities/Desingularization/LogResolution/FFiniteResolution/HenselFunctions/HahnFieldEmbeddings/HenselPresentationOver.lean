import Desingularization.LogResolution.HahnFieldEmbeddings.HenselianValues
open Set MvPolynomial
open scoped NNReal

namespace Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses
open Desingularization.LogResolution.AdditiveWords Desingularization.AbsorbingWords Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def _root_.Desingularization.AbsorbingWords.GaussFamily.HasHenselPresentationOver {E : Type u} [NormedField E] [Algebra k E] {v : AbsoluteValue K ℝ} {N : ℕ}
    (T : Desingularization.AbsorbingWords.GaussFamily k E v N) (v' : Valuation K ℝ≥0) (γ : Subfield K) : Prop :=
  ∀ x : E, ‖x‖ ≤ 1 → ∃ U : MvPolynomial (Fin N) v'.integer, ‖eval₂ (restrictPoint T.ι v'.integer) T.a U‖ = 1 ∧
    ∀ (κ' : Type u) [Field κ'] [Algebra k κ'] (j : E →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ'), (∀ y, ‖j y‖ = ‖y‖) →
      IsHenselianValueAt v' γ U (j.comp T.ι) (fun i => j (T.a i)) (j x)

end

end Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses
