import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.GaussPointFamilies
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.CoefficientAction

open Set

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
universe u w x y

def ExistsConcreteSystem : Prop :=
  ∀ (k₀ k : Type u) (K : Type w) (κ : Type u) [Field k₀] [Field k] [Field K] [Field κ] [Algebra k K]
    [Algebra k₀ κ] [Algebra k₀ k] [Algebra k (RealHahnSeriesField κ)] [IsAlgClosed κ] [Algebra.EssFiniteType k K]
    (p : ℕ) [Fact p.Prime] [CharP k₀ p], CoeffsInBaseField k₀ k κ → SupportInValueGroup k κ →
    ∀ (n : ℕ), Algebra.trdeg k K ≤ n → ¬ (AlgebraicIndependent.matroid k₀ κ).IsRkFinite univ →
    ∀ (v : AbsoluteValue K ℝ) (I : Type x) (N : ℕ) (E : I → Type y) [∀ i, NormedField (E i)]
      [∀ i, IsUltrametricDist (E i)] [∀ i, Algebra k (E i)] (T : ∀ i, GaussPointFamily k (E i) v N),
    ∃ S : MoveSystem k₀ κ (isometries k (RealHahnSeriesField κ)) (PointClass k κ v) (GradedEmbedding k κ v) I N n,
      (∀ Q hQ, S.xi (pointClass Q hQ) = Quotient.mk (sameGradedSetoid k κ v) ⟨Q, hQ⟩) ∧
      (∀ Q hQ, (S.L (S.xi (pointClass Q hQ)) : Set κ) = residueFieldImage Q) ∧
      (∀ g, g ∈ S.Gp ↔ (g : RealHahnSeriesField κ ≃ₐ[k] RealHahnSeriesField κ) ∈ gradedTrivial k (RealHahnSeriesField κ)) ∧
      (∀ (g : isometries k (RealHahnSeriesField κ)) (z : RealHahnSeriesField κ), ‖z‖ ≤ 1 →
        S.res g (z.coeff 0) = ((g : RealHahnSeriesField κ ≃ₐ[k] RealHahnSeriesField κ) z).coeff 0) ∧
      (∀ i b Q hQ (a' : Fin N → RealHahnSeriesField κ), (∀ j, ‖a' j‖ ≤ 1) →
        S.IsLegal (pointClass Q hQ) (fun j => (a' j).coeff 0) →
        ∃ Q' hQ', (T i).IsMove b a' Q Q' ∧
          S.mv (i, b) (fun j => (a' j).coeff 0) (pointClass Q hQ) = pointClass Q' hQ') ∧
      S.ConnectedSubgroupsNilpotent

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
