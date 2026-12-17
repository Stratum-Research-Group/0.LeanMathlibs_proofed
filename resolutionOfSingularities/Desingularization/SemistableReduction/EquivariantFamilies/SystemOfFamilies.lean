import Desingularization.HahnEmbedding.GaussFamily

open Set

namespace Desingularization.SemistableReduction.EquivariantActions
universe u v w x y

def ExistsSystemOfFamilies : Prop :=
  ∀ (k : Type u) (K : Type w) (κ : Type v) [Field k] [Field K] [Field κ] [Algebra k K]
    [Algebra k κ] [IsAlgClosed κ] [Algebra.EssFiniteType k K] (p : ℕ) [Fact p.Prime] [CharP k p]
    (n : ℕ), Algebra.trdeg k K ≤ n → ¬ (AlgebraicIndependent.matroid k κ).IsRkFinite univ →
    ∀ (v : AbsoluteValue K ℝ) (I : Type x) (N : ℕ) (E : I → Type y) [∀ i, NormedField (E i)]
      [∀ i, IsUltrametricDist (E i)] [∀ i, Algebra k (E i)] (T : ∀ i, Desingularization.AbsorbingWords.GaussFamily k (E i) v N),
    ∃ S : Desingularization.AbsorbingWords.MoveSystem k κ (Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (Desingularization.AbsorbingWords.PointClassOver k κ v) (Desingularization.AbsorbingWords.GradedEmbedding k κ v) I N n,
      (∀ Q hQ, S.xi (Desingularization.AbsorbingWords.mkPointClassOver Q hQ) = Quotient.mk (Desingularization.AbsorbingWords.sameGradedSetoid k κ v) ⟨Q, hQ⟩) ∧
      (∀ Q hQ, (S.L (S.xi (Desingularization.AbsorbingWords.mkPointClassOver Q hQ)) : Set κ) = Desingularization.AbsorbingWords.residueFieldImage Q) ∧
      (∀ g, g ∈ S.Gp ↔ (g : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) ∈ Desingularization.AbsorbingWords.grTrivialAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) ∧
      (∀ (g : Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (z : Desingularization.AbsorbingWords.RealHahnSeries κ), ‖z‖ ≤ 1 →
        S.res g (z.coeff 0) = ((g : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) z).coeff 0) ∧
      (∀ i b Q hQ (a' : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ), (∀ j, ‖a' j‖ ≤ 1) →
        S.IsLegal (Desingularization.AbsorbingWords.mkPointClassOver Q hQ) (fun j => (a' j).coeff 0) →
        ∃ Q' hQ', (T i).IsTransformedEmbedding b a' Q Q' ∧
          S.mv (i, b) (fun j => (a' j).coeff 0) (Desingularization.AbsorbingWords.mkPointClassOver Q hQ) = Desingularization.AbsorbingWords.mkPointClassOver Q' hQ') ∧
      S.ConnectedNilpotent

end Desingularization.SemistableReduction.EquivariantActions
