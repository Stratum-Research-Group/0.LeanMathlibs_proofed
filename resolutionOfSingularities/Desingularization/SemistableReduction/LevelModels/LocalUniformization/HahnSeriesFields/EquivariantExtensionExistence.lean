import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.GaussPointFamilies
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.AbsorbingWordExistence
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.AdditiveCoverExistence

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords

def IsAttachedSystem {k₀ k K κ I : Type*} [Field k₀] [Field k] [Field K] [Field κ] [Algebra k K] [Algebra k₀ κ]
    [Algebra k (RealHahnSeriesField κ)] {v : AbsoluteValue K ℝ} {N n : ℕ} {E : I → Type*} [∀ i, NormedField (E i)]
    [∀ i, Algebra k (E i)] (T : ∀ i, GaussPointFamily k (E i) v N)
    (S : MoveSystem k₀ κ (isometries k (RealHahnSeriesField κ)) (PointClass k κ v) (GradedEmbedding k κ v) I N n) : Prop :=
  (∀ Q hQ, S.xi (pointClass Q hQ) = Quotient.mk (sameGradedSetoid k κ v) ⟨Q, hQ⟩) ∧
  (∀ Q hQ, (S.L (S.xi (pointClass Q hQ)) : Set κ) = residueFieldImage Q) ∧
  (∀ g, g ∈ S.Gp ↔ (g : RealHahnSeriesField κ ≃ₐ[k] RealHahnSeriesField κ) ∈ gradedTrivial k (RealHahnSeriesField κ)) ∧
  (∀ (g : isometries k (RealHahnSeriesField κ)) (z : RealHahnSeriesField κ), ‖z‖ ≤ 1 →
    S.res g (z.coeff 0) = ((g : RealHahnSeriesField κ ≃ₐ[k] RealHahnSeriesField κ) z).coeff 0) ∧
  ∀ i b Q hQ (a' : Fin N → RealHahnSeriesField κ), (∀ j, ‖a' j‖ ≤ 1) →
    S.IsLegal (pointClass Q hQ) (fun j => (a' j).coeff 0) →
    ∃ Q' hQ', (T i).IsMove b a' Q Q' ∧ S.mv (i, b) (fun j => (a' j).coeff 0) (pointClass Q hQ) = pointClass Q' hQ'

structure IsEquivariantExtension {k κ 𝒜 Y Ξ I : Type*} [Field k] [Field κ] [Algebra k κ] [Group 𝒜]
    [MulAction 𝒜 Y] [MulAction 𝒜 Ξ] {N n : ℕ} (S : MoveSystem k κ 𝒜 Y Ξ I N n) {i₀ : I} {j₀ : Fin N}
    (R : S.AdditiveFamily i₀ j₀) {M : ℕ} (sh : List (((I × Bool) × Fin M) ⊕ Bool))
    (u : ∀ y₀ : Y, MvPolynomial (Fin (M * N)) (S.L (S.xi y₀)))
    (h : ∀ y₀ : Y, (Fin (M * N) → κ) → κ → S.finiteRankSupportSubgroup y₀) : Prop where
  ne : ∀ y₀, u y₀ ≠ 0
  u_smul : ∀ (g : 𝒜) y₀ α, MvPolynomial.aeval α (u y₀) ≠ 0 →
    MvPolynomial.aeval (fun i => S.res g (α i)) (u (g • y₀)) ≠ 0
  u_xi : ∀ y₀ y₁ (α : Fin (M * N) → κ), S.xi y₀ = S.xi y₁ → MvPolynomial.aeval α (u y₀) ≠ 0 →
    MvPolynomial.aeval α (u y₁) ≠ 0
  gen : ∀ y₀ (α : Fin (M * N) → κ) s (y : S.Fiber y₀), AlgebraicIndependent (S.L (S.xi y₀)) α →
    ((h y₀ α s).1 y).1 = S.evalShape R sh (fun i j => α (finProdFinEquiv (i, j))) s y.1
  smul : ∀ (g : 𝒜) y₀ α s (y : S.Fiber y₀) (y' : S.Fiber (g • y₀)),
    MvPolynomial.aeval α (u y₀) ≠ 0 → y'.1 = g • y.1 →
    ((h (g • y₀) (fun i => S.res g (α i)) (S.res g s)).1 y').1 = g • ((h y₀ α s).1 y).1
  spec : ∀ y₀ (m : ℕ) (ε : Fin m → ℤ) (α α' : Fin m → Fin (M * N) → κ) (s s' : Fin m → κ),
    (∀ j, MvPolynomial.aeval (α j) (u y₀) ≠ 0) → (∀ j, MvPolynomial.aeval (α' j) (u y₀) ≠ 0) →
    (∀ f : MvPolynomial _ (S.L (S.xi y₀)), MvPolynomial.aeval (affinePoint α s) f = 0 →
      MvPolynomial.aeval (affinePoint α' s') f = 0) →
    wordEval (h y₀) ε α s = 1 → wordEval (h y₀) ε α' s' = 1

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
