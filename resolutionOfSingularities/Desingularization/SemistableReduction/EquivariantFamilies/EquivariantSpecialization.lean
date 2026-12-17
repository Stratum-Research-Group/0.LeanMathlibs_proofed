import Desingularization.SemistableReduction.EquivariantFamilies.SystemOfFamilies
import Desingularization.HahnEmbedding.AbsorbingWord
import Desingularization.HahnEmbedding.AdditiveCover

namespace Desingularization.SemistableReduction.EquivariantActions

def IsAttachedSystem {k K κ I : Type*} [Field k] [Field K] [Field κ] [Algebra k K] [Algebra k κ]
    {v : AbsoluteValue K ℝ} {N n : ℕ} {E : I → Type*} [∀ i, NormedField (E i)]
    [∀ i, Algebra k (E i)] (T : ∀ i, Desingularization.AbsorbingWords.GaussFamily k (E i) v N)
    (S : Desingularization.AbsorbingWords.MoveSystem k κ (Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (Desingularization.AbsorbingWords.PointClassOver k κ v) (Desingularization.AbsorbingWords.GradedEmbedding k κ v) I N n) : Prop :=
  (∀ Q hQ, S.xi (Desingularization.AbsorbingWords.mkPointClassOver Q hQ) = Quotient.mk (Desingularization.AbsorbingWords.sameGradedSetoid k κ v) ⟨Q, hQ⟩) ∧
  (∀ Q hQ, (S.L (S.xi (Desingularization.AbsorbingWords.mkPointClassOver Q hQ)) : Set κ) = Desingularization.AbsorbingWords.residueFieldImage Q) ∧
  (∀ g, g ∈ S.Gp ↔ (g : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) ∈ Desingularization.AbsorbingWords.grTrivialAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) ∧
  (∀ (g : Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (z : Desingularization.AbsorbingWords.RealHahnSeries κ), ‖z‖ ≤ 1 →
    S.res g (z.coeff 0) = ((g : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) z).coeff 0) ∧
  ∀ i b Q hQ (a' : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ), (∀ j, ‖a' j‖ ≤ 1) →
    S.IsLegal (Desingularization.AbsorbingWords.mkPointClassOver Q hQ) (fun j => (a' j).coeff 0) →
    ∃ Q' hQ', (T i).IsTransformedEmbedding b a' Q Q' ∧ S.mv (i, b) (fun j => (a' j).coeff 0) (Desingularization.AbsorbingWords.mkPointClassOver Q hQ) = Desingularization.AbsorbingWords.mkPointClassOver Q' hQ'

structure ExtendsEquivariantly {k κ 𝒜 Y Ξ I : Type*} [Field k] [Field κ] [Algebra k κ] [Group 𝒜]
    [MulAction 𝒜 Y] [MulAction 𝒜 Ξ] {N n : ℕ} (S : Desingularization.AbsorbingWords.MoveSystem k κ 𝒜 Y Ξ I N n) {i₀ : I} {j₀ : Fin N}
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
    (∀ f : MvPolynomial _ (S.L (S.xi y₀)), MvPolynomial.aeval (Desingularization.AbsorbingWords.affinePoint α s) f = 0 →
      MvPolynomial.aeval (Desingularization.AbsorbingWords.affinePoint α' s') f = 0) →
    Desingularization.AbsorbingWords.valueWord (h y₀) ε α s = 1 → Desingularization.AbsorbingWords.valueWord (h y₀) ε α' s' = 1

end Desingularization.SemistableReduction.EquivariantActions
