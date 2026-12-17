import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.GroupLawSubstitution
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.GroupLawSubstitution
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]
  [Algebra k Ω] {η : SeminormPoint vk K} {P : K →ₐ[k] Ω} {σ σ' : Type}

theorem map_apply_eq_of_represents {a : σ → Ω} {τ : K → MvPowerSeries σ K} {g : Ω ≃ₐ[k] Ω} (hRep : Represents η P a τ g)
    (ι : boundedAlgebraicSeriesAlgebra η σ' →ₐ[k] Ω) (Θ : boundedAlgebraicSeriesAlgebra η σ →ₐ[k] boundedAlgebraicSeriesAlgebra η σ') (j : Ω ≃ₐ[k] Ω) (hj : ∀ z, ‖j z‖ = ‖z‖)
    (hC : ∀ y (h : (C y : MvPowerSeries σ K) ∈ boundedAlgebraicSeriesAlgebra η σ), ι (Θ ⟨_, h⟩) = j (P y))
    (hX : ∀ i (h : (X i : MvPowerSeries σ K) ∈ boundedAlgebraicSeriesAlgebra η σ), ι (Θ ⟨_, h⟩) = j (a i))
    (hn : ∀ F : boundedAlgebraicSeriesAlgebra η σ, ‖ι (Θ F)‖ = gaussNorm η F.1) (f : K) :
    j (g (P f)) = ι (Θ ⟨τ f, hRep.1 f⟩) := by
  have hψ : IsIsometricEvaluation η P a (((j.symm : Ω ≃ₐ[k] Ω) : Ω →ₐ[k] Ω).comp (ι.comp Θ)) := by
    refine ⟨fun y h => ?_, fun i h => ?_, fun F => ?_⟩
    · simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]; rw [hC y h, AlgEquiv.symm_apply_apply]
    · simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]; rw [hX i h, AlgEquiv.symm_apply_apply]
    · simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
      rw [← hn F, ← hj (j.symm _), AlgEquiv.apply_symm_apply]
  have := hRep.2 _ hψ f (hRep.1 f)
  rw [this]; simp

theorem isIsometricEvaluation_comp_renameAlgHom_finSumFinEquiv (hP : IsIsometricEmbedding η P) {n : ℕ} (b : Fin (n + n) → Ω) (ι : boundedAlgebraicSeriesAlgebra η (Fin (n + n)) →ₐ[k] Ω)
    (hι : IsIsometricEvaluation η P b ι) :
    IsIsometricEvaluation η P (fun s => b (finSumFinEquiv s)) (ι.comp (IsometricAutomorphisms.renameAlgHom finSumFinEquiv.toEmbedding η)) := by
  refine ⟨fun y h => ?_, fun s h => ?_, fun F => ?_⟩
  · have : IsometricAutomorphisms.renameAlgHom finSumFinEquiv.toEmbedding η ⟨_, h⟩ = ⟨C y, BoundedAlgebraicSeries.C_mem_boundedAlgebraicSeriesAlgebra hP.1 y⟩ :=
      Subtype.ext (by rw [IsometricAutomorphisms.coe_renameAlgHom_apply, rename_C])
    rw [AlgHom.comp_apply, this, hι.1]
  · have : IsometricAutomorphisms.renameAlgHom finSumFinEquiv.toEmbedding η ⟨_, h⟩ = ⟨X (finSumFinEquiv s), BoundedAlgebraicSeries.X_mem_boundedAlgebraicSeriesAlgebra hP.1 _⟩ :=
      Subtype.ext (by rw [IsometricAutomorphisms.coe_renameAlgHom_apply, rename_X]; rfl)
    rw [AlgHom.comp_apply, this, hι.2.1]
  · rw [AlgHom.comp_apply, hι.2.2, IsometricAutomorphisms.coe_renameAlgHom_apply, IsometricAutomorphisms.gaussNorm_rename _ (IsometricAutomorphisms.isBoundedCoeff_of_mem hP F.2)]

theorem apply_groupLaw_of_isIsometricEvaluation (hR : η.R = ⊤) {n : ℕ} (b : Fin n ⊕ Fin n → Ω) (ι : boundedAlgebraicSeriesAlgebra η (Fin n ⊕ Fin n) →ₐ[k] Ω)
    (hι : IsIsometricEvaluation η P b ι) (T : K) (ε : Fin n → Bool) (i : Fin n) (h : groupLaw T ε i ∈ boundedAlgebraicSeriesAlgebra η (Fin n ⊕ Fin n)) :
    ι ⟨groupLaw T ε i, h⟩ = b (Sum.inl i) + b (Sum.inr i) +
      (if ε i then P T * b (Sum.inl i) * b (Sum.inr i) else 0) := by
  let xL : boundedAlgebraicSeriesAlgebra η (Fin n ⊕ Fin n) := ⟨X (Sum.inl i), BoundedAlgebraicSeries.X_mem_boundedAlgebraicSeriesAlgebra hR _⟩
  let xR : boundedAlgebraicSeriesAlgebra η (Fin n ⊕ Fin n) := ⟨X (Sum.inr i), BoundedAlgebraicSeries.X_mem_boundedAlgebraicSeriesAlgebra hR _⟩
  let cT : boundedAlgebraicSeriesAlgebra η (Fin n ⊕ Fin n) := ⟨C T, BoundedAlgebraicSeries.C_mem_boundedAlgebraicSeriesAlgebra hR T⟩
  have hL : ι xL = b (Sum.inl i) := hι.2.1 _ _
  have hRr : ι xR = b (Sum.inr i) := hι.2.1 _ _
  have hc : ι cT = P T := hι.1 _ _
  by_cases hε : ε i = true
  · have : (⟨groupLaw T ε i, h⟩ : boundedAlgebraicSeriesAlgebra η (Fin n ⊕ Fin n)) = xL + xR + cT * xL * xR :=
      Subtype.ext (by simp [groupLaw, hε, xL, xR, cT])
    rw [this, map_add, map_add, map_mul, map_mul, hL, hRr, hc, if_pos hε]
  · have : (⟨groupLaw T ε i, h⟩ : boundedAlgebraicSeriesAlgebra η (Fin n ⊕ Fin n)) = xL + xR :=
      Subtype.ext (by simp [groupLaw, hε, xL, xR])
    rw [this, map_add, hL, hRr, if_neg hε, add_zero]

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.GroupLawSubstitution
