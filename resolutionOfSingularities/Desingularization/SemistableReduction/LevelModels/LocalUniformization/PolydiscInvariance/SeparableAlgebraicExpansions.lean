import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.FlattenExpansions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.SeparableAlgebraicityOfWords
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
universe u

attribute [local instance] FractionRing.liftAlgebra

variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem polynomialSubalgebra_top_le_comap_inlAlgHom {σ σ' : Type} :
    polynomialSubalgebra (⊤ : Subalgebra vk.integer K) σ ≤ (polynomialSubalgebra (⊤ : Subalgebra vk.integer K) (σ ⊕ σ')).comap
      ((inlAlgHom k σ σ').restrictScalars vk.integer) := by
  unfold polynomialSubalgebra
  rw [Algebra.adjoin_le_iff]
  rintro F (⟨s, _, rfl⟩ | ⟨j, rfl⟩)
  · rw [SetLike.mem_coe, Subalgebra.mem_comap, AlgHom.restrictScalars_apply, inlAlgHom_C]
    exact Algebra.subset_adjoin (Or.inl ⟨s, Algebra.mem_top, rfl⟩)
  · rw [SetLike.mem_coe, Subalgebra.mem_comap, AlgHom.restrictScalars_apply, inlAlgHom_X]
    exact Algebra.subset_adjoin (Or.inr ⟨_, rfl⟩)

theorem isSeparableAlgebraic_C {σ : Type} : IsSeparableAlgebraic vk (fun f : K => (C f : MvPowerSeries σ K)) := by
  intro f
  have hc : (C f : MvPowerSeries σ K) ∈ polynomialSubalgebra (⊤ : Subalgebra vk.integer K) σ :=
    Algebra.subset_adjoin (Or.inl ⟨f, Algebra.mem_top, rfl⟩)
  refine ⟨(Polynomial.X - Polynomial.C (⟨_, hc⟩ : polynomialSubalgebra (⊤ : Subalgebra vk.integer K) σ)).map
    (algebraMap (polynomialSubalgebra (⊤ : Subalgebra vk.integer K) σ) (MvPowerSeries σ K)), fun i => ?_, ?_, ?_⟩
  · rw [Polynomial.coeff_map]
    exact Subtype.prop _
  · simp
  · simp

theorem isSeparableAlgebraic_composeExpansions {σ₁ σ₂ : Type} (τ₁ : K →ₐ[k] MvPowerSeries σ₁ K) (h1 : ∀ f, constantCoeff (τ₁ f) = f)
    (hs1 : IsSeparableAlgebraic vk τ₁) (τ₂ : K → MvPowerSeries σ₂ K) (hs2 : IsSeparableAlgebraic vk τ₂) : IsSeparableAlgebraic vk (composeExpansions τ₁ τ₂) := by
  intro f
  let B := polynomialSubalgebra (⊤ : Subalgebra vk.integer K) (σ₁ ⊕ σ₂)
  let T₀ : Subalgebra vk.integer (MvPowerSeries (σ₁ ⊕ σ₂) K) :=
    { carrier := {z | algebraMap _ (FractionRing (MvPowerSeries (σ₁ ⊕ σ₂) K)) z ∈
        separableClosure (FractionRing B) (FractionRing (MvPowerSeries (σ₁ ⊕ σ₂) K))}
      mul_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, map_mul] at *
        exact IntermediateField.mul_mem _ ha hb
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, map_add] at *
        exact IntermediateField.add_mem _ ha hb
      algebraMap_mem' := fun c => algebraMap_mem_separableClosure_of_mem B _ (Subalgebra.algebraMap_mem _ c) }
  have hinclτ : ∀ a, inlAlgHom k σ₁ σ₂ (τ₁ a) ∈ T₀ := by
    intro a
    obtain ⟨G, hG, h0, hd⟩ := hs1 a
    refine algebraMap_mem_separableClosure_of_simple_root B _ (G.map (inlAlgHom k σ₁ σ₂).toRingHom) (fun i => ?_) ?_ ?_
    · rw [Polynomial.coeff_map]
      exact polynomialSubalgebra_top_le_comap_inlAlgHom (hG i)
    · rw [Polynomial.eval_map]
      exact (Polynomial.eval₂_at_apply _ _).trans (by rw [h0, map_zero])
    · rw [Polynomial.derivative_map, Polynomial.eval_map]
      refine fun h => hd (inlAlgHom_injective (k := k) (σ' := σ₂) ?_)
      rw [map_zero, ← h]
      exact (Polynomial.eval₂_at_apply _ _).symm
  have hΦ : polynomialSubalgebra (⊤ : Subalgebra vk.integer K) σ₂ ≤ T₀.comap ((mapCoeffsFlattenAlgHom τ₁).restrictScalars vk.integer) := by
    unfold polynomialSubalgebra
    rw [Algebra.adjoin_le_iff]
    rintro F (⟨s, _, rfl⟩ | ⟨j, rfl⟩)
    · rw [SetLike.mem_coe, Subalgebra.mem_comap, AlgHom.restrictScalars_apply, mapCoeffsFlattenAlgHom_C]
      exact hinclτ s
    · rw [SetLike.mem_coe, Subalgebra.mem_comap, AlgHom.restrictScalars_apply, mapCoeffsFlattenAlgHom_X]
      exact algebraMap_mem_separableClosure_of_mem B _ (Algebra.subset_adjoin (Or.inr ⟨_, rfl⟩))
  obtain ⟨G, hG, h0, hd⟩ := hs2 f
  have hy : mapCoeffsFlattenAlgHom τ₁ (τ₂ f) ∈ T₀ := by
    refine algebraMap_mem_separableClosure_of_simple_root_separable_coeffs B _ (G.map (mapCoeffsFlattenAlgHom (σ' := σ₂) τ₁).toRingHom)
      (fun i => by rw [Polynomial.coeff_map]; exact hΦ (hG i)) ?_ ?_
    · rw [Polynomial.eval_map]
      exact (Polynomial.eval₂_at_apply _ _).trans (by rw [h0, map_zero])
    · rw [Polynomial.derivative_map, Polynomial.eval_map]
      refine fun h => hd (mapCoeffsFlattenAlgHom_injective τ₁ h1 ?_)
      rw [map_zero, ← h]
      exact (Polynomial.eval₂_at_apply _ _).symm
  obtain ⟨H, hH, e0, e1⟩ := exists_simple_root_of_mem_separableClosure B _ hy
  refine ⟨H, hH, ?_, ?_⟩
  · rw [composeExpansions_apply τ₁ τ₂ f]
    exact e0
  · rw [composeExpansions_apply τ₁ τ₂ f]
    exact e1

theorem isSeparableAlgebraic_expansionOfList : ∀ (l : List (LocalPresentation vk K)), (∀ p ∈ l, IsSeparableAlgebraic vk p.τ) → IsSeparableAlgebraic vk (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.expansionOfList l).τ
  | [], _ => isSeparableAlgebraic_C (σ := Empty)
  | p :: l, h => isSeparableAlgebraic_composeExpansions p.τ p.id0 (h p (List.mem_cons_self ..)) _
      (isSeparableAlgebraic_expansionOfList l (fun q hq => h q (List.mem_cons_of_mem _ hq)))

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.SeparableAlgebraicityOfWords
