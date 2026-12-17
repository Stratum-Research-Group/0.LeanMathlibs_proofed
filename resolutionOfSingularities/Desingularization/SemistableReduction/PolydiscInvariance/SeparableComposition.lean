import Desingularization.SemistableReduction.PolydiscInvariance.FlattenPowerSeries
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.CarriedDeformationsSeparablyAlgebraic
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.CubeTranslations
universe u

attribute [local instance] FractionRing.liftAlgebra

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem polynomialSubalgebra_top_le_comap_inlAlgHom {σ σ' : Type} :
    polynomialSubalgebra (⊤ : Subalgebra k K) σ ≤ (polynomialSubalgebra (⊤ : Subalgebra k K) (σ ⊕ σ')).comap (inlAlgHom k σ σ') := by
  unfold polynomialSubalgebra
  rw [Algebra.adjoin_le_iff]
  rintro F (⟨s, _, rfl⟩ | ⟨j, rfl⟩)
  · rw [SetLike.mem_coe, Subalgebra.mem_comap, inlAlgHom_C]
    exact Algebra.subset_adjoin (Or.inl ⟨s, Algebra.mem_top, rfl⟩)
  · rw [SetLike.mem_coe, Subalgebra.mem_comap, inlAlgHom_X]
    exact Algebra.subset_adjoin (Or.inr ⟨_, rfl⟩)

theorem isSeparableAlgebraic_C {σ : Type} : IsSeparableAlgebraic k (fun f : K => (C f : MvPowerSeries σ K)) := by
  intro f
  have hc : (C f : MvPowerSeries σ K) ∈ polynomialSubalgebra (⊤ : Subalgebra k K) σ :=
    Algebra.subset_adjoin (Or.inl ⟨f, Algebra.mem_top, rfl⟩)
  refine ⟨(Polynomial.X - Polynomial.C (⟨_, hc⟩ : polynomialSubalgebra (⊤ : Subalgebra k K) σ)).map
    (algebraMap (polynomialSubalgebra (⊤ : Subalgebra k K) σ) (MvPowerSeries σ K)), fun i => ?_, ?_, ?_⟩
  · rw [Polynomial.coeff_map]
    exact Subtype.prop _
  · simp
  · simp

theorem isSeparableAlgebraic_compExpand {σ₁ σ₂ : Type} (τ₁ : K →ₐ[k] MvPowerSeries σ₁ K) (h1 : ∀ f, constantCoeff (τ₁ f) = f)
    (hs1 : IsSeparableAlgebraic k τ₁) (τ₂ : K → MvPowerSeries σ₂ K) (hs2 : IsSeparableAlgebraic k τ₂) : IsSeparableAlgebraic k (compExpand τ₁ τ₂) := by
  intro f
  let B := polynomialSubalgebra (⊤ : Subalgebra k K) (σ₁ ⊕ σ₂)
  let T₀ : Subalgebra k (MvPowerSeries (σ₁ ⊕ σ₂) K) :=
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
  have hΦ : polynomialSubalgebra (⊤ : Subalgebra k K) σ₂ ≤ T₀.comap (flattenMap τ₁) := by
    unfold polynomialSubalgebra
    rw [Algebra.adjoin_le_iff]
    rintro F (⟨s, _, rfl⟩ | ⟨j, rfl⟩)
    · rw [SetLike.mem_coe, Subalgebra.mem_comap, flattenMap_C]
      exact hinclτ s
    · rw [SetLike.mem_coe, Subalgebra.mem_comap, flattenMap_X]
      exact algebraMap_mem_separableClosure_of_mem B _ (Algebra.subset_adjoin (Or.inr ⟨_, rfl⟩))
  obtain ⟨G, hG, h0, hd⟩ := hs2 f
  have hy : flattenMap τ₁ (τ₂ f) ∈ T₀ := by
    refine algebraMap_mem_separableClosure_of_simple_root_of_coeff_mem B _ (G.map (flattenMap (σ' := σ₂) τ₁).toRingHom)
      (fun i => by rw [Polynomial.coeff_map]; exact hΦ (hG i)) ?_ ?_
    · rw [Polynomial.eval_map]
      exact (Polynomial.eval₂_at_apply _ _).trans (by rw [h0, map_zero])
    · rw [Polynomial.derivative_map, Polynomial.eval_map]
      refine fun h => hd (flattenMap_injective τ₁ h1 ?_)
      rw [map_zero, ← h]
      exact (Polynomial.eval₂_at_apply _ _).symm
  obtain ⟨H, hH, e0, e1⟩ := exists_polynomial_simple_root_of_mem_separableClosure B _ hy
  refine ⟨H, hH, ?_, ?_⟩
  · rw [compExpand_eq_flattenMap τ₁ τ₂ f]
    exact e0
  · rw [compExpand_eq_flattenMap τ₁ τ₂ f]
    exact e1

theorem isSeparableAlgebraic_composeList : ∀ (l : List (LocalPresentation k K)), (∀ p ∈ l, IsSeparableAlgebraic k p.τ) → IsSeparableAlgebraic k (Desingularization.SemistableReduction.BallPresentations.composeList l).τ
  | [], _ => isSeparableAlgebraic_C (σ := Empty)
  | p :: l, h => isSeparableAlgebraic_compExpand p.τ p.id0 (h p (List.mem_cons_self ..)) _
      (isSeparableAlgebraic_composeList l (fun q hq => h q (List.mem_cons_of_mem _ hq)))

end Desingularization.SemistableReduction.CubeTranslations.CarriedDeformationsSeparablyAlgebraic
