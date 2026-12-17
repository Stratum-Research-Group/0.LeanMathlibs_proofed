import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.GaussPointLaurentExtension
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.InvarianceOfNormalization
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.GaussPointCoaction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationInvariant Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.TorusInvariantNormalization MvPolynomial DirectSum IsLocalRing Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LogRegularLocus
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] {j : ℕ} (G : TorusGrading k K j)

theorem algebraMap_eq_coaction_mul_laurentMonomial {l : Fin j → ℤ} {y : K} (hy : y ∈ G.pc l) : algebraMap K (RationalFunctionField K j) y = coaction G y * Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.TorusInvariantNormalization.laurentMonomial (-l) := by
  rw [coaction_of_mem_piece G hy, mul_assoc, ← laurentMonomial_add, add_neg_cancel, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.TorusInvariantNormalization.laurentMonomial_zero, mul_one]

theorem exists_homogeneous_decomposition_coaction {A : Subalgebra k K} (hA : G.IsHomogeneous A) {a : K} (ha : a ∈ A) :
    ∃ (s : Finset (Fin j → ℤ)) (c : (Fin j → ℤ) → K), (∀ l, c l ∈ G.pc l ∧ c l ∈ A) ∧ a = ∑ l ∈ s, c l ∧
      coaction G a = ∑ l ∈ s, algebraMap K (RationalFunctionField K j) (c l) * Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.TorusInvariantNormalization.laurentMonomial l := by
  obtain ⟨s, c, hc, rfl⟩ := exists_sum_piece_of_mem hA ha
  refine ⟨s, c, hc, rfl, ?_⟩
  rw [map_sum]
  exact Finset.sum_congr rfl fun l _ => coaction_of_mem_piece G (hc l).1

theorem laurentExtension_coactionAlgHom_eq_inclusionAlgHom {A : Subalgebra k K} (hA : G.IsHomogeneous A) : laurentExtension (coactionAlgHom G) torusVar A = laurentExtension (inclusionAlgHom (k := k)) torusVar A := by
  apply le_antisymm
  · refine laurentExtension_le (fun x hx => ?_) (torusVar_mem_laurentExtension _) (inv_torusVar_mem_laurentExtension _)
    obtain ⟨s, c, hc, -, e⟩ := exists_homogeneous_decomposition_coaction G hA hx
    rw [coactionAlgHom_apply, e]
    exact sum_mem fun l _ => mul_mem (apply_mem_laurentExtension (φ := inclusionAlgHom) (hc l).2) (laurentMonomial_mem_laurentExtension _ l)
  · refine laurentExtension_le (fun x hx => ?_) (torusVar_mem_laurentExtension _) (inv_torusVar_mem_laurentExtension _)
    obtain ⟨s, c, hc, rfl, -⟩ := exists_homogeneous_decomposition_coaction G hA hx
    rw [map_sum]
    refine sum_mem fun l _ => ?_
    rw [inclusionAlgHom_apply, algebraMap_eq_coaction_mul_laurentMonomial G (hc l).1]
    exact mul_mem (apply_mem_laurentExtension (φ := coactionAlgHom G) (hc l).2) (laurentMonomial_mem_laurentExtension _ _)

theorem extendBoundary_coactionAlgHom_eq_inclusionAlgHom {S : Set K} (hS : ∀ f ∈ S, ∃ l, f ∈ G.pc l) {R' : Subalgebra k (RationalFunctionField K j)}
    (h1 : ∀ i, torusVar i ∈ R') (h2 : ∀ i, (torusVar i)⁻¹ ∈ R') : extendBoundary (coactionAlgHom G) S R' = extendBoundary (inclusionAlgHom (k := k)) S R' := by
  unfold extendBoundary spanIn
  congr 1
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨f, hf, rfl⟩
    obtain ⟨l, hl⟩ := hS f hf
    have e : coactionAlgHom G f = (⟨Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.TorusInvariantNormalization.laurentMonomial l, laurentMonomial_mem_of_torusVar_mem h1 h2 l⟩ : R') • inclusionAlgHom (k := k) f := by
      rw [Subalgebra.smul_def, coactionAlgHom_apply, coaction_of_mem_piece G hl, inclusionAlgHom_apply, mul_comm]; rfl
    rw [SetLike.mem_coe, e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨f, hf, rfl⟩)
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨f, hf, rfl⟩
    obtain ⟨l, hl⟩ := hS f hf
    have e : inclusionAlgHom (k := k) f = (⟨Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.TorusInvariantNormalization.laurentMonomial (-l), laurentMonomial_mem_of_torusVar_mem h1 h2 _⟩ : R') • coactionAlgHom G f := by
      rw [Subalgebra.smul_def, coactionAlgHom_apply, inclusionAlgHom_apply, algebraMap_eq_coaction_mul_laurentMonomial G hl, mul_comm]; rfl
    rw [SetLike.mem_coe, e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨f, hf, rfl⟩)

theorem exists_bound_neg_le (s : Finset (Fin j → ℤ)) : ∃ M : ℕ, ∀ l ∈ s, ∀ i, -(M : ℤ) ≤ l i := by
  classical
  refine ⟨s.sup (fun l => Finset.univ.sup (fun i => (-(l i)).toNat)), fun l hl i => ?_⟩
  have h1 : (-(l i)).toNat ≤ s.sup (fun l => Finset.univ.sup (fun i => (-(l i)).toNat)) :=
    le_trans (Finset.le_sup (f := fun i => (-(l i)).toNat) (Finset.mem_univ i))
      (Finset.le_sup (f := fun l : Fin j → ℤ => Finset.univ.sup (fun i => (-(l i)).toNat)) hl)
  have h2 : -(l i) ≤ ((-(l i)).toNat : ℤ) := Int.self_le_toNat _
  omega

theorem evalPolynomial_monomial {R : Subalgebra k K} (e : Fin j →₀ ℕ) (r : R) :
    evalPolynomial R (MvPolynomial.monomial e r) = algebraMap K (RationalFunctionField K j) (r : K) * Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.TorusInvariantNormalization.laurentMonomial (expToDegree e) := by
  rw [evalPolynomial_eq_algebraMap_map, map_monomial, algebraMap_monomial]; rfl

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.GaussPointCoaction
