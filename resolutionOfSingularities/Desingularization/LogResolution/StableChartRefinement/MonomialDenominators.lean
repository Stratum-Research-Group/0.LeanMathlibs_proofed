import Desingularization.LogResolution.StableChartRefinement.PushedBallLemmaDefs
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem mem_centerRing_of_hasMonomialDenominators {K : IntermediateField k Ω} {u : Ω} {m : ℕ} {b : Fin m → Ω} (Qb : adjoinTuple (adjoinTuple K ![u]) b →ₐ[k] Ω)
    (hu : ∀ f : adjoinTuple (adjoinTuple K ![u]) b, (f : Ω) = u → Qb f = u) (hb : ∀ i (f : adjoinTuple (adjoinTuple K ![u]) b), (f : Ω) = b i → Qb f = b i)
    {R₁ : ValuationChart (normValuation Ω) Qb.fieldRange} {A₁ : Subalgebra k Ω}
    (hDen : R₁.HasMonomialDenominators (((A₁ ⊔ Algebra.adjoin k (insert u (Set.range b))).comap (adjoinTuple (adjoinTuple K ![u]) b).val).map Qb)) :
    u ∈ R₁.R ∧ ∀ i, b i ∈ R₁.R := by
  have huE : u ∈ adjoinTuple (adjoinTuple K ![u]) b :=
    le_sup_left (b := adjoin k (Set.range b)) (le_sup_right (a := K) (subset_adjoin k _ ⟨0, rfl⟩))
  have hbE : ∀ i, b i ∈ adjoinTuple (adjoinTuple K ![u]) b :=
    fun i => le_sup_right (a := adjoinTuple K ![u]) (subset_adjoin k _ ⟨i, rfl⟩)
  refine ⟨hDen.1 (Subalgebra.mem_map.2 ⟨⟨u, huE⟩, (Subalgebra.mem_comap _ _ _).2 ?_, hu _ rfl⟩), fun i =>
    hDen.1 (Subalgebra.mem_map.2 ⟨⟨b i, hbE i⟩, (Subalgebra.mem_comap _ _ _).2 ?_, hb i _ rfl⟩)⟩
  · exact le_sup_right (a := A₁) (Algebra.subset_adjoin (Set.mem_insert _ _))
  · exact le_sup_right (a := A₁) (Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨i, rfl⟩))

theorem extension_apply_eq_of_apply_eq {K : IntermediateField k Ω} {u : Ω} {m : ℕ} {b : Fin m → Ω} (Q : adjoinTuple K ![u] →ₐ[k] Ω)
    (Qb : adjoinTuple (adjoinTuple K ![u]) b →ₐ[k] Ω) (hQu : ∀ f : adjoinTuple K ![u], (f : Ω) = u → Q f = u)
    (hQ : ∀ (f : adjoinTuple K ![u]) (f' : adjoinTuple (adjoinTuple K ![u]) b), (f : Ω) = f' → Qb f' = Q f) :
    ∀ f : adjoinTuple (adjoinTuple K ![u]) b, (f : Ω) = u → Qb f = u := fun f hf => by
  have huK : u ∈ adjoinTuple K ![u] := le_sup_right (a := K) (subset_adjoin k _ ⟨0, rfl⟩)
  rw [hQ ⟨u, huK⟩ f hf.symm, hQu _ rfl]

end Desingularization.LogResolution.PushedBall
