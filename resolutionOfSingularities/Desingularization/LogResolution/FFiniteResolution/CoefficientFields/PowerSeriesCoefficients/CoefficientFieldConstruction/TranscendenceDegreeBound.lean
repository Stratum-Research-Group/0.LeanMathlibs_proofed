import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.StableConvergentModels
open scoped Cardinal

universe u
namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.CoefficientFields

theorem trdeg_lt_alephZero_of_essFiniteType (k K : Type u) [Field k] [Field K] [Algebra k K] [Algebra.EssFiniteType k K] :
    Algebra.trdeg k K < ℵ₀ := by
  haveI : Algebra.IsAlgebraic (Algebra.EssFiniteType.subalgebra k K) K :=
    IsLocalization.isAlgebraic K (Algebra.EssFiniteType.submonoid k K)
  refine lt_of_le_of_lt (Algebra.IsAlgebraic.trdeg_le_cardinalMk k
    ((Algebra.EssFiniteType.finset k K : Finset K) : Set K) (alg := this)) ?_
  exact Cardinal.lt_aleph0_of_finite _

theorem trdeg_lt_of_algebraicIndependent_lift {k K k' K' : Type u} [Field k] [Field K] [Algebra k K] [Field k'] [Field K'] [Algebra k' K']
    [Algebra.EssFiniteType k K]
    (hK1 : ∀ (n : ℕ) (x : Fin n → K'), AlgebraicIndependent k' x → ∃ y : Option (Fin n) → K, AlgebraicIndependent k y) :
    Algebra.trdeg k' K' < Algebra.trdeg k K := by
  obtain ⟨N, hN⟩ := Cardinal.lt_aleph0.1 (trdeg_lt_alephZero_of_essFiniteType k K)
  by_contra hge
  rw [not_lt, hN] at hge
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis k' K'
  rw [← ht.cardinalMk_eq_trdeg] at hge
  obtain ⟨f⟩ : Nonempty (Fin N ↪ t) := by
    rw [← Cardinal.lift_mk_le']
    simpa using hge
  obtain ⟨y, hy⟩ := hK1 N (fun i => (f i : K')) (ht.1.comp _ f.injective)
  have h1 := hy.lift_cardinalMk_le_trdeg
  rw [hN] at h1
  simp at h1

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.CoefficientFields
