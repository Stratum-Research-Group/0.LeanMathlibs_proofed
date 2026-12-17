import Desingularization.FunctorialResolution.GroupoidSmoothness.EtaleChartConditions
universe u

namespace Desingularization.FunctorialResolution.GroupoidSmoothness

theorem pow_mem_adjoin_pow_image (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    {B : Type u} [CommRing B] [Algebra k B] (s : Set B) (e : ℕ) {x : B}
    (hx : x ∈ Algebra.adjoin k s) :
    x ^ (p ^ e) ∈ Algebra.adjoin k ((fun y : B => y ^ (p ^ e)) '' s) := by
  rcases subsingleton_or_nontrivial B with hB | hB
  · rw [Subsingleton.elim (x ^ (p ^ e)) 1]
    exact one_mem _
  haveI : CharP B p := charP_of_injective_algebraMap (algebraMap k B).injective p
  induction hx using Algebra.adjoin_induction with
  | mem y hy => exact Algebra.subset_adjoin ⟨y, hy, rfl⟩
  | algebraMap r =>
    rw [← map_pow]
    exact Subalgebra.algebraMap_mem _ _
  | add y z _ _ hy hz =>
    rw [add_pow_char_pow]
    exact add_mem hy hz
  | mul y z _ _ hy hz =>
    rw [mul_pow]
    exact mul_mem hy hz

theorem finiteType_powerSubalgebra (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p]
    {A : Type u} [CommRing A] [Algebra k A] [Algebra.FiniteType k A] (IS : Ideal A) (e : ℕ) :
    Algebra.FiniteType k (powerSubalgebra k IS (p ^ e)) := by
  classical
  have hQ : Algebra.FiniteType k (A ⧸ IS) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k IS) (Ideal.Quotient.mkₐ_surjective k IS)
  obtain ⟨t, ht⟩ := hQ.out
  rw [← Subalgebra.fg_iff_finiteType]
  refine ⟨t.image (fun y => y ^ (p ^ e)), ?_⟩
  unfold powerSubalgebra
  rw [Finset.coe_image]
  apply le_antisymm
  · apply Algebra.adjoin_le
    rintro _ ⟨y, -, rfl⟩
    exact Algebra.subset_adjoin ⟨y, rfl⟩
  · apply Algebra.adjoin_le
    rintro _ ⟨y, rfl⟩
    exact pow_mem_adjoin_pow_image k p (t : Set (A ⧸ IS)) e (by rw [ht]; trivial)

end Desingularization.FunctorialResolution.GroupoidSmoothness
