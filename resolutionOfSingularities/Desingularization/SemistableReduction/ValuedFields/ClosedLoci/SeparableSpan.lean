import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.HenselSequence
universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.LocalBoundedness

theorem span_eq_top_of_isSeparable {H : Type u} [Field H] {p : ℕ} [Fact p.Prime] [CharP H p] (K : Subfield H)
    (A : IntermediateField K H) [FiniteDimensional K A] [Algebra.IsSeparable K A] {j : ℕ}
    (u : Fin j → K)
    (hu : ∀ y : K, ∃ a : (Fin j → Fin p) → K, y = ∑ I, (∏ m, u m ^ (I m : ℕ)) * a I ^ p) :
    ∀ z : A, ∃ c : (Fin j → Fin p) → A,
      z = ∑ I, (∏ m, (algebraMap K A (u m)) ^ (I m : ℕ)) * c I ^ p := by
  intro z
  have hK : CharP K p := (algebraMap K H).charP (algebraMap K H).injective p
  have hA : CharP A p := (algebraMap A H).charP (algebraMap A H).injective p
  have : ExpChar K p := ExpChar.prime (Fact.out)
  let b := Module.finBasis K A
  have hspan := Field.span_map_pow_expChar_pow_eq_top_of_isSeparable (F := K) (E := A) p 1
    b.span_eq
  have hz : z ∈ Submodule.span K (Set.range fun i => b i ^ p ^ 1) := by
    rw [hspan]
    trivial
  obtain ⟨h, hh⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hz
  choose a ha using fun k => hu (h k)
  refine ⟨fun I => ∑ k, algebraMap K A (a k I) * b k, ?_⟩
  have hpow : ∀ I, (∑ k, algebraMap K A (a k I) * b k) ^ p
      = ∑ k, algebraMap K A (a k I ^ p) * b k ^ p := by
    intro I
    rw [sum_pow_char]
    simp [mul_pow, map_pow]
  simp_rw [hpow, Finset.mul_sum]
  rw [Finset.sum_comm, ← hh]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Algebra.smul_def, ha k, map_sum, Finset.sum_mul, pow_one]
  refine Finset.sum_congr rfl fun I _ => ?_
  simp only [map_mul, map_prod, map_pow]
  ring

end Desingularization.SemistableReduction.RegularModels.HullDynamics.LocalBoundedness
