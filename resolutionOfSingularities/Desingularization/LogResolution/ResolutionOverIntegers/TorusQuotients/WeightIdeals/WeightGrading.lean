import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.WeightSubmodules
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u
variable {k K' K'' : Type u} [CommRing k] [Field K'] [Algebra k K'] [Field K''] [Algebra k K''] [Algebra K' K'']
  [IsScalarTower k K' K'']

theorem one_mem_weightSubmodule_zero (T : K'') (E : Subalgebra k K'') : (1 : E) ∈ weightSubmodule (K' := K') T E 0 :=
  ⟨1, by simp⟩

theorem mul_mem_weightSubmodule (T : K'') (E : Subalgebra k K'') {i j : ℤ} {a b : E} (ha : a ∈ weightSubmodule (K' := K') T E i)
    (hb : b ∈ weightSubmodule (K' := K') T E j) (hT : T ≠ 0) : a * b ∈ weightSubmodule (K' := K') T E (i + j) := by
  obtain ⟨g, hg⟩ := ha
  obtain ⟨g', hg'⟩ := hb
  refine ⟨g * g', ?_⟩
  change (a : K'') * b = _
  rw [hg, hg', map_mul, zpow_add₀ hT]
  ring

open Classical in
theorem isInternal_weightSubmodule {T : K''} (E : Subalgebra k K'') (ht : Transcendental K' T) (hinv : IsWeightInvariant (K' := K') T E) :
    DirectSum.IsInternal (weightSubmodule (K' := K') T E) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    have hx' : ∑ l ∈ x.support, ((x l : E) : K'') = 0 := by
      rw [DirectSum.coeAddMonoidHom_eq_dfinsuppSum] at hx
      have := congrArg (fun z : E => (z : K'')) hx
      simpa [DFinsupp.sum] using this
    have hg : ∀ l, ∃ g : K', ((x l : E) : K'') = algebraMap K' K'' g * T ^ l := fun l => (x l).2
    choose g hg using hg
    have hsum : ∑ l ∈ x.support, algebraMap K' K'' (g l) * T ^ l = 0 := by
      rw [← hx']; exact Finset.sum_congr rfl fun l _ => (hg l).symm
    have h0 := eq_zero_of_sum_mul_zpow_eq_zero ht _ g hsum
    ext l
    by_cases hl : l ∈ x.support
    · have : ((x l : E) : K'') = 0 := by rw [hg l, h0 l hl]; simp
      simp only [DirectSum.zero_apply, ZeroMemClass.coe_zero]
      exact_mod_cast this
    · rw [DFinsupp.notMem_support_iff] at hl
      rw [hl]; rfl
  · intro y
    let N : Submodule k K'' :=
      (LinearMap.range (DirectSum.coeLinearMap (weightSubmodule (K' := K') T E))).map E.val.toLinearMap
    have hle : Submodule.span k {g | g ∈ E ∧ ∃ l, HasWeight (K' := K') T l g} ≤ N := by
      rw [Submodule.span_le]
      rintro z ⟨hz, l, hl⟩
      refine ⟨⟨z, hz⟩, ⟨DirectSum.of (fun i => weightSubmodule (K' := K') T E i) l ⟨⟨z, hz⟩, hl⟩, ?_⟩, rfl⟩
      rw [DirectSum.coeLinearMap_of]
    obtain ⟨z, ⟨a, ha⟩, hz⟩ := hle (hinv y y.2)
    refine ⟨a, ?_⟩
    apply Subtype.ext
    rw [← hz, ← ha]
    rfl

noncomputable def gradedRing {T : K''} (E : Subalgebra k K'') (ht : Transcendental K' T)
    (hinv : IsWeightInvariant (K' := K') T E) : GradedRing (weightSubmodule (K' := K') T E) :=
  { (isInternal_weightSubmodule E ht hinv).chooseDecomposition with
    one_mem := one_mem_weightSubmodule_zero T E
    mul_mem := fun _ _ _ _ ha hb => mul_mem_weightSubmodule T E ha hb (ne_zero_of_transcendental ht) }

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates
