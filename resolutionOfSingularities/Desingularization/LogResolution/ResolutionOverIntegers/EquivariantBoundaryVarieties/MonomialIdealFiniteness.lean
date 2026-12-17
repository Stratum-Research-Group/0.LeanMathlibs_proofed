import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialMembership
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MinimalExponents
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

section
variable {R : Subalgebra k K} {πR : Set K} (C : LogCoordinates R πR)

def monomialIdeal (E : Set (Fin C.r → ℤ)) : Ideal R := Ideal.span {y : R | ∃ a ∈ E, (y : K) = C.monomial a}

theorem map_monomialIdeal {E : Set (Fin C.r → ℤ)} (hE : E ⊆ C.Q) :
    Submodule.map (Algebra.linearMap R K) (monomialIdeal C E) = Submodule.span R (C.monomial '' E) := by
  rw [monomialIdeal, Ideal.span, Submodule.map_span]
  congr 1
  ext y
  constructor
  · rintro ⟨z, ⟨a, ha, hz⟩, rfl⟩
    exact ⟨a, ha, hz.symm⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨⟨C.monomial a, monomial_mem C (hE ha)⟩, ⟨a, ha, rfl⟩, rfl⟩

theorem mem_monomialSpan_iff {E : Set (Fin C.r → ℤ)} (hE : E ⊆ C.Q) (x : R) :
    (x : K) ∈ C.monomialSpan E ↔ x ∈ monomialIdeal C E := by
  unfold LogCoordinates.monomialSpan spanIn
  rw [SetLike.mem_coe, ← map_monomialIdeal C hE, Submodule.mem_map]
  constructor
  · rintro ⟨z, hz, hzx⟩
    have : z = x := Subtype.ext hzx
    exact this ▸ hz
  · intro h
    exact ⟨x, h, rfl⟩

set_option maxHeartbeats 600000 in
theorem finite_monomial_not_mem_maximalIdeal_pow [IsLocalRing R] (N : ℕ) :
    {a | ∃ ha : a ∈ C.Q, (⟨C.monomial a, monomial_mem C ha⟩ : R) ∉ IsLocalRing.maximalIdeal R ^ N}.Finite := by
  classical
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · convert Set.finite_empty using 1
    ext a
    simp
  obtain ⟨s, hs, -⟩ := C.fg.exists_minimal_closure_eq
  let g : (s → Fin N) → (Fin C.r → ℤ) := fun n => ∑ i, ((n i : ℕ)) • (i : Fin C.r → ℤ)
  refine (Set.finite_range g).subset ?_
  rintro a ⟨ha, hlow⟩
  have ha' : a ∈ AddSubmonoid.closure (s : Set (Fin C.r → ℤ)) := hs ▸ ha
  obtain ⟨n, hn⟩ := AddSubmonoid.mem_closure_finset'.1 ha'
  have hmem : ∀ i : s, (i : Fin C.r → ℤ) ∈ C.Q :=
    fun i => hs ▸ AddSubmonoid.subset_closure (Finset.mem_coe.2 i.2)
  have hprod : (⟨C.monomial a, monomial_mem C ha⟩ : R) =
      ∏ i : s, (⟨C.monomial i.1, monomial_mem C (hmem i)⟩ : R) ^ n i := by
    apply Subtype.ext
    simp only [SubmonoidClass.coe_finsetProd, SubmonoidClass.coe_pow]
    rw [hn]
    exact monomial_sum_nsmul C Finset.univ n (fun i => (i : Fin C.r → ℤ))
  have hlt : ∀ i : s, (i : Fin C.r → ℤ) ≠ 0 → n i < N := by
    intro i hi
    by_contra hge
    apply hlow
    rw [hprod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    apply Ideal.mul_mem_right
    exact Ideal.pow_le_pow_right (not_lt.1 hge) (Ideal.pow_mem_pow (monomial_mem_maximalIdeal C (hmem i) hi) _)
  refine ⟨fun i => ⟨if (i : Fin C.r → ℤ) = 0 then 0 else n i, ?_⟩, ?_⟩
  · split_ifs with h
    · exact hN
    · exact hlt i h
  · simp only [g, hn]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with h
    · simp [h]
    · rfl

end
end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MinimalExponents
