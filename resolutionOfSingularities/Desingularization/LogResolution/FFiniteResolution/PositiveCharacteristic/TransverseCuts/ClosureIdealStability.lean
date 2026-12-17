import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.StratumLogCoordinates
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.StrataFiniteness
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

section
variable {k : Type u} [Field k]

theorem isStrictlyStable_and_isStable_closureIdeal (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hS : RegularParameterProperties k) (hSt : StrictlyStableIdealProperties k) (A : LocalizedFrame k)
    {φ : IdealSheaf k A.K} {N : ℕ} {E : Fin N → IdealSheaf k A.K} (hP : IsBoundaryComponentIdeals A φ E) {ξ : Subalgebra k A.K} {r : ℕ}
    (hξ : IsStratumGenericPoint A φ ξ r) (hr : 0 < r) : IsStrictlyStable A.c (closureIdeal ξ) ∧ A.IsStable (closureIdeal ξ) := by
  obtain ⟨C, β, hsnc, hc, hCr, hE, -⟩ := exists_logCoordinates_of_isStratumGenericPoint hB hV hI hS A hP hξ
  have hξX := hξ.1
  have hξE := isEssentiallyFiniteType_of_mem_space hV A hξX
  have hξl := isLocalSubalgebra_of_isEssentiallyFiniteType hB hξE
  obtain ⟨-, s2, -, -, -, s6, -, s8, s9, -⟩ := hSt A
  have hJs : IsStrictlyStable A.c (sumIdeal (fun i : Fin C.r => radicalIdeal (E (β i)))) :=
    s6 C.r _ (fun i => (s2 _ (hP.st (β i))).2.2)
  have heN : ∀ i, (C.e i : A.K) ∈ nonUnitsIn ξ := (hS.mem C hξE hsnc).1
  have hU : (⋃ i, radicalIdeal (E (β i)) ξ) ⊆ nonUnitsIn ξ := by
    intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hx
    obtain ⟨hxξ, n, hn⟩ := hi
    rw [hE i] at hn
    exact mem_nonUnitsIn_of_pow_mem hxξ (spanIn_subset_nonUnitsIn hB hξl (spanIn_subset_nonUnitsIn hB hξl (by rintro _ rfl; exact heN i)) hn)
  have hJξ : sumIdeal (fun i : Fin C.r => radicalIdeal (E (β i))) ξ ⊆ nonUnitsIn ξ := spanIn_subset_nonUnitsIn hB hξl hU
  have hrad : radicalIn ξ (sumIdeal (fun i : Fin C.r => radicalIdeal (E (β i))) ξ) = nonUnitsIn ξ := by
    ext x; constructor
    · rintro ⟨hx, n, hn⟩; exact mem_nonUnitsIn_of_pow_mem hx (spanIn_subset_nonUnitsIn hB hξl hJξ hn)
    · intro hx
      have hxξ := hx.1
      rw [nonUnitsIn_eq_spanIn_baseUnits_of_numFreeParams_eq_zero hS C hξE hsnc hc] at hx
      have hxs : x ∈ sumIdeal (fun i : Fin C.r => radicalIdeal (E (β i))) ξ := by
        refine (Submodule.span_mono ?_ : Submodule.span ξ _ ≤ Submodule.span ξ _) hx
        rintro _ ⟨i, rfl⟩
        refine Set.mem_iUnion.2 ⟨i, ?_⟩
        show (C.e i : A.K) ∈ radicalIn ξ (E (β i) ξ)
        rw [hE i]; exact ⟨(heN i).1, 1, by rw [pow_one]; exact mem_spanIn_of_mem (mem_spanIn_of_mem rfl)⟩
      exact ⟨hxξ, 1, by rw [pow_one]; exact mem_spanIn_of_mem hxs⟩
  have hsst := s8 ξ hξX _ hJs (fun x hx => (hJξ hx).1) hrad
  refine ⟨hsst, s9 ξ hξX hsst fun h1 => ?_⟩
  exact (boundaryIdeal_subset_nonUnitsIn hB hV hI hS A hξX C hsnc ⟨0, by omega⟩ h1).2 (isUnitIn_one ξ)
end
end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.StrataFiniteness
