import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.BaseUnitsEquiv
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.StrataFiniteness
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem spanIn_subset {R : Subalgebra k K} {T : Set K} (hT : T ⊆ R) : spanIn R T ⊆ R := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact hT hx
  | zero => exact R.zero_mem
  | add x x' _ _ h1 h2 => exact R.add_mem h1 h2
  | smul a x _ h1 => exact R.mul_mem a.2 h1

theorem closureIdeal_self (ξ : Subalgebra k K) : closureIdeal ξ ξ = nonUnitsIn ξ := by
  ext f; rw [mem_closureIdeal_iff le_rfl]; exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

section
variable {k : Type u} [Field k]

theorem exists_logCoordinates_of_isStratumGenericPoint (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hS : RegularParameterProperties k) (A : LocalizedFrame k) {φ : IdealSheaf k A.K} {N : ℕ}
    {E : Fin N → IdealSheaf k A.K} (hP : IsBoundaryComponentIdeals A φ E) {ξ : Subalgebra k A.K} {r : ℕ} (hξ : IsStratumGenericPoint A φ ξ r) :
    ∃ (C : LogCoordinates ξ (A.F.π ξ)) (β : Fin C.r ↪ Fin N), IsSimpleNormalCrossings C ∧ C.c = 0 ∧ C.r = r ∧
      (∀ i, E (β i) ξ = spanIn ξ {(C.e i : A.K)}) ∧ ∀ l, l ∉ Set.range β → (1 : A.K) ∈ E l ξ := by
  obtain ⟨hξX, h1, C', hsnc', hc', hr'⟩ := hξ
  obtain ⟨C, β, hsnc, hE, hE1⟩ := hP.loc ξ hξX h1
  have hξE := isEssentiallyFiniteType_of_mem_space hV A hξX
  have hξl := isLocalSubalgebra_of_isEssentiallyFiniteType hB hξE
  have hξs : ξ ∈ spec ξ := hB.self hξl
  have hcl : closureIdeal ξ ξ = spanIn ξ ((fun i => (C'.e i : A.K)) '' ((Finset.univ : Finset (Fin C'.r)) : Set (Fin C'.r))) := by
    rw [closureIdeal_self, nonUnitsIn_eq_spanIn_baseUnits_of_numFreeParams_eq_zero hS C' hξE hsnc' hc', Finset.coe_univ, Set.image_univ]
  have htr : ∀ (K' : Type u) [Field K'] [Algebra k K'] (ρ : ξ →ₐ[k] K'), IsResidueMap ξ ρ →
      Algebra.trdeg k A.K = ((Finset.univ : Finset (Fin C'.r)).card : ℕ) + Algebra.trdeg k K' := by
    intro K' _ _ ρ hρ
    have := trdeg_eq_numMonomials_add_numFreeParams_add_trdeg hS C' hξE hsnc' hB K' ρ hρ
    rw [hc', Nat.add_zero] at this
    simpa using this
  have hbnd : ∀ ζ, IsLocalSubalgebra ζ → ξ ≤ ζ → ((∏ i, (C'.e i : A.K)) ∈ nonUnitsIn ζ ↔ (∏ j, (C.e j : A.K)) ∈ nonUnitsIn ζ) := by
    intro ζ hζ hξζ
    rw [prod_baseUnits_mem_nonUnitsIn_iff_boundaryIdeal_subset hB hV hI hS A hξX hξs C' hsnc' hζ hξζ, prod_baseUnits_mem_nonUnitsIn_iff_boundaryIdeal_subset hB hV hI hS A hξX hξs C hsnc hζ hξζ]
  obtain ⟨hr, hc⟩ := numMonomials_eq_card_and_numFreeParams_eq_zero hB hS C' hξE hsnc' Finset.univ hξs hcl (fun i hi => absurd (Finset.mem_univ i) hi)
    htr C hsnc hbnd
  refine ⟨C, β, hsnc, hc, by rw [hr, Finset.card_univ, Fintype.card_fin, hr'], hE, hE1⟩

theorem ne_top_of_logCoordinates (hS : RegularParameterProperties k) (hV : VarietyProperties k) (A : LocalizedFrame k) {ξ : Subalgebra k A.K} (hξX : ξ ∈ A.space)
    (C : LogCoordinates ξ (A.F.π ξ)) (hsnc : IsSimpleNormalCrossings C) (i : Fin C.r) : ξ ≠ ⊤ := by
  rintro rfl
  have := (hS.mem C (isEssentiallyFiniteType_of_mem_space hV A hξX) hsnc).1 i
  exact this.2 ⟨trivial, Units.ne_zero _, trivial⟩

theorem baseUnits_mem_monomials (hS : RegularParameterProperties k) {K : Type u} [Field K] [Algebra k K] {π : IdealSheaf k K} {R : Subalgebra k K}
    (C : LogCoordinates R (π R)) (hR : IsEssentiallyFiniteType R) (hsnc : IsSimpleNormalCrossings C) (hπR : π R ⊆ R) (i : Fin C.r) :
    (C.e i : K) ∈ monomials π R := by
  classical
  refine ⟨baseUnits_mem hS C hR hsnc i, Units.ne_zero _, fun t ht => ?_⟩
  have : t ∈ radicalIn R (π R) := ⟨hπR ht, 1, by rw [pow_one]; exact mem_spanIn_of_mem ht⟩
  rw [(hS.mem C hR hsnc).2.2.2.2] at this
  obtain ⟨htR, n, hn⟩ := this
  refine ⟨htR, n, spanIn_singleton_subset ?_ hn⟩
  rw [← Finset.mul_prod_erase Finset.univ (fun j => (C.e j : K)) (Finset.mem_univ i), mul_comm]
  exact mem_spanIn_singleton.2 ⟨_, Subalgebra.prod_mem _ fun j _ => baseUnits_mem hS C hR hsnc j, rfl⟩

theorem isMonomialIdeal_closureIdeal (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hS : RegularParameterProperties k) (A : LocalizedFrame k) {ξ : Subalgebra k A.K}
    (hξX : ξ ∈ A.space) (C2 : LogCoordinates ξ (A.F.π ξ)) (hsnc2 : IsSimpleNormalCrossings C2) (hc2 : C2.c = 0) {R : Subalgebra k A.K}
    (hR : R ∈ A.space) (hsR : IsSimpleNormalCrossingsAt A.F.π R) : IsMonomialIdeal A.F.π (closureIdeal ξ) R := by
  classical
  obtain ⟨C, hsnc⟩ := hsR
  have hπR := subset_of_isCoherentIdeal hV hI A A.F.idl hR
  unfold IsMonomialIdeal
  by_cases hRξ : R ≤ ξ
  · obtain ⟨-, -, hcl⟩ := exists_equiv_baseUnits_of_le hB hV hI hS A hR C hsnc hξX C2 hsnc2 hc2 hRξ
      (Finset.univ.filter (fun i => (C.e i : A.K) ∈ nonUnitsIn ξ)) (fun i => by simp)
    rw [hcl]
    apply Set.Subset.antisymm
    · refine Submodule.span_mono ?_
      rintro _ ⟨i, hi, rfl⟩
      exact ⟨mem_spanIn_of_mem ⟨i, hi, rfl⟩, baseUnits_mem_monomials hS C (isEssentiallyFiniteType_of_mem_space hV A hR) hsnc hπR i⟩
    · intro x hx
      have : Submodule.span R (spanIn R ((fun i => (C.e i : A.K)) ''
          ((Finset.univ.filter (fun i => (C.e i : A.K) ∈ nonUnitsIn ξ) : Finset (Fin C.r)) : Set (Fin C.r))) ∩
          monomials A.F.π R) ≤ _ := Submodule.span_le.2 (fun y hy => hy.1)
      exact this hx
  · have hcl : closureIdeal ξ R = (R : Set A.K) := by
      ext x; exact ⟨fun h => h.1, fun h => ⟨h, fun h' => absurd h' hRξ⟩⟩
    rw [hcl]
    apply Set.Subset.antisymm
    · intro x hx
      have h1 : (1 : A.K) ∈ (R : Set A.K) ∩ monomials A.F.π R :=
        ⟨R.one_mem, R.one_mem, one_ne_zero, fun t ht => ⟨hπR ht, 1, by
          rw [pow_one]; exact mem_spanIn_singleton.2 ⟨t, hπR ht, (mul_one t).symm⟩⟩⟩
      have := mul_mem_spanIn hx (mem_spanIn_of_mem (R := R) h1)
      rwa [mul_one] at this
    · exact spanIn_subset fun y hy => hy.1
end
end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.StrataFiniteness
