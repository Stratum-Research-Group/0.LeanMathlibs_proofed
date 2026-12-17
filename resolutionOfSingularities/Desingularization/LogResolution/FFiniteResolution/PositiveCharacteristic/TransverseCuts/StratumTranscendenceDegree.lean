import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.BoundaryComponents
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.ResidueMapExistence
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.StrataFiniteness
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem mem_closureIdeal_iff {ξ R : Subalgebra k K} (h : R ≤ ξ) {x : K} : x ∈ closureIdeal ξ R ↔ x ∈ R ∧ x ∈ nonUnitsIn ξ :=
  ⟨fun hx => ⟨hx.1, hx.2 h⟩, fun hx => ⟨hx.1, fun _ => hx.2⟩⟩

theorem isEssentiallyFiniteType_of_mem_spec (hB : SubalgebraSpecProperties k) {R ξ : Subalgebra k K} (hR : IsEssentiallyFiniteType R) (hξ : ξ ∈ spec R) : IsEssentiallyFiniteType ξ := by
  obtain ⟨A, h1, h2, h3⟩ := hR
  exact ⟨A, h1, h2, hB.trans h3 hξ⟩

theorem isLocalSubalgebra_of_isEssentiallyFiniteType (hB : SubalgebraSpecProperties k) {R : Subalgebra k K} (hR : IsEssentiallyFiniteType R) : IsLocalSubalgebra R := by
  obtain ⟨A, -, -, h3⟩ := hR
  exact (hB.spec_iff.1 h3).1

theorem exists_isResidueMap (hB : SubalgebraSpecProperties k) {ξ : Subalgebra k K} (hξ : IsLocalSubalgebra ξ) :
    ∃ (K₂ : Type u) (_ : Field K₂) (_ : Algebra k K₂) (ρ : ξ →ₐ[k] K₂), IsResidueMap ξ ρ := by
  have : IsLocalRing ξ := hB.loc_iff.1 hξ
  exact Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.JacobianIffCutOut.exists_isResidueMap hB

theorem eq_of_natCast_add_eq_natCast_add {a b N : ℕ} {x : Cardinal.{u}} (h1 : (N : Cardinal.{u}) = (a : Cardinal.{u}) + x)
    (h2 : (N : Cardinal.{u}) = (b : Cardinal.{u}) + x) : a = b := by
  have hx : x < Cardinal.aleph0 :=
    lt_of_le_of_lt (by rw [h1]; exact le_add_self) (Cardinal.natCast_lt_aleph0 (n := N))
  obtain ⟨t, rfl⟩ := Cardinal.lt_aleph0.1 hx
  have e1 : N = a + t := by exact_mod_cast h1
  have e2 : N = b + t := by exact_mod_cast h2
  omega

theorem trdeg_lt_alephZero_of_isEssentiallyFiniteType {R : Subalgebra k K} (hR : IsEssentiallyFiniteType R) : Algebra.trdeg k K < Cardinal.aleph0 := by
  obtain ⟨A, hfgA, hfr, -⟩ := hR
  have hfg : Algebra.FiniteType k A := (Subalgebra.fg_iff_finiteType A).1 hfgA
  have h1 : Algebra.trdeg k A < Cardinal.aleph0 := trdeg_lt_aleph0_of_finiteType
  haveI : Algebra.IsAlgebraic A K := ⟨fun x => by
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hfr x
    refine ⟨Polynomial.C ⟨b, hb⟩ * Polynomial.X - Polynomial.C ⟨a, ha⟩, ?_, ?_⟩
    · intro h
      have := congrArg (fun p => Polynomial.coeff p 1) h
      simp at this
      exact hb0 (by simpa using congrArg Subtype.val this)
    · simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
      show b * (a / b) - a = 0
      field_simp; ring⟩
  have h2 := trdeg_add_eq k A (A := K)
  rw [trdeg_eq_zero (R := A) (A := K), add_zero] at h2
  rw [← h2]
  exact h1

theorem prod_mem_nonUnitsIn {ζ : Subalgebra k K} {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → K) (hf : ∀ i, f i ∈ ζ)
    (j : ι) (hj : f j ∈ nonUnitsIn ζ) : (∏ i, f i) ∈ nonUnitsIn ζ := by
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ j), mul_comm]
  exact mul_mem_nonUnitsIn (Subalgebra.prod_mem _ fun i _ => hf i) hj

section
variable (hS : RegularParameterProperties k) {R : Subalgebra k K} {πR : Set K} (C : LogCoordinates R πR) (hR : IsEssentiallyFiniteType R) (hsnc : IsSimpleNormalCrossings C)
include hS hR hsnc

theorem baseUnits_mem : ∀ i, (C.e i : K) ∈ R := fun i => ((hS.mem C hR hsnc).1 i).1

theorem exists_mem_spec_closureIdeal_eq_spanIn (A : Finset (Fin C.r)) : ∃ ξ ∈ spec R, closureIdeal ξ R = spanIn R ((fun i => (C.e i : K)) '' (A : Set (Fin C.r))) ∧
    (∀ i, i ∉ A → IsUnitIn ξ (C.e i)) ∧ ∀ (K' : Type u) [Field K'] [Algebra k K'] (ρ : ξ →ₐ[k] K'), IsResidueMap ξ ρ →
      Algebra.trdeg k K = (A.card : ℕ) + Algebra.trdeg k K' := by
  obtain ⟨ξ, hξ, hcl, hu, -, htr⟩ := hS.face C hR hsnc A ∅
  refine ⟨ξ, hξ, ?_, hu, fun K' _ _ ρ hρ => ?_⟩
  · rw [hcl]; simp
  · have := htr K' ρ hρ; simpa using this

theorem trdeg_eq_numMonomials_add_numFreeParams_add_trdeg (hB : SubalgebraSpecProperties k) (K' : Type u) [Field K'] [Algebra k K'] (ρ : R →ₐ[k] K') (hρ : IsResidueMap R ρ) :
    Algebra.trdeg k K = ((C.r + C.c : ℕ) : Cardinal) + Algebra.trdeg k K' := by
  obtain ⟨ξ, hξ, hcl, -, -, htr⟩ := hS.face C hR hsnc Finset.univ Finset.univ
  have hmax := (hS.mem C hR hsnc).2.2.2.1
  have hRl := isLocalSubalgebra_of_isEssentiallyFiniteType hB hR
  have hdom : Dominates ξ R := by
    refine ⟨(hB.spec_iff.1 hξ).2.1, fun x hx => ?_⟩
    have : x ∈ closureIdeal ξ R := by
      rw [hcl]; rw [hmax] at hx; simpa [Set.image_univ] using hx
    exact ((mem_closureIdeal_iff (hB.spec_iff.1 hξ).2.1).1 this).2
  have := eq_of_mem_spec_of_dominates hB hRl hξ hdom
  subst this
  have := htr K' ρ hρ
  simpa using this

theorem exists_components_of_baseUnits_mem_nonUnitsIn (hB : SubalgebraSpecProperties k) {ξ : Subalgebra k K} (hξ : ξ ∈ spec R) {ι : Type*} (g : ι → Fin C.r)
    (hg : Function.Injective g) (hgn : ∀ i, (C.e (g i) : K) ∈ nonUnitsIn ξ) :
    ∃ Z : ι → Subalgebra k K, BoundaryComponents ξ (fun i => (C.e (g i) : K)) Z ∧ ∀ i, Z i ∈ spec R := by
  have hRξ : R ≤ ξ := (hB.spec_iff.1 hξ).2.1
  have hξl : IsLocalSubalgebra ξ := (hB.spec_iff.1 hξ).1
  have hf : ∀ i, ∃ Z ∈ spec R, closureIdeal Z R = spanIn R {(C.e (g i) : K)} ∧ ∀ i', i' ≠ g i → IsUnitIn Z (C.e i') := by
    intro i
    obtain ⟨Z, hZ, hcl, hu, -⟩ := exists_mem_spec_closureIdeal_eq_spanIn hS C hR hsnc {g i}
    refine ⟨Z, hZ, by rw [hcl]; simp, fun i' hi' => hu i' (by simpa using hi')⟩
  choose Z hZ hcl hu using hf
  have hRZ : ∀ i, R ≤ Z i := fun i => (hB.spec_iff.1 (hZ i)).2.1
  have hle : ∀ i, ξ ≤ Z i := by
    intro i
    refine le_of_forall_mem_nonUnitsIn hB hξ (hZ i) fun x hx hn => ?_
    have : x ∈ closureIdeal (Z i) R := (mem_closureIdeal_iff (hRZ i)).2 ⟨hx, hn⟩
    rw [hcl i] at this
    exact mem_nonUnitsIn_of_mem_spanIn hB hξl hRξ this (hgn i)
  refine ⟨Z, ⟨hle, fun i => (hB.spec_iff.1 (hZ i)).1, fun i => (hgn i).1, fun i => ?_, fun i i' hi => ?_,
    fun i x hx hn => ?_⟩, hZ⟩
  · have : (C.e (g i) : K) ∈ closureIdeal (Z i) R := by rw [hcl i]; exact mem_spanIn_of_mem rfl
    exact ((mem_closureIdeal_iff (hRZ i)).1 this).2
  · exact hu i (g i') fun h => hi (hg h)
  · refine mem_spanIn_of_mem_nonUnitsIn hB hξ (hle i) (fun y hy hn' => ?_) hx hn
    rw [← hcl i]; exact (mem_closureIdeal_iff (hRZ i)).2 ⟨hy, hn'⟩
end

theorem mem_nonUnitsIn_iff_subset_of_radicalIn_eq (hB : SubalgebraSpecProperties k) {R ζ : Subalgebra k K} {πR : Set K} {g : K} (hπR : πR ⊆ R)
    (hrad : radicalIn R πR = radicalIn R {g}) (hg : g ∈ R) (hζ : IsLocalSubalgebra ζ) (hRζ : R ≤ ζ) : g ∈ nonUnitsIn ζ ↔ πR ⊆ nonUnitsIn ζ := by
  constructor
  · intro hgn t ht
    have : t ∈ radicalIn R πR := ⟨hπR ht, 1, by rw [pow_one]; exact mem_spanIn_of_mem ht⟩
    rw [hrad] at this
    exact mem_nonUnitsIn_of_mem_radicalIn hB hζ hRζ this hgn
  · intro h
    have : g ∈ radicalIn R {g} := ⟨hg, 1, by rw [pow_one]; exact mem_spanIn_of_mem rfl⟩
    rw [← hrad] at this
    obtain ⟨-, n, hn⟩ := this
    exact mem_nonUnitsIn_of_pow_mem (hRζ hg) (n := n) (spanIn_subset_nonUnitsIn hB hζ h (spanIn_mono hRζ hn))

theorem spanIn_subset_nonUnitsIn_iff (hB : SubalgebraSpecProperties k) {ξ ζ : Subalgebra k K} (hζ : IsLocalSubalgebra ζ) (h : ξ ≤ ζ) {T : Set K} :
    spanIn ξ T ⊆ nonUnitsIn ζ ↔ T ⊆ nonUnitsIn ζ :=
  ⟨fun h' _ ht => h' (mem_spanIn_of_mem ht), fun h' => (spanIn_mono h).trans (spanIn_subset_nonUnitsIn hB hζ h')⟩

theorem numMonomials_eq_card_and_numFreeParams_eq_zero (hB : SubalgebraSpecProperties k) (hS : RegularParameterProperties k) {R : Subalgebra k K} {πR : Set K} (C : LogCoordinates R πR) (hR : IsEssentiallyFiniteType R)
    (hsnc : IsSimpleNormalCrossings C) (A : Finset (Fin C.r)) {ξ : Subalgebra k K} (hξ : ξ ∈ spec R)
    (hcl : closureIdeal ξ R = spanIn R ((fun i => (C.e i : K)) '' (A : Set (Fin C.r)))) (hu : ∀ i, i ∉ A → IsUnitIn ξ (C.e i))
    (htr : ∀ (K' : Type u) [Field K'] [Algebra k K'] (ρ : ξ →ₐ[k] K'), IsResidueMap ξ ρ →
      Algebra.trdeg k K = (A.card : ℕ) + Algebra.trdeg k K')
    {π2 : Set K} (C2 : LogCoordinates ξ π2) (hsnc2 : IsSimpleNormalCrossings C2)
    (hbnd : ∀ ζ, IsLocalSubalgebra ζ → ξ ≤ ζ → ((∏ i, (C.e i : K)) ∈ nonUnitsIn ζ ↔ (∏ j, (C2.e j : K)) ∈ nonUnitsIn ζ)) :
    C2.r = A.card ∧ C2.c = 0 := by
  classical
  have hRξ : R ≤ ξ := (hB.spec_iff.1 hξ).2.1
  have hξl : IsLocalSubalgebra ξ := (hB.spec_iff.1 hξ).1
  have hξE : IsEssentiallyFiniteType ξ := isEssentiallyFiniteType_of_mem_spec hB hR hξ
  have hgn : ∀ i : A, (C.e i.1 : K) ∈ nonUnitsIn ξ := by
    intro i
    have : (C.e i.1 : K) ∈ closureIdeal ξ R := by rw [hcl]; exact mem_spanIn_of_mem ⟨i.1, i.2, rfl⟩
    exact ((mem_closureIdeal_iff hRξ).1 this).2
  obtain ⟨Z, hc1, -⟩ := exists_components_of_baseUnits_mem_nonUnitsIn hS C hR hsnc hB hξ (fun i : A => i.1) Subtype.val_injective hgn
  obtain ⟨Z2, hc2, -⟩ := exists_components_of_baseUnits_mem_nonUnitsIn hS C2 hξE hsnc2 hB (hB.self hξl) id Function.injective_id
    (fun j => (hS.mem C2 hξE hsnc2).1 j)
  have he2 : ∀ j, (C2.e j : K) ∈ ξ := fun j => ((hS.mem C2 hξE hsnc2).1 j).1
  have he : ∀ i, (C.e i : K) ∈ R := baseUnits_mem hS C hR hsnc
  have h1 : ∀ j, ∃ i : A, (C.e i.1 : K) ∈ nonUnitsIn (Z2 j) := by
    intro j
    have hp2 := prod_mem_nonUnitsIn (fun j' => (C2.e j' : K)) (fun j' => hc2.le j (he2 j')) j (hc2.non j)
    have hp1 := (hbnd _ (hc2.loc j) (hc2.le j)).2 hp2
    obtain ⟨i, hi⟩ := exists_mem_nonUnitsIn_of_prod_mem _ (fun i => hc2.le j (hRξ (he i))) hp1
    have hiA : i ∈ A := by
      by_contra h
      exact hi.2 (isUnitIn_of_le (hc2.le j) (hu i h))
    exact ⟨⟨i, hiA⟩, hi⟩
  have h2 : ∀ i : A, ∃ j, (C2.e j : K) ∈ nonUnitsIn (Z i) := by
    intro i
    have hp1 := prod_mem_nonUnitsIn (fun i' => (C.e i' : K)) (fun i' => hc1.le i (hRξ (he i'))) i.1 (hc1.non i)
    have hp2 := (hbnd _ (hc1.loc i) (hc1.le i)).1 hp1
    exact exists_mem_nonUnitsIn_of_prod_mem _ (fun j => hc1.le i (he2 j)) hp2
  obtain ⟨f, -⟩ := exists_equiv_spanIn_singleton_eq hB hc1 hc2 h1 h2
  have hr : C2.r = A.card := by
    have := Fintype.card_congr f
    simpa using this
  obtain ⟨K2, _, _, ρ, hρ⟩ := exists_isResidueMap hB hξl
  have t1 := htr K2 ρ hρ
  have t2 := trdeg_eq_numMonomials_add_numFreeParams_add_trdeg hS C2 hξE hsnc2 hB K2 ρ hρ
  obtain ⟨N, hN⟩ := Cardinal.lt_aleph0.1 (trdeg_lt_alephZero_of_isEssentiallyFiniteType hR)
  rw [hN] at t1 t2
  have := eq_of_natCast_add_eq_natCast_add t1 t2
  omega
end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.StrataFiniteness
