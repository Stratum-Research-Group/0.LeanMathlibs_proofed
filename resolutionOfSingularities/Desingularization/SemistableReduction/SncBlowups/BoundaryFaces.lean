import Desingularization.SemistableReduction.SncBlowups.BoundaryComponents
import Desingularization.SemistableReduction.SncBlowups.ResidueFieldEquiv
open scoped BigOperators
namespace Desingularization.SemistableReduction.SingularLocusIdeals.BoundaryStrataProperties
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.Cubes
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem mem_closureIdeal_iff {ξ R : Subalgebra k K} (h : R ≤ ξ) {x : K} : x ∈ closureIdeal ξ R ↔ x ∈ R ∧ x ∈ Desingularization.LogRegularModels.nonUnits ξ :=
  ⟨fun hx => ⟨hx.1, hx.2 h⟩, fun hx => ⟨hx.1, fun _ => hx.2⟩⟩

theorem isEssentiallyFiniteType_of_mem_spec (hB : SubalgebraSpectrumProperties k) {R ξ : Subalgebra k K} (hR : IsEssentiallyFiniteType R) (hξ : ξ ∈ Desingularization.LogRegularModels.spec R) : IsEssentiallyFiniteType ξ := by
  obtain ⟨A, h1, h2, h3⟩ := hR
  exact ⟨A, h1, h2, hB.trans h3 hξ⟩

theorem isLocalSubalgebra_of_isEssentiallyFiniteType (hB : SubalgebraSpectrumProperties k) {R : Subalgebra k K} (hR : IsEssentiallyFiniteType R) : IsLocalSubalgebra R := by
  obtain ⟨A, -, -, h3⟩ := hR
  exact (hB.spec_iff.1 h3).1

theorem exists_isResidueMap (hB : SubalgebraSpectrumProperties k) {ξ : Subalgebra k K} (hξ : IsLocalSubalgebra ξ) :
    ∃ (K₂ : Type u) (_ : Field K₂) (_ : Algebra k K₂) (ρ : ξ →ₐ[k] K₂), IsResidueMap ξ ρ := by
  have : IsLocalRing ξ := hB.loc_iff.1 hξ
  exact Desingularization.SemistableReduction.SingularLocusIdeals.JacobianCriterionIffCut.exists_isResidueMap hB

theorem eq_of_natCast_add_eq_natCast_add {a b N : ℕ} {x : Cardinal.{u}} (h1 : (N : Cardinal.{u}) = (a : Cardinal.{u}) + x)
    (h2 : (N : Cardinal.{u}) = (b : Cardinal.{u}) + x) : a = b := by
  have hx : x < Cardinal.aleph0 :=
    lt_of_le_of_lt (by rw [h1]; exact le_add_self) (Cardinal.natCast_lt_aleph0 (n := N))
  obtain ⟨t, rfl⟩ := Cardinal.lt_aleph0.1 hx
  have e1 : N = a + t := by exact_mod_cast h1
  have e2 : N = b + t := by exact_mod_cast h2
  omega

theorem prod_mem_nonUnits {ζ : Subalgebra k K} {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → K) (hf : ∀ i, f i ∈ ζ)
    (j : ι) (hj : f j ∈ Desingularization.LogRegularModels.nonUnits ζ) : (∏ i, f i) ∈ Desingularization.LogRegularModels.nonUnits ζ := by
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ j), mul_comm]
  exact mul_mem_nonUnits (Subalgebra.prod_mem _ fun i _ => hf i) hj

section
variable (hS : SncLogCoordProperties k) {R : Subalgebra k K} {πR : Set K} (C : Desingularization.LogRegularModels.LogCoordinates R πR) (hR : IsEssentiallyFiniteType R) (hsnc : IsSncLogCoord C)
include hS hR hsnc

theorem monomialBase_mem : ∀ i, (C.e i : K) ∈ R := fun i => ((hS.mem C hR hsnc).1 i).1

theorem exists_face_mem_spec (A : Finset (Fin C.r)) : ∃ ξ ∈ Desingularization.LogRegularModels.spec R, closureIdeal ξ R = Desingularization.LogRegularModels.spanIn R ((fun i => (C.e i : K)) '' (A : Set (Fin C.r))) ∧
    (∀ i, i ∉ A → Desingularization.LogRegularModels.IsUnitIn ξ (C.e i)) ∧ ∀ (K' : Type u) [Field K'] [Algebra k K'] (ρ : ξ →ₐ[k] K'), IsResidueMap ξ ρ →
      Algebra.trdeg k K = (A.card : ℕ) + Algebra.trdeg k K' := by
  obtain ⟨ξ, hξ, hcl, hu, -, htr⟩ := hS.face C hR hsnc A ∅
  refine ⟨ξ, hξ, ?_, hu, fun K' _ _ ρ hρ => ?_⟩
  · rw [hcl]; simp
  · have := htr K' ρ hρ
    simpa using this

theorem trdeg_eq_add_trdeg_of_isResidueMap (hB : SubalgebraSpectrumProperties k) (K' : Type u) [Field K'] [Algebra k K'] (ρ : R →ₐ[k] K') (hρ : IsResidueMap R ρ) :
    Algebra.trdeg k K = ((C.r + C.c : ℕ) : Cardinal) + Algebra.trdeg k K' := by
  obtain ⟨ξ, hξ, hcl, -, -, htr⟩ := hS.face C hR hsnc Finset.univ Finset.univ
  have hmax := (hS.mem C hR hsnc).2.2.2.1
  have hRl := isLocalSubalgebra_of_isEssentiallyFiniteType hB hR
  have hdom : Desingularization.LogRegularModels.Dominates ξ R := by
    refine ⟨(hB.spec_iff.1 hξ).2.1, fun x hx => ?_⟩
    have : x ∈ closureIdeal ξ R := by
      rw [hcl]; rw [hmax] at hx; simpa [Set.image_univ] using hx
    exact ((mem_closureIdeal_iff (hB.spec_iff.1 hξ).2.1).1 this).2
  have := eq_of_mem_spec_of_dominates hB hRl hξ hdom
  subst this
  have := htr K' ρ hρ
  simpa using this

theorem exists_boundaryComponents_mem_spec (hB : SubalgebraSpectrumProperties k) {ξ : Subalgebra k K} (hξ : ξ ∈ Desingularization.LogRegularModels.spec R) {ι : Type*} (g : ι → Fin C.r)
    (hg : Function.Injective g) (hgn : ∀ i, (C.e (g i) : K) ∈ Desingularization.LogRegularModels.nonUnits ξ) :
    ∃ Z : ι → Subalgebra k K, BoundaryComponents ξ (fun i => (C.e (g i) : K)) Z ∧ ∀ i, Z i ∈ Desingularization.LogRegularModels.spec R := by
  have hRξ : R ≤ ξ := (hB.spec_iff.1 hξ).2.1
  have hξl : IsLocalSubalgebra ξ := (hB.spec_iff.1 hξ).1
  have hf : ∀ i, ∃ Z ∈ Desingularization.LogRegularModels.spec R, closureIdeal Z R = Desingularization.LogRegularModels.spanIn R {(C.e (g i) : K)} ∧ ∀ i', i' ≠ g i → Desingularization.LogRegularModels.IsUnitIn Z (C.e i') := by
    intro i
    obtain ⟨Z, hZ, hcl, hu, -⟩ := exists_face_mem_spec hS C hR hsnc {g i}
    refine ⟨Z, hZ, by rw [hcl]; simp, fun i' hi' => hu i' (by simpa using hi')⟩
  choose Z hZ hcl hu using hf
  have hRZ : ∀ i, R ≤ Z i := fun i => (hB.spec_iff.1 (hZ i)).2.1
  have hle : ∀ i, ξ ≤ Z i := by
    intro i
    refine le_of_forall_mem_nonUnits hB hξ (hZ i) fun x hx hn => ?_
    have : x ∈ closureIdeal (Z i) R := (mem_closureIdeal_iff (hRZ i)).2 ⟨hx, hn⟩
    rw [hcl i] at this
    exact mem_nonUnits_of_mem_spanIn_singleton hB hξl hRξ this (hgn i)
  refine ⟨Z, ⟨hle, fun i => (hB.spec_iff.1 (hZ i)).1, fun i => (hgn i).1, fun i => ?_, fun i i' hi => ?_,
    fun i x hx hn => ?_⟩, hZ⟩
  · have : (C.e (g i) : K) ∈ closureIdeal (Z i) R := by rw [hcl i]; exact mem_spanIn_of_mem rfl
    exact ((mem_closureIdeal_iff (hRZ i)).1 this).2
  · exact hu i (g i') fun h => hi (hg h)
  · refine mem_spanIn_of_mem_nonUnits_of_le hB hξ (hle i) (fun y hy hn' => ?_) hx hn
    rw [← hcl i]
    exact (mem_closureIdeal_iff (hRZ i)).2 ⟨hy, hn'⟩
end

theorem mem_nonUnits_iff_subset_of_radical_eq (hB : SubalgebraSpectrumProperties k) {R ζ : Subalgebra k K} {πR : Set K} {g : K} (hπR : πR ⊆ R)
    (hrad : Desingularization.LogRegularModels.radical R πR = Desingularization.LogRegularModels.radical R {g}) (hg : g ∈ R) (hζ : IsLocalSubalgebra ζ) (hRζ : R ≤ ζ) : g ∈ Desingularization.LogRegularModels.nonUnits ζ ↔ πR ⊆ Desingularization.LogRegularModels.nonUnits ζ := by
  constructor
  · intro hgn t ht
    have : t ∈ Desingularization.LogRegularModels.radical R πR := ⟨hπR ht, 1, by rw [pow_one]; exact mem_spanIn_of_mem ht⟩
    rw [hrad] at this
    exact mem_nonUnits_of_mem_radical hB hζ hRζ this hgn
  · intro h
    have : g ∈ Desingularization.LogRegularModels.radical R {g} := ⟨hg, 1, by rw [pow_one]; exact mem_spanIn_of_mem rfl⟩
    rw [← hrad] at this
    obtain ⟨-, n, hn⟩ := this
    exact mem_nonUnits_of_pow_mem (hRζ hg) (n := n) (spanIn_subset_nonUnits hB hζ h (spanIn_subset_spanIn_of_le hRζ hn))

theorem spanIn_subset_nonUnits_iff (hB : SubalgebraSpectrumProperties k) {ξ ζ : Subalgebra k K} (hζ : IsLocalSubalgebra ζ) (h : ξ ≤ ζ) {T : Set K} :
    Desingularization.LogRegularModels.spanIn ξ T ⊆ Desingularization.LogRegularModels.nonUnits ζ ↔ T ⊆ Desingularization.LogRegularModels.nonUnits ζ :=
  ⟨fun h' _ ht => h' (mem_spanIn_of_mem ht), fun h' => (spanIn_subset_spanIn_of_le h).trans (spanIn_subset_nonUnits hB hζ h')⟩

theorem latticeRank_eq_card_and_numFreeParams_eq_zero_of_face (hB : SubalgebraSpectrumProperties k) (hS : SncLogCoordProperties k) {R : Subalgebra k K} {πR : Set K} (C : Desingularization.LogRegularModels.LogCoordinates R πR) (hR : IsEssentiallyFiniteType R)
    (hsnc : IsSncLogCoord C) (A : Finset (Fin C.r)) {ξ : Subalgebra k K} (hξ : ξ ∈ Desingularization.LogRegularModels.spec R)
    (hcl : closureIdeal ξ R = Desingularization.LogRegularModels.spanIn R ((fun i => (C.e i : K)) '' (A : Set (Fin C.r)))) (hu : ∀ i, i ∉ A → Desingularization.LogRegularModels.IsUnitIn ξ (C.e i))
    (htr : ∀ (K' : Type u) [Field K'] [Algebra k K'] (ρ : ξ →ₐ[k] K'), IsResidueMap ξ ρ →
      Algebra.trdeg k K = (A.card : ℕ) + Algebra.trdeg k K')
    {π2 : Set K} (C2 : Desingularization.LogRegularModels.LogCoordinates ξ π2) (hsnc2 : IsSncLogCoord C2)
    (hbnd : ∀ ζ, IsLocalSubalgebra ζ → ξ ≤ ζ → ((∏ i, (C.e i : K)) ∈ Desingularization.LogRegularModels.nonUnits ζ ↔ (∏ j, (C2.e j : K)) ∈ Desingularization.LogRegularModels.nonUnits ζ)) :
    C2.r = A.card ∧ C2.c = 0 := by
  classical
  have hRξ : R ≤ ξ := (hB.spec_iff.1 hξ).2.1
  have hξl : IsLocalSubalgebra ξ := (hB.spec_iff.1 hξ).1
  have hξE : IsEssentiallyFiniteType ξ := isEssentiallyFiniteType_of_mem_spec hB hR hξ
  have hgn : ∀ i : A, (C.e i.1 : K) ∈ Desingularization.LogRegularModels.nonUnits ξ := by
    intro i
    have : (C.e i.1 : K) ∈ closureIdeal ξ R := by rw [hcl]; exact mem_spanIn_of_mem ⟨i.1, i.2, rfl⟩
    exact ((mem_closureIdeal_iff hRξ).1 this).2
  obtain ⟨Z, hc1, -⟩ := exists_boundaryComponents_mem_spec hS C hR hsnc hB hξ (fun i : A => i.1) Subtype.val_injective hgn
  obtain ⟨Z2, hc2, -⟩ := exists_boundaryComponents_mem_spec hS C2 hξE hsnc2 hB (hB.self hξl) id Function.injective_id
    (fun j => (hS.mem C2 hξE hsnc2).1 j)
  have he2 : ∀ j, (C2.e j : K) ∈ ξ := fun j => ((hS.mem C2 hξE hsnc2).1 j).1
  have he : ∀ i, (C.e i : K) ∈ R := monomialBase_mem hS C hR hsnc
  have h1 : ∀ j, ∃ i : A, (C.e i.1 : K) ∈ Desingularization.LogRegularModels.nonUnits (Z2 j) := by
    intro j
    have hp2 := prod_mem_nonUnits (fun j' => (C2.e j' : K)) (fun j' => hc2.le j (he2 j')) j (hc2.non j)
    have hp1 := (hbnd _ (hc2.loc j) (hc2.le j)).2 hp2
    obtain ⟨i, hi⟩ := exists_mem_nonUnits_of_prod_mem _ (fun i => hc2.le j (hRξ (he i))) hp1
    have hiA : i ∈ A := by
      by_contra h
      exact hi.2 (isUnitIn_of_le (hc2.le j) (hu i h))
    exact ⟨⟨i, hiA⟩, hi⟩
  have h2 : ∀ i : A, ∃ j, (C2.e j : K) ∈ Desingularization.LogRegularModels.nonUnits (Z i) := by
    intro i
    have hp1 := prod_mem_nonUnits (fun i' => (C.e i' : K)) (fun i' => hc1.le i (hRξ (he i'))) i.1 (hc1.non i)
    have hp2 := (hbnd _ (hc1.loc i) (hc1.le i)).1 hp1
    exact exists_mem_nonUnits_of_prod_mem _ (fun j => hc1.le i (he2 j)) hp2
  obtain ⟨f, -⟩ := exists_equiv_spanIn_eq_of_boundaryComponents hB hc1 hc2 h1 h2
  have hr : C2.r = A.card := by
    have := Fintype.card_congr f
    simpa using this
  obtain ⟨K2, _, _, ρ, hρ⟩ := exists_isResidueMap hB hξl
  have t1 := htr K2 ρ hρ
  have t2 := trdeg_eq_add_trdeg_of_isResidueMap hS C2 hξE hsnc2 hB K2 ρ hρ
  rw [C.dim] at t1 t2
  have := eq_of_natCast_add_eq_natCast_add t1 t2
  omega
end Desingularization.SemistableReduction.SingularLocusIdeals.BoundaryStrataProperties
