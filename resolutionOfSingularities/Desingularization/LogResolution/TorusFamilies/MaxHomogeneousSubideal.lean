import Desingularization.LogResolution.TorusFamilies.PowerWeight
open scoped BigOperators
namespace Desingularization.LogResolution.Torification.HomogeneousLogCoords
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable (i : K →ₐ[k] K') {μ : K'}

noncomputable def muGrading (ht : Transcendental i.fieldRange μ)
    (htop : IntermediateField.adjoin k (Set.range i ∪ {μ}) = ⊤) : Desingularization.LogRegularModels.TorusGrading k K' 1 :=
  WeightGrading.gradingByPowers i μ ht (by rwa [Set.range_const])

theorem mem_muGrading_component_iff (ht : Transcendental i.fieldRange μ)
    (htop : IntermediateField.adjoin k (Set.range i ∪ {μ}) = ⊤) (l : Fin 1 → ℤ) (f : K') :
    f ∈ (muGrading i ht htop).pc l ↔ HasPowerWeight i μ (l 0) f := WeightGrading.mem_weightSubmodule i μ (l 0) f

theorem isHomogeneous_muGrading_iff (ht : Transcendental i.fieldRange μ)
    (htop : IntermediateField.adjoin k (Set.range i ∪ {μ}) = ⊤) (f : K') :
    IsHomogeneous (muGrading i ht htop) f ↔ IsPowerHomogeneous i μ f := by
  constructor
  · rintro ⟨l, hl⟩
    exact ⟨l 0, (mem_muGrading_component_iff i ht htop l f).1 hl⟩
  · rintro ⟨l, hl⟩
    exact ⟨fun _ => l, (mem_muGrading_component_iff i ht htop _ f).2 hl⟩

theorem muGrading_isInvariant (ht : Transcendental i.fieldRange μ)
    (htop : IntermediateField.adjoin k (Set.range i ∪ {μ}) = ⊤) {E : Subalgebra k K'} (hinv : IsPowerInvariant i μ E) :
    (muGrading i ht htop).IsInvariant E := by
  intro x hx
  have := hinv x hx
  refine Submodule.span_le.2 ?_ this
  rintro g ⟨hgE, l, hl⟩
  exact Submodule.mem_iSup_of_mem (fun _ => l) (Submodule.mem_inf.2 ⟨(mem_muGrading_component_iff i ht htop _ g).2 hl, hgE⟩)

variable (μ) (E : Subalgebra k K')

noncomputable def weightSubmodule (n : ℤ) : Submodule k E := (Desingularization.LogResolution.Torification.WeightGrading.weightSubmodule i μ n).comap E.val.toLinearMap

theorem mem_weightSubmodule_iff {n : ℤ} {x : E} : x ∈ weightSubmodule i μ E n ↔ HasPowerWeight i μ n (x : K') := WeightGrading.mem_weightSubmodule i μ n x

theorem weightSubmodule_iSupIndep (ht : Transcendental i.fieldRange μ) : iSupIndep (weightSubmodule i μ E) := by
  intro n
  rw [Submodule.disjoint_def]
  intro x hx hx'
  have h1 : (x : K') ∈ WeightGrading.weightSubmodule i μ n := hx
  have h2 : (x : K') ∈ ⨆ (j) (_ : j ≠ n), WeightGrading.weightSubmodule i μ j := by
    have : Submodule.map E.val.toLinearMap (⨆ (j) (_ : j ≠ n), weightSubmodule i μ E j) ≤
        ⨆ (j) (_ : j ≠ n), WeightGrading.weightSubmodule i μ j := by
      rw [Submodule.map_iSup]
      refine iSup_mono fun j => ?_
      rw [Submodule.map_iSup]
      exact iSup_mono fun _ => Submodule.map_comap_le _ _
    exact this (Submodule.mem_map_of_mem hx')
  have := (Submodule.disjoint_def.1 ((WeightGrading.iSupIndep_weightSubmodule i μ ht) n)) _ h1 h2
  exact Subtype.ext this

theorem iSup_weightSubmodule_eq_top (hinv : IsPowerInvariant i μ E) : iSup (weightSubmodule i μ E) = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨x, hx⟩ -
  have h := hinv x hx
  have key : ∀ y ∈ Submodule.span k {g | g ∈ E ∧ IsPowerHomogeneous i μ g},
      ∃ z : E, (z : K') = y ∧ z ∈ iSup (weightSubmodule i μ E) := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨hyE, l, hl⟩ := hy
      exact ⟨⟨y, hyE⟩, rfl, Submodule.mem_iSup_of_mem l ((mem_weightSubmodule_iff i μ E).2 hl)⟩
    | zero => exact ⟨0, rfl, Submodule.zero_mem _⟩
    | add y y' _ _ h h' =>
      obtain ⟨z, rfl, hz⟩ := h
      obtain ⟨z', rfl, hz'⟩ := h'
      exact ⟨z + z', rfl, Submodule.add_mem _ hz hz'⟩
    | smul a y _ h =>
      obtain ⟨z, rfl, hz⟩ := h
      exact ⟨a • z, rfl, Submodule.smul_mem _ a hz⟩
  obtain ⟨z, hz, hz'⟩ := key x h
  have : z = ⟨x, hx⟩ := Subtype.ext hz
  rw [← this]
  exact hz'

theorem weightSubmodule_isInternal (ht : Transcendental i.fieldRange μ) (hinv : IsPowerInvariant i μ E) :
    DirectSum.IsInternal (weightSubmodule i μ E) :=
  (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2 ⟨weightSubmodule_iSupIndep i μ E ht, iSup_weightSubmodule_eq_top i μ E hinv⟩

noncomputable def gradedRing (ht : Transcendental i.fieldRange μ) (hinv : IsPowerInvariant i μ E) : GradedRing (weightSubmodule i μ E) :=
  { (weightSubmodule_isInternal i μ E ht hinv).chooseDecomposition with
    one_mem := (mem_weightSubmodule_iff i μ E).2 (hasPowerWeight_one i)
    mul_mem := fun _ _ _ _ hx hy => (mem_weightSubmodule_iff i μ E).2
      (hasPowerWeight_mul i (WeightGrading.ne_zero_of_transcendental i μ ht) ((mem_weightSubmodule_iff i μ E).1 hx) ((mem_weightSubmodule_iff i μ E).1 hy)) }

noncomputable def maxHomogeneousSubideal (ht : Transcendental i.fieldRange μ) (hinv : IsPowerInvariant i μ E) (p : Ideal E) : Ideal E :=
  letI := gradedRing i μ E ht hinv
  (Ideal.homogeneousCore (weightSubmodule i μ E) p).toIdeal

variable {i μ E}

theorem maxHomogeneousSubideal_isPrime (ht : Transcendental i.fieldRange μ) (hinv : IsPowerInvariant i μ E) {p : Ideal E} (hp : p.IsPrime) :
    (maxHomogeneousSubideal i μ E ht hinv p).IsPrime := by
  letI := gradedRing i μ E ht hinv
  exact Ideal.IsPrime.homogeneousCore hp

theorem maxHomogeneousSubideal_le (ht : Transcendental i.fieldRange μ) (hinv : IsPowerInvariant i μ E) (p : Ideal E) :
    maxHomogeneousSubideal i μ E ht hinv p ≤ p := by
  letI := gradedRing i μ E ht hinv
  exact Ideal.toIdeal_homogeneousCore_le _ _

theorem mem_maxHomogeneousSubideal (ht : Transcendental i.fieldRange μ) (hinv : IsPowerInvariant i μ E) {p : Ideal E} {x : E}
    (hx : IsPowerHomogeneous i μ (x : K')) (hxp : x ∈ p) : x ∈ maxHomogeneousSubideal i μ E ht hinv p := by
  letI := gradedRing i μ E ht hinv
  obtain ⟨n, hn⟩ := hx
  exact Ideal.mem_homogeneousCore_of_homogeneous_of_mem ⟨n, (mem_weightSubmodule_iff i μ E).2 hn⟩ hxp

theorem maxHomogeneousSubideal_le_span_homogeneous (ht : Transcendental i.fieldRange μ) (hinv : IsPowerInvariant i μ E) (p : Ideal E) :
    maxHomogeneousSubideal i μ E ht hinv p ≤ Ideal.span {x : E | IsPowerHomogeneous i μ (x : K') ∧ x ∈ p} := by
  letI := gradedRing i μ E ht hinv
  show Ideal.span _ ≤ _
  apply Ideal.span_mono
  rintro _ ⟨⟨x, n, hn⟩, hx, rfl⟩
  exact ⟨⟨n, (mem_weightSubmodule_iff i μ E).1 hn⟩, hx⟩

theorem mem_maxHomogeneousSubideal_of_sum_mem (ht : Transcendental i.fieldRange μ) (hinv : IsPowerInvariant i μ E) {p : Ideal E}
    (s : Finset ℤ) (t : ℤ → E) (hts : ∀ n ∈ s, HasPowerWeight i μ n (t n : K'))
    (hsum : ∑ n ∈ s, t n ∈ maxHomogeneousSubideal i μ E ht hinv p) : ∀ n ∈ s, t n ∈ maxHomogeneousSubideal i μ E ht hinv p := by
  letI := gradedRing i μ E ht hinv
  intro m hm
  have hh := (Ideal.homogeneousCore (weightSubmodule i μ E) p).isHomogeneous m hsum
  have e : (DirectSum.decompose (weightSubmodule i μ E) (∑ n ∈ s, t n) m : E) = t m := by
    rw [DirectSum.decompose_sum, DFinsupp.finsetSum_apply, Submodule.coe_sum]
    rw [Finset.sum_eq_single m]
    · exact DirectSum.decompose_of_mem_same _ ((mem_weightSubmodule_iff i μ E).2 (hts m hm))
    · intro b hb hbm
      exact DirectSum.decompose_of_mem_ne _ ((mem_weightSubmodule_iff i μ E).2 (hts b hb)) hbm
    · intro h
      exact absurd hm h
  rw [← e]
  exact hh

end Desingularization.LogResolution.Torification.HomogeneousLogCoords
