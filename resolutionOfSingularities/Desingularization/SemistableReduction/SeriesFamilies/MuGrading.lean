import Desingularization.SemistableReduction.SeriesFamilies.MuWeight
open scoped BigOperators
namespace Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable (i : K →ₐ[k] K') {μ : K'}

noncomputable def muGrading (ht : Transcendental i.fieldRange μ)
    (htop : IntermediateField.adjoin k (Set.range i ∪ {μ}) = ⊤) : Desingularization.LogRegularModels.TorusGrading k K' 1 :=
  WeightGrading.powGrading i μ ht (by rwa [Set.range_const])

theorem mem_muGrading_component_iff (ht : Transcendental i.fieldRange μ)
    (htop : IntermediateField.adjoin k (Set.range i ∪ {μ}) = ⊤) (l : Fin 1 → ℤ) (f : K') :
    f ∈ (muGrading i ht htop).pc l ↔ HasMuWeight i μ (l 0) f := WeightGrading.mem_weightPiece i μ (l 0) f

theorem isHomogeneous_muGrading_iff (ht : Transcendental i.fieldRange μ)
    (htop : IntermediateField.adjoin k (Set.range i ∪ {μ}) = ⊤) (f : K') :
    IsHomogeneous (muGrading i ht htop) f ↔ IsMuHomogeneous i μ f := by
  constructor
  · rintro ⟨l, hl⟩
    exact ⟨l 0, (mem_muGrading_component_iff i ht htop l f).1 hl⟩
  · rintro ⟨l, hl⟩
    exact ⟨fun _ => l, (mem_muGrading_component_iff i ht htop _ f).2 hl⟩

theorem muGrading_inv_of_isMuInvariant (ht : Transcendental i.fieldRange μ)
    (htop : IntermediateField.adjoin k (Set.range i ∪ {μ}) = ⊤) {E : Subalgebra k K'} (hinv : IsMuInvariant i μ E) :
    (muGrading i ht htop).IsInvariant E := by
  intro x hx
  have := hinv x hx
  refine Submodule.span_le.2 ?_ this
  rintro g ⟨hgE, l, hl⟩
  exact Submodule.mem_iSup_of_mem (fun _ => l) (Submodule.mem_inf.2 ⟨(mem_muGrading_component_iff i ht htop _ g).2 hl, hgE⟩)

variable (μ) (E : Subalgebra k K')

noncomputable def weightComponent (n : ℤ) : Submodule k E := (WeightGrading.weightPiece i μ n).comap E.val.toLinearMap

theorem mem_weightComponent_iff {n : ℤ} {x : E} : x ∈ weightComponent i μ E n ↔ HasMuWeight i μ n (x : K') := WeightGrading.mem_weightPiece i μ n x

theorem iSupIndep_weightComponent (ht : Transcendental i.fieldRange μ) : iSupIndep (weightComponent i μ E) := by
  intro n
  rw [Submodule.disjoint_def]
  intro x hx hx'
  have h1 : (x : K') ∈ WeightGrading.weightPiece i μ n := hx
  have h2 : (x : K') ∈ ⨆ (j) (_ : j ≠ n), WeightGrading.weightPiece i μ j := by
    have : Submodule.map E.val.toLinearMap (⨆ (j) (_ : j ≠ n), weightComponent i μ E j) ≤
        ⨆ (j) (_ : j ≠ n), WeightGrading.weightPiece i μ j := by
      rw [Submodule.map_iSup]
      refine iSup_mono fun j => ?_
      rw [Submodule.map_iSup]
      exact iSup_mono fun _ => Submodule.map_comap_le _ _
    exact this (Submodule.mem_map_of_mem hx')
  have := (Submodule.disjoint_def.1 ((WeightGrading.iSupIndep_weightPiece i μ ht) n)) _ h1 h2
  exact Subtype.ext this

theorem iSup_weightComponent_eq_top (hinv : IsMuInvariant i μ E) : iSup (weightComponent i μ E) = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨x, hx⟩ -
  have h := hinv x hx
  have key : ∀ y ∈ Submodule.span k {g | g ∈ E ∧ IsMuHomogeneous i μ g},
      ∃ z : E, (z : K') = y ∧ z ∈ iSup (weightComponent i μ E) := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨hyE, l, hl⟩ := hy
      exact ⟨⟨y, hyE⟩, rfl, Submodule.mem_iSup_of_mem l ((mem_weightComponent_iff i μ E).2 hl)⟩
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

theorem isInternal_weightComponent (ht : Transcendental i.fieldRange μ) (hinv : IsMuInvariant i μ E) :
    DirectSum.IsInternal (weightComponent i μ E) :=
  (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2 ⟨iSupIndep_weightComponent i μ E ht, iSup_weightComponent_eq_top i μ E hinv⟩

noncomputable def gradedRing (ht : Transcendental i.fieldRange μ) (hinv : IsMuInvariant i μ E) : GradedRing (weightComponent i μ E) :=
  { (isInternal_weightComponent i μ E ht hinv).chooseDecomposition with
    one_mem := (mem_weightComponent_iff i μ E).2 (hasMuWeight_one i)
    mul_mem := fun _ _ _ _ hx hy => (mem_weightComponent_iff i μ E).2
      (hasMuWeight_mul i (WeightGrading.ne_zero_of_transcendental i μ ht) ((mem_weightComponent_iff i μ E).1 hx) ((mem_weightComponent_iff i μ E).1 hy)) }

noncomputable def largestHomogeneousIdealIn (ht : Transcendental i.fieldRange μ) (hinv : IsMuInvariant i μ E) (p : Ideal E) : Ideal E :=
  letI := gradedRing i μ E ht hinv
  (Ideal.homogeneousCore (weightComponent i μ E) p).toIdeal

variable {i μ E}

theorem largestHomogeneousIdealIn_isPrime (ht : Transcendental i.fieldRange μ) (hinv : IsMuInvariant i μ E) {p : Ideal E} (hp : p.IsPrime) :
    (largestHomogeneousIdealIn i μ E ht hinv p).IsPrime := by
  letI := gradedRing i μ E ht hinv
  exact Ideal.IsPrime.homogeneousCore hp

theorem largestHomogeneousIdealIn_le (ht : Transcendental i.fieldRange μ) (hinv : IsMuInvariant i μ E) (p : Ideal E) :
    largestHomogeneousIdealIn i μ E ht hinv p ≤ p := by
  letI := gradedRing i μ E ht hinv
  exact Ideal.toIdeal_homogeneousCore_le _ _

theorem mem_largestHomogeneousIdealIn (ht : Transcendental i.fieldRange μ) (hinv : IsMuInvariant i μ E) {p : Ideal E} {x : E}
    (hx : IsMuHomogeneous i μ (x : K')) (hxp : x ∈ p) : x ∈ largestHomogeneousIdealIn i μ E ht hinv p := by
  letI := gradedRing i μ E ht hinv
  obtain ⟨n, hn⟩ := hx
  exact Ideal.mem_homogeneousCore_of_homogeneous_of_mem ⟨n, (mem_weightComponent_iff i μ E).2 hn⟩ hxp

theorem largestHomogeneousIdealIn_le_span (ht : Transcendental i.fieldRange μ) (hinv : IsMuInvariant i μ E) (p : Ideal E) :
    largestHomogeneousIdealIn i μ E ht hinv p ≤ Ideal.span {x : E | IsMuHomogeneous i μ (x : K') ∧ x ∈ p} := by
  letI := gradedRing i μ E ht hinv
  show Ideal.span _ ≤ _
  apply Ideal.span_mono
  rintro _ ⟨⟨x, n, hn⟩, hx, rfl⟩
  exact ⟨⟨n, (mem_weightComponent_iff i μ E).1 hn⟩, hx⟩

theorem mem_largestHomogeneousIdealIn_of_sum_mem (ht : Transcendental i.fieldRange μ) (hinv : IsMuInvariant i μ E) {p : Ideal E}
    (s : Finset ℤ) (t : ℤ → E) (hts : ∀ n ∈ s, HasMuWeight i μ n (t n : K'))
    (hsum : ∑ n ∈ s, t n ∈ largestHomogeneousIdealIn i μ E ht hinv p) : ∀ n ∈ s, t n ∈ largestHomogeneousIdealIn i μ E ht hinv p := by
  letI := gradedRing i μ E ht hinv
  intro m hm
  have hh := (Ideal.homogeneousCore (weightComponent i μ E) p).isHomogeneous m hsum
  have e : (DirectSum.decompose (weightComponent i μ E) (∑ n ∈ s, t n) m : E) = t m := by
    rw [DirectSum.decompose_sum, DFinsupp.finsetSum_apply, Submodule.coe_sum]
    rw [Finset.sum_eq_single m]
    · exact DirectSum.decompose_of_mem_same _ ((mem_weightComponent_iff i μ E).2 (hts m hm))
    · intro b hb hbm
      exact DirectSum.decompose_of_mem_ne _ ((mem_weightComponent_iff i μ E).2 (hts b hb)) hbm
    · intro h
      exact absurd hm h
  rw [← e]
  exact hh

end Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates
