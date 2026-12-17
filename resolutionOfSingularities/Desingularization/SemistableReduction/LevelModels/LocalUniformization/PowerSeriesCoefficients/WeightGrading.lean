import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.HasWeight
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.HomogeneousLogCoordinates
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable (i : K →ₐ[k] K') {μ : K'}

noncomputable def muGrading (ht : Transcendental i.fieldRange μ)
    (htop : IntermediateField.adjoin k (Set.range i ∪ {μ}) = ⊤) : TorusGrading vk K' 1 :=
  MuPowerGradings.muPowerGrading i μ ht (by rwa [Set.range_const])

theorem mem_muGrading_component_iff (ht : Transcendental i.fieldRange μ)
    (htop : IntermediateField.adjoin k (Set.range i ∪ {μ}) = ⊤) (l : Fin 1 → ℤ) (f : K') :
    f ∈ (muGrading (vk := vk) i ht htop).pc l ↔ HasWeight i μ (l 0) f := MuPowerGradings.mem_muPowerPiece_iff i μ (l 0) f

theorem isHomogeneous_muGrading_iff (ht : Transcendental i.fieldRange μ)
    (htop : IntermediateField.adjoin k (Set.range i ∪ {μ}) = ⊤) (f : K') :
    IsHomogeneous (muGrading (vk := vk) i ht htop) f ↔ IsWeightHomogeneous i μ f := by
  constructor
  · rintro ⟨l, hl⟩; exact ⟨l 0, (mem_muGrading_component_iff i ht htop l f).1 hl⟩
  · rintro ⟨l, hl⟩; exact ⟨fun _ => l, (mem_muGrading_component_iff i ht htop _ f).2 hl⟩

theorem muGrading_isHomogeneousSubalgebra (ht : Transcendental i.fieldRange μ)
    (htop : IntermediateField.adjoin k (Set.range i ∪ {μ}) = ⊤) {E : Subalgebra vk.integer K'} (hinv : IsWeightInvariant i μ E) :
    (muGrading (vk := vk) i ht htop).IsHomogeneousSubalgebra E := by
  intro x hx
  have h := hinv x hx
  have hsub : Submodule.span vk.integer {g | g ∈ E ∧ IsWeightHomogeneous i μ g} ≤
      ⨆ l, ((muGrading (vk := vk) i ht htop).pc l).restrictScalars vk.integer ⊓ Subalgebra.toSubmodule E := by
    rw [Submodule.span_le]
    rintro g ⟨hgE, l, hl⟩
    apply Submodule.mem_iSup_of_mem (fun _ => l)
    have hg : g ∈ (muGrading (vk := vk) i ht htop).pc (fun _ => l) := (mem_muGrading_component_iff (vk := vk) i ht htop (fun _ => l) g).2 hl
    exact Submodule.mem_inf.2 ⟨hg, hgE⟩
  exact hsub h

variable (μ) (E : Subalgebra vk.integer K')

noncomputable def weightPiece (n : ℤ) : Submodule vk.integer E :=
  ((MuPowerGradings.muPowerPiece i μ n).restrictScalars vk.integer).comap E.val.toLinearMap

theorem mem_weightPiece_iff {n : ℤ} {x : E} : x ∈ weightPiece i μ E n ↔ HasWeight i μ n (x : K') := MuPowerGradings.mem_muPowerPiece_iff i μ n x

theorem weightPiece_iSupIndep (ht : Transcendental i.fieldRange μ) : iSupIndep (weightPiece i μ E) := by
  intro n
  rw [Submodule.disjoint_def]
  intro x hx hx'
  have h1 : (x : K') ∈ MuPowerGradings.muPowerPiece i μ n := hx
  have h2 : (x : K') ∈ ⨆ (j) (_ : j ≠ n), MuPowerGradings.muPowerPiece i μ j := by
    have : Submodule.map E.val.toLinearMap (⨆ (j) (_ : j ≠ n), weightPiece i μ E j) ≤
        ⨆ (j) (_ : j ≠ n), (MuPowerGradings.muPowerPiece i μ j).restrictScalars vk.integer := by
      rw [Submodule.map_iSup]; refine iSup_mono fun j => ?_
      rw [Submodule.map_iSup]; exact iSup_mono fun _ => Submodule.map_comap_le _ _
    have hle : (⨆ (j) (_ : j ≠ n), (MuPowerGradings.muPowerPiece i μ j).restrictScalars vk.integer) ≤
        (⨆ (j) (_ : j ≠ n), MuPowerGradings.muPowerPiece i μ j).restrictScalars vk.integer :=
      iSup₂_le fun j hj y hy => (le_iSup₂ (f := fun j (_ : j ≠ n) => MuPowerGradings.muPowerPiece i μ j) j hj : _) hy
    exact hle (this (Submodule.mem_map_of_mem hx'))
  have := (Submodule.disjoint_def.1 ((MuPowerGradings.iSupIndep_muPowerPiece i μ ht) n)) _ h1 h2
  exact Subtype.ext this

theorem iSup_weightPiece_eq_top (hinv : IsWeightInvariant i μ E) : iSup (weightPiece i μ E) = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨x, hx⟩ -
  have h := hinv x hx
  have key : ∀ y ∈ Submodule.span vk.integer {g | g ∈ E ∧ IsWeightHomogeneous i μ g},
      ∃ z : E, (z : K') = y ∧ z ∈ iSup (weightPiece i μ E) := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨hyE, l, hl⟩ := hy
      exact ⟨⟨y, hyE⟩, rfl, Submodule.mem_iSup_of_mem l ((mem_weightPiece_iff i μ E).2 hl)⟩
    | zero => exact ⟨0, rfl, Submodule.zero_mem _⟩
    | add y y' _ _ h h' =>
      obtain ⟨z, rfl, hz⟩ := h; obtain ⟨z', rfl, hz'⟩ := h'
      exact ⟨z + z', rfl, Submodule.add_mem _ hz hz'⟩
    | smul a y _ h =>
      obtain ⟨z, rfl, hz⟩ := h
      exact ⟨a • z, rfl, Submodule.smul_mem _ a hz⟩
  obtain ⟨z, hz, hz'⟩ := key x h
  have : z = ⟨x, hx⟩ := Subtype.ext hz
  rw [← this]; exact hz'

theorem weightPiece_isInternal (ht : Transcendental i.fieldRange μ) (hinv : IsWeightInvariant i μ E) :
    DirectSum.IsInternal (weightPiece i μ E) :=
  (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2 ⟨weightPiece_iSupIndep i μ E ht, iSup_weightPiece_eq_top i μ E hinv⟩

noncomputable def gradedRing (ht : Transcendental i.fieldRange μ) (hinv : IsWeightInvariant i μ E) : GradedRing (weightPiece i μ E) :=
  { (weightPiece_isInternal i μ E ht hinv).chooseDecomposition with
    one_mem := (mem_weightPiece_iff i μ E).2 (hasWeight_one i)
    mul_mem := fun _ _ _ _ hx hy => (mem_weightPiece_iff i μ E).2
      (hasWeight_mul i (MuPowerGradings.ne_zero_of_transcendental i μ ht) ((mem_weightPiece_iff i μ E).1 hx) ((mem_weightPiece_iff i μ E).1 hy)) }

noncomputable def largestHomogeneousIdealIn (ht : Transcendental i.fieldRange μ) (hinv : IsWeightInvariant i μ E) (p : Ideal E) : Ideal E :=
  letI := gradedRing i μ E ht hinv
  (Ideal.homogeneousCore (weightPiece i μ E) p).toIdeal

variable {i μ E}

theorem largestHomogeneousIdealIn_isPrime (ht : Transcendental i.fieldRange μ) (hinv : IsWeightInvariant i μ E) {p : Ideal E} (hp : p.IsPrime) :
    (largestHomogeneousIdealIn i μ E ht hinv p).IsPrime := by
  letI := gradedRing i μ E ht hinv
  exact Ideal.IsPrime.homogeneousCore hp

theorem largestHomogeneousIdealIn_le (ht : Transcendental i.fieldRange μ) (hinv : IsWeightInvariant i μ E) (p : Ideal E) :
    largestHomogeneousIdealIn i μ E ht hinv p ≤ p := by
  letI := gradedRing i μ E ht hinv
  exact Ideal.toIdeal_homogeneousCore_le _ _

theorem mem_largestHomogeneousIdealIn (ht : Transcendental i.fieldRange μ) (hinv : IsWeightInvariant i μ E) {p : Ideal E} {x : E}
    (hx : IsWeightHomogeneous i μ (x : K')) (hxp : x ∈ p) : x ∈ largestHomogeneousIdealIn i μ E ht hinv p := by
  letI := gradedRing i μ E ht hinv
  obtain ⟨n, hn⟩ := hx
  exact Ideal.mem_homogeneousCore_of_homogeneous_of_mem ⟨n, (mem_weightPiece_iff i μ E).2 hn⟩ hxp

theorem largestHomogeneousIdealIn_le_span (ht : Transcendental i.fieldRange μ) (hinv : IsWeightInvariant i μ E) (p : Ideal E) :
    largestHomogeneousIdealIn i μ E ht hinv p ≤ Ideal.span {x : E | IsWeightHomogeneous i μ (x : K') ∧ x ∈ p} := by
  letI := gradedRing i μ E ht hinv
  show Ideal.span _ ≤ _
  apply Ideal.span_mono
  rintro _ ⟨⟨x, n, hn⟩, hx, rfl⟩
  exact ⟨⟨n, (mem_weightPiece_iff i μ E).1 hn⟩, hx⟩

theorem mem_largestHomogeneousIdealIn_of_sum_mem (ht : Transcendental i.fieldRange μ) (hinv : IsWeightInvariant i μ E) {p : Ideal E}
    (s : Finset ℤ) (t : ℤ → E) (hts : ∀ n ∈ s, HasWeight i μ n (t n : K'))
    (hsum : ∑ n ∈ s, t n ∈ largestHomogeneousIdealIn i μ E ht hinv p) : ∀ n ∈ s, t n ∈ largestHomogeneousIdealIn i μ E ht hinv p := by
  letI := gradedRing i μ E ht hinv
  intro m hm
  have hh := (Ideal.homogeneousCore (weightPiece i μ E) p).isHomogeneous m hsum
  have e : (DirectSum.decompose (weightPiece i μ E) (∑ n ∈ s, t n) m : E) = t m := by
    rw [DirectSum.decompose_sum, DFinsupp.finsetSum_apply, Submodule.coe_sum]
    rw [Finset.sum_eq_single m]
    · exact DirectSum.decompose_of_mem_same _ ((mem_weightPiece_iff i μ E).2 (hts m hm))
    · intro b hb hbm
      exact DirectSum.decompose_of_mem_ne _ ((mem_weightPiece_iff i μ E).2 (hts b hb)) hbm
    · intro h; exact absurd hm h
  rw [← e]; exact hh

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.HomogeneousLogCoordinates
