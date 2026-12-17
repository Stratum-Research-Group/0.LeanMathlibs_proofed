import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.SeparableGenerator
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.OrthonormalBasisLattice

section
variable {Kb M1 : Type u} [NormedField Kb] [NormedField M1] (K1 : Subfield Kb) (f : K1 →+* M1)

def sublattice (S : Subfield Kb) : Subfield M1 := (S.comap K1.subtype).map f

def distinguishedSubmodule (Y : Subfield M1) : Subfield Kb := (Y.comap f).map K1.subtype

variable {K1 f}

theorem mem_lattice {S : Subfield Kb} {x : Kb} (hx : x ∈ S) (h1 : x ∈ K1) : f ⟨x, h1⟩ ∈ sublattice K1 f S :=
  ⟨⟨x, h1⟩, hx, rfl⟩

theorem lattice_iff {S : Subfield Kb} (y : K1) : f y ∈ sublattice K1 f S ↔ (y : Kb) ∈ S := by
  refine ⟨fun ⟨w, hw, hwy⟩ => ?_, fun h => ⟨y, h, rfl⟩⟩
  rw [f.injective hwy] at hw
  exact hw

theorem mem_reductionSubmodule {Y : Subfield M1} {x : Kb} : x ∈ distinguishedSubmodule K1 f Y ↔ ∃ h : x ∈ K1, f ⟨x, h⟩ ∈ Y := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w.2, hw⟩
  · rintro ⟨h, hY⟩
    exact ⟨⟨x, h⟩, hY, rfl⟩

theorem lattice_le_range (S : Subfield Kb) : sublattice K1 f S ≤ f.fieldRange := by
  rintro _ ⟨w, -, rfl⟩
  exact ⟨w, rfl⟩

theorem isClosed_range [CompleteSpace Kb] (hcl : IsClosed (K1 : Set Kb)) (hf : ∀ x, ‖f x‖ = ‖x‖) :
    IsClosed (Set.range f) := by
  haveI : CompleteSpace K1 := hcl.completeSpace_coe
  have hi : Isometry f := AddMonoidHomClass.isometry_of_norm f hf
  exact hi.isUniformInducing.isComplete_range.isClosed

theorem range_eq_closure (hf : ∀ x, ‖f x‖ = ‖x‖) (hclo : IsClosed (Set.range f)) (X : Subfield Kb)
    (hK1 : (K1 : Set Kb) = closure (X : Set Kb)) (Y : Subfield M1) (hXY : X ≤ distinguishedSubmodule K1 f Y)
    (hY : Y ≤ f.fieldRange) : ((f.fieldRange : Subfield M1) : Set M1) = closure (Y : Set M1) := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hx : (x : Kb) ∈ closure (X : Set Kb) := by
      rw [← hK1]
      exact x.2
    obtain ⟨x', hx', hd⟩ := Metric.mem_closure_iff.1 hx ε hε
    obtain ⟨h1, hY'⟩ := mem_reductionSubmodule.1 (hXY hx')
    refine ⟨f ⟨x', h1⟩, hY', ?_⟩
    rw [dist_eq_norm, ← map_sub, hf]
    rw [dist_eq_norm] at hd
    exact hd
  · refine closure_minimal (fun y hy => hY hy) ?_
    have : ((f.fieldRange : Subfield M1) : Set M1) = Set.range f := rfl
    rw [this]
    exact hclo

end

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.OrthonormalBasisLattice
