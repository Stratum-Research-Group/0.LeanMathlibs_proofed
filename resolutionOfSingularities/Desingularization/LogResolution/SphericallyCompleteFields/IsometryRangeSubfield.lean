import Desingularization.LogResolution.SphericallyCompleteFields.SeparableAdjoin
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.ShrinkingRadius

section
variable {Kb M1 : Type u} [NormedField Kb] [NormedField M1] (K1 : Subfield Kb) (f : K1 →+* M1)

def mapInterSubfield (S : Subfield Kb) : Subfield M1 := (S.comap K1.subtype).map f

def comapSubfield (Y : Subfield M1) : Subfield Kb := (Y.comap f).map K1.subtype

variable {K1 f}

theorem map_mem_mapInterSubfield {S : Subfield Kb} {x : Kb} (hx : x ∈ S) (h1 : x ∈ K1) : f ⟨x, h1⟩ ∈ mapInterSubfield K1 f S :=
  ⟨⟨x, h1⟩, hx, rfl⟩

theorem map_mem_mapInterSubfield_iff {S : Subfield Kb} (y : K1) : f y ∈ mapInterSubfield K1 f S ↔ (y : Kb) ∈ S := by
  refine ⟨fun ⟨w, hw, hwy⟩ => ?_, fun h => ⟨y, h, rfl⟩⟩
  rw [f.injective hwy] at hw
  exact hw

theorem mem_comapSubfield {Y : Subfield M1} {x : Kb} : x ∈ comapSubfield K1 f Y ↔ ∃ h : x ∈ K1, f ⟨x, h⟩ ∈ Y := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w.2, hw⟩
  · rintro ⟨h, hY⟩
    exact ⟨⟨x, h⟩, hY, rfl⟩

theorem mapInterSubfield_le_fieldRange (S : Subfield Kb) : mapInterSubfield K1 f S ≤ f.fieldRange := by
  rintro _ ⟨w, -, rfl⟩
  exact ⟨w, rfl⟩

theorem isClosed_range_of_isometry [CompleteSpace Kb] (hcl : IsClosed (K1 : Set Kb)) (hf : ∀ x, ‖f x‖ = ‖x‖) :
    IsClosed (Set.range f) := by
  haveI : CompleteSpace K1 := hcl.completeSpace_coe
  have hi : Isometry f := AddMonoidHomClass.isometry_of_norm f hf
  exact hi.isUniformInducing.isComplete_range.isClosed

theorem fieldRange_eq_closure_of_isometry (hf : ∀ x, ‖f x‖ = ‖x‖) (hclo : IsClosed (Set.range f)) (X : Subfield Kb)
    (hK1 : (K1 : Set Kb) = closure (X : Set Kb)) (Y : Subfield M1) (hXY : X ≤ comapSubfield K1 f Y)
    (hY : Y ≤ f.fieldRange) : ((f.fieldRange : Subfield M1) : Set M1) = closure (Y : Set M1) := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hx : (x : Kb) ∈ closure (X : Set Kb) := by
      rw [← hK1]
      exact x.2
    obtain ⟨x', hx', hd⟩ := Metric.mem_closure_iff.1 hx ε hε
    obtain ⟨h1, hY'⟩ := mem_comapSubfield.1 (hXY hx')
    refine ⟨f ⟨x', h1⟩, hY', ?_⟩
    rw [dist_eq_norm, ← map_sub, hf]
    rw [dist_eq_norm] at hd
    exact hd
  · refine closure_minimal (fun y hy => hY hy) ?_
    have : ((f.fieldRange : Subfield M1) : Set M1) = Set.range f := rfl
    rw [this]
    exact hclo

end

end Desingularization.LogResolution.AdditivePolynomials.ShrinkingRadius
