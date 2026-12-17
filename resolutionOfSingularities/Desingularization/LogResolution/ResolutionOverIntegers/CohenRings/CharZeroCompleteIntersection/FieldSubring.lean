import Mathlib

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero.CoefficientFieldCharZero

variable {A : Type*} [CommRing A]

def IsFieldSubring (S : Subring A) : Prop := ∀ x ∈ S, x ≠ 0 → ∃ y ∈ S, x * y = 1

theorem isFieldSubring_range {F : Type*} [Field F] [Nontrivial A] (f : F →+* A) : IsFieldSubring f.range := by
  rintro _ ⟨x, rfl⟩ hx
  refine ⟨f x⁻¹, ⟨x⁻¹, rfl⟩, ?_⟩
  have : x ≠ 0 := by rintro rfl; exact hx (map_zero f)
  rw [← map_mul, mul_inv_cancel₀ this, map_one]

theorem exists_maximal_isFieldSubring_ge (S₀ : Subring A) (h₀ : IsFieldSubring S₀) :
    ∃ S, S₀ ≤ S ∧ Maximal (fun T => IsFieldSubring T) S := by
  refine zorn_le_nonempty₀ {S | IsFieldSubring S} (fun c hc hch y hy => ?_) S₀ h₀
  refine ⟨sSup c, fun x hx hx0 => ?_, fun z hz => le_sSup hz⟩
  obtain ⟨T, hT, hxT⟩ := (Subring.mem_sSup_of_directedOn ⟨y, hy⟩ hch.directedOn).1 hx
  obtain ⟨w, hw, e⟩ := hc hT x hxT hx0
  exact ⟨w, le_sSup hT hw, e⟩

@[instance_reducible]
noncomputable def fieldOfIsFieldSubring [Nontrivial A] {S : Subring A} (h : IsFieldSubring S) : Field S :=
  IsField.toField ⟨⟨0, 1, fun e => zero_ne_one (congrArg Subtype.val e)⟩, mul_comm, fun {a} ha => by
    obtain ⟨y, hy, e⟩ := h a.1 a.2 (fun e => ha (Subtype.ext e))
    exact ⟨⟨y, hy⟩, Subtype.ext e⟩⟩

def SubringAsField (S : Subring A) : Type _ := S

@[instance_reducible]
noncomputable def fieldSubringAsField [Nontrivial A] {S : Subring A} (h : IsFieldSubring S) : Field (SubringAsField S) := fieldOfIsFieldSubring h

noncomputable def subringAsFieldInclusion [Nontrivial A] {S : Subring A} (h : IsFieldSubring S) :
    letI := fieldSubringAsField h; SubringAsField S →+* A :=
  letI := fieldSubringAsField h
  { toFun := fun x => (show S from x).1
    map_one' := rfl
    map_mul' := fun _ _ => rfl
    map_zero' := rfl
    map_add' := fun _ _ => rfl }

theorem subringAsFieldInclusion_mk [Nontrivial A] {S : Subring A} (h : IsFieldSubring S) (s : A) (hs : s ∈ S) :
    subringAsFieldInclusion h (show SubringAsField S from ⟨s, hs⟩) = s := rfl

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero.CoefficientFieldCharZero
