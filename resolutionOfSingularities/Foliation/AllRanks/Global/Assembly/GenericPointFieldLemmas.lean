import Mathlib
import Foliation.AllRanks.Global.Assembly.TopLevelFrame

open Foliation.Statement.RationalCharts Foliation.Compat.Torification IsLocalRing

universe u

namespace Foliation.AllRanks.Global.Assembly

section

variable {k E : Type u} [Field k] [Field E] [Algebra k E] (K : IntermediateField k E)

theorem toE_top_coe : ((Statement.mapToExtension K (⊤ : Subalgebra k K) : Subalgebra k E) : Set E) = (K : Set E) := by
  ext x
  constructor
  · rintro ⟨y, -, rfl⟩; exact y.2
  · intro hx; exact ⟨⟨x, hx⟩, trivial, rfl⟩

theorem onor_top_coe :
    ((kummerNormalization K (Statement.mapToExtension K (⊤ : Subalgebra k K)) (Fin.elim0 : Fin 0 → E) 1 : Subalgebra k E) : Set E) = (K : Set E) := by
  have hbot : IntermediateField.adjoin K (Set.range (Fin.elim0 : Fin 0 → E) ∪ {z : E | z ^ 1 = 1}) = ⊥ := by
    rw [IntermediateField.adjoin_eq_bot_iff]
    rintro z (⟨i, -⟩ | hz)
    · exact i.elim0
    · have : z = 1 := by simpa using hz
      rw [this]; exact one_mem _
  ext x
  constructor
  · rintro ⟨-, hx⟩
    have hx' : x ∈ IntermediateField.adjoin K (Set.range (Fin.elim0 : Fin 0 → E) ∪ {z : E | z ^ 1 = 1}) := hx
    rw [hbot, IntermediateField.mem_bot] at hx'
    obtain ⟨y, rfl⟩ := hx'
    exact y.2
  · intro hx
    refine ⟨?_, ?_⟩
    · have hxO : x ∈ Statement.mapToExtension K (⊤ : Subalgebra k K) := by
        rw [← SetLike.mem_coe, toE_top_coe]; exact hx
      show IsIntegral (Statement.mapToExtension K (⊤ : Subalgebra k K)) x
      have : x = algebraMap (Statement.mapToExtension K (⊤ : Subalgebra k K)) E ⟨x, hxO⟩ := rfl
      rw [this]; exact isIntegral_algebraMap
    · show x ∈ IntermediateField.adjoin K (Set.range (Fin.elim0 : Fin 0 → E) ∪ {z : E | z ^ 1 = 1})
      rw [hbot, IntermediateField.mem_bot]
      exact ⟨⟨x, hx⟩, rfl⟩

theorem localizationAt_coe_of_coe_eq_field {O : Subalgebra k E} (hO : (O : Set E) = (K : Set E)) (M : Ideal O) (hM : M ≠ ⊤) :
    ((localizationAt O M : Subalgebra k E) : Set E) = (K : Set E) := by
  apply Set.Subset.antisymm
  · have : localizationAt O M ≤ K.toSubalgebra := by
      apply Algebra.adjoin_le
      rintro z ⟨a, b, -, rfl⟩
      have ha : (a : E) ∈ K := by rw [← SetLike.mem_coe, ← hO]; exact a.2
      have hb : (b : E) ∈ K := by rw [← SetLike.mem_coe, ← hO]; exact b.2
      exact K.div_mem ha hb
    exact this
  · intro x hx
    have hxO : x ∈ O := by rw [← SetLike.mem_coe, hO]; exact hx
    refine Algebra.subset_adjoin ⟨⟨x, hxO⟩, 1, fun h1 => hM ((Ideal.eq_top_iff_one M).2 h1), ?_⟩
    simp

theorem isField_of_coe_eq_field {O : Subalgebra k E} (hO : (O : Set E) = (K : Set E)) : IsField O := by
  refine ⟨⟨0, 1, fun h => zero_ne_one (congrArg Subtype.val h)⟩, fun a b => mul_comm a b, fun {a} ha => ?_⟩
  have haK : (a : E) ∈ K := by rw [← SetLike.mem_coe, ← hO]; exact a.2
  have hinv : (a : E)⁻¹ ∈ O := by rw [← SetLike.mem_coe, hO]; exact K.inv_mem haK
  have ha0 : (a : E) ≠ 0 := fun h => ha (Subtype.ext h)
  exact ⟨⟨(a : E)⁻¹, hinv⟩, Subtype.ext (by simp [ha0])⟩

end

end Foliation.AllRanks.Global.Assembly
