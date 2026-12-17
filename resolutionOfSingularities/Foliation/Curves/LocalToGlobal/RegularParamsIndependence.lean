import Foliation.Curves.LocalToGlobal.RegularParameterNotDivides
import Foliation.Statement.LogCanonicalModification

universe u

namespace Foliation.Curves.LocalToGlobal

open IsLocalRing

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem isNonunitIn_of_sum_mul_mem_sq_of_regularParams {St Sp : Subalgebra k E} (hle : Sp ≤ St) [IsRegularLocalRing St] {ι ι' : Type*} [Fintype ι]
    [Fintype ι'] (y : ι → St) (hspan : Ideal.span (Set.range y) = maximalIdeal St)
    (hdim : ringKrullDim St = (Fintype.card ι : WithBot ℕ∞)) (φ : ι' → ι) (hφ : Function.Injective φ)
    (roots : ι' → E) (hroot : ∀ a, ((y (φ a) : St) : E) = roots a)
    (hinv : ∀ a ∈ Sp, a ≠ 0 → a⁻¹ ∈ St → a⁻¹ ∈ Sp) :
    ∀ cf : ι' → E, (∀ i, cf i ∈ Sp) →
      (∑ i, cf i * roots i) ∈ ((↑) : Sp → E) '' ((Statement.CompleteModels.maximalIdealOf k Sp ^ 2 : Ideal Sp) : Set Sp) →
      ∀ i, Statement.CompleteModels.IsNonunitIn (Sp : Set E) (cf i) := by
  classical
  intro cf hcf hz i
  obtain ⟨w, hw, hwe⟩ := hz
  let incl : Sp →+* St := (Subalgebra.inclusion hle).toRingHom
  have hnu : ∀ a : Sp, Statement.CompleteModels.IsNonunitIn (Sp : Set E) (a : E) → incl a ∈ maximalIdeal St := by
    intro a ha
    rw [mem_maximalIdeal, mem_nonunits_iff]
    rintro ⟨⟨u, v, huv, hvu⟩, hu⟩
    have hu' : u = incl a := hu
    have huv' : (a : E) * (v : E) = 1 := by
      have := congrArg Subtype.val huv; rw [hu'] at this; exact this
    have ha0 : (a : E) ≠ 0 := by intro h; rw [h, zero_mul] at huv'; exact zero_ne_one huv'
    have hinv' : (a : E)⁻¹ = v := (eq_inv_of_mul_eq_one_right huv').symm
    rcases ha with h0 | hni
    · exact ha0 h0
    · exact hni (hinv _ a.2 ha0 (by rw [hinv']; exact v.2))
  have hle' : Statement.CompleteModels.maximalIdealOf k Sp ≤ (maximalIdeal St).comap incl :=
    Ideal.span_le.2 fun a ha => hnu a ha
  have hw2 : incl w ∈ maximalIdeal St ^ 2 :=
    Ideal.le_comap_pow _ 2 ((Ideal.pow_right_mono hle' 2) hw)
  have hy : ∀ l, y l ∈ maximalIdeal St := fun l => hspan ▸ Ideal.subset_span ⟨l, rfl⟩
  have hli := (linearIndependent_cotangent_of_regularParams y hspan hdim hy).comp φ hφ
  let g : ι' → St := fun a => ⟨cf a, hle (hcf a)⟩
  have hsumE : ((∑ a, g a * y (φ a) : St) : E) = ∑ a, cf a * roots a := by
    rw [AddSubmonoidClass.coe_finsetSum]
    exact Finset.sum_congr rfl fun a _ => by rw [Subalgebra.coe_mul, hroot]
  have hsum : incl w = ∑ a, g a * y (φ a) := by
    apply Subtype.ext
    rw [hsumE]
    exact hwe
  have hzm : incl w ∈ maximalIdeal St := Ideal.pow_le_self two_ne_zero hw2
  have hcot : (maximalIdeal St).toCotangent ⟨incl w, hzm⟩ = 0 := (Ideal.toCotangent_eq_zero _ _).2 hw2
  have hexp : (⟨incl w, hzm⟩ : maximalIdeal St) = ∑ a, g a • (⟨y (φ a), hy (φ a)⟩ : maximalIdeal St) := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    simp only [Submodule.coe_smul, smul_eq_mul]
    exact hsum
  rw [hexp, map_sum] at hcot
  simp only [map_smul] at hcot
  have hcot' : ∑ a, (IsLocalRing.residue St (g a)) •
      (maximalIdeal St).toCotangent ⟨y (φ a), hy (φ a)⟩ = 0 := by
    rw [← hcot]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← IsLocalRing.ResidueField.algebraMap_eq, algebraMap_smul]
  have hres := Fintype.linearIndependent_iff.1 hli _ hcot' i
  have hgm : g i ∈ maximalIdeal St := (IsLocalRing.residue_eq_zero_iff _).1 hres
  by_cases h0 : cf i = 0
  · exact Or.inl h0
  right
  intro hi
  apply (mem_maximalIdeal _).1 hgm
  exact ⟨⟨g i, ⟨(cf i)⁻¹, hle hi⟩, Subtype.ext (mul_inv_cancel₀ h0), Subtype.ext (inv_mul_cancel₀ h0)⟩, rfl⟩

end Foliation.Curves.LocalToGlobal
