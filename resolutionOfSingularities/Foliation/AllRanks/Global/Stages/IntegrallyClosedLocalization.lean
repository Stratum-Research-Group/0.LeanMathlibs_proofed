import Mathlib
import Foliation.AllRanks.Global.Stages.IntegralClosureIdealDivision
import Foliation.AllRanks.Local.Slicing.SliceDataForLowerRank

noncomputable section

namespace Foliation.AllRanks.Global.Stages

universe u

open Statement.RationalCharts Compat.Torification Resolution Stages

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

def IsIntegrallyClosedInFracE (T : Subalgebra k E) : Prop := ∀ x : E, x ∈ fracE T → IsIntegral T x → x ∈ T

theorem locE_eq_localizationAt_fractions (A : Subalgebra k E) (q : Ideal A) (hq : q.IsPrime) : locE A q = localizationAt A q := by
  apply le_antisymm
  · intro z hz
    obtain ⟨a, b, hb, rfl⟩ := exists_eq_div_of_mem_locE A q hq hz
    exact Algebra.subset_adjoin ⟨a, b, hb, rfl⟩
  · show Algebra.adjoin k _ ≤ _
    rw [Algebra.adjoin_le_iff]
    rintro _ ⟨a, b, hb, rfl⟩
    rw [div_eq_mul_inv]
    exact (locE A q).mul_mem (Algebra.subset_adjoin (Or.inl a.2)) (Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩))

theorem subalgebra_le_locE (A : Subalgebra k E) (q : Ideal A) : A ≤ locE A q := fun a ha => Algebra.subset_adjoin (Or.inl ha)

theorem isIntegrallyClosedInFracE_locE {A : Subalgebra k E} (hA : IsIntegrallyClosedInFracE A) (q : Ideal A) (hq : q.IsPrime) : IsIntegrallyClosedInFracE (locE A q) := by
  intro x hx hi
  rw [locE_eq_localizationAt_fractions A q hq] at hx hi ⊢
  letI := (Subalgebra.inclusion (Local.Slicing.le_localizationAt A q hq)).toRingHom.toAlgebra
  haveI := Local.Slicing.isLocalization_localizationAt A q hq
  haveI : IsScalarTower A (localizationAt A q) E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  obtain ⟨⟨m, hm⟩, hmx⟩ := IsIntegral.exists_multiple_integral_of_isLocalization q.primeCompl x hi
  have hsm : ((⟨m, hm⟩ : q.primeCompl) • x) = (m : E) * x := by rw [Submonoid.smul_def, Algebra.smul_def]; rfl
  rw [hsm] at hmx
  have hm0 : (m : E) ≠ 0 := fun h => hm (by rw [show m = 0 from Subtype.ext h]; exact q.zero_mem)
  have hfr : (m : E) * x ∈ fracE A := by
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hx
    rw [← locE_eq_localizationAt_fractions A q hq] at ha hb
    obtain ⟨a', s1, hs1, rfl⟩ := exists_eq_div_of_mem_locE A q hq ha
    obtain ⟨b', s2, hs2, rfl⟩ := exists_eq_div_of_mem_locE A q hq hb
    have hs10 : (s1 : E) ≠ 0 := fun h => hs1 (by rw [show s1 = 0 from Subtype.ext h]; exact q.zero_mem)
    have hs20 : (s2 : E) ≠ 0 := fun h => hs2 (by rw [show s2 = 0 from Subtype.ext h]; exact q.zero_mem)
    have hb'0 : (b' : E) ≠ 0 := by rintro h; rw [h, zero_div] at hb0; exact hb0 rfl
    refine ⟨(m : E) * a' * s2, A.mul_mem (A.mul_mem m.2 a'.2) s2.2, b' * s1, A.mul_mem b'.2 s1.2,
      mul_ne_zero hb'0 hs10, ?_⟩
    field_simp
  have h1 : (m : E) * x ∈ A := hA _ hfr hmx
  have e : x = ((m : E) * x) * (m : E)⁻¹ := by field_simp
  rw [e]
  exact (localizationAt A q).mul_mem (Local.Slicing.le_localizationAt A q hq h1)
    (by rw [← locE_eq_localizationAt_fractions A q hq]; exact Algebra.subset_adjoin (Or.inr ⟨m, hm, rfl⟩))

theorem isIntegral_trans_of_le {A T : Subalgebra k E} (hAT : A ≤ T) (hT : ∀ t ∈ T, IsIntegral A t) {x : E}
    (hx : IsIntegral T x) : IsIntegral A x := by
  letI : Algebra A T := (Subalgebra.inclusion hAT).toRingHom.toAlgebra
  haveI : IsScalarTower A T E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : Algebra.IsIntegral A T := ⟨fun t => by
    have h := hT t t.2
    exact (isIntegral_algHom_iff (IsScalarTower.toAlgHom A T E) Subtype.val_injective).1 h⟩
  exact isIntegral_trans x hx

theorem isIntegrallyClosedInFracE_rootChart (B : Subalgebra k E) (J : Set E) (ph s : E) (hJ : J ⊆ B) (hph : ph ∈ B) :
    IsIntegrallyClosedInFracE (rootChart B J ph s) := by
  intro x hx hi
  have hCle : Algebra.adjoin k ((B : Set E) ∪ (fun f => f / ph) '' J) ≤ rootChart B J ph s := Algebra.adjoin_le (by
    rintro y (hy | ⟨z, hz, rfl⟩)
    · exact base_le_rootChart B J ph s hy
    · exact div_mem_rootChart B J ph s hJ hph hz)
  refine ⟨isIntegral_trans_of_le hCle (fun t ht => ht.1) hi, ?_⟩
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hx
  exact (IntermediateField.adjoin k ((B : Set E) ∪ {s})).div_mem ha.2 hb.2

end Foliation.AllRanks.Global.Stages
