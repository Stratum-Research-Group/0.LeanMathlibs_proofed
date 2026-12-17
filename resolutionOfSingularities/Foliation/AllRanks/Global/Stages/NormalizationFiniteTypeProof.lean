import Foliation.AllRanks.Global.Stages.FibreEtaleNextStage
import Foliation.Compat.Algebra.NormalizationFinite

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open Statement.RationalCharts Desingularization.LogRegularModels Compat.Torification Resolution Stages

universe u

section

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem fg_normE [CharZero k] (C : Subalgebra k E) (hC : C.FG) : (normE C).FG := by
  classical
  have : Desingularization.PerfectBaseField k := Desingularization.PerfectBaseField.of_perfectField k
  set L := IntermediateField.adjoin k (C : Set E) with hL
  have hCL : ∀ x ∈ C, x ∈ L := fun x hx => IntermediateField.subset_adjoin k _ hx
  let C' : Subalgebra k L := C.comap (IntermediateField.val L)
  let φ : C' →+* C :=
    { toFun := fun y => ⟨((y : L) : E), y.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let φ' : C →+* C' :=
    { toFun := fun c => ⟨⟨c, hCL c c.2⟩, c.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hmap : C'.map (IntermediateField.val L) = C := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩; exact hy
    · intro hx; exact ⟨⟨x, hCL x hx⟩, hx, rfl⟩
  have hC'fg : C'.FG := Subalgebra.fg_of_fg_map C' (IntermediateField.val L) Subtype.val_injective (hmap ▸ hC)
  have hfrac : Desingularization.SemistableReduction.BirationalAlgebra.SpansFractionField C' := by
    intro x
    have hx : (x : E) ∈ IntermediateField.adjoin k (C : Set E) := x.2
    rw [IntermediateField.mem_adjoin_iff_div] at hx
    obtain ⟨r, hr, s, hs, hrs⟩ := hx
    rw [Algebra.adjoin_eq] at hr hs
    by_cases hs0 : s = 0
    · refine ⟨0, zero_mem _, 1, one_mem _, one_ne_zero, ?_⟩
      apply Subtype.ext
      rw [hrs, hs0, div_zero]
      simp
    · refine ⟨⟨r, hCL r hr⟩, hr, ⟨s, hCL s hs⟩, hs, ?_, ?_⟩
      · intro h; exact hs0 (congrArg Subtype.val h)
      · apply Subtype.ext
        rw [hrs, IntermediateField.coe_div]
  have hch := (Desingularization.SemistableReduction.BirationalAlgebra.normalizationFinite k hC'fg hfrac).1
  have heq : normE C = (normalization C').map (IntermediateField.val L) := by
    ext x
    constructor
    · intro hx
      obtain ⟨hi, ha⟩ := (mem_normE_iff_isIntegral_mem_adjoin C x).1 hx
      refine ⟨⟨x, ha⟩, ?_, rfl⟩
      apply Algebra.subset_adjoin
      show IsIntegral C' (⟨x, ha⟩ : L)
      obtain ⟨p, hpm, hp⟩ := hi
      refine ⟨p.map φ', hpm.map φ', ?_⟩
      have key : ((IntermediateField.val L).toRingHom.comp (algebraMap C' L)).comp φ' = algebraMap C E := by
        ext c; rfl
      apply (IntermediateField.val L).toRingHom.injective
      rw [map_zero, Polynomial.hom_eval₂, Polynomial.eval₂_map, key]
      exact hp
    · rintro ⟨y, hy, rfl⟩
      refine (mem_normE_iff_isIntegral_mem_adjoin C _).2 ⟨?_, y.2⟩
      obtain ⟨p, hpm, hp⟩ := Desingularization.SemistableReduction.BirationalAlgebra.NormalizationFinite.mem_normalize_iff_isIntegral.1 hy
      refine ⟨p.map φ, hpm.map φ, ?_⟩
      have key : (algebraMap C E).comp φ = (IntermediateField.val L).toRingHom.comp (algebraMap C' L) := by
        ext c; rfl
      rw [Polynomial.eval₂_map, key]
      have h2 := congrArg (IntermediateField.val L).toRingHom hp
      rw [Polynomial.hom_eval₂, map_zero] at h2
      exact h2
  rw [heq]
  exact hch.1.map _

end

theorem normalizationFiniteType : NormalizationFiniteType.{u} := fun _ _ _ _ _ _ C hC => fg_normE C hC

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem nextFibreProductEtale_of_rootChartsAreEtaleCharts (Good : CoverGoodness k E) (hR : RootChartsAreEtaleCharts Good) : NextFibreProductEtale Good :=
  nextFibreProductEtale_of_rootChartsAreEtaleCharts_of_normalizationFiniteType Good hR normalizationFiniteType

end Foliation.AllRanks.Global.Stages

end
