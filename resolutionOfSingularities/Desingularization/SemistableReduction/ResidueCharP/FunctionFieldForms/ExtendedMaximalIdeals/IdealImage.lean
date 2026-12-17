import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.IdealDefinedOverForm
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.Basic
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

noncomputable def idealImage (R : Subalgebra g.vE.integer K) (I : Ideal R) : Set K := Subtype.val '' (I : Set R)

theorem coe_mem_idealImage_iff {R : Subalgebra g.vE.integer K} {I : Ideal R} (x : R) : (x : K) ∈ idealImage R I ↔ x ∈ I :=
  Subtype.val_injective.mem_set_image

theorem idealImage_subset (R : Subalgebra g.vE.integer K) (I : Ideal R) : idealImage R I ⊆ R := by
  rintro _ ⟨x, -, rfl⟩
  exact x.2

theorem idealImage_span (R : Subalgebra g.vE.integer K) (S : Set R) :
    idealImage R (Ideal.span S) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R (Subtype.val '' S) := by
  have h := Submodule.map_span (Algebra.linearMap R K) S
  have e : ⇑(Algebra.linearMap R K) = Subtype.val := rfl
  show Subtype.val '' ((Submodule.span R S : Submodule R R) : Set R) = ((Submodule.span R (Subtype.val '' S) : Submodule R K) : Set K)
  rw [← e, ← h, Submodule.map_coe]

theorem idealImage_inf (R : Subalgebra g.vE.integer K) (I J : Ideal R) : idealImage R (I ⊓ J) = idealImage R I ∩ idealImage R J := by
  unfold idealImage
  rw [← Set.image_inter Subtype.val_injective]
  rfl

theorem idealImage_colon (R : Subalgebra g.vE.integer K) (I J : Ideal R) :
    idealImage R (I.colon J) = colon R (idealImage R I) (idealImage R J) := by
  ext x
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x.2, ?_⟩
    rintro _ ⟨j, hj, rfl⟩
    have := (Submodule.mem_colon.mp hx) j hj
    exact ⟨x * j, this, rfl⟩
  · rintro ⟨hxR, h⟩
    refine ⟨⟨x, hxR⟩, ?_, rfl⟩
    refine Submodule.mem_colon.mpr fun j hj => ?_
    have := h j ⟨j, hj, rfl⟩
    exact (coe_mem_idealImage_iff (I := I) (⟨x, hxR⟩ * j)).mp this

theorem fg_of_idealImage_eq_span (R : Subalgebra g.vE.integer K) (X : Ideal R) (T : Set K) (hT : T.Finite) (hTR : T ⊆ R)
    (h : idealImage R X = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R T) : X.FG := by
  classical
  set S : Set R := Subtype.val ⁻¹' T
  have hS : Subtype.val '' S = T := Set.image_preimage_eq_of_subset (by rw [Subtype.range_coe]; exact hTR)
  have hSf : S.Finite := hT.preimage Subtype.val_injective.injOn
  have hX : X = Ideal.span S := by
    ext x
    rw [← coe_mem_idealImage_iff (I := X), ← coe_mem_idealImage_iff (I := Ideal.span S), idealImage_span, hS, h]
  exact ⟨hSf.toFinset, by rw [hSf.coe_toFinset, hX]⟩

theorem isIdealDefinedOverForm_extendIdeal (L : FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) (s : Set L.FormField) : IsIdealDefinedOverForm L R (L.extendIdeal R s) := by
  apply Set.Subset.antisymm
  · refine Submodule.span_mono ?_
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨y, Submodule.subset_span ⟨y, hy, rfl⟩, rfl⟩
  · show (Submodule.span R (L.incl '' L.restrictSet (L.extendIdeal R s)) : Set K) ⊆ (Submodule.span R (L.incl '' s) : Set K)
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨y, hy, rfl⟩
    exact hy

theorem exists_idealImage_span_eq_extendIdeal (L : FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) (S : Finset R)
    (hS : ∀ x ∈ S, ∃ y : L.FormField, L.incl y = (x : K)) : ∃ s : Finset L.FormField, idealImage R (Ideal.span (S : Set R)) = L.extendIdeal R (s : Set L.FormField) := by
  classical
  have hsub : ((S.image Subtype.val : Finset K) : Set K) ⊆ L.incl '' Set.univ := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨y, hy⟩ := hS x hx
    exact ⟨y, trivial, hy⟩
  obtain ⟨s, -, hs⟩ := Finset.subset_set_image_iff.mp hsub
  refine ⟨s, ?_⟩
  rw [idealImage_span, FunctionFieldFormOver.extendIdeal, ← Finset.coe_image, ← hs, Finset.coe_image]

end
end Desingularization.SemistableReduction.LevelIdeals
