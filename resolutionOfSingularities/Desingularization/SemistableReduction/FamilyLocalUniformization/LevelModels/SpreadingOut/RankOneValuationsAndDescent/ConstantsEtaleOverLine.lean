import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.EtaleOverLine
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.EtaleConstantsOverAffineLine
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.AlgebraicOverUniformizer
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.TranscendentalUniformizer
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk}

theorem essFiniteType_subfield (L : Desingularization.SemistableReduction.LevelSubrings.DiscretelyValuedSubfield g) : Algebra.EssFiniteType kk L.E := by
  classical
  rw [IntermediateField.essFiniteType_iff]
  obtain ⟨s₀, hs₀⟩ := g.fg
  obtain ⟨s, hs⟩ := L.fin
  refine ⟨s₀ ∪ s, ?_⟩
  rw [hs]
  apply le_antisymm
  · refine IntermediateField.adjoin_le_iff.2 ?_
    intro y hy
    rw [Finset.coe_union] at hy
    rcases hy with hy | hy
    · exact IntermediateField.subset_adjoin _ _ (Or.inl (by rw [hs₀]; exact IntermediateField.subset_adjoin _ _ hy))
    · exact IntermediateField.subset_adjoin _ _ (Or.inr hy)
  · refine IntermediateField.adjoin_le_iff.2 ?_
    rintro y (hy | hy)
    · have h1 : g.E₀ ≤ IntermediateField.adjoin kk ((s₀ ∪ s : Finset g.Eb) : Set g.Eb) := by
        rw [hs₀]; exact IntermediateField.adjoin.mono _ _ _ (by rw [Finset.coe_union]; exact Set.subset_union_left)
      exact h1 hy
    · exact IntermediateField.subset_adjoin _ _ (by rw [Finset.coe_union]; exact Or.inr hy)

theorem trdeg_subfield_eq_one [IsAlgClosed kk] (L : Desingularization.SemistableReduction.LevelSubrings.DiscretelyValuedSubfield g) : Algebra.trdeg kk L.E = 1 := by
  have h1 : IsTranscendenceBasis kk (fun _ : PUnit.{u + 1} => g.π) := by
    refine isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic.2
      ⟨algebraicIndependent_unique_type_iff.2 (Desingularization.SemistableReduction.LevelSubrings.EventuallyDvdUniformizerOfVertexValuations.transcendental_uniformizer (Desingularization.SemistableReduction.LevelSubrings.DiscretelyValuedSubfield.bot g)), ⟨fun x => ?_⟩⟩
    rw [Set.range_const]
    exact Desingularization.SemistableReduction.LevelSubrings.isAlgebraic_adjoin_uniformizer g x
  have h2 : IsTranscendenceBasis kk (fun _ : PUnit.{u + 1} => (⟨g.π, L.le g.π_mem⟩ : L.E)) :=
    IsTranscendenceBasis.of_comp_algebraMap (A' := g.Eb) h1
  rw [← h2.cardinalMk_eq_trdeg]
  simp
end

theorem etale_inclusion_of_eq {k F : Type u} [Field k] [Field F] [Algebra k F] {A A' B : Subalgebra k F} (e : A' = A) (h : A ≤ B)
    (hE : (Subalgebra.inclusion h).toRingHom.Etale) : (Subalgebra.inclusion (e.le.trans h)).toRingHom.Etale := by
  subst e; exact hE

theorem constantsEtaleOverLine : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ConstantsEtaleOverLine.{u} := by
  classical
  intro kk _ _ g K _ _ L Sg hSg
  let f₀ : L.E →+* L.incl.fieldRange := ((algebraMap g.Eb K).comp (algebraMap L.E g.Eb)).codRestrict L.incl.fieldRange
    (fun x => by obtain ⟨y, hy⟩ := L.base x x.2; exact RingHom.mem_fieldRange.mpr ⟨y, hy⟩)
  let f₁ : L.E →+* L.formField := (L.incl.rangeRestrictFieldEquiv.symm : L.incl.fieldRange →+* L.formField).comp f₀
  have hf₁ : ∀ x : L.E, L.incl (f₁ x) = algebraMap g.Eb K x := fun x =>
    congrArg Subtype.val (L.incl.rangeRestrictFieldEquiv.apply_symm_apply (f₀ x))
  let θ : L.E →ₐ[kk] L.formField :=
    { f₁ with
      commutes' := fun c => L.incl.injective (by
        show L.incl (f₁ (algebraMap kk L.E c)) = _
        rw [hf₁, L.compat]; rfl) }
  have hθ : ∀ x : L.E, L.incl (θ x) = algebraMap g.Eb K x := hf₁
  have hcst : ∀ y ∈ L.familyConstants, ∃ e : L.E, θ e = y := by
    rintro y ⟨e, he, hy⟩
    exact ⟨⟨e, he⟩, L.incl.injective (by rw [hθ, hy])⟩
  have hθinj : Function.Injective θ := θ.toRingHom.injective
  choose! pre hpre using hcst
  have := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.essFiniteType_subfield L.toDiscretelyValuedSubfield
  obtain ⟨x, C₁, hfg, hF, hfr, hx, h, hE⟩ := Desingularization.SemistableReduction.LevelSubrings.exists_fg_etale_over_line_of_trdeg_eq_one kk L.E (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.trdeg_subfield_eq_one L.toDiscretelyValuedSubfield) (Sg.image pre)
  have hadj : Algebra.adjoin kk {θ x} = (Algebra.adjoin kk {x}).map θ := by
    rw [AlgHom.map_adjoin, Set.image_singleton]
  refine ⟨θ x, C₁.map θ, hfg.map θ, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨e, _, rfl⟩
    exact ⟨e, e.2, hθ e⟩
  · intro y hy
    exact ⟨pre y, hF _ (Finset.mem_image_of_mem _ hy), hpre y (hSg y hy)⟩
  · intro y hy
    obtain ⟨a, ha, b, hb, hb0, hab⟩ := hfr (pre y)
    refine ⟨θ a, ⟨a, ha, rfl⟩, θ b, ⟨b, hb, rfl⟩, (map_ne_zero θ.toRingHom).mpr hb0, ?_⟩
    rw [← hpre y hy, hab, map_div₀]
  · exact fun hal => hx ((isAlgebraic_algHom_iff θ hθinj).1 hal)
  · have h3 := Desingularization.SemistableReduction.LevelSubrings.etale_inclusion_map θ h hE
    exact ⟨hadj.le.trans (Subalgebra.map_mono h), Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.etale_inclusion_of_eq hadj _ h3⟩

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
