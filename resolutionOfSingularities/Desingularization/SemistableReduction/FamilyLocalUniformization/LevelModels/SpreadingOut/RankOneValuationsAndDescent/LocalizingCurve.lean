import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.FGIntegralMultiple
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.FGSubalgebraLocalizing
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

theorem existsFGSubalgebraLocalizingToLevelRing : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsFGSubalgebraLocalizingToLevelRing.{u} := by
  intro kk _ _ g K _ _ L
  obtain ⟨N, hNfg, hN1, hϖN, hNfr⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_fg_mul_eq_of_valuation_le_one L.toDiscretelyValuedSubfield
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
  have hOst : ∀ x : L.E, L.toDiscretelyValuedSubfield.familyValuation x ≤ 1 → θ x ∈ L.subfieldIntegers := fun x hx => ⟨x, x.2, hx, hθ x⟩
  refine ⟨N.map θ, hNfg.map θ, ?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact hOst x (hN1 x hx)
  · refine ⟨⟨L.ϖ, L.mem⟩, hϖN, L.incl.injective ?_⟩
    show L.incl (θ ⟨L.ϖ, L.mem⟩) = L.incl L.formUniformizer
    rw [hθ]
    exact ((L.base L.ϖ L.mem).choose_spec).symm
  · rintro x ⟨e, he, he1, hxe⟩
    obtain ⟨a, ha, b, hb, hb1, hab⟩ := hNfr ⟨e, he⟩ he1
    have hxθ : x = θ ⟨e, he⟩ := L.incl.injective (by rw [hxe, hθ])
    have hb0 : b ≠ 0 := fun h => by rw [h, map_zero] at hb1; exact zero_ne_one hb1
    have hθb0 : θ b ≠ 0 := (map_ne_zero θ.toRingHom).mpr hb0
    refine ⟨θ a, ⟨a, ha, rfl⟩, θ b, ⟨b, hb, rfl⟩, hOst b hb1.le, ?_, ?_⟩
    · have : (θ b)⁻¹ = θ b⁻¹ := (map_inv₀ θ b).symm
      rw [this]
      refine hOst _ ?_
      rw [map_inv₀, hb1, inv_one]
    · rw [hxθ, ← hab, map_mul, mul_div_cancel_right₀ _ hθb0]

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
