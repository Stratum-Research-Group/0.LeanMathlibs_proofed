import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.ModelChartOverCurve
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.NonunitsInLocalization
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem exists_valuationSubalgebra_dominates_of_isLocalRing (R : Subalgebra g.vE.integer K) [hl : IsLocalRing R] :
    ∃ O : Subalgebra g.vE.integer K, (∀ x : K, x ∈ O ∨ x⁻¹ ∈ O) ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates O R := by
  haveI : IsLocalRing R.toSubring := hl
  let L : LocalSubring K := ⟨R.toSubring⟩
  obtain ⟨B, hle, hloc⟩ := L.exists_le_valuationSubring
  let O : Subalgebra g.vE.integer K :=
    { B.toSubring with algebraMap_mem' := fun r => hle (R.algebraMap_mem r) }
  refine ⟨O, fun x => B.mem_or_inv_mem x, ⟨fun x hx => hle hx, ?_⟩⟩
  rintro x ⟨hxR, hxu⟩
  refine ⟨hle hxR, fun hu => hxu ?_⟩
  have hunit : IsUnit (Subring.inclusion hle ⟨x, hxR⟩) :=
    IsUnit.of_mul_eq_one (⟨x⁻¹, hu.2.2⟩ : B.toSubring) (Subtype.ext (mul_inv_cancel₀ hu.2.1))
  have h2 : IsUnit (⟨x, hxR⟩ : R) := hloc.map_nonunit _ hunit
  exact ⟨hxR, hu.2.1, ((Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isUnit_iff_ne_zero_and_inv_mem R ⟨x, hxR⟩).1 h2).2⟩

theorem dominates_localizationAt_comap {A D : Subalgebra g.vE.integer K} (h : A ≤ D) {Q : Ideal D} (hQ : Q.IsPrime) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt D Q) (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A (Q.comap (Subalgebra.inclusion h))) := by
  have hp : (Q.comap (Subalgebra.inclusion h)).IsPrime := Ideal.comap_isPrime _ _
  have hle : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A (Q.comap (Subalgebra.inclusion h)) ≤ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt D Q := by
    refine Algebra.adjoin_le ?_
    rintro x (hx | ⟨b, hb, rfl⟩)
    · exact Desingularization.SemistableReduction.LevelSubrings.mem_localizationAt_of_mem_subalgebra _ (h hx)
    · exact Desingularization.SemistableReduction.LevelSubrings.inv_mem_localizationAt_of_not_mem_ideal (b := Subalgebra.inclusion h b) hb
  refine ⟨hle, fun x hx => ?_⟩
  obtain ⟨a, b, hb, ha, hab⟩ := _root_.Desingularization.SemistableReduction.LevelSubrings.exists_mul_eq_mem_of_mem_nonunitsIn_localizationAt hp hx
  exact _root_.Desingularization.SemistableReduction.LevelSubrings.mem_nonunitsIn_localizationAt_of_mul_eq hQ (hle hx.1) (a := Subalgebra.inclusion h a) (b := Subalgebra.inclusion h b) hb ha hab

theorem isUnitIn_iff_of_dominates {F : Type u} [Field F] [Algebra kk F] {S R : Subalgebra kk F} (h : Desingularization.LogRegularModels.Dominates S R) {a : F} (ha : a ∈ R) :
    Desingularization.LogRegularModels.IsUnitIn R a ↔ Desingularization.LogRegularModels.IsUnitIn S a :=
  ⟨fun hu => ⟨h.1 hu.1, hu.2.1, h.1 hu.2.2⟩, fun hu => by
    by_contra hn
    exact (h.2 ⟨ha, hn⟩).2 hu⟩

theorem eq_comapSubalgebra_localizationAt_of_dominates (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) {A D : Subalgebra g.vE.integer K} (hAL : Desingularization.SemistableReduction.LevelSubrings.IsChartDefinedOver L A) (hAD : A ≤ D) {Q : Ideal D} (hQ : Q.IsPrime)
    {S T R : Subalgebra kk L.formField} (hT : ∀ a : L.comapSubalgebra D, a ∈ Q.comap (L.comapSubalgebraHom D) ↔ ¬ Desingularization.LogRegularModels.IsUnitIn T a) (hDT : L.comapSubalgebra D ≤ T)
    (hST : Desingularization.LogRegularModels.Dominates S T) (hR : R ∈ Desingularization.LogRegularModels.spec (L.comapSubalgebra A)) (hSR : Desingularization.LogRegularModels.Dominates S R) :
    R = L.comapSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A (Q.comap (Subalgebra.inclusion hAD))) := by
  rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.comapSubalgebra_localizationAt_eq_localizationAt_comap L hAL (Ideal.comap_isPrime _ _)]
  obtain ⟨p, _, hp, hRp, -⟩ := (Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties kk).atPrime (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.le_of_mem_spec_subfield hR) hR
  rw [hRp]
  congr 1
  ext a
  have haD : (a : L.formField) ∈ L.comapSubalgebra D := hAD a.2
  rw [hp a, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isUnitIn_iff_of_dominates hSR (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.le_of_mem_spec_subfield hR a.2), ← Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isUnitIn_iff_of_dominates hST (hDT haD), ← hT ⟨a, haD⟩]
  exact Iff.rfl

theorem eq_of_dominates_of_subfieldIntegers_subset (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (c : L.PointedAffineCurve) {X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K} (hX : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety X)
    {A B : Subalgebra g.vE.integer K} (hA : A.FG) (hAL : Desingularization.SemistableReduction.LevelSubrings.IsChartDefinedOver L A) (hAX : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A ⊆ X)
    (hB : B.FG) (hBL : Desingularization.SemistableReduction.LevelSubrings.IsChartDefinedOver L B) (hBX : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec B ⊆ X) {A' B' : Subalgebra kk L.formField}
    (hmA : Desingularization.SemistableReduction.LevelSubrings.IsLocalizationAtUnits L (L.comapSubalgebra A) A') (hmB : Desingularization.SemistableReduction.LevelSubrings.IsLocalizationAtUnits L (L.comapSubalgebra B) B') (hOA : c.Oc ≤ A') (hOB : c.Oc ≤ B')
    {S R R' : Subalgebra kk L.formField} (hS : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra S) (hOS : L.subfieldIntegers ⊆ (S : Set L.formField))
    (hR : R ∈ Desingularization.LogRegularModels.spec A') (hR' : R' ∈ Desingularization.LogRegularModels.spec B')
    (hd : Desingularization.LogRegularModels.Dominates S R) (hd' : Desingularization.LogRegularModels.Dominates S R') : R = R' := by
  classical
  have hB0 := Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties kk
  have hOst : ∀ {M R₁ : Subalgebra kk L.formField}, c.Oc ≤ M → R₁ ∈ Desingularization.LogRegularModels.spec M →
      Desingularization.LogRegularModels.Dominates S R₁ → L.subfieldIntegers ⊆ (R₁ : Set L.formField) := by
    intro M R₁ hOM hR₁ hd₁ y hy
    obtain ⟨a, ha, u, hu, hu0, hui, rfl⟩ := c.frac y hy
    have huR : u ∈ R₁ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.le_of_mem_spec_subfield hR₁ (hOM hu)
    have : Desingularization.LogRegularModels.IsUnitIn R₁ u := (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isUnitIn_iff_of_dominates hd₁ huR).2 ⟨hd₁.1 huR, hu0, hOS hui⟩
    rw [div_eq_mul_inv]
    exact mul_mem (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.le_of_mem_spec_subfield hR₁ (hOM ha)) this.2.2
  have hRs := hmA.mem_spec_of_subfieldIntegers_subset hR (hOst hOA hR hd)
  have hRs' := hmB.mem_spec_of_subfieldIntegers_subset hR' (hOst hOB hR' hd')
  obtain ⟨sA, hsA⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_finset_eq_adjoin_image_embedding L A hA hAL
  obtain ⟨sB, hsB⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_finset_eq_adjoin_image_embedding L B hB hBL
  set D : Subalgebra g.vE.integer K :=
    Algebra.adjoin g.vE.integer (L.incl '' ((sA ∪ sB : Finset L.formField) : Set L.formField)) with hD
  obtain ⟨hDL, hDs⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.adjoin_finset_chart_definedOver kk g K L (sA ∪ sB)
  have hAD : A ≤ D := by
    rw [hsA, hD]; exact Algebra.adjoin_mono (Set.image_mono (by simp))
  have hBD : B ≤ D := by
    rw [hsB, hD]; exact Algebra.adjoin_mono (Set.image_mono (by simp))
  have hDS : L.comapSubalgebra D ≤ S := by
    rw [hDs]
    refine Algebra.adjoin_le ?_
    rintro x (hx | hx)
    · exact hOS hx
    · rw [Finset.coe_union] at hx
      rcases hx with hx | hx
      · refine hd.1 (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.le_of_mem_spec_subfield hRs (show L.incl x ∈ A from ?_))
        rw [hsA]; exact Algebra.subset_adjoin ⟨x, hx, rfl⟩
      · refine hd'.1 (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.le_of_mem_spec_subfield hRs' (show L.incl x ∈ B from ?_))
        rw [hsB]; exact Algebra.subset_adjoin ⟨x, hx, rfl⟩
  obtain ⟨T, ⟨hT, hST⟩, -⟩ := hB0.centre hS hDS
  obtain ⟨Qs, hQs, hQsT, -, -⟩ := hB0.atPrime (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.le_of_mem_spec_subfield hT) hT
  obtain ⟨Q, hQ, hQQ⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_isPrime_comap_eq L hDL hQs
  have hTQ : ∀ a : L.comapSubalgebra D, a ∈ Q.comap (L.comapSubalgebraHom D) ↔ ¬ Desingularization.LogRegularModels.IsUnitIn T a := by
    rw [hQQ]; exact hQsT
  rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.eq_comapSubalgebra_localizationAt_of_dominates L hAL hAD hQ hTQ (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.le_of_mem_spec_subfield hT) hST hRs hd,
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.eq_comapSubalgebra_localizationAt_of_dominates L hBL hBD hQ hTQ (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.le_of_mem_spec_subfield hT) hST hRs' hd']
  haveI := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isLocalRing_localizationAt hQ
  obtain ⟨O, hO, hOd⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_valuationSubalgebra_dominates_of_isLocalRing (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt D Q)
  have h1 := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.dominates_localizationAt_comap hAD hQ
  have h2 := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.dominates_localizationAt_comap hBD hQ
  congr 1
  exact hX.2 _ (hAX ⟨_, Ideal.comap_isPrime _ _, rfl⟩) _ (hBX ⟨_, Ideal.comap_isPrime _ _, rfl⟩) O hO
    ⟨h1.1.trans hOd.1, h1.2.trans hOd.2⟩ ⟨h2.1.trans hOd.1, h2.2.trans hOd.2⟩

end
end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
