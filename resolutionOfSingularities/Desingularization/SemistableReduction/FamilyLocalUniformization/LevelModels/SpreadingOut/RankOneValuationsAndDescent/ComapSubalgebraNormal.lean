import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.ValuationVarietyAxioms
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts

section
variable {F₀ F : Type*} [CommRing F₀] [Field F] [Algebra F₀ F]

theorem isIntegral_of_le {S T : Subalgebra F₀ F} (h : S ≤ T) {x : F} (hx : IsIntegral S x) : IsIntegral T x := by
  have := hx.map_of_comp_eq (Subalgebra.inclusion h).toRingHom (RingHom.id F) (by ext; rfl)
  simpa using this

theorem isIntegral_of_mem_adjoin_integral (A : Subalgebra F₀ F) {x : F} (hx : x ∈ Algebra.adjoin F₀ {y : F | IsIntegral A y}) :
    IsIntegral A x := by
  induction hx using Algebra.adjoin_induction with
  | mem y hy => exact hy
  | algebraMap r => exact isIntegral_algebraMap (R := A) (x := algebraMap F₀ A r)
  | add y z _ _ hy hz => exact hy.add hz
  | mul y z _ _ hy hz => exact hy.mul hz
end

section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K] (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K)
variable {R R' : Subalgebra g.vE.integer K} {x : L.formField}

theorem isUnitIn_comapSubalgebra_iff : Desingularization.LogRegularModels.IsUnitIn (L.comapSubalgebra R) x ↔ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R (L.incl x) := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, (map_ne_zero L.incl).2 h2, by rw [← map_inv₀]; exact h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, (map_ne_zero L.incl).1 h2, by show L.incl x⁻¹ ∈ R; rw [map_inv₀]; exact h3⟩

theorem mem_nonUnits_comapSubalgebra_iff : x ∈ Desingularization.LogRegularModels.nonUnits (L.comapSubalgebra R) ↔ L.incl x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R :=
  ⟨fun h => ⟨h.1, fun hu => h.2 ((Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.isUnitIn_comapSubalgebra_iff L).2 hu)⟩, fun h => ⟨h.1, fun hu => h.2 ((Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.isUnitIn_comapSubalgebra_iff L).1 hu)⟩⟩

theorem comapSubalgebra_mono (h : R ≤ R') : L.comapSubalgebra R ≤ L.comapSubalgebra R' := fun _ hx => h hx

theorem dominates_comapSubalgebra (h : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates R' R) : Desingularization.LogRegularModels.Dominates (L.comapSubalgebra R') (L.comapSubalgebra R) :=
  ⟨Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.comapSubalgebra_mono L h.1, fun _ hx => (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.mem_nonUnits_comapSubalgebra_iff L).2 (h.2 ((Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.mem_nonUnits_comapSubalgebra_iff L).1 hx))⟩

theorem isLocalSubalgebra_comapSubalgebra (h : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsLocalSubalgebra R) : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra (L.comapSubalgebra R) := fun x hx => by
  rcases h (L.incl x) hx with h1 | h1
  · exact Or.inl ((Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.isUnitIn_comapSubalgebra_iff L).2 h1)
  · exact Or.inr ((Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.isUnitIn_comapSubalgebra_iff L).2 (by rw [map_sub, map_one]; exact h1))

theorem isIntegral_embedding_of_isIntegral_comapSubalgebra {y : L.formField} (hy : IsIntegral (L.comapSubalgebra R) y) : IsIntegral R (L.incl y) :=
  hy.map_of_comp_eq (L.comapSubalgebraHom R) L.incl (by ext; rfl)

theorem isIntegral_embedding_of_forall_embedding_mem {B : Subalgebra kk L.formField} (h : ∀ b ∈ B, L.incl b ∈ R) {y : L.formField} (hy : IsIntegral B y) :
    IsIntegral R (L.incl y) :=
  Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.isIntegral_embedding_of_isIntegral_comapSubalgebra L (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.isIntegral_of_le (show B ≤ L.comapSubalgebra R from h) hy)

theorem baseChangeSubalgebra_le {B : Subalgebra kk L.formField} (h : ∀ b ∈ B, L.incl b ∈ R) : L.baseChangeSubalgebra B ≤ R :=
  Algebra.adjoin_le (by rintro _ ⟨b, hb, rfl⟩; exact h b hb)

theorem baseChangeSubalgebra_mono {B B' : Subalgebra kk L.formField} (h : B ≤ B') : L.baseChangeSubalgebra B ≤ L.baseChangeSubalgebra B' :=
  Algebra.adjoin_mono (Set.image_mono h)

theorem embedding_mem_baseChangeSubalgebra {B : Subalgebra kk L.formField} {b : L.formField} (hb : b ∈ B) : L.incl b ∈ L.baseChangeSubalgebra B :=
  Algebra.subset_adjoin ⟨b, hb, rfl⟩

end
end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts
