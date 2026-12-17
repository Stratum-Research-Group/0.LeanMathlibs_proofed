import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.LevelIdeal
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
namespace LevelIdeal

section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem comapSubalgebra_le_of_mem_iff_div {L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K} {A : Subalgebra g.vE.integer K} {A' S' : Subalgebra kk L.formField}
    (hiff : ∀ x : L.formField, x ∈ L.comapSubalgebra A ↔ ∃ a ∈ A', ∃ u ∈ A', u ∈ L.subfieldIntegers ∧ u⁻¹ ∈ L.subfieldIntegers ∧ x = a / u)
    (hA'S : A' ≤ S') (hO : ∀ y ∈ L.subfieldIntegers, y ∈ S') : L.comapSubalgebra A ≤ S' := by
  intro x hx
  obtain ⟨a, ha, u, -, -, hu2, rfl⟩ := (hiff x).1 hx
  rw [div_eq_mul_inv]
  exact S'.mul_mem (hA'S ha) (hO _ hu2)

omit [Field K] [Algebra g.Eb K] in
theorem add_mem_nonUnits_of_mem_spec {F : Type u} [Field F] [Algebra kk F] {A' S : Subalgebra kk F} (h : S ∈ Desingularization.LogRegularModels.spec A') :
    ∀ a ∈ Desingularization.LogRegularModels.nonUnits S, ∀ b ∈ Desingularization.LogRegularModels.nonUnits S, a + b ∈ Desingularization.LogRegularModels.nonUnits S := by
  have hB := Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties kk
  have hl := (hB.spec_iff.1 h).1
  intro a ha b hb
  rw [← hB.nonU_add hl]
  exact Submodule.add_mem _ (Submodule.subset_span ha) (Submodule.subset_span hb)

theorem baseChangeLocalization_mem_spec_and_isVertical {L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K} {X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K} (s : Desingularization.SemistableReduction.LevelSubrings.SpreadingOut L X) {A : Subalgebra g.vE.integer K}
    (hAL : Desingularization.SemistableReduction.LevelSubrings.IsChartDefinedOver L A) {A' : Subalgebra kk L.formField}
    (hiff : ∀ x : L.formField, x ∈ L.comapSubalgebra A ↔ ∃ a ∈ A', ∃ u ∈ A', u ∈ L.subfieldIntegers ∧ u⁻¹ ∈ L.subfieldIntegers ∧ x = a / u)
    {S' : Subalgebra kk L.formField} (hS'A' : S' ∈ Desingularization.LogRegularModels.spec A') (hS'𝒳 : S' ∈ s.𝒳) (hv : L.formUniformizer ∈ Desingularization.LogRegularModels.nonUnits S') :
    L.baseChangeLocalization S' ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A ∧ L.baseChangeLocalization S' ∈ X ∧ Desingularization.SemistableReduction.LevelSubrings.IsVertical g (L.baseChangeLocalization S') ∧ Desingularization.SemistableReduction.LevelSubrings.IsPointDefinedOver L (L.baseChangeLocalization S') ∧
      L.comapSubalgebra (L.baseChangeLocalization S') = S' ∧ L.comapSubalgebra A ≤ S' := by
  have hadd := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.add_mem_nonUnits_of_mem_spec hS'A'
  obtain ⟨R, hRX, hRv, rfl⟩ := s.vert S' hS'𝒳 hv
  have hPt := s.lev R hRX hRv
  rw [← hPt]
  have hB := Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties kk
  have hA'S : A' ≤ L.comapSubalgebra R := (hB.spec_iff.1 hS'A').2.1
  have hOst : L.subfieldIntegers ⊆ (L.comapSubalgebra R : Set L.formField) := fun y hy => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.mem_comapSubalgebra_of_mem_subfieldIntegers L R hy
  have hle : L.comapSubalgebra A ≤ L.comapSubalgebra R := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.comapSubalgebra_le_of_mem_iff_div hiff hA'S hOst
  have hAup : A ≤ L.baseChangeSubalgebra (L.comapSubalgebra R) := by
    rw [hAL]
    exact Algebra.adjoin_mono (Set.image_mono (fun x hx => hle hx))
  have hmax := (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.normalIdeal_maximal kk g K L (L.comapSubalgebra R) hOst hv hadd).1
  set p : Ideal A := (L.extendedMaximalIdeal (L.comapSubalgebra R)).comap (Subalgebra.inclusion hAup) with hpdef
  have hp : p.IsPrime := hmax.isPrime.comap _
  have hπp : (⟨algebraMap g.Eb K g.π, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.algebraMap_uniformizer_mem A⟩ : A) ∈ p :=
    Ideal.subset_span (Or.inr ⟨g.π, g.π_lt, rfl⟩)
  have h1p : (1 : A) ∉ p := (Ideal.ne_top_iff_one p).1 hp.ne_top
  have hVert : Desingularization.SemistableReduction.LevelSubrings.IsVertical g (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) :=
    Desingularization.SemistableReduction.LevelSubrings.mem_nonunitsIn_localizationAt_of_mul_eq hp (Desingularization.SemistableReduction.LevelSubrings.mem_localizationAt_of_mem_subalgebra p (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.algebraMap_uniformizer_mem A)) h1p hπp (by simp)
  have heq := L.localizationAt_eq_baseChangeLocalization_of_isVertical hp hAL hVert
  have hspec : L.comapSubalgebra R ∈ Desingularization.LogRegularModels.spec (L.comapSubalgebra A) := hB.mid hS'A' (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.le_comapSubalgebra_of_mem_iff_exists_div hiff) hle
  obtain ⟨q, -, hqiff, hqeq, -⟩ := hB.atPrime hle hspec
  have hpq : p.comap (L.comapSubalgebraHom A) = q := by
    ext a
    rw [hqiff, Ideal.mem_comap, hpdef, Ideal.mem_comap]
    constructor
    · intro hm hu
      apply hmax.ne_top
      apply Ideal.eq_top_of_isUnit_mem _ hm
      have hi : L.incl (a : L.formField)⁻¹ ∈ L.baseChangeSubalgebra (L.comapSubalgebra R) := Algebra.subset_adjoin ⟨_, hu.2.2, rfl⟩
      refine IsUnit.of_mul_eq_one (⟨_, hi⟩ : L.baseChangeSubalgebra (L.comapSubalgebra R)) (Subtype.ext ?_)
      show L.incl (a : L.formField) * L.incl (a : L.formField)⁻¹ = 1
      rw [← map_mul, mul_inv_cancel₀ hu.2.1, map_one]
    · intro hu
      exact Ideal.subset_span (Or.inl ⟨a, ⟨hle a.2, hu⟩, rfl⟩)
  have hq : Desingularization.LogRegularModels.localizationAt (L.comapSubalgebra A) (p.comap (L.comapSubalgebraHom A)) = L.comapSubalgebra R := by rw [hpq, ← hqeq]
  exact ⟨⟨p, hp, by rw [heq, hq]; exact hPt⟩, hRX, hRv, hPt, rfl, hle⟩
end

end LevelIdeal
end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
