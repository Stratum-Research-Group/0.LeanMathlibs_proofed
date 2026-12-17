import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.LocallyGeneratedIdeal
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals
namespace LevelIdeal

theorem add_mem_nonunitsIn_of_mem_spec {k : Type u} [Field k] {vk : Valuation k ℝ≥0} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {F : Type u} [Field F] [Algebra k F]
    (hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties vk) {A' S : Subalgebra vk.integer F} (h : S ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A') :
    ∀ a ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn S, ∀ b ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn S, a + b ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn S := by
  have hl := (hB.spec_iff.1 h).1
  intro a ha b hb
  rw [← hB.nonU_add hl]
  exact Submodule.add_mem _ (Submodule.subset_span ha) (Submodule.subset_span hb)

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem baseChangePoint_mem_spec_and_isVertical {L : FunctionFieldForm g K} {X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K} (s : FormModel L X) {A : Subalgebra g.vE.integer K}
    (hAL : IsChartDefinedOverForm L A) {S' : Subalgebra L.valuation.integer L.FormField} (hS'A : S' ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (L.restrictSubalgebra A)) (hS'𝒳 : S' ∈ s.𝒳)
    (hv : L.uniformizerForm ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn S') :
    L.baseChangePoint S' ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A ∧ L.baseChangePoint S' ∈ X ∧ IsVertical g (L.baseChangePoint S') ∧ IsPointDefinedOverForm L (L.baseChangePoint S') ∧
      L.restrictSubalgebra (L.baseChangePoint S') = S' ∧ L.restrictSubalgebra A ≤ S' := by
  have hB := specLocalization_valuation L
  have hadd := add_mem_nonunitsIn_of_mem_spec hB hS'A
  obtain ⟨R, hRX, hRv, rfl⟩ := exists_isVertical_eq_restrictSubalgebra_of_mem_model s hS'𝒳 hv
  have hPt := s.isPointDefinedOverForm_of_isVertical R hRX hRv
  rw [← hPt]
  have hle : L.restrictSubalgebra A ≤ L.restrictSubalgebra R := (hB.spec_iff.1 hS'A).2.1
  have hAup : A ≤ L.baseChangeSubalgebra (L.restrictSubalgebra R) := by
    rw [hAL]
    exact Algebra.adjoin_mono (Set.image_mono (fun x hx => hle hx))
  have hmax := (isMaximalIdealOfLocalForm_of_split integersSplitOverLevelIntegers linearIndepOverFieldFormOfLevelField kk g K L (L.restrictSubalgebra R) hv hadd).1
  set p : Ideal A := (L.extendedMaxIdeal (L.restrictSubalgebra R)).comap (Subalgebra.inclusion hAup) with hpdef
  have hp : p.IsPrime := hmax.isPrime.comap _
  have hπp : (⟨algebraMap g.Eb K g.π, uniformizer_mem A⟩ : A) ∈ p :=
    Ideal.subset_span (Or.inr ⟨g.π, g.π_lt, rfl⟩)
  have h1p : (1 : A) ∉ p := (Ideal.ne_top_iff_one p).1 hp.ne_top
  have hVert : IsVertical g (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) :=
    mem_nonunitsIn_localizationAt_of_mul_mem_rankOneBase hp (mem_localizationAt_of_mem_rankOneBase p (uniformizer_mem A)) h1p hπp (by simp)
  have heq := L.localizationAt_eq_baseChangePoint_of_isVertical hp hAL hVert
  obtain ⟨q, -, hqiff, hqeq, -⟩ := hB.atPrime hle hS'A
  have hpq : p.comap (L.restrictSubalgebraHom A) = q := by
    ext a
    rw [hqiff, Ideal.mem_comap, hpdef, Ideal.mem_comap]
    constructor
    · intro hm hu
      apply hmax.ne_top
      apply Ideal.eq_top_of_isUnit_mem _ hm
      have hi : L.incl (a : L.FormField)⁻¹ ∈ L.baseChangeSubalgebra (L.restrictSubalgebra R) := Algebra.subset_adjoin ⟨_, hu.2.2, rfl⟩
      refine IsUnit.of_mul_eq_one (⟨_, hi⟩ : L.baseChangeSubalgebra (L.restrictSubalgebra R)) (Subtype.ext ?_)
      show L.incl (a : L.FormField) * L.incl (a : L.FormField)⁻¹ = 1
      rw [← map_mul, mul_inv_cancel₀ hu.2.1, map_one]
    · intro hu
      exact Ideal.subset_span (Or.inl ⟨a, ⟨hle a.2, hu⟩, rfl⟩)
  have hq : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt (L.restrictSubalgebra A) (p.comap (L.restrictSubalgebraHom A)) = L.restrictSubalgebra R := by rw [hpq, ← hqeq]
  exact ⟨⟨p, hp, by rw [heq, hq]; exact hPt⟩, hRX, hRv, hPt, rfl, hle⟩
end

end LevelIdeal
end Desingularization.SemistableReduction.LevelIdeals
