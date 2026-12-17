import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.GoodCenterHypotheses
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.BareResidueField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.SpecLocalizationFromCoherence
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.AwayIntegrality
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.ComplementIdeals
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.UnitJacobianParameters
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ExistsSingularLocusIdeal
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem valuation_boundaryConstant_lt_one {j} (F : EquivariantVarietyWithBoundary vk K j) : vk F.ϖ < 1 := by
  have : ((vk F.ϖ : NNReal) : ℝ) < 1 := by
    rw [F.nrm]
    have h := Real.exp_lt_exp.mpr (show (-1 : ℝ) < 0 by norm_num)
    rwa [Real.exp_zero] at h
  exact_mod_cast this

theorem isUnitIn_boundaryConstant {j} (F : EquivariantVarietyWithBoundary vk K j) {R : Subalgebra vk.integer K} (hR : R ∈ F.X) (h1 : (1 : K) ∈ F.π R) :
    IsUnitIn R (algebraMap k K F.ϖ) := by
  have hmem : algebraMap k K F.ϖ ∈ R :=
    show algebraMap vk.integer K ⟨F.ϖ, (valuation_boundaryConstant_lt_one F).le⟩ ∈ R from R.algebraMap_mem _
  rw [F.const R hR] at h1
  obtain ⟨g, hg⟩ := Submodule.mem_span_singleton.1 h1
  have hg' : (g : K) * algebraMap k K F.ϖ = 1 := hg
  have h0 : algebraMap k K F.ϖ ≠ 0 := fun h => by
    rw [h, mul_zero] at hg'
    exact zero_ne_one hg'
  refine ⟨hmem, h0, ?_⟩
  rw [← eq_inv_of_mul_eq_one_left hg']
  exact g.2

theorem algebraMap_mem_of_one_mem_boundaryIdeal {j} (F : EquivariantVarietyWithBoundary vk K j) {R : Subalgebra vk.integer K} (hR : R ∈ F.X) (h1 : (1 : K) ∈ F.π R) (a : k) :
    algebraMap k K a ∈ R :=
  LogCharts.JacobianParameters.algebraMap_mem_of_isUnitIn (valuation_boundaryConstant_lt_one F) (isUnitIn_boundaryConstant F hR h1) a

theorem algebraMap_mem_of_spec_off_boundary (hB : SpecLocalizationProperties vk) {j} (F : EquivariantVarietyWithBoundary vk K j) {A : Subalgebra vk.integer K}
    (hAU : ∀ R ∈ spec A, R ∈ F.X ∧ (1 : K) ∈ F.π R) (a : k) : algebraMap k K a ∈ A := by
  have hmem : algebraMap k K F.ϖ ∈ A :=
    show algebraMap vk.integer K ⟨F.ϖ, (valuation_boundaryConstant_lt_one F).le⟩ ∈ A from A.algebraMap_mem _
  have hun : IsUnit (⟨_, hmem⟩ : A) := by
    by_contra hn
    obtain ⟨P, hP, hxP⟩ := exists_max_ideal_of_mem_nonunits hn
    have hsp : localizationAt A P ∈ spec A := ⟨P, hP.isPrime, rfl⟩
    exact ChartGradings.not_mem_of_isUnitIn_localizationAt hP.isPrime (c := ⟨_, hmem⟩) (isUnitIn_boundaryConstant F (hAU _ hsp).1 (hAU _ hsp).2) hxP
  exact LogCharts.JacobianParameters.algebraMap_mem_of_isUnitIn (valuation_boundaryConstant_lt_one F) ((hB.isU_iff (⟨_, hmem⟩ : A)).2 hun) a

theorem isNoetherianRing_of_isAffineChart (hB : SpecLocalizationProperties vk) {A : Subalgebra vk.integer K} (hA : GlobalPrincipalization.IsAffineChart A)
    (hk : ∀ c : k, algebraMap k K c ∈ A) : IsNoetherianRing A := by
  haveI : Algebra.FiniteType vk.integer A := (hB.chart hA).2.2.2
  letI : Algebra k A := ((algebraMap k K).codRestrict A hk).toAlgebra
  haveI : IsScalarTower vk.integer k A :=
    IsScalarTower.of_algebraMap_eq (fun x => Subtype.ext (IsScalarTower.algebraMap_apply vk.integer k K x))
  haveI : Algebra.FiniteType k A := Algebra.FiniteType.of_restrictScalars_finiteType vk.integer k A
  exact Algebra.FiniteType.isNoetherianRing k A

theorem isCoherentIdealSheaf_reducedIdeal_compl (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) {V W : ModelSpace vk K} (hW : IsSeparatedVariety W) (hVW : IsOpenSubspace V W) (hVne : V.Nonempty)
    (hN : ∀ A, GlobalPrincipalization.IsAffineChart A → spec A ⊆ W → IsNoetherianRing A) :
    IsCoherentIdealSheaf W (fun R => {f | f ∈ R ∧ ∀ R' ∈ W, R ≤ R' → R' ∉ V → f ∈ nonunitsIn R'}) := by
  have htop : (⊤ : Subalgebra vk.integer K) ∈ V := by
    obtain ⟨R₀, hR₀⟩ := hVne
    obtain ⟨A₀, hA₀, -, hA₀V⟩ := hVW.2 R₀ hR₀
    exact hA₀V (hB.top hA₀.2.1)
  intro A hA hAW
  have hcov : ∀ R' ∈ spec A, R' ∈ V → ∃ h ∈ {h | h ∈ A ∧ spec (away A h) ⊆ V}, IsUnitIn R' h :=
    fun R' hR' hV' => by
      obtain ⟨f, hf, hfU, hsub⟩ := hV.basis hVW hV' hA hR'
      exact ⟨f, ⟨hf, hsub⟩, hfU⟩
  obtain ⟨h, hhT, hhU⟩ := hcov ⊤ (hB.top hA.2.1) htop
  obtain ⟨T', -, hT'f, hT'e⟩ := UniformizerPowers.exists_finite_subset_span_eq_of_isNoetherianRing (hN A hA hAW)
    (ChartGradings.radical_subset : radical A {h | h ∈ A ∧ spec (away A h) ⊆ V} ⊆ A)
  obtain ⟨S, fS, sS, nzS, eS⟩ := ChartGradings.exists_finite_radical_span_eq_span_of_isAffineChart hB hA (T := {h | h ∈ A ∧ spec (away A h) ⊆ V}) (fun x hx => hx.1)
    ⟨h, hhT, hhU.2.1⟩ ⟨T', hT'f, hT'e⟩
  exact ⟨S, fS, sS, nzS, fun R hR => (ChartGradings.complementIdeal_eq_radical_span hB hV hW hA hAW (fun x hx => hx) hcov hR).trans (eS R hR)⟩

theorem span_closureIdeal (hB : SpecLocalizationProperties vk) {ξ R : Subalgebra vk.integer K} (hξ : IsLocalSubalgebra ξ) : span R (closureIdeal ξ R) = closureIdeal ξ R := by
  refine Set.Subset.antisymm (fun x hx => ?_) (fun x hx => Submodule.subset_span hx)
  induction hx using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => exact ⟨R.zero_mem, fun _ => ⟨ξ.zero_mem, fun h => h.2.1 rfl⟩⟩
  | add x y _ _ hx hy =>
    refine ⟨R.add_mem hx.1 hy.1, fun h => ?_⟩
    rw [← hB.nonU_add hξ]
    exact Submodule.add_mem _ (Submodule.subset_span (hx.2 h)) (Submodule.subset_span (hy.2 h))
  | smul a x _ hx =>
    rw [Subalgebra.smul_def, smul_eq_mul]
    exact ⟨R.mul_mem a.2 hx.1, fun h => JacobianCriterionOffBoundary.mul_mem_nonunitsIn hB hξ (h a.2) (hx.2 h)⟩

theorem closureIdeal_eq_span_closureIdeal (hB : SpecLocalizationProperties vk) {ξ R R₂ : Subalgebra vk.integer K} (hξ : IsLocalSubalgebra ξ) (hR₂ : R₂ ∈ spec R) (hR₂ξ : R₂ ≤ ξ) :
    closureIdeal ξ R₂ = span R₂ (closureIdeal ξ R) := by
  have hs := (hB.spec_iff.1 hR₂).2
  have hRR₂ : R ≤ R₂ := hs.1
  apply Set.Subset.antisymm
  · intro f hf
    obtain ⟨a, ha, b, hb, hbu, rfl⟩ := hs.2 f hf.1
    have hb0 : b ≠ 0 := hbu.2.1
    have haN : a ∈ nonunitsIn ξ := by
      have h := JacobianCriterionOffBoundary.mul_mem_nonunitsIn hB hξ (hR₂ξ hbu.1) (hf.2 hR₂ξ)
      have e : b * (a / b) = a := by field_simp
      rwa [e] at h
    have h := Submodule.smul_mem (Submodule.span R₂ (closureIdeal ξ R)) (⟨b⁻¹, hbu.2.2⟩ : R₂)
      (Submodule.subset_span (show a ∈ closureIdeal ξ R from ⟨ha, fun _ => haN⟩))
    rw [div_eq_inv_mul]
    exact h
  · rw [← span_closureIdeal hB (R := R₂) hξ]
    exact Submodule.span_mono fun g hg => ⟨hRR₂ hg.1, fun _ => hg.2 (hRR₂.trans hR₂ξ)⟩

end Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ExistsSingularLocusIdeal
