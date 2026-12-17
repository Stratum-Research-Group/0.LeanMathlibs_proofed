import Desingularization.SemistableReduction.LevelModels.StableIdeals.ConstantsAndJacobianCut.ConstantsLogCoordinates
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.ValuationVarietyAxioms
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.StableSncModel
open scoped BigOperators NNReal
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ConstantsSubalgebra
universe u

section
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem algHom_algebraMap_of_hasConstants {ξ : Subalgebra vk.integer K} (hk : Desingularization.SemistableReduction.LevelSubrings.ConstantsSubalgebra.ContainsConstants ξ) (ρ : ξ →ₐ[vk.integer] K') (c : k) :
    ρ ⟨algebraMap k K c, hk c⟩ = algebraMap k K' c := by
  have hint : ∀ c : k, vk c ≤ 1 → ρ ⟨algebraMap k K c, hk c⟩ = algebraMap k K' c := fun c hc =>
    ρ.commutes (⟨c, hc⟩ : vk.integer)
  by_cases hc : vk c ≤ 1
  · exact hint c hc
  · have hc0 : c ≠ 0 := by rintro rfl; simp at hc
    have hci : vk c⁻¹ ≤ 1 := by
      rw [map_inv₀]; exact inv_le_one_of_one_le₀ (not_le.1 hc).le
    have h1 : ρ ⟨algebraMap k K c, hk c⟩ * ρ ⟨algebraMap k K c⁻¹, hk c⁻¹⟩ = 1 := by
      rw [← map_mul, ← map_one ρ]
      exact congrArg ρ (Subtype.ext (by
        show algebraMap k K c * algebraMap k K c⁻¹ = 1
        rw [← map_mul, mul_inv_cancel₀ hc0, map_one]))
    rw [hint _ hci, map_inv₀] at h1
    exact eq_of_mul_inv_eq_one h1

noncomputable def residueMapOverConstants {ξ : Subalgebra vk.integer K} (hk : Desingularization.SemistableReduction.LevelSubrings.ConstantsSubalgebra.ContainsConstants ξ) (ρ : ξ →ₐ[vk.integer] K') : Desingularization.SemistableReduction.LevelSubrings.ConstantsSubalgebra.toSubalgebraOfConstants ξ hk →ₐ[k] K' where
  toFun x := ρ ⟨x.1, x.2⟩
  map_one' := map_one ρ
  map_mul' x y := map_mul ρ ⟨x.1, x.2⟩ ⟨y.1, y.2⟩
  map_zero' := map_zero ρ
  map_add' x y := map_add ρ ⟨x.1, x.2⟩ ⟨y.1, y.2⟩
  commutes' c := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ConstantsSubalgebra.algHom_algebraMap_of_hasConstants hk ρ c

theorem isResidueMap_toFieldSubalgebra {ξ : Subalgebra vk.integer K} (hk : Desingularization.SemistableReduction.LevelSubrings.ConstantsSubalgebra.ContainsConstants ξ) {ρ : ξ →ₐ[vk.integer] K'} (hρ : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.IsResidueMap ξ ρ) :
    Desingularization.SemistableReduction.SingularLocusIdeals.IsResidueMap (Desingularization.SemistableReduction.LevelSubrings.ConstantsSubalgebra.toSubalgebraOfConstants ξ hk) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ConstantsSubalgebra.residueMapOverConstants hk ρ) :=
  ⟨fun z => by obtain ⟨x, hx⟩ := hρ.1 z; exact ⟨⟨x.1, x.2⟩, hx⟩, fun f => hρ.2 ⟨f.1, f.2⟩⟩

theorem isEssentialPoint_toFieldSubalgebra (hBo : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties vk) (hBa : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) {R : Subalgebra vk.integer K} (hk : Desingularization.SemistableReduction.LevelSubrings.ConstantsSubalgebra.ContainsConstants R) (h : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.IsEssentiallyFiniteType R) :
    Desingularization.SemistableReduction.SingularLocusIdeals.IsEssentiallyFiniteType (Desingularization.SemistableReduction.LevelSubrings.ConstantsSubalgebra.toSubalgebraOfConstants R hk) := by
  obtain ⟨A, ⟨t, ht⟩, hfrac, hRA⟩ := h
  obtain ⟨hloc, hAR, hfr⟩ := hBo.spec_iff.1 hRA
  have hsub : ∀ a ∈ A, a ∈ Algebra.adjoin k (t : Set K) := by
    intro a ha
    rw [← ht] at ha
    induction ha using Algebra.adjoin_induction with
    | mem x hx => exact Algebra.subset_adjoin hx
    | algebraMap r => exact (Algebra.adjoin k (t : Set K)).algebraMap_mem (r : k)
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
  refine ⟨Algebra.adjoin k (t : Set K), ⟨t, rfl⟩, fun x => ?_, hBa.spec_iff.2 ⟨hloc, ?_, fun x hx => ?_⟩⟩
  · obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hfrac x
    exact ⟨a, hsub a ha, b, hsub b hb, hb0, rfl⟩
  · refine Algebra.adjoin_le fun x hx => hAR ?_
    rw [← ht]; exact Algebra.subset_adjoin hx
  · obtain ⟨a, ha, b, hb, hbU, rfl⟩ := hfr x hx
    exact ⟨a, hsub a ha, b, hsub b hb, hbU, rfl⟩
end

theorem jacobianCut_of_field {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] (hBo : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties vk)
    (hBa : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) (hJ : Desingularization.SemistableReduction.SingularLocusIdeals.JacobianCriterionIffCut k) : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.JacobianCriterionOffBoundary vk := by
  intro K K' _ _ _ _ π ξ R ρ c hess hξR hρ h1 hgood htr
  obtain ⟨C₀⟩ := hgood
  obtain ⟨hk, hm₀, hr₀⟩ := Desingularization.SemistableReduction.LevelSubrings.ConstantsSubalgebra.hasConstants_and_ranks_eq_zero_of_one_mem C₀ h1
  obtain ⟨ϖ, hϖ0, hϖlt, -⟩ := C₀.bdry
  obtain ⟨hξl, hRξ, hξfr⟩ := hBo.spec_iff.1 hξR
  have hkξ := hk.mono hRξ
  have key := hJ (fun _ => π R) (Desingularization.SemistableReduction.LevelSubrings.ConstantsSubalgebra.toSubalgebraOfConstants ξ hkξ) (Desingularization.SemistableReduction.LevelSubrings.ConstantsSubalgebra.toSubalgebraOfConstants R hk) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ConstantsSubalgebra.residueMapOverConstants hkξ ρ) c (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ConstantsSubalgebra.isEssentialPoint_toFieldSubalgebra hBo hBa hk hess)
    (hBa.spec_iff.2 ⟨hξl, hRξ, hξfr⟩) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ConstantsSubalgebra.isResidueMap_toFieldSubalgebra hkξ hρ) h1 ⟨Desingularization.SemistableReduction.LevelSubrings.ConstantsSubalgebra.toConstantsLogCoord C₀ hk hm₀ hr₀ h1⟩ htr
  refine Iff.trans (Iff.trans Iff.rfl key) ⟨?_, ?_⟩
  · rintro ⟨C', b, -, hr, hcl⟩
    have : IsEmpty (Fin C'.r) := by rw [hr]; infer_instance
    have : IsEmpty (Fin (Desingularization.SemistableReduction.LevelSubrings.ConstantsSubalgebra.ofConstantsLogCoord hk C' hr h1 hϖ0 hϖlt).r) := (inferInstance : IsEmpty (Fin 0))
    refine ⟨Desingularization.SemistableReduction.LevelSubrings.ConstantsSubalgebra.ofConstantsLogCoord hk C' hr h1 hϖ0 hϖlt, b, Or.inl rfl, rfl, ?_⟩
    rw [Desingularization.SemistableReduction.LevelSubrings.ConstantsSubalgebra.closureIdeal_toFieldSubalgebra, Desingularization.SemistableReduction.LevelSubrings.ConstantsSubalgebra.spanIn_toFieldSubalgebra] at hcl
    rw [hcl]
    congr 2
    rw [Set.range_eq_empty, Set.range_eq_empty]
  · rintro ⟨C, b, -, hr, hcl⟩
    obtain ⟨-, hm, -⟩ := Desingularization.SemistableReduction.LevelSubrings.ConstantsSubalgebra.hasConstants_and_ranks_eq_zero_of_one_mem C h1
    have : IsEmpty (Fin C.r) := by rw [hr]; infer_instance
    have : IsEmpty (Fin (Desingularization.SemistableReduction.LevelSubrings.ConstantsSubalgebra.toConstantsLogCoord C hk hm hr h1).r) := (inferInstance : IsEmpty (Fin 0))
    refine ⟨Desingularization.SemistableReduction.LevelSubrings.ConstantsSubalgebra.toConstantsLogCoord C hk hm hr h1, b, fun a => ⟨fun _ i => i.elim0, fun _ => AddSubmonoid.mem_bot.2 (Subsingleton.elim _ _)⟩, rfl, ?_⟩
    rw [Desingularization.SemistableReduction.LevelSubrings.ConstantsSubalgebra.closureIdeal_toFieldSubalgebra, Desingularization.SemistableReduction.LevelSubrings.ConstantsSubalgebra.spanIn_toFieldSubalgebra, hcl]
    congr 2
    rw [Set.range_eq_empty, Set.range_eq_empty]

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ConstantsSubalgebra

namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
universe u

theorem jacobianCut_of_isAlgClosed (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField g.Eb] :
    Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.JacobianCriterionOffBoundary g.vE := by
  haveI : IsAlgClosed g.Eb := g.ground.1
  haveI : CharP g.Eb p := charP_of_injective_algebraMap (algebraMap kk g.Eb).injective p
  have hE := Desingularization.SemistableReduction.strong_embedded_local_uniformization g.Eb p 0
  have hJ : Desingularization.SemistableReduction.SingularLocusIdeals.JacobianCriterionIffCut g.Eb := Desingularization.SemistableReduction.FamilyLocalUniformization.LocalRefinement.LogRegularChartPropositions.jacobianCriterionIffCut g.Eb p 0 hE
  exact @ConstantsSubalgebra.jacobianCut_of_field g.Eb _ g.vE _ _ (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.valuation_specLocalization g) (Desingularization.SemistableReduction.FamilyLocalUniformization.LocalRefinement.LogRegularChartPropositions.chartSpectrum_properties g.Eb p 0 hE) hJ
end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
