import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.AwayAdjoin
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
set_option maxHeartbeats 1000000
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubePointLiesOverUniquePoint
universe u

variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem cubePointLiesOverUniquePoint_of_varietyProperties (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) : CubePointLiesOverUniquePoint vk := by
  intro K K' _ _ _ _ i ι _ v N X π hQ hX hπ hP R' hR'
  obtain ⟨R, hRX, hdom, hspec⟩ := hR'
  have hspec' : R' ∈ spec (cubeChart i R π v N) := hspec
  have hl : CommutativeAlgebra.IsLocalSubalgebra R' := ((hB.spec_iff).1 hspec').1
  have hπR : π R ⊆ R := idealSheaf_apply_subset hB hV hX hπ hRX
  refine ⟨R, hRX, hdom, hspec', fun R₁ h1 hd1 => eq_of_dominates_of_dominates hV i hX hRX h1 hl hdom hd1, isLocalSubalgebra_comap i hl,
    dominates_comap_of_dominates_map i hdom, fun J => pullbackIdeal_eq_span_image hV i hX hRX hl hdom J, fun g hg => ?_, fun h1 => ?_⟩
  · have he := cubeChart_eq_cubeChartOfGenerator i R π v N g hg
    refine ⟨he, fun a => coord_mem_and_ne_zero_of_mem_spec_cubeChartOfGenerator hB i R v N g ?_ hQ.2.1 (he ▸ hspec') a⟩
    exact hπR (by rw [hg]; exact Submodule.subset_span (Set.mem_singleton g))
  · rw [pullbackIdeal_eq_span_image hV i hX hRX hl hdom π] at h1
    obtain ⟨g, hg⟩ := hP R hRX
    have hgR : g ∈ R := hπR (by rw [hg]; exact Submodule.subset_span (Set.mem_singleton g))
    have hsub : span R' (i '' π R) ⊆ span R' {i g} := by
      unfold span
      rw [SetLike.coe_subset_coe, Submodule.span_le]
      rintro _ ⟨f, hf, rfl⟩
      rw [hg] at hf
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hf
      refine Submodule.mem_span_singleton.2 ⟨⟨i r, hdom.1 ((mem_map_iff i R r).2 r.2)⟩, ?_⟩
      change (i r : K') * i g = i (r • g)
      rw [Subalgebra.smul_def, smul_eq_mul, map_mul]
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (hsub h1)
    rw [Subalgebra.smul_def, smul_eq_mul] at hc
    have hig0 : i g ≠ 0 := right_ne_zero_of_mul_eq_one hc
    have huR' : IsUnitIn R' (i g) :=
      ⟨hdom.1 ((mem_map_iff i R g).2 hgR), hig0, by rw [← eq_inv_of_mul_eq_one_left hc]; exact c.2⟩
    have huR : IsUnitIn R g := by
      by_contra hn
      exact ((dominates_comap_of_dominates_map i hdom).2 ⟨hgR, hn⟩).2 ((isUnitIn_comap_iff i R' g).2 huR')
    obtain ⟨-, hg0, hgi⟩ := huR
    refine ⟨by rw [hg]; exact Submodule.mem_span_singleton.2 ⟨⟨g⁻¹, hgi⟩, by
      rw [Subalgebra.smul_def, smul_eq_mul]; exact inv_mul_cancel₀ hg0⟩, ?_⟩
    have hptR : IsPoint R := by
      obtain ⟨A, hA, hRA, -⟩ := hV.pt hX hRX
      exact ⟨A, hA, hRA⟩
    have hpt := hB.pt hptR
    haveI : IsIntegrallyClosed R := hpt.2.2.2.2.2.1
    have hinj : Function.Injective (i.restrictScalars vk.integer) := i.toRingHom.injective
    haveI : IsIntegrallyClosed (R.map (i.restrictScalars vk.integer)) :=
      IsIntegrallyClosed.of_equiv (Subalgebra.equivMapOfInjective R (i.restrictScalars vk.integer) hinj).toRingEquiv
    have hS : ∀ x ∈ R.map (i.restrictScalars vk.integer), x ∈ i.fieldRange := by
      rintro _ ⟨b, -, rfl⟩; exact ⟨b, rfl⟩
    haveI : IsIntegrallyClosed (R.map (i.restrictScalars vk.integer) ⊔ Algebra.adjoin vk.integer (Set.range v) : Subalgebra vk.integer K') :=
      isIntegrallyClosed_sup_adjoin_of_algebraicIndependent (R.map (i.restrictScalars vk.integer)) v (algebraicIndependent_of_subset_fieldRange i (R.map (i.restrictScalars vk.integer)) hS v hQ.2.1)
    have hv0 : ∀ a, v a ≠ 0 := fun a => hQ.2.1.ne_zero a
    have hm : (∏ a, v a) ∈ (R.map (i.restrictScalars vk.integer) ⊔ Algebra.adjoin vk.integer (Set.range v) : Subalgebra vk.integer K') :=
      prod_mem fun a _ => mem_sup_adjoin_range (R.map (i.restrictScalars vk.integer)) v a
    have hm0 : (∏ a, v a) ≠ 0 := Finset.prod_ne_zero_iff.2 fun a _ => hv0 a
    haveI := isIntegrallyClosed_away hB (R.map (i.restrictScalars vk.integer) ⊔ Algebra.adjoin vk.integer (Set.range v)) hm hm0
    have hDa : (R.map (i.restrictScalars vk.integer) ⊔ Algebra.adjoin vk.integer (Set.range v)) ≤
        away (R.map (i.restrictScalars vk.integer) ⊔ Algebra.adjoin vk.integer (Set.range v)) (∏ a, v a) :=
      fun x hx => Algebra.subset_adjoin (Or.inl hx)
    have hfr : ∀ z : K', ∃ a ∈ away (R.map (i.restrictScalars vk.integer) ⊔ Algebra.adjoin vk.integer (Set.range v)) (∏ a, v a),
        ∃ b ∈ away (R.map (i.restrictScalars vk.integer) ⊔ Algebra.adjoin vk.integer (Set.range v)) (∏ a, v a), b ≠ 0 ∧ z = a / b := fun z => by
      obtain ⟨a, ha, b, hb, hb0, hz⟩ := exists_eq_div_of_adjoin_eq_top i R hpt.2.2.1 v hQ.2.2 z
      exact ⟨a, hDa ha, b, hDa hb, hb0, hz⟩
    have hch : cubeChartOfGenerator i R g v N = away (R.map (i.restrictScalars vk.integer) ⊔ Algebra.adjoin vk.integer (Set.range v)) (∏ a, v a) := by
      unfold cubeChartOfGenerator
      rw [adjoin_union_eq_away_of_inv_mem i R v N g hgR hg0 hgi hv0]
      exact normalization_eq_of_isIntegral_mem _ (mem_of_isIntegral_of_isIntegrallyClosed _ hfr)
    have hs2 : R' ∈ spec (away (R.map (i.restrictScalars vk.integer) ⊔ Algebra.adjoin vk.integer (Set.range v)) (∏ a, v a)) := by
      rw [← hch, ← cubeChart_eq_cubeChartOfGenerator i R π v N g hg]; exact hspec'
    exact comap_mem_spec_of_mem_spec_away hB i R v hQ.2.1 hs2

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
