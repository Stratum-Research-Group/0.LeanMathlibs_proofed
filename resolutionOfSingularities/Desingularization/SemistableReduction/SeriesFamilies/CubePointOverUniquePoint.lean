import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.SeriesFamilies.AwayAdjoinSpec
open scoped BigOperators
namespace Desingularization.SemistableReduction.BallFamilies
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.BallFamilies.CubePointLiesOverUniquePoint
universe u

variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem cubePointLiesOverUniquePoint_of_variety (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) : CubePointLiesOverUniquePoint k := by
  intro K K' _ _ _ _ i ι _ v N X π hQ hX hπ hP R' hR'
  obtain ⟨R, hRX, hdom, hspec⟩ := hR'
  have hspec' : R' ∈ Desingularization.LogRegularModels.spec (cubeChart i R π v N) := hspec
  have hl : BirationalAlgebra.IsLocalSubalgebra R' := ((hB.spec_iff).1 hspec').1
  have hπR : π R ⊆ R := apply_subset_of_mem hB hV hX hπ hRX
  refine ⟨R, hRX, hdom, hspec', fun R₁ h1 hd1 => eq_of_dominates_map_of_dominates_map hV i hX hRX h1 hl hdom hd1, isLocalSubalgebra_comap i hl,
    dominates_comap_of_dominates_map i hdom, fun J => pullAlong_eq_span_image hV i hX hRX hl hdom J, fun g hg => ?_, fun h1 => ?_⟩
  · have he := cubeChart_eq_cubeChartOfGenerator i R π v N g hg
    refine ⟨he, fun a => mem_and_ne_zero_and_pow_div_mem_of_mem_spec hB i R v N g ?_ hQ.2.1 (he ▸ hspec') a⟩
    exact hπR (by rw [hg]; exact Submodule.subset_span (Set.mem_singleton g))
  · rw [pullAlong_eq_span_image hV i hX hRX hl hdom π] at h1
    obtain ⟨g, hg⟩ := hP R hRX
    have hgR : g ∈ R := hπR (by rw [hg]; exact Submodule.subset_span (Set.mem_singleton g))
    have hsub : Desingularization.LogRegularModels.spanIn R' (i '' π R) ⊆ Desingularization.LogRegularModels.spanIn R' {i g} := by
      unfold Desingularization.LogRegularModels.spanIn
      rw [SetLike.coe_subset_coe, Submodule.span_le]
      rintro _ ⟨f, hf, rfl⟩
      rw [hg] at hf
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hf
      refine Submodule.mem_span_singleton.2 ⟨⟨i r, hdom.1 ((apply_mem_map_iff i R r).2 r.2)⟩, ?_⟩
      change (i r : K') * i g = i (r • g)
      rw [Subalgebra.smul_def, smul_eq_mul, map_mul]
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (hsub h1)
    rw [Subalgebra.smul_def, smul_eq_mul] at hc
    have hig0 : i g ≠ 0 := right_ne_zero_of_mul_eq_one hc
    have huR' : Desingularization.LogRegularModels.IsUnitIn R' (i g) :=
      ⟨hdom.1 ((apply_mem_map_iff i R g).2 hgR), hig0, by rw [← eq_inv_of_mul_eq_one_left hc]; exact c.2⟩
    have huR : Desingularization.LogRegularModels.IsUnitIn R g := by
      by_contra hn
      exact ((dominates_comap_of_dominates_map i hdom).2 ⟨hgR, hn⟩).2 ((isUnit_comap_iff i R' g).2 huR')
    obtain ⟨-, hg0, hgi⟩ := huR
    refine ⟨by rw [hg]; exact Submodule.mem_span_singleton.2 ⟨⟨g⁻¹, hgi⟩, by
      rw [Subalgebra.smul_def, smul_eq_mul]; exact inv_mul_cancel₀ hg0⟩, ?_⟩
    have hptR : IsPoint R := by
      obtain ⟨A, hA, hRA, -⟩ := hV.pt hX hRX
      exact ⟨A, hA, hRA⟩
    have hpt := hB.pt hptR
    haveI : IsIntegrallyClosed R := hpt.2.2.2.2.2.1
    haveI : IsIntegrallyClosed (R.map i) :=
      IsIntegrallyClosed.of_equiv (Subalgebra.equivMapOfInjective R i i.toRingHom.injective).toRingEquiv
    have hS : ∀ x ∈ R.map i, x ∈ i.fieldRange := by
      rintro _ ⟨b, -, rfl⟩; exact ⟨b, rfl⟩
    haveI : IsIntegrallyClosed (R.map i ⊔ Algebra.adjoin k (Set.range v) : Subalgebra k K') :=
      isIntegrallyClosed_sup_adjoin_of_algebraicIndependent (R.map i) v (algebraicIndependent_of_le_fieldRange i (R.map i) hS v hQ.2.1)
    have hv0 : ∀ a, v a ≠ 0 := fun a => hQ.2.1.ne_zero a
    have hm : (∏ a, v a) ∈ (R.map i ⊔ Algebra.adjoin k (Set.range v) : Subalgebra k K') :=
      prod_mem fun a _ => mem_sup_adjoin_range (R.map i) v a
    have hm0 : (∏ a, v a) ≠ 0 := Finset.prod_ne_zero_iff.2 fun a _ => hv0 a
    haveI := isIntegrallyClosed_away hB (R.map i ⊔ Algebra.adjoin k (Set.range v)) hm hm0
    have hDa : (R.map i ⊔ Algebra.adjoin k (Set.range v)) ≤
        away (R.map i ⊔ Algebra.adjoin k (Set.range v)) (∏ a, v a) :=
      fun x hx => Algebra.subset_adjoin (Or.inl hx)
    have hfr : ∀ z : K', ∃ a ∈ away (R.map i ⊔ Algebra.adjoin k (Set.range v)) (∏ a, v a),
        ∃ b ∈ away (R.map i ⊔ Algebra.adjoin k (Set.range v)) (∏ a, v a), b ≠ 0 ∧ z = a / b := fun z => by
      obtain ⟨a, ha, b, hb, hb0, hz⟩ := exists_eq_div_of_adjoin_eq_top i R hpt.2.2.1 v hQ.2.2 z
      exact ⟨a, hDa ha, b, hDa hb, hb0, hz⟩
    have hch : cubeChartOfGenerator i R g v N = away (R.map i ⊔ Algebra.adjoin k (Set.range v)) (∏ a, v a) := by
      unfold cubeChartOfGenerator
      rw [adjoin_eq_away_prod_of_isUnit i R v N g hgR hg0 hgi hv0]
      exact normalize_eq_self_of_integrallyClosed _ (mem_of_isIntegral_of_isIntegrallyClosed _ hfr)
    have hs2 : R' ∈ Desingularization.LogRegularModels.spec (away (R.map i ⊔ Algebra.adjoin k (Set.range v)) (∏ a, v a)) := by
      rw [← hch, ← cubeChart_eq_cubeChartOfGenerator i R π v N g hg]; exact hspec'
    exact comap_mem_spec_of_mem_spec_away hB i R v hQ.2.1 hs2

end Desingularization.SemistableReduction.BallFamilies
