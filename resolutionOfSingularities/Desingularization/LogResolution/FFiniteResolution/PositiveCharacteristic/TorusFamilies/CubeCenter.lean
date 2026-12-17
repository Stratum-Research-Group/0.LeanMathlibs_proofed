import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.AdjoinLocalizationAway
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ExistsUniqueCenterOfMemMonomialCube
universe u

variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem cubeCenter_of_subalgebraSpec_of_variety (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) : ExistsUniqueCenterOfMemMonomialCube k := by
  intro K K' _ _ _ _ i ι _ v N X π hQ hX hπ hP R' hR'
  obtain ⟨R, hRX, hdom, hspec⟩ := hR'
  have hspec' : R' ∈ spec (cubeChart i R π v N) := hspec
  have hl : BirationalSubalgebras.IsLocalSubalgebra R' := ((hB.spec_iff).1 hspec').1
  have hπR : π R ⊆ R := idealSheaf_subset hB hV hX hπ hRX
  refine ⟨R, hRX, hdom, hspec', fun R₁ h1 hd1 => eq_of_dominates_map hV i hX hRX h1 hl hdom hd1, isLocalRing_comap i hl,
    dominates_comap i hdom, fun J => pullbackIdeal_eq_spanIn_image_of_dominates hV i hX hRX hl hdom J, fun g hg => ?_, fun h1 => ?_⟩
  · have he := cubeChart_eq_cubeChartOfGenerator i R π v N g hg
    refine ⟨he, fun a => apply_mem_and_generator_mem_radicalIn_of_mem_spec hB i R v N g ?_ hQ.2.1 (he ▸ hspec') a⟩
    exact hπR (by rw [hg]; exact Submodule.subset_span (Set.mem_singleton g))
  · rw [pullbackIdeal_eq_spanIn_image_of_dominates hV i hX hRX hl hdom π] at h1
    obtain ⟨g, hg⟩ := hP R hRX
    have hgR : g ∈ R := hπR (by rw [hg]; exact Submodule.subset_span (Set.mem_singleton g))
    have hsub : spanIn R' (i '' π R) ⊆ spanIn R' {i g} := by
      unfold spanIn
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
    have huR' : IsUnitIn R' (i g) :=
      ⟨hdom.1 ((apply_mem_map_iff i R g).2 hgR), hig0, by rw [← eq_inv_of_mul_eq_one_left hc]; exact c.2⟩
    have huR : IsUnitIn R g := by
      by_contra hn
      exact ((dominates_comap i hdom).2 ⟨hgR, hn⟩).2 ((isUnitIn_comap_iff i R' g).2 huR')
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
      prod_mem fun a _ => apply_mem_sup_adjoin_range (R.map i) v a
    have hm0 : (∏ a, v a) ≠ 0 := Finset.prod_ne_zero_iff.2 fun a _ => hv0 a
    haveI := isIntegrallyClosed_localizationAway hB (R.map i ⊔ Algebra.adjoin k (Set.range v)) hm hm0
    have hDa : (R.map i ⊔ Algebra.adjoin k (Set.range v)) ≤
        localizationAway (R.map i ⊔ Algebra.adjoin k (Set.range v)) (∏ a, v a) :=
      fun x hx => Algebra.subset_adjoin (Or.inl hx)
    have hfr : ∀ z : K', ∃ a ∈ localizationAway (R.map i ⊔ Algebra.adjoin k (Set.range v)) (∏ a, v a),
        ∃ b ∈ localizationAway (R.map i ⊔ Algebra.adjoin k (Set.range v)) (∏ a, v a), b ≠ 0 ∧ z = a / b := fun z => by
      obtain ⟨a, ha, b, hb, hb0, hz⟩ := exists_eq_div_of_mem_sup_adjoin i R hpt.2.2.1 v hQ.2.2 z
      exact ⟨a, hDa ha, b, hDa hb, hb0, hz⟩
    have hch : cubeChartOfGenerator i R g v N = localizationAway (R.map i ⊔ Algebra.adjoin k (Set.range v)) (∏ a, v a) := by
      unfold cubeChartOfGenerator
      rw [adjoin_eq_localizationAway_of_inv_mem i R v N g hgR hg0 hgi hv0]
      exact normalization_eq_self_of_forall_isIntegral_mem _ (mem_of_isIntegral_of_forall_eq_div _ hfr)
    have hs2 : R' ∈ spec (localizationAway (R.map i ⊔ Algebra.adjoin k (Set.range v)) (∏ a, v a)) := by
      rw [← hch, ← cubeChart_eq_cubeChartOfGenerator i R π v N g hg]; exact hspec'
    exact comap_mem_spec_of_mem_spec_localizationAway hB i R v hQ.2.1 hs2

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
