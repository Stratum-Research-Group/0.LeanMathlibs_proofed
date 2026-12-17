import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.BoundaryMonoidFactorization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.ResidueExpansion
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.UnitBallGaussNorm

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence

universe u

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity in
def ProductChartUniformBallOfGeneratorMem (kb : Type u) [Field kb] : Prop := ∀ (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p]
  [PerfectRing O p] (Vp : PerfectCompleteValuation p O) (Kb K : Type u) [Field Kb] [Algebra kb Kb] [Field K]
  [Algebra kb K] {N : ℕ} (ib : Kb →ₐ[kb] K) (β : Fin N → K),
  AlgebraicIndependent ib.fieldRange β → IntermediateField.adjoin kb (Set.range ib ∪ Set.range β) = ⊤ →
  ∀ (Ab : Subalgebra kb Kb) (h : K) (R' : Subalgebra kb K) (π : IdealSheaf kb Kb) (π' : IdealSheaf kb K) (g : Kb),
  Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsAffineChart Ab → h ∈ Algebra.adjoin kb ((ib '' (Ab : Set Kb)) ∪ Set.range β) → h ≠ 0 →
  R' ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spec (productChart ib β Ab h) →
  π (R'.comap ib) = spanIn (R'.comap ib) {g} → IsSncAt π (R'.comap ib) → π' R' = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spanIn R' {ib g} → g ∈ R'.comap ib →
  ∀ (z : TiltPoint Vp kb K) (τ : TiltPoint Vp kb Kb), TiltPointRestriction.IsRestriction ib z τ → R' ≤ z.R →
    (∀ f ∈ R', z.seminorm f ≤ 1 ∧ (z.seminorm f < 1 ↔ ¬ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsUnitIn R' f)) →
  (∀ ψ : R' →+* FractionRing O, IsUnitBallPoint Vp π' R' z ψ → IsUnitBallPoint Vp π (R'.comap ib) τ (ψ.comp (comapInclusion ib R'))) ∧
  (∀ φ : R'.comap ib →+* FractionRing O, IsUnitBallPoint Vp π (R'.comap ib) τ φ →
     ∃ ψ : R' →+* FractionRing O, IsUnitBallPoint Vp π' R' z ψ ∧ ψ.comp (comapInclusion ib R') = φ)

theorem productChartUniformBallOfGeneratorMem_of_ascends (kb : Type u) [Field kb] [Desingularization.LogResolution.FFiniteCharPos kb] (hC : ProductPullbackNormAndSncPrincipal.PartOfRegularSystemOfParametersAscends kb) : ProductChartUniformBallOfGeneratorMem kb := by
  intro p _ O _ _ _ Vp Kb K _ _ _ _ N ib β hind hgen Ab h R' π π' g hA hh h0 hR' hπ hs hπ' hgR z τ hres hRz hzv
  refine ⟨fun ψ hψ => FractionNormProducts.isUnitBallPoint_comp_comapHom ib R' π π' g hπ hπ' hgR z τ hres ψ hψ, fun φ hφ => ?_⟩
  classical
  obtain ⟨hφR, ϖ, hϖ, hb1, hb2, hcl0, -⟩ := id hφ
  obtain ⟨ψ, hclϖ, hext⟩ := FractionNormProducts.exists_extension_fractionNorm_sub_le ib β hind hgen Ab h R' hA hh h0 hR' z τ hres hRz hzv φ hφR (Vp.v ϖ) hϖ
    (fun f => by exact_mod_cast hcl0 f)
  have hclψ : ∀ f : R', fractionNorm Vp (ψ f - z.η (Subalgebra.inclusion hRz f)) < 1 := fun f => (hclϖ f).trans_lt hϖ
  have hgπ : g ∈ π (R'.comap ib) := by rw [hπ]; exact Submodule.subset_span rfl
  have hgR' : ib g ∈ R' := hgR
  have hz1 : ∀ f : R', (fractionNorm Vp (z.η (Subalgebra.inclusion hRz f)) : ℝ) ≤ 1 := fun f => by
    have := (hzv f f.2).1
    rwa [TiltPointSeminorm.seminorm_eq_fractionNorm_residueMap (hRz f.2)] at this
  have hzπ : ∀ f ∈ π' R', ∃ hf : f ∈ R', fractionNorm Vp (z.η (Subalgebra.inclusion hRz ⟨f, hf⟩)) ≤ Vp.v ϖ := by
    intro f hf
    rw [hπ'] at hf
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hf
    refine ⟨R'.mul_mem t.2 hgR', ?_⟩
    have e0 : (⟨t • ib g, R'.mul_mem t.2 hgR'⟩ : R') = t * ⟨ib g, hgR'⟩ := rfl
    have e1 : z.η (Subalgebra.inclusion hRz ⟨ib g, hgR'⟩) = τ.η ⟨g, hφR hgR⟩ := (hres.2 _ _ _).symm
    have h1 := hb1 g hgπ
    rw [TiltPointSeminorm.seminorm_eq_fractionNorm_residueMap (hφR hgR)] at h1
    rw [e0, map_mul, map_mul, NormFunctionTransfer.fractionNorm_mul, e1]
    exact (mul_le_of_le_one_left bot_le (by exact_mod_cast hz1 t)).trans (by exact_mod_cast h1)
  refine ⟨ψ, ⟨hRz, ϖ, hϖ, fun f hf => ?_, fun f hf => ?_, fun f => by exact_mod_cast hclϖ f, fun m hm => ?_⟩, hext⟩
  · obtain ⟨hfR, h1⟩ := hzπ f hf
    rw [TiltPointSeminorm.seminorm_eq_fractionNorm_residueMap (hRz hfR)]; exact_mod_cast h1
  · obtain ⟨hfR, h1⟩ := hzπ f hf
    have h2 := NormFunctionTransfer.fractionNorm_add_le_max Vp (ψ f - z.η (Subalgebra.inclusion hRz f)) (z.η (Subalgebra.inclusion hRz f))
    rw [sub_add_cancel] at h2
    exact_mod_cast h2.trans (max_le (hclϖ f) h1)
  obtain ⟨s, x, hxM, hfac⟩ := FractionNormProducts.exists_boundaryMonoid_factorization hC ib β hind hgen Ab h R' π π' g hA hh h0 hR' hπ hs hπ' hgR
  obtain ⟨w, μ, hwU, hmw⟩ := hfac m hm
  set xb : Fin s → R'.comap ib := fun l => ⟨x l, (hxM l).1⟩ with hxb
  have hmR : m = ⟨w, hwU.1⟩ * ∏ l, comapInclusion ib R' (xb l) ^ μ l := by
    apply Subtype.ext
    rw [Subalgebra.coe_mul, SubmonoidClass.coe_finsetProd]
    simp only [SubmonoidClass.coe_pow, FractionNormProducts.coe_comapHom, hxb]
    exact hmw
  set zR : R' →+* FractionRing O := z.η.comp (Subalgebra.inclusion hRz).toRingHom with hzR
  have hw1 : fractionNorm Vp (zR ⟨w, hwU.1⟩) = 1 := by
    have h1 := hzv w hwU.1
    rw [TiltPointSeminorm.seminorm_eq_fractionNorm_residueMap (hRz hwU.1)] at h1
    have h2 : ¬ ((fractionNorm Vp (z.η ⟨w, hRz hwU.1⟩) : ℝ) < 1) := fun hlt => h1.2.1 hlt hwU
    have h3 : (fractionNorm Vp (zR ⟨w, hwU.1⟩) : ℝ) = 1 := le_antisymm h1.1 (not_lt.1 h2)
    exact_mod_cast h3
  have key : fractionNorm Vp (ψ m - zR m) < fractionNorm Vp (zR m) := by
    rw [hmR, map_mul, map_mul, map_prod, map_prod]
    simp only [map_pow]
    apply FractionNormProducts.fractionNorm_mul_sub_mul_lt
    · rw [hw1]; exact hclψ _
    · apply FractionNormProducts.fractionNorm_prod_sub_prod_lt
      intro l _
      apply FractionNormProducts.fractionNorm_pow_sub_pow_lt
      have e1 : ψ (comapInclusion ib R' (xb l)) = φ (xb l) := by rw [← hext]; rfl
      have e2 : zR (comapInclusion ib R' (xb l)) = τ.η (Subalgebra.inclusion hφ.1 (xb l)) := (hres.2 _ _ _).symm
      rw [e1, e2]
      have h3 := IsUnitBallPoint.fractionNorm_sub_lt_seminorm_of_mem_boundaryMonoid Vp hφ (xb l) (hxM l)
      rw [TiltPointSeminorm.seminorm_eq_fractionNorm_residueMap (hφ.1 (xb l).2)] at h3
      exact_mod_cast h3
  rw [TiltPointSeminorm.seminorm_eq_fractionNorm_residueMap (hRz m.2)]
  exact_mod_cast key

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.UnitBallGaussNorm
