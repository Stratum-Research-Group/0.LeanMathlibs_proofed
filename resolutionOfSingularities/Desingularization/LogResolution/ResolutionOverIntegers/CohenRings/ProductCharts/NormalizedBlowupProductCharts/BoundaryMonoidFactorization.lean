import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.FractionNormExtension
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.MonomialDivisibility
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.RegularParametersAscend
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.UnitBallGaussNorm

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence IsLocalRing

universe u

namespace FractionNormProducts

variable {kb Kb K : Type u} [Field kb] [Field Kb] [Algebra kb Kb] [Field K] [Algebra kb K] {N : ℕ}

theorem exists_boundaryMonoid_factorization [Desingularization.LogResolution.FFiniteCharPos kb] (hC : ProductPullbackNormAndSncPrincipal.PartOfRegularSystemOfParametersAscends kb) (ib : Kb →ₐ[kb] K) (β : Fin N → K)
    (hind : AlgebraicIndependent ib.fieldRange β)
    (hgen : IntermediateField.adjoin kb (Set.range ib ∪ Set.range β) = ⊤) (Ab : Subalgebra kb Kb) (h : K)
    (R' : Subalgebra kb K) (π : IdealSheaf kb Kb) (π' : IdealSheaf kb K) (g : Kb) (hA : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsAffineChart Ab)
    (hh : h ∈ Algebra.adjoin kb ((ib '' (Ab : Set Kb)) ∪ Set.range β)) (h0 : h ≠ 0)
    (hR' : R' ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spec (productChart ib β Ab h))
    (hπ : π (R'.comap ib) = spanIn (R'.comap ib) {g}) (hs : IsSncAt π (R'.comap ib))
    (hπ' : π' R' = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spanIn R' {ib g}) (hgR : g ∈ R'.comap ib) :
    ∃ (s : ℕ) (x : Fin s → Kb), (∀ l, x l ∈ boundaryMonoid π (R'.comap ib)) ∧
      ∀ m ∈ boundaryMonoid π' R', ∃ (w : K) (μ : Fin s → ℕ), Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsUnitIn R' w ∧ m = w * ∏ l, ib (x l) ^ μ l := by
  classical
  have hB0 : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms kb := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.chartAxioms_of_isNoetherianRing kb
  have hG0 := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.gradingProperties_of_chartAxioms (k := kb) hB0
  have hV0 : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties kb := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.varietyProperties_of_gradingProperties (k := kb) hB0 hG0
  have hI0 : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheafProperties kb := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealSheafProperties_of_varietyProperties (k := kb) hB0 hG0 hV0
  have hAB : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.SubalgebraSpecProperties kb := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.subalgebraSpec_properties kb
  have hc : R'.comap ib ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spec Ab := WeightedProductChart.comap_mem_spec_of_mem_spec_productChart ib β hind Ab hh h0 hR'
  have hg0 : g ≠ 0 := by
    rintro rfl
    obtain ⟨C, -⟩ := hs
    obtain ⟨a₀, ha₀, -, hrad⟩ := C.bdry
    set m : Kb := ((∏ i, C.e i ^ a₀ i : Kbˣ) : Kb) with hm
    have hmR : m ∈ R'.comap ib := C.mem a₀ ha₀
    have hmm : m ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.radicalIn (R'.comap ib) {m} :=
      ⟨hmR, 1, by rw [pow_one]; exact Submodule.subset_span rfl⟩
    rw [← hrad, hπ] at hmm
    obtain ⟨-, n, hn⟩ := hmm
    have hz : ∀ y ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn (R'.comap ib) {(0 : Kb)},
        y ∈ (⊥ : Submodule (R'.comap ib) Kb) := fun y hy => by
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy
      rw [smul_zero]; exact Submodule.zero_mem _
    have h0' := (Submodule.span_le.2 hz) hn
    rw [Submodule.mem_bot] at h0'
    exact Units.ne_zero _ (pow_eq_zero_iff'.1 h0').1
  obtain ⟨a, ha, b, hb, hbU, hgab⟩ := (hAB.spec_iff.1 hc).2.2 g hgR
  have hb0 : b ≠ 0 := hbU.2.1
  have hch' := hAB.away_chart hA hb hb0
  have hcA : R'.comap ib ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spec (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.localizationAway Ab b) := by
    rw [hch'.2]; exact ⟨hc, hbU⟩
  have hgA : g ∈ Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.localizationAway Ab b :=
    (hAB.mem_away hb hb0).2 ⟨1, by rw [pow_one, hgab, mul_div_cancel₀ _ hb0]; exact ha⟩
  have hX : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalVariety (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.localizationAway Ab b)) := hV0.spec_var hch'.1
  have hπ0 : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsCoherentIdeal (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.localizationAway Ab b))
      (fun R => Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R {g}) :=
    hI0.loc (fun R hR => ⟨Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.localizationAway Ab b, {g}, hch'.1, hR,
      ⟨Set.singleton_subset_iff.2 hgA, fun _ _ => rfl⟩, g, rfl, hg0⟩)
  have hs0 : IsSncAt (fun R => Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R {g}) (R'.comap ib) := by
    show ∃ C : LogCoordinates (R'.comap ib) (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn (R'.comap ib) {g}), ∀ a, a ∈ C.Q ↔ ∀ i, 0 ≤ a i
    rw [← hπ]; exact hs
  obtain ⟨_, hreg, s, x, α, hx, hα, hπx⟩ :=
    Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncPrincipalIffRegularMonomial.exists_regular_monomial_of_isStrictNormalCrossingsPrincipal (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialDegreeIdeal.isRegularLocalRingOfSnc kb) _ _ _ hX hcA hπ0 ⟨hs0, g, rfl⟩
  obtain ⟨u₀, hu₀⟩ : ∃ u₀ : R'.comap ib, g = (u₀ : Kb) * ((∏ l, x l ^ α l : R'.comap ib) : Kb) := by
    have : g ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn (R'.comap ib) {g} := Submodule.subset_span rfl
    rw [hπx] at this
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 this
    exact ⟨t, ht.symm⟩
  obtain ⟨u₁, hu₁⟩ : ∃ u₁ : R'.comap ib, ((∏ l, x l ^ α l : R'.comap ib) : Kb) = (u₁ : Kb) * g := by
    have : ((∏ l, x l ^ α l : R'.comap ib) : Kb) ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn (R'.comap ib) {g} := by
      rw [hπx]; exact Submodule.subset_span rfl
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 this
    exact ⟨t, ht.symm⟩
  have hxM : ∀ l, (x l : Kb) ∈ boundaryMonoid π (R'.comap ib) := by
    intro l
    obtain ⟨c, hc⟩ : x l ∣ ∏ j, x j ^ α j :=
      dvd_trans (dvd_pow_self _ (by have := hα l; omega)) (Finset.dvd_prod_of_mem _ (Finset.mem_univ l))
    refine ⟨(x l).2, fun h0x => hg0 ?_, fun y hy => ?_⟩
    · rw [hu₀, hc, Subalgebra.coe_mul, h0x, zero_mul, mul_zero]
    · rw [hπ] at hy
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hy
      refine ⟨by rw [Subalgebra.smul_def]; exact (R'.comap ib).mul_mem t.2 hgR, 1, ?_⟩
      rw [pow_one]
      refine Submodule.mem_span_singleton.2 ⟨t * u₀ * c, ?_⟩
      rw [Subalgebra.smul_def, Subalgebra.smul_def, hu₀, hc]
      simp only [Subalgebra.coe_mul]
      ring
  refine ⟨s, fun l => x l, hxM, fun m hm => ?_⟩
  obtain ⟨hmR, hm0, hmrad⟩ := hm
  have hlocR' : IsLocalRing R' := hAB.loc_iff.1 (hAB.spec_iff.1 hR').1
  have hreg' : IsRegularLocalRing R' := WeightedProductChart.isRegularLocalRing_of_isRegularLocalRing_comap ib β hind hgen hA hh h0 hR' hreg
  have hx' := hC Kb K ib β hind hgen Ab h R' hA hh h0 hR' x hx
  have hgπ : ib g ∈ π' R' := by rw [hπ']; exact Submodule.subset_span rfl
  obtain ⟨-, n, hn⟩ := hmrad hgπ
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hn
  rw [Subalgebra.smul_def] at hr
  have hP' : ∏ l, ib (x l : Kb) ^ α l = ib u₁ * ib g := by
    rw [← map_mul, ← hu₁]
    simp only [SubmonoidClass.coe_finsetProd, SubmonoidClass.coe_pow, map_prod, map_pow]
  have hdvd : (⟨m, hmR⟩ : R') ∣ ∏ l, (⟨ib (x l), (x l).2⟩ : R') ^ (n * α l) := by
    refine ⟨r * ⟨ib u₁, u₁.2⟩ ^ n, Subtype.ext ?_⟩
    simp only [Subalgebra.coe_mul, SubmonoidClass.coe_finsetProd, SubmonoidClass.coe_pow]
    calc ∏ l, ib (x l : Kb) ^ (n * α l) = (∏ l, ib (x l : Kb) ^ α l) ^ n := by
          rw [← Finset.prod_pow]; exact Finset.prod_congr rfl fun l _ => by rw [← pow_mul, mul_comm]
      _ = (ib u₁ * ib g) ^ n := by rw [hP']
      _ = m * ((r : K) * ib u₁ ^ n) := by rw [mul_pow, ← hr]; ring
  obtain ⟨μ, w, hw, hmw, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.dvdMonomialIsUnitMulMonomial R' s _ (fun l => n * α l) ⟨m, hmR⟩ hx' hdvd
  refine ⟨w, μ, (isUnit_iff_isUnitIn w).1 hw, ?_⟩
  have := congrArg (fun y : R' => (y : K)) hmw
  simp only [Subalgebra.coe_mul, SubmonoidClass.coe_finsetProd, SubmonoidClass.coe_pow] at this
  exact this

end FractionNormProducts

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.UnitBallGaussNorm
