import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.RadicalUnitMulMonomial
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SncCoordinateDrop Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.CompositeValuationRing Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.RestrictResidueMap

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.NormalizedBlowupProperties

variable (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))]

theorem boundaryMonomial_lifts : BoundaryMonomialLifts.{u} p := by
  intro K _ _ _ h _ R hRW hRO _hoff _hZ hsnc hprin mb hmb
  obtain ⟨C, hS⟩ := hsnc.1
  obtain ⟨hOW, hvalO, hnO⟩ := mem_modelSpace_of_mem_divisors h h.hO
  haveI := hnO
  have hps := MonomialBlowupCenter.pullback_boundaryIdeal_subset h.F R
  obtain ⟨i, hxiO, hiff, hcen⟩ := exists_boundaryEquation_center_of_le (isNormalVariety_modelSpace h) hRW C hS hOW hvalO hRO (spanIn_boundaryIdealWithDivisors_subset_nonUnitsIn hRO hvalO h.hO hps)
  obtain ⟨chart, hA0, hRA0, -⟩ := exists_isNormalAffineChart_of_mem (isNormalVariety_modelSpace h) hRW
  have hpt : IsChartPoint R := ⟨chart, hA0, hRA0⟩
  haveI := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialDegreeIdeal.isLocalRing_of_isChartPoint hpt
  haveI := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialDegreeIdeal.isNoetherianRing_of_isChartPoint hpt
  have hxm := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialDegreeIdeal.boundaryEquation_mem C hS
  have hf := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialDegreeIdeal.maximalIdealGenerators_mem_maximalIdeal C hS
  have hspan := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialDegreeIdeal.span_maximalIdealGenerators C hS
  have hker := ker_restrictResidueMap_eq_span h hRO C hS i hiff
  have hsurj := restrictResidueMap_surjective h.ρ hRO
  have hreg := isRegularLocalRing_of_ker_eq_span (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialDegreeIdeal.maximalIdealGenerators C hxm) hf hspan C.dim (restrictResidueMap h.ρ hRO) hsurj i hker
  have hSX := residueSubalgebra_mem_componentFrame_space h hRW hRO hcen hreg
  obtain ⟨g, hg⟩ := hprin
  have hgU := isUnitIn_component_of_pullback_eq_span h hRW hRO hg
  have hgπ : g ∈ pullback h.F.X h.F.π R := by rw [hg]; exact Submodule.subset_span rfl
  have hgR : g ∈ R := hps hgπ
  have hbd : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback h.F.X h.F.π) h.D R ⊆ radicalIn R {g} := by
    intro z hz
    refine ⟨MonomialBlowupCenter.boundaryIdealWithDivisors_subset h.F h.D R hz, 1, ?_⟩
    rw [pow_one]
    have hsub : {f | ∃ a ∈ pullback h.F.X h.F.π R, ∃ b ∈ Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.allDivisorsIdeal h.D R, f = a * b} ⊆ spanIn R {g} := by
      rintro _ ⟨a, ha, b, hb, rfl⟩
      rw [hg] at ha
      obtain ⟨r, hr, rfl⟩ := mem_spanIn_singleton_iff.1 ha
      exact mem_spanIn_singleton_iff.2 ⟨r * b, R.mul_mem hr hb.1, by ring⟩
    exact Submodule.span_le.2 hsub hz
  obtain ⟨a, haQ, u, huU, hgeq⟩ := C.mono g hgR hgU.2.1 hbd
  have hann := (hS a).1 haQ
  obtain ⟨bn, hab⟩ : ∃ bn : Fin C.r → ℕ, a = fun l => ((bn l : ℕ) : ℤ) :=
    ⟨fun l => (a l).toNat, funext fun l => (Int.toNat_of_nonneg (hann l)).symm⟩
  subst hab
  beta_reduce at hgeq
  rw [Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialDegreeIdeal.coe_prod_chartUnits_zpow] at hgeq
  have hbi : bn i = 0 := by
    by_contra hne
    have hxp : C.boundaryEquation i ^ bn i ∈ nonUnitsIn h.O := by
      obtain ⟨k', hk'⟩ : ∃ k', bn i = k' + 1 := ⟨bn i - 1, by omega⟩
      rw [hk', pow_succ, mul_comm]
      exact AdmissibleIdealPullback.mul_mem_nonUnitsIn hxiO (h.O.pow_mem (hRO (hxm i)) _)
    have hrest : ∏ l ∈ Finset.univ.erase i, C.boundaryEquation l ^ bn l ∈ h.O :=
      Subalgebra.prod_mem _ (fun l _ => h.O.pow_mem (hRO (hxm l)) _)
    have e : g = C.boundaryEquation i ^ bn i * ((∏ l ∈ Finset.univ.erase i, C.boundaryEquation l ^ bn l) * u) := by
      rw [hgeq]; unfold monomial
      rw [← Finset.mul_prod_erase Finset.univ (fun l => C.boundaryEquation l ^ bn l) (Finset.mem_univ i)]; ring
    have hgn : g ∈ nonUnitsIn h.O := by
      rw [e]; exact AdmissibleIdealPullback.mul_mem_nonUnitsIn hxp (h.O.mul_mem hrest (hRO huU.1))
    exact hgn.2 hgU
  set xB : Fin C.r → R := fun l => Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialDegreeIdeal.maximalIdealGenerators C hxm (Sum.inl l) with hxB
  set uB : R := ⟨u, huU.1⟩ with huBdef
  have huB : IsUnit uB := (NormalAffineChart.isUnitIn_iff_isUnit uB).1 huU
  have hgB : g = ((uB * ∏ l, xB l ^ bn l : R) : K) := by
    rw [hgeq]; simp [uB, xB, monomial, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialDegreeIdeal.maximalIdealGenerators, LogCoordinates.boundaryEquation]
  set φ := restrictResidueMap h.ρ hRO with hφ
  set bS : residueSubalgebra h.O h.ρ R := ∏ l ∈ Finset.univ.erase i, φ (xB l) with hbS
  have hbID : (bS : h.KH) ∈ Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.allDivisorsIdeal (traceDivisors h.F h.D h.O h.ρ) (residueSubalgebra h.O h.ρ R) := by
    show (bS : h.KH) ∈ residueSubalgebra h.O h.ρ R ∧ ∀ T ∈ ⋃ j, traceDivisors h.F h.D h.O h.ρ j, residueSubalgebra h.O h.ρ R ≤ T →
      (bS : h.KH) ∈ nonUnitsIn T
    refine ⟨bS.2, fun T hT hST => ?_⟩
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hT
    obtain ⟨l, hli, hxO, hlT⟩ := exists_boundaryEquation_mem_nonUnits_of_traceDivisors h hRW hRO C hS rfl i hiff hcen hj hST
    have hlm : l ∈ Finset.univ.erase i := Finset.mem_erase.2 ⟨hli, Finset.mem_univ l⟩
    have e := (Finset.mul_prod_erase (Finset.univ.erase i) (fun l => φ (xB l)) hlm).symm
    rw [show bS = _ from e, MulMemClass.coe_mul]
    exact AdmissibleIdealPullback.mul_mem_nonUnitsIn hlT (hST (SetLike.coe_mem _))
  have hgO : g ∈ h.O := hRO hgR
  have hρg : h.ρ ⟨g, hgO⟩ ∈ pullback h.FH.X h.FH.π (residueSubalgebra h.O h.ρ R) := by
    refine Submodule.subset_span ⟨residueSubalgebra h.O h.ρ R, hSX, ⟨le_rfl, subset_rfl⟩, ?_⟩
    rw [h.hfr.2.1 _ hSX]
    exact MonomialBlowupCenter.residueMap_mem_boundaryIdealOnClosure h hRW hRO hgπ hgO
  have ht : h.ρ ⟨g, hgO⟩ * (bS : h.KH) ∈
      Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback h.FH.X h.FH.π) (traceDivisors h.F h.D h.O h.ρ) (residueSubalgebra h.O h.ρ R) :=
    Submodule.subset_span ⟨_, hρg, _, hbID, rfl⟩
  obtain ⟨-, n, hn⟩ := hmb.2.2 ht
  set mbS : residueSubalgebra h.O h.ρ R := ⟨mb, hmb.1⟩ with hmbS
  have hmbS0 : mbS ≠ 0 := fun h0 => hmb.2.1 (congrArg Subtype.val h0)
  have hρgc : h.ρ ⟨g, hgO⟩ = ((φ (uB * ∏ l, xB l ^ bn l) : residueSubalgebra h.O h.ρ R) : h.KH) := by
    rw [coe_restrictResidueMap]; congr 1; exact Subtype.ext hgB
  have htc : ((φ uB * (∏ l, φ (xB l) ^ bn l) * bS : residueSubalgebra h.O h.ρ R) : h.KH) = h.ρ ⟨g, hgO⟩ * (bS : h.KH) := by
    rw [hρgc, map_mul, map_prod]; simp only [map_pow]; rfl
  have hn' : (φ uB * (∏ l, φ (xB l) ^ bn l) * ∏ l ∈ Finset.univ.erase i, φ (xB l)) ^ n ∈ Ideal.span {mbS} := by
    obtain ⟨r, hr, hr'⟩ := mem_spanIn_singleton_iff.1 hn
    refine Ideal.mem_span_singleton'.2 ⟨⟨r, hr⟩, Subtype.ext ?_⟩
    show r * mb = (((φ uB * (∏ l, φ (xB l) ^ bn l) * bS) ^ n : residueSubalgebra h.O h.ρ R) : h.KH)
    rw [SubmonoidClass.coe_pow, htc, hr']
  have hP := prod_erase_mem_radical_of_pow_mem i (fun l => φ (xB l)) bn hbi (φ uB) mbS (huB.map φ) n hn'
  obtain ⟨γ, uu, huu, -, hφm⟩ := exists_unit_mul_monomial_map_eq (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialDegreeIdeal.maximalIdealGenerators C hxm) hf hspan C.dim φ hsurj i hker mbS hmbS0 hP
  refine ⟨((uu * ∏ l, xB l ^ γ l : R) : K), ⟨SetLike.coe_mem _, ?_, ?_⟩, hRO (SetLike.coe_mem _), ?_⟩
  · intro h0
    have h0' : (uu * ∏ l, xB l ^ γ l) = 0 := Subtype.ext h0
    have := hφm
    rw [h0', map_zero] at this
    exact hmbS0 this.symm
  · intro z hz
    exact mem_radicalIn_unit_mul_monomial C hS γ uu huu ⟨MonomialBlowupCenter.boundaryIdealWithDivisors_subset h.F h.D R hz, 1, by rw [pow_one]; exact Submodule.subset_span hz⟩
  · exact congrArg Subtype.val hφm

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.NormalizedBlowupProperties
