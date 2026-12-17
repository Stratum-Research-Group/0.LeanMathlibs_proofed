import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.SpecAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.TiltChartLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ResidueBoundaryIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.RestrictResidueMap Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ResidueMapLift Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.CompositeValuationRing
open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SncCoordinateDrop IsLocalRing

universe u

noncomputable section

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.TraceSnc

theorem mem_of_valuationRing_le_of_not_mem {k L : Type u} [CommRing k] [Field L] [Algebra k L] {T U : Subalgebra k L}
    (hT : ∀ x : L, x ∈ T ∨ x⁻¹ ∈ T) [IsNoetherianRing T] (hTLeU : T ≤ U) {x : L} (hxU : x ∈ U) (hxT : x ∉ T)
    (y : L) : y ∈ U := by
  by_cases hyT : y ∈ T
  · exact hTLeU hyT
  have hxi : x⁻¹ ∈ T := (hT x).resolve_left hxT
  have hyi : y⁻¹ ∈ T := (hT y).resolve_left hyT
  have hy0 : y ≠ 0 := by rintro rfl; exact hyT T.zero_mem
  have hx0 : x ≠ 0 := by rintro rfl; exact hxT T.zero_mem
  by_contra hyU
  have key : ∀ n : ℕ, y⁻¹ * x ^ n ∈ T := by
    intro n
    rcases hT (y⁻¹ * x ^ n) with h | h
    · exact h
    · exfalso; apply hyU
      have e : y = (y⁻¹ * x ^ n)⁻¹ * x ^ n := by field_simp
      rw [e]; exact U.mul_mem (hTLeU h) (U.pow_mem hxU n)
  set a : T := ⟨x⁻¹, hxi⟩ with ha
  have hI : Ideal.span {a} ≠ ⊤ := by
    rw [Ne, Ideal.span_singleton_eq_top]
    intro hu
    apply hxT
    obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.1 hu
    have e : x⁻¹ * (b : L) = 1 := congrArg Subtype.val hb
    rw [inv_mul_eq_one₀ hx0] at e
    rw [e]; exact b.2
  have hmem : (⟨y⁻¹, hyi⟩ : T) ∈ ⨅ n : ℕ, (Ideal.span {a}) ^ n := by
    refine Ideal.mem_iInf.2 fun n => ?_
    have e : (⟨y⁻¹, hyi⟩ : T) = ⟨y⁻¹ * x ^ n, key n⟩ * a ^ n := Subtype.ext (by
      show y⁻¹ = y⁻¹ * x ^ n * x⁻¹ ^ n
      rw [inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero n hx0), mul_one])
    rw [e]; exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self a) n)
  have hbot : ⨅ n : ℕ, (Ideal.span {a}) ^ n = ⊥ := Ideal.iInf_pow_eq_bot_of_isDomain _ hI
  rw [hbot, Ideal.mem_bot] at hmem
  exact (inv_ne_zero hy0) (congrArg Subtype.val hmem)

namespace TraceLocalData

variable {p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}} [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] {K : Type u} [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K]
  {h : ComponentSetting p K} [TrivialAlgebraCondition (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH] (d : TraceLocalData h)

theorem inv_residueBoundaryEquation_not_mem_localizationAt {l : Fin d.C.r} (hl : l ≠ d.i) : (d.residueBoundaryEquation l)⁻¹ ∉ localizationAt d.residuePoint (d.residueEquationIdeal l) := by
  intro hm
  obtain ⟨a, b, hb, e⟩ := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.TiltChartDomination.mem_localization_iff (d.residueBoundaryIdeal_isPrime l)).1 hm
  have hb0 : (b : h.KH) ≠ 0 := fun h0 => hb (by rw [show b = 0 from Subtype.ext h0]; exact zero_mem _)
  have hx0 := d.residueBoundaryEquation_ne_zero hl
  apply hb
  refine Ideal.mem_span_singleton'.2 ⟨a, Subtype.ext ?_⟩
  show (a : h.KH) * d.residueBoundaryEquation l = b
  rw [eq_div_iff hb0] at e
  rw [← e]; field_simp

end TraceLocalData

variable (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))]

theorem traceComponentIsLocalization : TraceComponentIsLocalization.{u} p := by
  intro K _ _ _ h _ d hZ hSX j T hT hST
  have hb := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.specAxioms_of_isNoetherianRing (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p)
  obtain ⟨R', hR'X, h1R', hR'O, ⟨O', hO'D, hne, hR'O'⟩, rfl, hdvr⟩ := hT
  have hV : IsValuationSubalgebra (compositeValuationRing h.O h.ρ (residueSubalgebra h.O h.ρ R')) := isValuationSubalgebra_compositeValuationRing (mem_component_or_inv_mem h) h.res hdvr.1
  have hR'W := mem_modelSpace_of_one_mem_boundaryIdeal h hR'X h1R'
  have hd' := dominates_compositeValuationRing h.res hR'O (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.RestrictResidueMap.isLocalSubalgebra_of_mem (isNormalVariety_modelSpace h) hR'W)
  obtain ⟨A, hA, hRA, hAW⟩ := exists_isNormalAffineChart_of_mem (isNormalVariety_modelSpace h) d.hRW
  have hRV : d.R ≤ compositeValuationRing h.O h.ρ (residueSubalgebra h.O h.ρ R') := le_compositeValuationRing d.hRO hST
  obtain ⟨c, ⟨hc, hdc⟩, -⟩ := hb.centre (hb.val hV).1 ((le_of_mem_spec hRA).trans hRV)
  have hcR' : c = R' := (isNormalVariety_modelSpace h).2 c (hAW hc) R' hR'W _ hV hdc hd'
  have hRR' : d.R ≤ R' := hcR' ▸ le_center_of_dominates hRA hc hRV hdc
  have hRO' : d.R ≤ O' := hRR'.trans hR'O'
  obtain ⟨hO'W, hvalO', hnO'⟩ := mem_modelSpace_of_mem_divisors h hO'D
  have := hnO'
  obtain ⟨l, hlO', hiffl, hcenO'⟩ := exists_boundaryEquation_center_of_le (isNormalVariety_modelSpace h) d.hRW d.C d.hS hO'W hvalO' hRO'
    (spanIn_boundaryIdealWithDivisors_subset_nonUnitsIn hRO' hvalO' hO'D (MonomialBlowupCenter.pullback_boundaryIdeal_subset h.F d.R))
  have hli : l ≠ d.i := by
    rintro rfl
    apply hne
    apply le_antisymm
    · exact le_of_forall_mem_nonUnitsIn d.hRO hcenO' (fun z hz hzO => (hiffl z hz).2 ((d.hiff z hz).1 hzO))
    · exact le_of_forall_mem_nonUnitsIn hRO' d.hcen (fun z hz hzO' => (d.hiff z hz).2 ((hiffl z hz).1 hzO'))
  refine ⟨O', hO'D, hne, hRO', ?_⟩
  rw [d.tracePrime_eq_residueBoundaryIdeal hiffl]
  have hxnu : d.C.boundaryEquation l ∈ nonUnitsIn R' := ⟨hRR' (d.boundaryEquation_mem l), fun hu => hlO'.2 ⟨hR'O' hu.1, hu.2.1, hR'O' hu.2.2⟩⟩
  have hR'l := Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.RestrictResidueMap.isLocalSubalgebra_of_mem (isNormalVariety_modelSpace h) hR'W
  have hxT : ¬ IsUnitIn (residueSubalgebra h.O h.ρ R') (d.residueBoundaryEquation l) := fun hu =>
    hxnu.2 ((isUnitIn_residueSubalgebra_iff h.res hR'O hR'l (hRR' (d.boundaryEquation_mem l))).1 hu)
  obtain ⟨P', hP', hcP⟩ := hc
  have hAO : A ≤ h.O := (le_of_mem_spec hRA).trans d.hRO
  have hR'e : R' = localizationAt A P' := hcR'.symm.trans hcP
  subst hR'e
  have hAS : residueSubalgebra h.O h.ρ A ≤ d.residuePoint := fun z hz => by
    obtain ⟨x, hx, rfl⟩ := Subalgebra.mem_map.1 hz
    exact Subalgebra.mem_map.2 ⟨x, le_of_mem_spec hRA hx, rfl⟩
  obtain ⟨Q, -, hQe⟩ := exists_prime_localizationAt_eq_residueSubalgebra h.res hAO hP' hR'O hAS hST
  rw [← hQe] at hxT hdvr ⊢
  have hxQ : d.residueEquationIdeal l ≤ Q := by
    rw [TraceLocalData.residueEquationIdeal, Ideal.span_le, Set.singleton_subset_iff]
    exact mem_of_not_isUnit_localizationAt Q (b := d.residueRingHom (d.regularParameters (Sum.inl l))) hxT
  have hle : localizationAt d.residuePoint Q ≤ localizationAt d.residuePoint (d.residueEquationIdeal l) := by
    apply Algebra.adjoin_le
    rintro z (hz | ⟨b, hb, rfl⟩)
    · exact Algebra.subset_adjoin (Or.inl hz)
    · exact Algebra.subset_adjoin (Or.inr ⟨b, fun hb' => hb (hxQ hb'), rfl⟩)
  have := hdvr.2.1
  refine le_antisymm hle (fun z hz => ?_)
  by_contra hzT
  exact d.inv_residueBoundaryEquation_not_mem_localizationAt hli (mem_of_valuationRing_le_of_not_mem hdvr.1 hle hz hzT _)

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.TraceSnc

end
