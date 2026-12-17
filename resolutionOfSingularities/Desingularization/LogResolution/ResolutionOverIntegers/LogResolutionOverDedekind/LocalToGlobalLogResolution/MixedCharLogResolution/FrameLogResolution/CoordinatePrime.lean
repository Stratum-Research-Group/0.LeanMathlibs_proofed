import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupCenters.ChartLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.SpecAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.BoundaryCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.RestrictResidueMap Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ResidueMapLift Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.CompositeValuationRing
open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SncCoordinateDrop Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.TraceSnc IsLocalRing

universe u

noncomputable section

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.CoordinatePrimes

section
variable {p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}} [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] {K : Type u} [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K]
  {h : ComponentSetting p K} [TrivialAlgebraCondition (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH] (d : TraceLocalData h)

theorem boundaryGenerator_notMem_of_isPrime {bn : Fin d.C.r → ℕ} {uB : d.R} (hu : IsUnit uB) (hg : (⟨d.g, d.boundaryGenerator_mem_point⟩ : d.R) = uB * ∏ l, boundaryCoord d l ^ bn l)
    {P : Ideal d.R} (hP : P.IsPrime) (hx : ∀ m, bn m ≠ 0 → boundaryCoord d m ∉ P) : (⟨d.g, d.boundaryGenerator_mem_point⟩ : d.R) ∉ P := by
  rw [hg]
  intro hI
  rcases hP.mem_or_mem hI with h2 | h2
  · exact hP.ne_top (Ideal.eq_top_of_isUnit_mem _ h2 hu)
  · obtain ⟨m, -, hm⟩ := (Ideal.IsPrime.prod_mem_iff (hp := hP)).1 h2
    have hbm : bn m ≠ 0 := fun h0 => by
      rw [h0, pow_zero] at hm; exact hP.ne_top ((Ideal.eq_top_iff_one _).2 hm)
    exact hx m hbm (hP.mem_of_pow_mem _ hm)

abbrev coordinatePrime (l : Fin d.C.r) : Ideal d.R := (d.residueEquationIdeal l).comap d.residueRingHom

theorem coordinatePrime_isPrime (l : Fin d.C.r) : (coordinatePrime d l).IsPrime := Ideal.IsPrime.comap _ (hK := d.residueBoundaryIdeal_isPrime l)

theorem boundaryCoord_componentIndex_mem_coordinatePrime (l : Fin d.C.r) : boundaryCoord d d.i ∈ coordinatePrime d l := by
  rw [coordinatePrime, d.comap_residueBoundaryIdeal]; exact Ideal.subset_span ⟨d.i, by simp, rfl⟩

theorem boundaryCoord_mem_coordinatePrime (l : Fin d.C.r) : boundaryCoord d l ∈ coordinatePrime d l := by
  rw [coordinatePrime, d.comap_residueBoundaryIdeal]; exact Ideal.subset_span ⟨l, by simp, rfl⟩

theorem boundaryCoord_notMem_coordinatePrime {l m : Fin d.C.r} (hmi : m ≠ d.i) (hml : m ≠ l) : boundaryCoord d m ∉ coordinatePrime d l := by
  rw [coordinatePrime, d.comap_residueBoundaryIdeal]
  exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialDegreeIdeal.notMem_span_image_comp_inl d.regularParameters d.coordinates_mem_maximalIdeal d.span_range_coordinates_eq_maximalIdeal d.C.dim (S := {d.i, l}) (i := m) (by simp [hmi, hml])

theorem localizationAt_le_of_nonUnitsIn_iff {P : Ideal d.R} {O' : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (hRO' : d.R ≤ O') {x : d.R}
    (hxP : x ∈ P) (hiff : ∀ z ∈ d.R, z ∈ nonUnitsIn O' ↔ z ∈ spanIn d.R {(x : K)}) : localizationAt d.R P ≤ O' := by
  apply Algebra.adjoin_le
  rintro z (hz | ⟨s, hs, rfl⟩)
  · exact hRO' hz
  · have hsx : (s : K) ∉ spanIn d.R {(x : K)} := fun hm => by
      obtain ⟨r, hr, e⟩ := mem_spanIn_singleton_iff.1 hm
      apply hs
      have : s = ⟨r, hr⟩ * x := Subtype.ext e
      rw [this]; exact P.mul_mem_left _ hxP
    have hsU : IsUnitIn O' (s : K) := by
      by_contra hn
      exact hsx ((hiff _ s.2).1 ⟨hRO' s.2, hn⟩)
    exact hsU.2.2

end

section
variable {p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}} [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] {K : Type u} [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K]
  {h : ComponentSetting p K} [TrivialAlgebraCondition (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH] (d : TraceLocalData h)

theorem mem_residueEquationIdeal_of_mem_allDivisorsIdeal (hSX : d.residuePoint ∈ h.FH.X) {bn : Fin d.C.r → ℕ} {uB : d.R} (hu : IsUnit uB)
    (hg : (⟨d.g, d.boundaryGenerator_mem_point⟩ : d.R) = uB * ∏ l, boundaryCoord d l ^ bn l) (hbi : bn d.i = 0) {l : Fin d.C.r} (hli : l ≠ d.i)
    (hbl : bn l = 0) {b : d.residuePoint} (hb : (b : h.KH) ∈ Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.allDivisorsIdeal (traceDivisors h.F h.D h.O h.ρ) d.residuePoint) : b ∈ d.residueEquationIdeal l := by
  have hpt : IsChartPoint d.R := d.isChartPoint_point
  obtain ⟨j0, O'', hO''D, hRO'', hiffl⟩ := exists_component_center_eq_span_of_exponent_eq_zero d hu hg hbl
  have hxlO'' : d.C.boundaryEquation l ∈ nonUnitsIn O'' := (hiffl _ (d.boundaryEquation_mem l)).2 (Submodule.subset_span rfl)
  have hne : O'' ≠ h.O := by
    rintro rfl
    exact SncCoordinateDrop.boundaryEquation_notMem_spanIn hpt d.C d.hS hli ((d.hiff _ (d.boundaryEquation_mem l)).1 hxlO'')
  have hj0 : j0 ≠ 0 := by
    rintro rfl
    exact hne (d.hsub 0 ⟨hO''D, hRO''⟩ ⟨h.hO, d.hRO⟩)
  obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 hj0
  have hP := coordinatePrime_isPrime d l
  set R' := localizationAt d.R (coordinatePrime d l) with hR'def
  have hRR' : d.R ≤ R' := fun _ hx => Algebra.subset_adjoin (Or.inl hx)
  have hR'O : R' ≤ h.O := localizationAt_le_of_nonUnitsIn_iff d d.hRO (boundaryCoord_componentIndex_mem_coordinatePrime d l) d.hiff
  have hR'O'' : R' ≤ O'' := localizationAt_le_of_nonUnitsIn_iff d hRO'' (boundaryCoord_mem_coordinatePrime d l) hiffl
  obtain ⟨A, hA, hRA, hAW⟩ := RestrictResidueMap.exists_isNormalAffineChart_of_mem (isNormalVariety_modelSpace h) d.hRW
  have hR'A : R' ∈ spec A := NormalAffineChart.mem_spec_trans hRA ⟨_, hP, rfl⟩
  have hR'W : R' ∈ h.Wa := hAW hR'A
  have hR'l : IsLocalSubalgebra R' := NormalAffineChart.isLocalSubalgebra_localizationAt hP
  have hgP := boundaryGenerator_notMem_of_isPrime d hu hg hP (fun m hm => boundaryCoord_notMem_coordinatePrime d (fun e => hm (e ▸ hbi)) (fun e => hm (e ▸ hbl)))
  have hgU : IsUnitIn R' d.g := not_not.1 (fun hn => hgP ((NormalAffineChart.mem_iff_not_isUnitIn_localizationAt hP _).2 hn))
  obtain ⟨Sg, -, -, -, hsp⟩ := isCoherentIdeal_pullback_modelSpace h A hA hAW
  have h1 : (1 : K) ∈ pullback h.F.X h.F.π R' := by
    rw [hsp R' hR'A]
    have hgS : d.g ∈ spanIn d.R Sg := by rw [← hsp d.R hRA, d.hg]; exact Submodule.subset_span rfl
    have hg' : d.g ∈ spanIn R' Sg := QuasiProjectiveNormalizedBlowup.spanIn_subset_spanIn_of_le hRR' hgS
    have := Submodule.smul_mem (Submodule.span R' Sg) (⟨d.g⁻¹, hgU.2.2⟩ : R') hg'
    rwa [Subalgebra.smul_def, smul_eq_mul, inv_mul_cancel₀ hgU.2.1] at this
  have hX := (((Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.blowupModelProperties p).var h.model).2.2.2.2.2 R').1 ⟨hR'W, h1⟩
  have hST : d.residuePoint ≤ residueSubalgebra h.O h.ρ R' := residueSubalgebra_mono hRR'
  have hAO : A ≤ h.O := (RestrictResidueMap.le_of_mem_spec hRA).trans d.hRO
  have hAS : residueSubalgebra h.O h.ρ A ≤ d.residuePoint := residueSubalgebra_mono (RestrictResidueMap.le_of_mem_spec hRA)
  have hTe : residueSubalgebra h.O h.ρ R' = localizationAt d.residuePoint (d.residueEquationIdeal l) := by
    obtain ⟨P', hP', hR'e⟩ := hR'A
    obtain ⟨Q, hQ, hQe⟩ := exists_prime_localizationAt_eq_residueSubalgebra h.res hAO hP' (hR'e ▸ hR'O) hAS (hR'e ▸ hST)
    rw [← hR'e] at hQe
    rw [← hQe]
    congr 1
    apply le_antisymm
    · intro q hq
      obtain ⟨r, rfl⟩ := d.residueHom_surjective q
      by_contra hn
      have hrP : r ∉ coordinatePrime d l := hn
      have hrU : IsUnitIn R' (r : K) := not_not.1 (fun hh => hrP ((NormalAffineChart.mem_iff_not_isUnitIn_localizationAt hP r).2 hh))
      have hU := (isUnitIn_residueSubalgebra_iff h.res hR'O hR'l (hRR' r.2)).2 hrU
      rw [← hQe] at hU
      exact (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.LocalSubalgebra.mem_iff_not_isUnitIn_localizationAt hQ _).1 hq hU
    · rw [TraceLocalData.residueEquationIdeal, Ideal.span_le, Set.singleton_subset_iff]
      apply mem_of_not_isUnit_localizationAt Q
      rw [hQe]
      intro hU
      have := (isUnitIn_residueSubalgebra_iff h.res hR'O hR'l (hRR' (d.boundaryEquation_mem l))).1 hU
      exact (NormalAffineChart.mem_iff_not_isUnitIn_localizationAt hP _).1 (boundaryCoord_mem_coordinatePrime d l) this
  have hdvr : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsDVRSubalgebra (residueSubalgebra h.O h.ρ R') := by
    rw [hTe]
    obtain ⟨A', hA', hSA', -⟩ := RestrictResidueMap.exists_isNormalAffineChart_of_mem h.FH.var hSX
    exact TraceRadical.isDVRSubalgebra_localizationAt_span_singleton ⟨A', hA', hSA'⟩ (d.residueBoundaryEquation_ne_zero hli) (d.residueBoundaryIdeal_isPrime l)
  have hT : residueSubalgebra h.O h.ρ R' ∈ traceDivisors h.F h.D h.O h.ρ j :=
    ⟨R', hX.1, hX.2, hR'O, ⟨O'', hO''D, hne, hR'O''⟩, rfl, hdvr⟩
  have hbT := hb.2 _ (Set.mem_iUnion.2 ⟨j, hT⟩) hST
  rw [hTe] at hbT
  exact mem_of_not_isUnit_localizationAt _ hbT.2

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.CoordinatePrimes

end
