import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.StalkGeneralizations.ReducedLevelSetting
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.StalkGeneralizations.ComponentSetting
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.CohenRingData
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.BlowupChartAxioms.ToricExtensionProperties
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.StalkGeneralizations.FiberSaturatedLogResolution
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.LevelSpace
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.StalkGeneralizations.RelativeLogResolution
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.StrictNormalCrossingsSpreading.ToricLogRegular
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LogSettingStrata
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.TrivialNormalizedBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.NormSphereTopology
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.StalkGeneralizations.ComponentResidueMaps
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BlowupModelBasic
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxiomsOfNoetherian
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.PrincipalPullback
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.DivisibleLocusBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocallyGeneratedIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtension
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.AwayProducts
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.TrivialPoint
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.LogPrincipalizationDefs
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RationalPowerIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.StrictNormalCrossingsSpreading.LogRegularDivisors
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.StableBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.AdmissibleIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.StalkGeneralizations.RadicalOfBoundaryEquations
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.StalkGeneralizations.UniqueFactorizationOfRegularRing
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RegularityOfSncCharts
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.FiberSaturatedLogResolution.RadicalBoundaryEquations

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.FiberSaturatedLogResolution.PrimeBoundaryDivisors

section
variable {k K : Type u} [CommRing k] [IsNoetherianRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem exists_isPrimeSpanSingletonIn_mem_nonUnitsIn {R O : Subalgebra k K} (hpt : IsChartPoint R) [IsRegularLocalRing R] (hRO : R ≤ O)
    (hval : IsValuationSubalgebra O) (hnt : ∃ y : K, y ∉ O) :
    ∃ x, x ∈ R ∧ x ≠ 0 ∧ x ∈ nonUnitsIn O ∧ IsPrimeSpanSingletonIn R x ∧ x ∈ nonUnitsIn R := by
  have hB := chartAxioms_of_isNoetherianRing k
  have : IsLocalRing O := hB.loc_iff.1 (hB.val hval).1
  obtain ⟨hdom, hufd⟩ := Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.FiberSaturatedLogResolution.UniqueFactorizationRegularLocal.isDomain_and_uniqueFactorizationMonoid_of_isRegularLocalRing R
  have := hdom
  have : UniqueFactorizationMonoid R := hufd
  let f : R →+* O := (Subalgebra.inclusion hRO).toRingHom
  let P : Ideal R := (IsLocalRing.maximalIdeal O).comap f
  have hPp : P.IsPrime := Ideal.comap_isPrime f _
  have memP : ∀ z : R, z ∈ P ↔ (z : K) ∈ nonUnitsIn O := by
    intro z
    show f z ∈ IsLocalRing.maximalIdeal O ↔ _
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, ← hB.isU_iff]
    exact ⟨fun h => ⟨hRO z.2, h⟩, fun h => h.2⟩
  have hne : P ≠ ⊥ := by
    obtain ⟨y, hy⟩ := hnt
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := (hB.pt hpt).2.2.1 y
    intro hbot
    have hbP : (⟨b, hb⟩ : R) ∈ P := by
      rw [memP]; refine ⟨hRO hb, fun hu => hy ?_⟩
      rw [div_eq_mul_inv]; exact O.mul_mem (hRO ha) hu.2.2
    rw [hbot, Ideal.mem_bot] at hbP
    exact hb0 (congrArg Subtype.val hbP)
  obtain ⟨x', hxP, hpr⟩ := hPp.exists_mem_prime_of_ne_bot hne
  refine ⟨x', x'.2, fun h => hpr.ne_zero (Subtype.ext h), (memP x').1 hxP, ?_,
    ⟨x'.2, fun hu => hpr.not_isUnit ((hB.isU_iff x').1 hu)⟩⟩
  intro a b ha hb hab
  obtain ⟨r, hr, e⟩ := mem_spanIn_singleton_iff.1 hab
  have hdvd : x' ∣ (⟨a, ha⟩ : R) * ⟨b, hb⟩ := ⟨⟨r, hr⟩, Subtype.ext (by simp [e, mul_comm])⟩
  rcases hpr.dvd_or_dvd hdvd with ⟨c, hc⟩ | ⟨c, hc⟩
  · left
    refine mem_spanIn_singleton_iff.2 ⟨c, c.2, ?_⟩
    have := congrArg Subtype.val hc
    simpa [mul_comm] using this
  · right
    refine mem_spanIn_singleton_iff.2 ⟨c, c.2, ?_⟩
    have := congrArg Subtype.val hc
    simpa [mul_comm] using this

theorem exists_spanIn_eq_inter_nonUnitsIn {W : PointSpace k K} (hWv : IsNormalVariety W) {R O : Subalgebra k K} (hR : R ∈ W) (hO : O ∈ W)
    (hval : IsValuationSubalgebra O) [IsNoetherianRing O] (hnt : ∃ y : K, y ∉ O) (hRO : R ≤ O) [IsRegularLocalRing R] :
    ∃ x, x ∈ R ∧ x ≠ 0 ∧ x ∈ nonUnitsIn O ∧ ∀ z, z ∈ R ∧ z ∈ nonUnitsIn O ↔ z ∈ spanIn R {x} := by
  obtain ⟨A, hA, hRA, hsub⟩ := exists_isNormalAffineChart_of_mem hWv hR
  have hpt : IsChartPoint R := ⟨A, hA, hRA⟩
  have hOA := mem_spec_of_isValuationSubalgebra_of_le hWv hsub hO hval (le_trans (le_of_mem_spec hRA) hRO)
  have hcen := exists_isUnitIn_mul_mem_of_mem_spec hOA (le_of_mem_spec hRA)
  obtain ⟨x, hxR, hx0, hxO, hpr, hxnu⟩ := exists_isPrimeSpanSingletonIn_mem_nonUnitsIn hpt hRO hval hnt
  refine ⟨x, hxR, hx0, hxO, fun z => ⟨fun h => mem_spanIn_singleton_of_mem_nonUnitsIn hRO hval hcen hxO hx0 hpr hxnu h.1 h.2,
    fun hz => ⟨?_, ?_⟩⟩⟩
  · obtain ⟨r, hr, rfl⟩ := mem_spanIn_singleton_iff.1 hz
    exact R.mul_mem hr hxR
  · obtain ⟨r, hr, rfl⟩ := mem_spanIn_singleton_iff.1 hz
    exact mul_mem_nonUnitsIn (hRO hr) hxO

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.FiberSaturatedLogResolution.PrimeBoundaryDivisors
