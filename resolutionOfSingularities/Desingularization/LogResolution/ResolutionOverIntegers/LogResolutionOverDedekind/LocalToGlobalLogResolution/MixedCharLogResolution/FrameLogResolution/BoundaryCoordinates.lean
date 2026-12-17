import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.TraceComponentLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.DVRSubalgebraLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.DropCoordinateSnc
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.RestrictResidueMap Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ResidueMapLift Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.CompositeValuationRing
open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SncCoordinateDrop Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.TraceSnc IsLocalRing

universe u

noncomputable section

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.CoordinatePrimes

theorem prod_dvd_of_prime_of_forall_dvd {A : Type*} [CommRing A] [IsDomain A] {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (x : ι → A) (hp : ∀ l ∈ s, Prime (x l)) (hnd : ∀ l ∈ s, ∀ m ∈ s, l ≠ m → ¬ x l ∣ x m) {z : A}
    (hz : ∀ l ∈ s, x l ∣ z) : ∏ l ∈ s, x l ∣ z := by
  induction s using Finset.induction_on generalizing z with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    obtain ⟨w, rfl⟩ := hz a (Finset.mem_insert_self a s)
    refine mul_dvd_mul_left _ (ih (fun l hl => hp l (Finset.mem_insert_of_mem hl))
      (fun l hl m hm => hnd l (Finset.mem_insert_of_mem hl) m (Finset.mem_insert_of_mem hm)) (fun l hl => ?_))
    have hla : l ≠ a := fun e => ha (e ▸ hl)
    rcases (hp l (Finset.mem_insert_of_mem hl)).dvd_or_dvd (hz l (Finset.mem_insert_of_mem hl)) with h | h
    · exact absurd h (hnd l (Finset.mem_insert_of_mem hl) a (Finset.mem_insert_self a s) hla)
    · exact h

section
variable {p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}} [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] {K : Type u} [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K]
  {h : ComponentSetting p K} [TrivialAlgebraCondition (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH] (d : TraceLocalData h)

abbrev boundaryCoord (l : Fin d.C.r) : d.R := d.regularParameters (Sum.inl l)

theorem coe_boundaryCoord (l : Fin d.C.r) : ((boundaryCoord d l : d.R) : K) = d.C.boundaryEquation l := rfl

theorem boundaryGenerator_eq_unit_mul_prod_pow : ∃ bn : Fin d.C.r → ℕ, bn d.i = 0 ∧ ∃ uB : d.R, IsUnit uB ∧
    (⟨d.g, d.boundaryGenerator_mem_point⟩ : d.R) = uB * ∏ l, boundaryCoord d l ^ bn l := by
  have hgU := isUnitIn_component_of_pullback_eq_span h d.hRW d.hRO d.hg
  have hbd : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback h.F.X h.F.π) h.D d.R ⊆ radicalIn d.R {d.g} := by
    intro z hz
    refine ⟨MonomialBlowupCenter.boundaryIdealWithDivisors_subset h.F h.D d.R hz, 1, ?_⟩
    rw [pow_one]
    have hsub : {f | ∃ a ∈ pullback h.F.X h.F.π d.R, ∃ b ∈ Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.allDivisorsIdeal h.D d.R, f = a * b} ⊆ spanIn d.R {d.g} := by
      rintro _ ⟨a, ha, b, hb, rfl⟩
      rw [d.hg] at ha
      obtain ⟨r, hr, rfl⟩ := mem_spanIn_singleton_iff.1 ha
      exact mem_spanIn_singleton_iff.2 ⟨r * b, d.R.mul_mem hr hb.1, by ring⟩
    exact Submodule.span_le.2 hsub hz
  obtain ⟨a, haQ, u, huU, hgeq⟩ := d.C.mono d.g d.boundaryGenerator_mem_point hgU.2.1 hbd
  have hann := (d.hS a).1 haQ
  obtain ⟨bn, hab⟩ : ∃ bn : Fin d.C.r → ℕ, a = fun l => ((bn l : ℕ) : ℤ) :=
    ⟨fun l => (a l).toNat, funext fun l => (Int.toNat_of_nonneg (hann l)).symm⟩
  subst hab
  beta_reduce at hgeq
  rw [Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialDegreeIdeal.coe_prod_chartUnits_zpow] at hgeq
  have hbi : bn d.i = 0 := by
    by_contra hne
    have hxp : d.C.boundaryEquation d.i ^ bn d.i ∈ nonUnitsIn h.O := by
      obtain ⟨k', hk'⟩ : ∃ k', bn d.i = k' + 1 := ⟨bn d.i - 1, by omega⟩
      rw [hk', pow_succ, mul_comm]
      exact AdmissibleIdealPullback.mul_mem_nonUnitsIn d.boundaryEquation_mem_nonUnitsIn_component (h.O.pow_mem (d.hRO (d.boundaryEquation_mem d.i)) _)
    have hrest : ∏ l ∈ Finset.univ.erase d.i, d.C.boundaryEquation l ^ bn l ∈ h.O :=
      Subalgebra.prod_mem _ (fun l _ => h.O.pow_mem (d.hRO (d.boundaryEquation_mem l)) _)
    have e : d.g = d.C.boundaryEquation d.i ^ bn d.i * ((∏ l ∈ Finset.univ.erase d.i, d.C.boundaryEquation l ^ bn l) * u) := by
      rw [hgeq]; unfold monomial
      rw [← Finset.mul_prod_erase Finset.univ (fun l => d.C.boundaryEquation l ^ bn l) (Finset.mem_univ d.i)]; ring
    have hgn : d.g ∈ nonUnitsIn h.O := by
      rw [e]; exact AdmissibleIdealPullback.mul_mem_nonUnitsIn hxp (h.O.mul_mem hrest (d.hRO huU.1))
    exact hgn.2 hgU
  refine ⟨bn, hbi, ⟨u, huU.1⟩, (NormalAffineChart.isUnitIn_iff_isUnit (⟨u, huU.1⟩ : d.R)).1 huU, Subtype.ext ?_⟩
  show d.g = _
  rw [hgeq]; simp [boundaryCoord, monomial, TraceLocalData.regularParameters, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialDegreeIdeal.maximalIdealGenerators, LogCoordinates.boundaryEquation]

end

section
variable {p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}} [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] {K : Type u} [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K]
  {h : ComponentSetting p K} [TrivialAlgebraCondition (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH] (d : TraceLocalData h)

theorem span_boundaryCoord_isPrime (l : Fin d.C.r) : (Ideal.span {boundaryCoord d l}).IsPrime := by
  have := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialDegreeIdeal.isPrime_span_image_comp_inl d.regularParameters d.coordinates_mem_maximalIdeal d.span_range_coordinates_eq_maximalIdeal d.C.dim {l}
  rwa [Set.image_singleton] at this

theorem boundaryCoord_notMem_span_of_ne {l m : Fin d.C.r} (hml : m ≠ l) : boundaryCoord d m ∉ Ideal.span {boundaryCoord d l} := by
  have := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialDegreeIdeal.notMem_span_image_comp_inl d.regularParameters d.coordinates_mem_maximalIdeal d.span_range_coordinates_eq_maximalIdeal d.C.dim (S := {l}) (i := m) (by simpa using hml)
  rwa [Set.image_singleton] at this

theorem exists_component_center_eq_span_of_exponent_eq_zero {bn : Fin d.C.r → ℕ} {uB : d.R} (hu : IsUnit uB) (hg : (⟨d.g, d.boundaryGenerator_mem_point⟩ : d.R) = uB * ∏ l, boundaryCoord d l ^ bn l)
    {l : Fin d.C.r} (hbl : bn l = 0) :
    ∃ j, ∃ O'' ∈ h.D j, d.R ≤ O'' ∧ ∀ z ∈ d.R, z ∈ nonUnitsIn O'' ↔ z ∈ spanIn d.R {d.C.boundaryEquation l} := by
  classical
  by_contra hno
  have hpt : IsChartPoint d.R := d.isChartPoint_point
  set wR : d.R := ∏ m ∈ Finset.univ.erase l, boundaryCoord d m with hwR
  have hw : (wR : K) ∈ Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.allDivisorsIdeal h.D d.R := by
    refine ⟨wR.2, fun O' hO' hRO' => ?_⟩
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hO'
    obtain ⟨hO'W, hvalO', hnO'⟩ := mem_modelSpace_of_mem_divisors h hj
    have := hnO'
    obtain ⟨l', hl'O', hiff', -⟩ := exists_boundaryEquation_center_of_le (isNormalVariety_modelSpace h) d.hRW d.C d.hS hO'W hvalO' hRO'
      (spanIn_boundaryIdealWithDivisors_subset_nonUnitsIn hRO' hvalO' hj (MonomialBlowupCenter.pullback_boundaryIdeal_subset h.F d.R))
    have hl' : l' ≠ l := by rintro rfl; exact hno ⟨j, O', hj, hRO', hiff'⟩
    have hmem : l' ∈ Finset.univ.erase l := Finset.mem_erase.2 ⟨hl', Finset.mem_univ _⟩
    have e : (wR : K) = d.C.boundaryEquation l' * ((∏ m ∈ (Finset.univ.erase l).erase l', boundaryCoord d m : d.R) : K) := by
      rw [hwR, ← Finset.mul_prod_erase _ _ hmem, MulMemClass.coe_mul]; rfl
    rw [e]; exact AdmissibleIdealPullback.mul_mem_nonUnitsIn hl'O' (hRO' (SetLike.coe_mem _))
  have hgπ : d.g ∈ pullback h.F.X h.F.π d.R := by rw [d.hg]; exact Submodule.subset_span rfl
  have hgB : d.g * (wR : K) ∈ radicalIn d.R (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback h.F.X h.F.π) h.D d.R) := ⟨d.R.mul_mem d.boundaryGenerator_mem_point wR.2, 1, by
    rw [pow_one]
    exact Submodule.subset_span (Submodule.subset_span ⟨d.g, hgπ, _, hw, rfl⟩)⟩
  obtain ⟨b₀, hb₀, hrad⟩ := SncCoordinateDrop.exists_radicalIn_eq_prod_boundaryEquation_pow d.C d.hS
  rw [hrad] at hgB
  obtain ⟨-, n, hn⟩ := hgB
  have hpr := SncCoordinateDrop.isPrimeElementIn_boundaryEquation hpt d.C d.hS l
  have hxl := SncCoordinateDrop.boundaryEquation_mem_nonUnitsIn hpt d.C d.hS l
  have hn' : (d.g * (wR : K)) ^ n ∈ spanIn d.R {d.C.boundaryEquation l} :=
    SncCoordinateDrop.mem_spanIn_singleton_trans (SncCoordinateDrop.prod_pow_mem_spanIn_singleton d.boundaryEquation_mem b₀ (hb₀ l)) hn
  have hgj := SncCoordinateDrop.mem_spanIn_singleton_of_pow_mem hpr hxl (d.R.mul_mem d.boundaryGenerator_mem_point wR.2) n hn'
  have hI : (⟨d.g, d.boundaryGenerator_mem_point⟩ : d.R) * wR ∈ Ideal.span {boundaryCoord d l} :=
    (TraceRadical.mem_span_singleton_iff_mem_spanIn (boundaryCoord d l) _).2 hgj
  rw [hg] at hI
  have hP := span_boundaryCoord_isPrime d l
  rcases hP.mem_or_mem hI with h1 | h1
  · rcases hP.mem_or_mem h1 with h2 | h2
    · exact hP.ne_top (Ideal.eq_top_of_isUnit_mem _ h2 hu)
    · obtain ⟨m, -, hm⟩ := (Ideal.IsPrime.prod_mem_iff (hp := hP)).1 h2
      have hbm : bn m ≠ 0 := fun h0 => by
        rw [h0, pow_zero] at hm; exact hP.ne_top ((Ideal.eq_top_iff_one _).2 hm)
      have hml : m ≠ l := by rintro rfl; exact hbm hbl
      exact boundaryCoord_notMem_span_of_ne d hml (hP.mem_of_pow_mem _ hm)
  · obtain ⟨m, hm, hmI⟩ := (Ideal.IsPrime.prod_mem_iff (hp := hP)).1 h1
    exact boundaryCoord_notMem_span_of_ne d (Finset.ne_of_mem_erase hm) hmI

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.CoordinatePrimes

end
