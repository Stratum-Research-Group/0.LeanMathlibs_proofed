import Foliation.Curves.GlobalStep.NormalizationFibres
import Foliation.Curves.GlobalStep.NilpotentLocusClosed
import Foliation.Curves.GlobalStep.GoodChartExists
import Foliation.Curves.GlobalStep.LcLocusClosed
import Foliation.Compat.Regularity.RegularLocusOpen
import Foliation.Compat.Algebra.LogChartProperties

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Statement.CompleteModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Compat.Patching

universe u

section
variable {k L : Type u} [Field k] [Field L] [Algebra k L]

def HoldsNear (C R0 : Subalgebra k L) (P : Subalgebra k L → Prop) : Prop :=
  ∃ e ∈ C, IsUnitIn R0 e ∧ ∀ R' ∈ spec (away C e), P R'

variable [Desingularization.PerfectBaseField k]

theorem holdsNear_mono {C R0 : Subalgebra k L} {P Q : Subalgebra k L → Prop} (h : ∀ R, P R → Q R)
    (hP : HoldsNear C R0 P) : HoldsNear C R0 Q := by
  obtain ⟨e, he, heU, hPe⟩ := hP
  exact ⟨e, he, heU, fun R' hR' => h R' (hPe R' hR')⟩

theorem holdsNear_and {C R0 : Subalgebra k L} (hC : IsAffineChart C) {P Q : Subalgebra k L → Prop}
    (hP : HoldsNear C R0 P) (hQ : HoldsNear C R0 Q) : HoldsNear C R0 (fun R => P R ∧ Q R) := by
  have hB := ChartProperties.subalgebraSpectrumProperties k
  obtain ⟨e, he, heU, hPe⟩ := hP
  obtain ⟨f, hf, hfU, hQf⟩ := hQ
  refine ⟨e * f, C.mul_mem he hf, Localizations.IsUnitIn.mul heU hfU, fun R' hR' => ?_⟩
  rw [(hB.away_chart hC (C.mul_mem he hf) (mul_ne_zero heU.2.1 hfU.2.1)).2] at hR'
  obtain ⟨hR'C, hu⟩ := hR'
  have hCR' := Localizations.le_of_mem_spec hR'C
  have hue := Localizations.IsUnitIn.of_mul_left hu (hCR' he) (hCR' hf)
  have hu' : IsUnitIn R' (f * e) := by rw [mul_comm]; exact hu
  have huf := Localizations.IsUnitIn.of_mul_left hu' (hCR' hf) (hCR' he)
  refine ⟨hPe R' ?_, hQf R' ?_⟩
  · rw [(hB.away_chart hC he heU.2.1).2]; exact ⟨hR'C, hue⟩
  · rw [(hB.away_chart hC hf hfU.2.1).2]; exact ⟨hR'C, huf⟩

theorem holdsNear_of_chart_through {B C R0 : Subalgebra k L} (hB : IsAffineChart B) (hC : IsAffineChart C) (hR0B : R0 ∈ spec B)
    (hR0C : R0 ∈ spec C) {P : Subalgebra k L → Prop} (h : HoldsNear C R0 P) : HoldsNear B R0 P := by
  have hb := ChartProperties.subalgebraSpectrumProperties k
  have hv := ChartProperties.normalVarietyProperties k
  obtain ⟨e, he, heU, hP⟩ := h
  obtain ⟨hC', hspec⟩ := hb.away_chart hC he heU.2.1
  have hR0' : R0 ∈ spec (away C e) := by rw [hspec]; exact ⟨hR0C, heU⟩
  have hopen : IsOpenSubspace (spec (away C e)) (spec (away C e)) := ⟨le_rfl, fun R hR => ⟨_, hC', hR, le_rfl⟩⟩
  obtain ⟨f, hf, hfU, hsub⟩ := hv.basis hopen hR0' hB hR0B
  exact ⟨f, hf, hfU, fun R' hR' => hP R' (hsub hR')⟩

theorem holdsNear_of_le_chart {B C R0 : Subalgebra k L} (hB : IsAffineChart B) (hC : IsAffineChart C) (hBC : B ≤ C)
    (hCB : spec C ⊆ spec B) (hR0C : R0 ∈ spec C) {P : Subalgebra k L → Prop} (h : HoldsNear B R0 P) :
    HoldsNear C R0 P := by
  have hb := ChartProperties.subalgebraSpectrumProperties k
  obtain ⟨e, he, heU, hP⟩ := h
  refine ⟨e, hBC he, heU, fun R' hR' => hP R' ?_⟩
  rw [(hb.away_chart hC (hBC he) heU.2.1).2] at hR'
  rw [(hb.away_chart hB he heU.2.1).2]
  exact ⟨hCB hR'.1, hR'.2⟩

theorem holdsNear_finite_subset {B R0 : Subalgebra k L} (hB : IsAffineChart B) (hR0 : R0 ∈ spec B) {T : Set L} (hT : T.Finite)
    (hTR : T ⊆ R0) : HoldsNear B R0 (fun R => T ⊆ R) := by
  have hb := ChartProperties.subalgebraSpectrumProperties k
  obtain ⟨f, hf, hfU, hTf⟩ := hb.spread hR0 hT hTR
  refine ⟨f, hf, hfU, fun R' hR' => hTf.trans (Localizations.le_of_mem_spec hR')⟩

theorem holdsNear_derivation_stable {B R0 : Subalgebra k L} (hB : IsAffineChart B) (hR0 : R0 ∈ spec B) (θ : Derivation k L L)
    (hθ : ∀ s ∈ R0, θ s ∈ R0) : HoldsNear B R0 (fun R => ∀ s ∈ R, θ s ∈ R) := by
  classical
  have hb := ChartProperties.subalgebraSpectrumProperties k
  obtain ⟨TB, hTB⟩ := hB.1
  have hBR := Localizations.le_of_mem_spec hR0
  obtain ⟨f, hf, hfU, hTf⟩ := hb.spread hR0 ((TB.finite_toSet).image θ) (by
    rintro _ ⟨t, ht, rfl⟩
    exact hθ t (hBR (hTB ▸ Algebra.subset_adjoin ht)))
  refine ⟨f, hf, hfU, fun R' hR' => ?_⟩
  have hBaway : ∀ a ∈ B, θ a ∈ away B f := by
    intro a ha
    rw [← hTB] at ha
    exact derivation_mapsTo_of_adjoin θ (TB : Set L) (away B f) (by rw [hTB]; exact subalgebra_le_away B f)
      (fun s hs => hTf ⟨s, hs, rfl⟩) a ha
  have h1 := derivation_mapsTo_away θ B hf hBaway
  exact derivation_mapsTo_of_isLocalizationOf θ (hb.spec_iff.1 hR').2 h1

theorem exists_prime_isRegularLocalRing_iff {B R : Subalgebra k L} (hR : R ∈ spec B) : ∃ (p : Ideal B) (_ : p.IsPrime),
    (∀ a : B, a ∈ p ↔ ¬ IsUnitIn R a) ∧ (IsRegularLocalRing R ↔ IsRegularLocalRing (Localization.AtPrime p)) := by
  obtain ⟨p, hp, hmem, -, hloc⟩ := Localizations.exists_isLocalizationAtPrime_of_mem_spec (Localizations.le_of_mem_spec hR) hR
  letI : Algebra B R := (Subalgebra.inclusion (Localizations.le_of_mem_spec hR)).toRingHom.toAlgebra
  haveI := hloc
  let e := IsLocalization.algEquiv p.primeCompl R (Localization.AtPrime p)
  exact ⟨p, hp, hmem, ⟨fun h => IsRegularLocalRing.of_ringEquiv e.toRingEquiv,
    fun h => IsRegularLocalRing.of_ringEquiv e.symm.toRingEquiv⟩⟩

theorem holdsNear_isRegularLocalRing {B R0 : Subalgebra k L} (hB : IsAffineChart B) (hR0 : R0 ∈ spec B) (hreg : IsRegularLocalRing R0) :
    HoldsNear B R0 (fun R => IsRegularLocalRing R) := by
  have hb := ChartProperties.subalgebraSpectrumProperties k
  obtain ⟨-, -, -, hft⟩ := hb.chart hB
  have hU := Compat.Regularity.isOpen_regularLocus k B (LogCharts.LogChartProperties.dimensionFormula k)
  obtain ⟨p0, hp0, hmem0, hiff0⟩ := exists_prime_isRegularLocalRing_iff hR0
  have hP0 : (⟨p0, hp0⟩ : PrimeSpectrum B) ∈
      {P : PrimeSpectrum B | IsRegularLocalRing (Localization.AtPrime P.asIdeal)} := hiff0.1 hreg
  obtain ⟨V, ⟨f, rfl⟩, hPV, hVU⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hP0 hU
  have hf0 : f ∉ p0 := hPV
  have hfU : IsUnitIn R0 (f : L) := by
    by_contra h; exact hf0 ((hmem0 f).2 h)
  refine ⟨f, f.2, hfU, fun R' hR' => ?_⟩
  rw [(hb.away_chart hB f.2 hfU.2.1).2] at hR'
  obtain ⟨p', hp', hmem', hiff'⟩ := exists_prime_isRegularLocalRing_iff hR'.1
  have hf' : f ∉ p' := fun h => (hmem' f).1 h hR'.2
  exact hiff'.2 (hVU (show (⟨p', hp'⟩ : PrimeSpectrum B) ∈ PrimeSpectrum.basicOpen f from hf'))

theorem holdsNear_isLogCanonicalAt [CharZero k] {C R0 : Subalgebra k L} (hC : IsAffineChart C) (hR0 : R0 ∈ spec C) {n : ℕ}
    (x : Fin n → C) (bx : Module.Basis (Fin n) C Ω[C⁄k]) (hbx : ∀ i, bx i = KaehlerDifferential.D k C (x i))
    (θ : Derivation k L L) (hθC : ∀ a ∈ C, θ a ∈ C) (hg : IsLogCanonicalAt k R0 θ) :
    HoldsNear C R0 (fun R => IsLogCanonicalAt k R θ) := by
  obtain ⟨I, hI, -⟩ := exists_ideal_zeroLocus_eq_nilpotentLocus k L C hC.1 hC.2.1 n x bx hbx θ (derivationToSubalgebra θ C hθC) (fun a => rfl)
  obtain ⟨p0, hp0, rfl⟩ := hR0
  have hg0 := (hI p0 hp0 _ (localizationSet_eq_localizationAt hp0).symm).1 hg
  obtain ⟨g, hgI, hgp⟩ := SetLike.not_le_iff_exists.1 hg0
  refine ⟨g, g.2, isUnitIn_localizationAt hgp, fun R' hR' => ?_⟩
  rw [((ChartProperties.subalgebraSpectrumProperties k).away_chart hC g.2 (coe_ne_zero_of_not_mem hgp)).2] at hR'
  obtain ⟨⟨p', hp', rfl⟩, hu⟩ := hR'
  refine (hI p' hp' _ (localizationSet_eq_localizationAt hp').symm).2 (fun hle => ?_)
  exact (Localizations.mem_iff_not_isUnitIn_localizationAt hp' g).1 (hle hgI) hu

end

end Foliation.Curves.GlobalStep
