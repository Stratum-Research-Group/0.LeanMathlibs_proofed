import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.SncBoundaryIdealSucc
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ToricGoodSpace
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.TrivialNormalizedBlowup
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SncCoordinateDrop

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ToricResolutionMonomial

section
variable {k K : Type u} [CommRing k] [IsNoetherianRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem spanIn_subset_spanIn_of_le {R S : Subalgebra k K} (h : R ≤ S) (A : Set K) : spanIn R A ⊆ spanIn S A := by
  intro z hz
  unfold spanIn at *
  refine Submodule.span_induction (p := fun z _ => z ∈ (Submodule.span S A : Set K))
    (fun x hx => Submodule.subset_span hx) (Submodule.zero_mem _)
    (fun _ _ _ _ h1 h2 => Submodule.add_mem _ h1 h2)
    (fun r x _ hx => ?_) hz
  exact Submodule.smul_mem (Submodule.span S A) (⟨r, h r.2⟩ : S) hx

theorem exists_mem_le_of_isSncAt_boundaryIdeal {X : PointSpace k K} (hX : IsNormalVariety X) {π : IdealSheaf k K} (hI : IsCoherentIdeal X π) (hIs : IdealSheafProperties k)
    {m : ℕ} (D : Fin m → Set (Subalgebra k K))
    (hDO : ∀ i, ∀ O ∈ D i, O ∈ X ∧ Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsDVRSubalgebra O ∧ (1 : K) ∈ π O)
    {R R0 : Subalgebra k K} (hpt : IsChartPoint R) (hR0X : R0 ∈ X) (hdom : Dominates R R0)
    (hsnc : IsSncAt (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback X π) D) R) {g : K} (hg : pullback X π R = spanIn R {g})
    {O1 O2 : Subalgebra k K} {i1 i2 : Fin m} (hO1 : O1 ∈ D i1) (hO2 : O2 ∈ D i2) (hR1 : R ≤ O1) (hR2 : R ≤ O2) :
    ∃ R1 ∈ X, (1 : K) ∈ π R1 ∧ R1 ≤ O1 ∧ R1 ≤ O2 := by
  classical
  have hB := chartAxioms_of_isNoetherianRing k
  obtain ⟨C, hS⟩ := hsnc
  have hxR : ∀ i, C.boundaryEquation i ∈ R := MonomialDegreeIdeal.boundaryEquation_mem C hS
  have hx0 : ∀ i, C.boundaryEquation i ≠ 0 := fun i => Units.ne_zero _
  have hnu : ∀ i, C.boundaryEquation i ∈ nonUnitsIn R := boundaryEquation_mem_nonUnitsIn hpt C hS
  have hpr : ∀ i, IsPrimeElementIn R (C.boundaryEquation i) := isPrimeElementIn_boundaryEquation hpt C hS
  obtain ⟨chart, hA0, hR0A, hsubA⟩ := exists_isNormalAffineChart_mem_spec hX hR0X
  have hAR : chart ≤ R := le_trans (le_of_mem_spec hR0A) hdom.1
  have hcomp : ∀ O', (∃ i, O' ∈ D i) → R ≤ O' →
      O' ∈ spec chart ∧ IsValuationSubalgebra O' ∧ IsNoetherianRing O' ∧ IsLocalSubalgebra O' := by
    rintro O' ⟨i, hi⟩ hRO'
    obtain ⟨hX', ⟨hval, hnoe, -⟩, -⟩ := hDO i O' hi
    exact ⟨mem_spec_of_isValuationSubalgebra hX hsubA hX' hval (le_trans hAR hRO'), hval, hnoe, (hB.val hval).1⟩
  have hgR : g ∈ R := by
    have h := pullback_subset hX hI R; rw [hg] at h; exact h (mem_spanIn_singleton_self g)
  have hbd : ∀ O', (∃ i, O' ∈ D i) → R ≤ O' → Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback X π) D R ⊆ nonUnitsIn O' := by
    rintro O' ⟨i, hi⟩ hRO'
    unfold Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors
    try unfold idealMul
    try unfold Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.mulI
    apply spanIn_subset_nonUnitsIn hRO' (hcomp O' ⟨i, hi⟩ hRO').2.2.2
    rintro _ ⟨a, ha, b, hb, rfl⟩
    have hb' : b ∈ R ∧ ∀ O ∈ ⋃ i, D i, R ≤ O → b ∈ nonUnitsIn O := hb
    exact mul_mem_nonUnitsIn (hRO' (pullback_subset hX hI R ha)) (hb'.2 O' (Set.mem_iUnion.2 ⟨i, hi⟩) hRO')
  obtain ⟨b₀, hb₀, hrad⟩ := exists_radicalIn_eq_prod_boundaryEquation_pow C hS
  have hmon : ∀ O', (∃ i, O' ∈ D i) → R ≤ O' → ∃ l, C.boundaryEquation l ∈ nonUnitsIn O' := by
    intro O' hi hRO'
    have hmR : ∏ i, C.boundaryEquation i ^ b₀ i ∈ R := Subalgebra.prod_mem _ fun i _ => R.pow_mem (hxR i) _
    have hm : ∏ i, C.boundaryEquation i ^ b₀ i ∈ radicalIn R (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback X π) D R) := by
      rw [hrad]; exact ⟨hmR, 1, by rw [pow_one]; exact mem_spanIn_singleton_self _⟩
    obtain ⟨-, n, hn⟩ := hm
    rw [spanIn_boundaryIdealWithDivisors] at hn
    have h1 := mem_nonUnitsIn_of_pow_mem (hRO' hmR) (hbd O' hi hRO' hn)
    obtain ⟨l, -, hl⟩ := exists_mem_nonUnitsIn_of_prod_mem Finset.univ _ (fun i _ => hRO' (R.pow_mem (hxR i) _)) h1
    exact ⟨l, mem_nonUnitsIn_of_pow_mem (hRO' (hxR l)) hl⟩
  have hcen : ∀ O', (∃ i, O' ∈ D i) → R ≤ O' → ∀ l, C.boundaryEquation l ∈ nonUnitsIn O' →
      ∀ z ∈ R, z ∈ nonUnitsIn O' ↔ z ∈ spanIn R {C.boundaryEquation l} := by
    intro O' hi hRO' l hl z hz
    obtain ⟨hOA, hval, hnoe, -⟩ := hcomp O' hi hRO'
    haveI := hnoe
    constructor
    · exact mem_spanIn_singleton_of_mem_nonUnitsIn hRO' hval (exists_isUnitIn_mul_mem_of_mem_spec hOA hAR) hl (hx0 l) (hpr l) (hnu l) hz
    · intro h; obtain ⟨r, hr, rfl⟩ := mem_spanIn_singleton_iff.1 h; exact mul_mem_nonUnitsIn (hRO' hr) hl
  obtain ⟨l1, hl1⟩ := hmon O1 ⟨i1, hO1⟩ hR1
  obtain ⟨l2, hl2⟩ := hmon O2 ⟨i2, hO2⟩ hR2
  have hgU1 : IsUnitIn O1 g :=
    isUnitIn_of_pullback_eq_spanIn hI hA0 hsubA hR0A hR0X hdom (hcomp O1 ⟨i1, hO1⟩ hR1).1 hR1 (hDO i1 O1 hO1).2.2 hgR hg
  have hgU2 : IsUnitIn O2 g :=
    isUnitIn_of_pullback_eq_spanIn hI hA0 hsubA hR0A hR0X hdom (hcomp O2 ⟨i2, hO2⟩ hR2).1 hR2 (hDO i2 O2 hO2).2.2 hgR hg
  haveI := MonomialDegreeIdeal.isLocalRing_of_isChartPoint hpt
  haveI := MonomialDegreeIdeal.isNoetherianRing_of_isChartPoint hpt
  set f := MonomialDegreeIdeal.maximalIdealGenerators C (MonomialDegreeIdeal.boundaryEquation_mem C hS) with hf
  set T : Set (Fin C.r) := {l1, l2} with hT
  set P : Ideal R := Ideal.span ((fun i => f (Sum.inl i)) '' T) with hP
  have hPp : P.IsPrime :=
    MonomialDegreeIdeal.isPrime_span_image_comp_inl f (MonomialDegreeIdeal.maximalIdealGenerators_mem_maximalIdeal C hS) (MonomialDegreeIdeal.span_maximalIdealGenerators C hS) C.dim T
  have hfx : ∀ i, ((f (Sum.inl i) : R) : K) = C.boundaryEquation i := fun i => rfl
  have hxP : ∀ l ∈ T, f (Sum.inl l) ∈ P := fun l hl => Ideal.subset_span ⟨l, hl, rfl⟩
  have hTP : ∀ (O : Subalgebra k K) (i : Fin m), O ∈ D i → R ≤ O → ∀ l ∈ T, C.boundaryEquation l ∈ nonUnitsIn O →
      ∀ z (hz : z ∈ R), z ∈ nonUnitsIn O → (⟨z, hz⟩ : R) ∈ P := by
    intro O i hO hRO l hlT hl z hz hzO
    obtain ⟨r, hr, e⟩ := mem_spanIn_singleton_iff.1 ((hcen O ⟨i, hO⟩ hRO l hl z hz).1 hzO)
    have e' : (⟨z, hz⟩ : R) = ⟨r, hr⟩ * f (Sum.inl l) :=
      Subtype.ext (by show z = r * C.boundaryEquation l; exact e)
    rw [e']; exact P.mul_mem_left _ (hxP l hlT)
  have hbdg : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback X π) D R ⊆ radicalIn R {g} := by
    unfold Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors
    try unfold idealMul
    try unfold Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.mulI
    apply Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SncOpenLocalization.spanIn_subset_radicalIn
    rintro _ ⟨a, ha, c, hc, rfl⟩
    have hc' : c ∈ R ∧ ∀ O ∈ ⋃ i, D i, R ≤ O → c ∈ nonUnitsIn O := hc
    rw [hg] at ha
    obtain ⟨ρ, hρ, rfl⟩ := mem_spanIn_singleton_iff.1 ha
    exact ⟨R.mul_mem (R.mul_mem hρ hgR) hc'.1, 1, by
      rw [pow_one]; exact mem_spanIn_singleton_iff.2 ⟨ρ * c, R.mul_mem hρ hc'.1, by ring⟩⟩
  obtain ⟨a, haQ, u, hu, hga⟩ := C.mono g hgR hgU1.2.1 hbdg
  have hann := (hS a).1 haQ
  rw [coe_prod_chartUnits_pow C a hann] at hga
  have hb0 : ∀ (O : Subalgebra k K) (i : Fin m), O ∈ D i → R ≤ O → IsUnitIn O g → ∀ l, C.boundaryEquation l ∈ nonUnitsIn O →
      (a l).toNat = 0 := by
    intro O i hO hRO hgU l hl
    by_contra h
    have hm := prod_pow_mem_spanIn_singleton hxR (fun i => (a i).toNat) (j := l) (by omega)
    have hgs : g ∈ spanIn R {C.boundaryEquation l} := by rw [hga]; exact mul_mem_spanIn_singleton hu.1 hm
    exact ((hcen O ⟨i, hO⟩ hRO l hl g hgR).2 hgs).2 hgU
  have hgP : (⟨g, hgR⟩ : R) ∉ P := by
    have e : (⟨g, hgR⟩ : R) = ⟨u, hu.1⟩ * ∏ i, f (Sum.inl i) ^ (a i).toNat := by
      apply Subtype.ext
      show g = u * ((∏ i, f (Sum.inl i) ^ (a i).toNat : R) : K)
      rw [hga]; push_cast; rfl
    rw [e]; intro h
    rcases hPp.mem_or_mem h with h1 | h1
    · exact hPp.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 ((NormalAffineChart.isUnitIn_iff_isUnit _).1 hu))
    · obtain ⟨i, -, hi⟩ := (hPp.prod_mem_iff).1 h1
      by_cases hiT : i ∈ T
      · have hai : (a i).toNat = 0 := by
          rcases hiT with h' | h'
          · subst h'; exact hb0 O1 i1 hO1 hR1 hgU1 _ hl1
          · rw [Set.mem_singleton_iff] at h'; subst h'; exact hb0 O2 i2 hO2 hR2 hgU2 _ hl2
        rw [hai, pow_zero] at hi
        exact hPp.ne_top ((Ideal.eq_top_iff_one _).2 hi)
      · exact MonomialDegreeIdeal.notMem_span_image_comp_inl f (MonomialDegreeIdeal.maximalIdealGenerators_mem_maximalIdeal C hS) (MonomialDegreeIdeal.span_maximalIdealGenerators C hS) C.dim hiT
          (hPp.mem_of_pow_mem _ hi)
  obtain ⟨S, -, hSA, -, hSe⟩ := hI chart hA0 hsubA
  have hlocR : IsLocalSubalgebra R := by obtain ⟨AR, -, hRAR⟩ := hpt; exact (hB.spec_iff.1 hRAR).1
  have hpa : pullback X π R = spanIn R (π R0) := hIs.pull_at hX hR0X hlocR hdom
  obtain ⟨s, hsS, hsP⟩ : ∃ s ∈ S, ∀ hs : s ∈ R, (⟨s, hs⟩ : R) ∉ P := by
    by_contra hc
    push Not at hc
    apply hgP
    have hsub : S ⊆ spanIn R (Subtype.val '' ((fun i => f (Sum.inl i)) '' T)) := by
      intro s hs
      obtain ⟨hsR, hsP'⟩ := hc s hs
      exact (MonomialDegreeIdeal.coe_mem_spanIn_iff _ ⟨s, hsR⟩).2 hsP'
    have hgs : g ∈ spanIn R S := by
      have h1 : g ∈ spanIn R (π R0) := by rw [← hpa, hg]; exact mem_spanIn_singleton_self g
      rw [hSe R0 hR0A] at h1
      exact Submodule.span_le.2 (spanIn_subset_spanIn_of_le hdom.1 S) h1
    exact (MonomialDegreeIdeal.coe_mem_spanIn_iff _ ⟨g, hgR⟩).1 (Submodule.span_le.2 hsub hgs)
  let q : Ideal chart := P.comap (Subalgebra.inclusion hAR)
  have hq : q.IsPrime := Ideal.IsPrime.comap _
  have hR1A : localizationAt chart q ∈ spec chart := ⟨q, hq, rfl⟩
  have hle : ∀ (O : Subalgebra k K), R ≤ O →
      (∀ z (hz : z ∈ R), z ∈ nonUnitsIn O → (⟨z, hz⟩ : R) ∈ P) → localizationAt chart q ≤ O := by
    intro O hRO hTO
    unfold localizationAt
    rw [Algebra.adjoin_le_iff]
    rintro x (hx | ⟨b, hb, rfl⟩)
    · exact hRO (hAR hx)
    · have hbO : (b : K) ∈ O := hRO (hAR b.2)
      have hbU : IsUnitIn O b := by
        by_contra hn
        exact hb (hTO b (hAR b.2) ⟨hbO, hn⟩)
      exact hbU.2.2
  refine ⟨localizationAt chart q, hsubA hR1A, ?_, hle O1 hR1 (hTP O1 i1 hO1 hR1 l1 (by simp [hT]) hl1),
    hle O2 hR2 (hTP O2 i2 hO2 hR2 l2 (by simp [hT]) hl2)⟩
  have hsA : s ∈ chart := hSA hsS
  have hsq : (⟨s, hsA⟩ : chart) ∉ q := hsP (hAR hsA)
  have hs0 : s ≠ 0 := by
    intro h0
    apply hsq
    have : (⟨s, hsA⟩ : chart) = 0 := Subtype.ext h0
    rw [this]; exact q.zero_mem
  have hinv : s⁻¹ ∈ localizationAt chart q := Algebra.subset_adjoin (Or.inr ⟨⟨s, hsA⟩, hsq, rfl⟩)
  rw [hSe _ hR1A]
  have e : (1 : K) = s⁻¹ * s := (inv_mul_cancel₀ hs0).symm
  rw [e]
  exact Submodule.smul_mem (Submodule.span (localizationAt chart q) S) (⟨s⁻¹, hinv⟩ : localizationAt chart q)
    (Submodule.subset_span hsS)

end

theorem sncPrincipalOfSncBoundary (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] :
    SncPrincipalOfSncBoundary.{u} p := by
  intro K _ _ _ F nD D _hOK hDD W hW R hR hsnc hprin
  refine ⟨⟨hsnc, fun i O1 hO1 O2 hO2 => ?_⟩, hprin⟩
  obtain ⟨g, hg⟩ := hprin
  have hWv : IsNormalVariety W := ((Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.modelProperties.{u} p).var hW).1
  obtain ⟨J, -, rfl⟩ := hW
  obtain ⟨R0, hR0, hdom⟩ := ToricResolution.SimplicialReduction.exists_dominates_of_mem_normalizedBlowup hR
  have hpt : IsChartPoint R := ToricResolution.SimplicialReduction.isChartPoint_of_mem hWv hR
  obtain ⟨R1, hR1X, h1, hle1, hle2⟩ := exists_mem_le_of_isSncAt_boundaryIdeal F.var F.idl (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.idealSheafProperties.{u} p) D
    (fun i O hO => (hDD.1 i).2 O hO) hpt hR0 hdom hsnc hg hO1.1 hO2.1 hO1.2 hO2.2
  exact (hDD.2 R1 hR1X h1).2 i ⟨hO1.1, hle1⟩ ⟨hO2.1, hle2⟩

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ToricResolutionMonomial
