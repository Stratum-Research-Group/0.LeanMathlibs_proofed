import Foliation.Curves.GlobalStep.KummerGoodOpenOnChart
import Foliation.Curves.GlobalStep.VeryGoodLocusOpenPreGood
import Foliation.Curves.GlobalStep.KummerMonomialDeltaEquation
import Foliation.Curves.GlobalStep.PhiAndLocalEquations

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Statement.CompleteModels Compat.Patching

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isLocalGeneratorAt_of_unit_mul {D : Derivation k K K} {R : Subalgebra k K} {l l0 c : K} (hl0 : IsLocalGeneratorAt k D R l0)
    (hc : c ∈ R) (hci : c⁻¹ ∈ R) (hc0 : c ≠ 0) (he : l0 = c * l) : IsLocalGeneratorAt k D R l := by
  have hl : l = c⁻¹ * l0 := by rw [he, ← mul_assoc, inv_mul_cancel₀ hc0, one_mul]
  refine ⟨fun a ha => ?_, fun l' hl' => ?_⟩
  · rw [hl, mul_assoc]; exact R.mul_mem hci (hl0.1 a ha)
  · obtain ⟨d, hd, hd'⟩ := hl0.2 l' hl'
    exact ⟨d * c, R.mul_mem hd hc, by rw [hd', he, mul_assoc]⟩

theorem spanIn_spanIn_of_le {R R' : Subalgebra k K} (h : R ≤ R') (S : Set K) : spanIn R' (spanIn R S) = spanIn R' S := by
  unfold spanIn
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    intro x hx
    refine Submodule.span_induction (p := fun x _ => x ∈ (Submodule.span R' S : Set K))
      (fun x hx => Submodule.subset_span hx) (Submodule.zero_mem _) (fun x y _ _ hx hy => Submodule.add_mem _ hx hy)
      (fun a x _ hx => ?_) hx
    rw [Subalgebra.smul_def]
    exact Submodule.smul_mem _ (⟨a, h a.2⟩ : R') hx
  · exact Submodule.span_mono Submodule.subset_span

variable [Desingularization.PerfectBaseField k]

theorem spec_away_subset {A : Subalgebra k K} (hA : IsAffineChart A) {f : K} (hf : f ∈ A) (hf0 : f ≠ 0) :
    spec (away A f) ⊆ spec A := fun R hR => by
  rw [((ChartProperties.subalgebraSpectrumProperties k).away_chart hA hf hf0).2] at hR; exact hR.1

end

theorem kummerGoodSpreadsToOpen : KummerGoodSpreadsToOpen.{u} := by
  intro k K _ _ _ _ D hD sX AX hXc hXs W hW l fπ r' m G hr hm hfπ L _ _ _ _ n ζ hn hζ hadj a c0 ha y hyW hKP hK
  haveI := perfectBaseField_of_charZero' k
  have hb := ChartProperties.subalgebraSpectrumProperties k
  have hv := ChartProperties.normalVarietyProperties k
  obtain ⟨hXv, hπI, -, hgenX⟩ := singularLocusClosedByIdeal k K D hD sX AX hXc hXs
  have hWv := isVariety_of_isPrincipalizingBlowupModel hXv hW
  haveI : FiniteDimensional K L := finiteDimensional_of_adjoin_kummerRoots hm L G n ζ hn hζ hadj
  obtain ⟨hGy, hpull, R₀, hR₀X, hdom, hlgen⟩ := hKP
  obtain ⟨hn0, -⟩ := kummerRoots_ne_zero_of_isKummerGoodAt D l fπ hfπ L hn a ha c0 y hK
  have hl0' : l ≠ 0 := generator_ne_zero_of_isKummerGoodAt D l fπ L n a c0 y hK

  obtain ⟨AX0, hAX0, hR₀AX0, hAX0X, l0, hl0⟩ := hgenX R₀ hR₀X
  obtain ⟨c, hc0, hcR, hciR, hl0c⟩ := isLocalGeneratorAt_eq_unit_mul hlgen (hl0 R₀ hR₀AX0) hl0'
  obtain ⟨f0, hf0, hf0U, hcf0⟩ := hb.spread hR₀AX0 (Set.toFinite {c, c⁻¹})
    (by rintro z (rfl | rfl); exacts [hcR, hciR])
  obtain ⟨hAX1, hAX1sp⟩ := hb.away_chart hAX0 hf0 hf0U.2.1
  set AX1 := away AX0 f0 with hAX1def
  have hR₀AX1 : R₀ ∈ spec AX1 := by rw [hAX1sp]; exact ⟨hR₀AX0, hf0U⟩
  have hAX1X : spec AX1 ⊆ spaceOfAffineCharts AX := (spec_away_subset hAX0 hf0 hf0U.2.1).trans hAX0X
  have hcAX1 : c ∈ AX1 := hcf0 (Set.mem_insert c _)
  have hciAX1 : c⁻¹ ∈ AX1 := hcf0 (Set.mem_insert_of_mem c rfl)
  have hgen1 : ∀ R ∈ spec AX1, IsLocalGeneratorAt k D R l := fun R hR =>
    isLocalGeneratorAt_of_unit_mul (hl0 R (spec_away_subset hAX0 hf0 hf0U.2.1 hR)) (Localizations.le_of_mem_spec hR hcAX1)
      (Localizations.le_of_mem_spec hR hciAX1) hc0 hl0c
  obtain ⟨S, hSfin, hSAX1, -, hSgen⟩ := hπI AX1 hAX1 hAX1X

  have hyl : IsLocalSubalgebra y := by
    obtain ⟨A', hA', hyA', -⟩ := hv.pt hWv hyW
    exact (hb.spec_iff.1 hyA').1
  have hpy : pullback (spaceOfAffineCharts AX) (nonGoodLocusIdeal D (spaceOfAffineCharts AX)) y = spanIn y S := by
    rw [(ChartProperties.idealSheafAxioms k).pull_at hXv hR₀X hyl hdom, hSgen R₀ hR₀AX1, spanIn_spanIn_of_le hdom.1]
  rw [hpy] at hpull
  have hAX1y : AX1 ≤ y := (Localizations.le_of_mem_spec hR₀AX1).trans hdom.1

  have hSa : ∀ s ∈ S, ∃ t ∈ y, s = t * fπ := by
    intro s hs
    have : s ∈ spanIn y {fπ} := by rw [← hpull]; exact Submodule.subset_span hs
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 this
    exact ⟨t, t.2, by rw [← ht, Subalgebra.smul_def, smul_eq_mul]⟩
  choose! as has hase using hSa
  have hfS : fπ ∈ spanIn y S := by rw [hpull]; exact Submodule.subset_span rfl
  obtain ⟨N, bs, gs, hbg⟩ := Submodule.mem_span_set'.1 hfS

  obtain ⟨A0, hA0, hyA0, hA0W⟩ := hv.pt hWv hyW
  obtain ⟨TX, hTX⟩ := hAX1.1
  obtain ⟨f1, hf1, hf1U, hTf1⟩ := hb.spread hyA0 TX.finite_toSet (fun z hz =>
    hAX1y (hTX ▸ Algebra.subset_adjoin hz))
  obtain ⟨hA1, hA1sp⟩ := hb.away_chart hA0 hf1 hf1U.2.1
  have hyA1 : y ∈ spec (away A0 f1) := by rw [hA1sp]; exact ⟨hyA0, hf1U⟩
  have hAX1A1 : AX1 ≤ away A0 f1 := by rw [← hTX]; exact Algebra.adjoin_le hTf1
  set T : Set K := as '' S ∪ Set.range (fun j => (bs j : K)) ∪ Set.range G with hT
  have hTfin : T.Finite := ((hSfin.image _).union (Set.finite_range _)).union (Set.finite_range _)
  have hTy : T ⊆ y := by
    rintro z ((⟨s, hs, rfl⟩ | ⟨j, rfl⟩) | ⟨i, rfl⟩)
    exacts [has s hs, (bs j).2, hGy i]
  obtain ⟨f2, hf2, hf2U, hTf2⟩ := hb.spread hyA1 hTfin hTy
  obtain ⟨hA, hAsp⟩ := hb.away_chart hA1 hf2 hf2U.2.1
  set A := away (away A0 f1) f2 with hAdef
  have hyA : y ∈ spec A := by rw [hAsp]; exact ⟨hyA1, hf2U⟩
  have hAA0 : spec A ⊆ spec A0 :=
    (spec_away_subset hA1 hf2 hf2U.2.1).trans (spec_away_subset hA0 hf1 hf1U.2.1)
  have hA1A : away A0 f1 ≤ A := subalgebra_le_away _ _
  have hTA : T ⊆ A := hTf2
  have hGA : ∀ i, G i ∈ A := fun i => hTA (Or.inr ⟨i, rfl⟩)

  have hKPA : ∀ y' ∈ spec A, HasKummerChartDataAt D (spaceOfAffineCharts AX) l fπ G y' := by
    intro y' hy'
    have hAy' := Localizations.le_of_mem_spec hy'
    have hy'l : IsLocalSubalgebra y' := (hb.spec_iff.1 hy').1
    obtain ⟨R₀', ⟨hR₀'sp, hdom'⟩, -⟩ := hb.centre hy'l ((hAX1A1.trans hA1A).trans hAy')
    refine ⟨fun i => hAy' (hGA i), ?_, R₀', hAX1X hR₀'sp, hdom', hgen1 R₀' hR₀'sp⟩
    rw [(ChartProperties.idealSheafAxioms k).pull_at hXv (hAX1X hR₀'sp) hy'l hdom', hSgen R₀' hR₀'sp, spanIn_spanIn_of_le hdom'.1]
    unfold spanIn
    congr 1
    apply le_antisymm
    · rw [Submodule.span_le]
      intro s hs
      have hasy : as s ∈ y' := hAy' (hTA (Or.inl (Or.inl ⟨s, hs, rfl⟩)))
      rw [SetLike.mem_coe, Submodule.mem_span_singleton]
      exact ⟨⟨as s, hasy⟩, by rw [Subalgebra.smul_def, smul_eq_mul]; exact (hase s hs).symm⟩
    · rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe, ← hbg]
      refine Submodule.sum_mem _ fun j _ => ?_
      have hby : (bs j : K) ∈ y' := hAy' (hTA (Or.inl (Or.inr ⟨j, rfl⟩)))
      rw [Subalgebra.smul_def]
      exact Submodule.smul_mem _ (⟨(bs j : K), hby⟩ : y') (Submodule.subset_span (gs j).2)

  have hnA : ∀ i, n i ∈ normalizationIn L A := fun i => by
    rw [mem_normalizationIn]
    refine ⟨Polynomial.X ^ m - Polynomial.C (⟨G i, hGA i⟩ : A), Polynomial.monic_X_pow_sub_C _ hm.ne', ?_⟩
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, hn i]
    exact sub_self _
  obtain ⟨s, hs, hsU, hsK⟩ := exists_away_isKummerGoodAt D l fπ n a c0 hA hyA hnA hn0 hK
  obtain ⟨hAs, hAssp⟩ := hb.away_chart hA hs hsU.2.1
  have hsub : spec (away A s) ⊆ spec A := spec_away_subset hA hs hsU.2.1
  refine ⟨spec (away A s), ⟨fun R hR => hA0W (hAA0 (hsub hR)), fun R hR => ⟨away A s, hAs, hR, le_rfl⟩⟩,
    by rw [hAssp]; exact ⟨hyA, hsU⟩, fun y' hy' => ⟨hKPA y' (hsub hy'), hsK y' hy'⟩⟩

end Foliation.Curves.GlobalStep
