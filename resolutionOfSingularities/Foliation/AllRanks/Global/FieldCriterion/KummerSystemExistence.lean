import Foliation.AllRanks.Global.FieldCriterion.KummerDataExistence

noncomputable section

universe u

namespace Foliation.AllRanks.Global.FieldCriterion

open Desingularization.LogRegularModels Compat.Torification Statement.RationalCharts Curves.GlobalStep LocalGoodness FieldCriterion Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)

theorem exists_isKummerChartSystem_covering_nbl (h0 : FoliationSetting K F X π) (ff : FrameData K F X π)
    {V : Model k K} {La : DivisorList k K} {af : IdealSheaf k K} {Mb : DivisorList k K} (hD : ListedBlowupData K F X π ff V La af Mb) :
    ∃ CS : Stages.ChartSystem k E K, IsKummerChartSystem K F X π ff V La af Mb CS ∧
      ∀ R ∈ normalizedBlowup V af, ∃ c, ∃ Q : Ideal (CS.chart c), Q.IsPrime ∧ Stages.LiesOverPoint K (CS.chart c) Q R := by
  have : CharZero k := h0.2.1
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  obtain ⟨hYo, -, -⟩ := nbl_isFrameOpen_isFrameList_listOnBlowup K F X π h0 ff hD
  rcases (normalizedBlowup V af).eq_empty_or_nonempty with hY0 | hYne
  · refine ⟨⟨⟨Fin 0, fun i => i.elim0⟩, fun i => i.elim0, fun i => i.elim0⟩, fun c => c.elim0, ?_⟩
    intro R hR; rw [hY0] at hR; exact absurd hR (Set.notMem_empty _)
  have hYv : IsNormalVariety (normalizedBlowup V af) := isNormalVariety_of_isFrameOpen' K F X π ff hYo hYne
  obtain ⟨⟨s, hsfin, -, hsC, hYeq⟩, -⟩ := hYv

  let P : Subalgebra k K → K → Prop := fun C t => t ∈ C ∧ t ≠ 0 ∧
    ∃ (A : Subalgebra k K) (h : Fin La.length → K) (m : Fin Mb.length → K),
      IsTrivializedAffine V La A h ∧ InvariantIdeals.IsFoliationGood K F (frameKummerChart ff A La h) (piGens K X π A) ∧
      A ≤ Desingularization.SemistableReduction.BirationalAlgebra.away C t ∧ (∀ c', m c' ≠ 0 ∧ ∀ R ∈ spec (Desingularization.SemistableReduction.BirationalAlgebra.away C t), Mb.divisor c' R = spanIn R {m c'})
  have hCY : ∀ C ∈ s, spec C ⊆ normalizedBlowup V af := fun C hC R hR => by
    rw [hYeq]; exact Set.mem_biUnion hC hR
  have hloc : ∀ C ∈ s, ∀ R ∈ spec C, ∃ t, P C t ∧ IsUnitIn R t := by
    intro C hC R hRC
    obtain ⟨A, h, A', m, hTA, hg, hA'c, hA'sub, hAA', hm, hRA'⟩ := exists_kumData_near_mem_nbl K F X π h0 ff hD (hCY C hC hRC)
    obtain ⟨f, hf, g, hg', hfU, hgU, hfg⟩ := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.exists_away_eq_away_of_mem_spec k (hsC C hC) hA'c hRC hRA'
    have hA'g : A' ≤ Desingularization.SemistableReduction.BirationalAlgebra.away A' g := fun x hx => Algebra.subset_adjoin (Or.inl hx)
    have hsp : spec (Desingularization.SemistableReduction.BirationalAlgebra.away A' g) ⊆ spec A' := by
      rw [((Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k).away_chart hA'c hg' hgU.2.1).2]; exact fun R hR => hR.1
    refine ⟨f, ⟨hf, hfU.2.1, A, h, m, hTA, hg, ?_, fun c' => ⟨(hm c').1, fun R hR => (hm c').2 R ?_⟩⟩, hfU⟩
    · rw [hfg]; exact hAA'.trans hA'g
    · rw [hfg] at hR; exact hsp hR
  have hq : ∀ C ∈ s, ∃ T' : Set K, T' ⊆ {t | P C t} ∧ T'.Finite ∧ ∀ R ∈ spec C, ∃ f ∈ T', IsUnitIn R f := by
    intro C hC
    obtain ⟨T', hT'sub, hT'fin, hT'cov⟩ := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.exists_finite_subset_covering_spec k (T := {t | P C t}) (hsC C hC) (fun t ht => ht.1)
    refine ⟨T', hT'sub, hT'fin, fun R hR => ?_⟩
    obtain ⟨t, ht, htU⟩ := hloc C hC R hR
    exact hT'cov R hR ⟨t, ht, htU⟩
  choose T' hT'sub hT'fin hT'cov using hq
  let I : Set (Subalgebra k K × K) := {p | ∃ hC : p.1 ∈ s, p.2 ∈ T' p.1 hC}
  have hIfin : I.Finite := by
    refine (Set.Finite.biUnion' hsfin (fun C hC => (hT'fin C hC).image (fun t => (C, t)))).subset ?_
    rintro ⟨C, t⟩ ⟨hC, ht⟩
    exact Set.mem_iUnion₂.2 ⟨C, hC, ⟨t, ht, rfl⟩⟩
  haveI := hIfin.fintype
  let e : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  have hP : ∀ j, P (e j).1.1 (e j).1.2 := by
    intro j
    obtain ⟨hC, ht⟩ := (e j).2
    exact hT'sub _ hC ht
  have hdat : ∀ j, ∃ (A : Subalgebra k K) (h : Fin La.length → K) (m : Fin Mb.length → K),
      IsTrivializedAffine V La A h ∧ InvariantIdeals.IsFoliationGood K F (frameKummerChart ff A La h) (piGens K X π A) ∧
      A ≤ Desingularization.SemistableReduction.BirationalAlgebra.away (e j).1.1 (e j).1.2 ∧
      (∀ c', m c' ≠ 0 ∧ ∀ R ∈ spec (Desingularization.SemistableReduction.BirationalAlgebra.away (e j).1.1 (e j).1.2), Mb.divisor c' R = spanIn R {m c'}) :=
    fun j => (hP j).2.2
  choose Ad hd md hAd using hdat
  let CS0 : Stages.ChartFamily k E :=
    ⟨Fin (Fintype.card I), fun j => frameKummerChart ff (Desingularization.SemistableReduction.BirationalAlgebra.away (e j).1.1 (e j).1.2) (listOnBlowup V La Mb)
      (Fin.append (hd j) (md j))⟩
  refine ⟨⟨CS0, fun j => frameKummerChart ff (Ad j) La (hd j), fun j => Ad j⟩, ?_, ?_⟩
  · intro j
    obtain ⟨hC, -⟩ := (e j).2
    have hch := (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k).away_chart (hsC _ hC) (hP j).1 (hP j).2.1
    refine ⟨Ad j, hd j, Desingularization.SemistableReduction.BirationalAlgebra.away (e j).1.1 (e j).1.2, md j, (hAd j).1, (hAd j).2.1, hch.1, ?_,
      (hAd j).2.2.1, (hAd j).2.2.2, rfl, rfl, rfl⟩
    rw [hch.2]; exact fun R hR => hCY _ hC hR.1
  · intro R hR
    rw [hYeq] at hR
    obtain ⟨C, hC, hRC⟩ := Set.mem_iUnion₂.1 hR
    obtain ⟨f, hf, hfU⟩ := hT'cov C hC R hRC
    let p : I := ⟨(C, f), hC, hf⟩
    refine ⟨e.symm p, ?_⟩
    have hep : (e (e.symm p)).1 = (C, f) := by rw [Equiv.apply_symm_apply]
    have hRs : R ∈ spec (Desingularization.SemistableReduction.BirationalAlgebra.away (e (e.symm p)).1.1 (e (e.symm p)).1.2) := by
      rw [hep, ((Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k).away_chart (hsC C hC) (hT'sub C hC hf).1 (hT'sub C hC hf).2.1).2]
      exact ⟨hRC, hfU⟩
    exact exists_prime_liesOver_of_mem_spec K (KummerCharts.le_kummerChart K _ _ _ _ _ (mem_of_mem_toE K _)) (fun y hy => hy.1) hRs

end Foliation.AllRanks.Global.FieldCriterion
