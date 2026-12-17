import Foliation.AllRanks.Global.FieldCriterion.KummerSystemCoveredPair
import Foliation.Curves.GlobalStep.PrincipalPullbackLemmas

noncomputable section

universe u

namespace Foliation.AllRanks.Global.FieldCriterion

open Desingularization.LogRegularModels Compat.Torification Statement.RationalCharts Curves.GlobalStep LocalGoodness FieldCriterion Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem localization_le_locAt (S : Subalgebra k E) (M : Ideal S) : Statement.RationalCharts.localizationAt S M ≤ Desingularization.LogRegularModels.localizationAt S M := by
  apply Algebra.adjoin_le
  rintro z ⟨a, b, hb, rfl⟩
  rw [div_eq_mul_inv]
  exact mul_mem (Algebra.subset_adjoin (Or.inl a.2)) (Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩))

theorem kummerRoots_eq_kummerRoots_append {r' t : ℕ} (G : Fin r' → E) (m : ℕ) (h : Fin t → E) (e : Fin t → ℕ) :
    KummerCharts.kummerRoots G m h e =
      KummerCharts.kummerRoots (Fin.elim0 : Fin 0 → E) m (Fin.append G h) (Fin.append (fun _ => m) e) := by
  rw [KummerCharts.kummerRoots_append]
  ext x
  simp only [KummerCharts.kummerRoots, Set.mem_union, Set.mem_setOf_eq]
  constructor
  · rintro (⟨i, hi⟩ | ⟨a, ha⟩)
    · exact Or.inl (Or.inr ⟨i, hi⟩)
    · exact Or.inr ⟨a, ha⟩
  · rintro ((⟨i, -⟩ | ⟨i, hi⟩) | ⟨a, ha⟩)
    · exact i.elim0
    · exact Or.inl ⟨i, hi⟩
    · exact Or.inr ⟨a, ha⟩

theorem kummerRoots_elim0 (m : ℕ) :
    KummerCharts.kummerRoots (Fin.elim0 : Fin 0 → E) m (Fin.elim0 : Fin 0 → E) (Fin.elim0 : Fin 0 → ℕ) = ∅ := by
  ext x
  simp only [KummerCharts.kummerRoots, Set.mem_union, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
  rintro (⟨i, -⟩ | ⟨i, -⟩) <;> exact i.elim0

theorem kummerChart_elim0_eq (K : IntermediateField k E) (A : Subalgebra k E) (hnorm : IsIntegrallyClosed A)
    (hAK : ∀ a ∈ A, a ∈ K) (hfrac : ∀ x ∈ K, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ x = a / b) (m : ℕ) :
    KummerCharts.kummerChart K A (Fin.elim0 : Fin 0 → E) m (Fin.elim0 : Fin 0 → E) (Fin.elim0 : Fin 0 → ℕ) = A := by
  apply le_antisymm
  · rintro x ⟨hxi, hxF⟩
    have hxK : x ∈ K := by
      have : x ∈ KummerCharts.kummerExtension K (Fin.elim0 : Fin 0 → E) m (Fin.elim0 : Fin 0 → E) (Fin.elim0 : Fin 0 → ℕ) := hxF
      unfold KummerCharts.kummerExtension at this
      rw [kummerRoots_elim0, IntermediateField.adjoin_empty] at this
      obtain ⟨y, rfl⟩ := (IntermediateField.mem_bot).1 this
      exact y.2
    exact KummerCharts.mem_of_isIntegral_of_mem_fractionField K A hnorm hfrac hxK hxi
  · exact KummerCharts.le_kummerChart K A _ _ _ _ hAK

variable (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)

theorem isEtaleOverAt_frameKummerChart_of_offZ (h0 : FoliationSetting K F X π) (hKD : TrivializedAffineKummerData K F X π) (ff : FrameData K F X π)
    {V : Model k K} {La : DivisorList k K} (hL : IsFrameList ff V La) {A : Subalgebra k K} {h : Fin La.length → K}
    (hTA : IsTrivializedAffine V La A h) (Q : Ideal (frameKummerChart ff A La h)) (hQ : Q.IsPrime)
    (hoff : Stages.PrimeOffZ K X π (frameKummerChart ff A La h) Q) :
    Stages.IsEtaleOverAt (Statement.mapToExtension K A) (frameKummerChart ff A La h) (Stages.idealSet Q) := by
  have : CharZero k := h0.2.1
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hX : IsNormalVariety X := h0.2.2.2.2.1
  have hVo : ff.IsFrameOpen V := hL.1
  have hAB : Statement.mapToExtension K A ≤ frameKummerChart ff A La h := KummerCharts.le_kummerChart K (Statement.mapToExtension K A) _ _ _ _ (mem_of_mem_toE K A)
  obtain ⟨p₂, hp₂, hl2⟩ := exists_liesOver_localizationAt_of_toE_le K hAB hQ
  have hRAs : Desingularization.LogRegularModels.localizationAt A p₂ ∈ spec A := ⟨p₂, hp₂, rfl⟩
  have hRAV : Desingularization.LogRegularModels.localizationAt A p₂ ∈ V := hTA.2.1 hRAs
  have hlocRA : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra (Desingularization.LogRegularModels.localizationAt A p₂) := ((Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k).spec_iff.1 hRAs).1
  obtain ⟨R, hRX, hlR, h1⟩ := hoff
  obtain ⟨R₁, hR₁X, hd1⟩ := exists_dominated_of_isFrameOpen ff hVo _ hRAV
  have hl1' : Stages.LiesOverPoint K _ Q R₁ := dominates_trans_of_dominates hl2 (dominates_toE_toE K hd1)
  have he : R₁ = R := eq_of_liesOver_of_liesOver K X hX R₁ hR₁X R hRX _ Q hQ hl1' hlR

  obtain ⟨S, hSA, hSgen⟩ := piGens_coherent h0 ff hVo hTA.1 hTA.2.1
  have hpi1 : pullback X π (Desingularization.LogRegularModels.localizationAt A p₂) = spanIn (Desingularization.LogRegularModels.localizationAt A p₂) {1} := by
    rw [pull_eq_of_dominates hX subset_rfl π hlocRA hR₁X hd1]
    have h1' : (1 : K) ∈ π R₁ := he ▸ h1
    apply le_antisymm
    · intro x hx
      have hxR : x ∈ (Desingularization.LogRegularModels.localizationAt A p₂ : Set K) := by
        have := pull_subset_of_dominates' hX h0.2.2.2.2.2.2.1 hR₁X hlocRA hd1
        rw [pull_eq_of_dominates hX subset_rfl π hlocRA hR₁X hd1] at this
        exact this hx
      show x ∈ (Submodule.span (Desingularization.LogRegularModels.localizationAt A p₂) {(1 : K)} : Set K)
      rw [SetLike.mem_coe, Submodule.mem_span_singleton]
      exact ⟨⟨x, hxR⟩, by rw [Subalgebra.smul_def, smul_eq_mul, mul_one]⟩
    · exact Submodule.span_le.2 (Set.singleton_subset_iff.2 (Submodule.subset_span h1'))
  obtain ⟨t, htS, ht0, hSt⟩ := (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k).gen_of_princ hlocRA one_ne_zero
    ((hSgen _ hRAs).symm.trans hpi1)
  have htU : IsUnitIn (Desingularization.LogRegularModels.localizationAt A p₂) t := isUnitIn_of_spanIn_eq_spanIn_one ht0 (hSt.symm.trans ((hSgen _ hRAs).symm.trans hpi1))
  have htA : t ∈ A := hSA htS
  have htpi : ((t : K) : E) ∈ piGens K X π A :=
    ⟨t, htA, fun R' hR' => by rw [hSgen R' hR']; exact Submodule.subset_span htS, rfl⟩

  set P : Ideal (Statement.mapToExtension K A) := Q.comap (Subalgebra.inclusion hAB) with hPdef
  have hP : P.IsPrime := Ideal.IsPrime.comap _
  have htQ : ((t : K) : E) ∉ Stages.idealSet Q := fun hm =>
    ((mem_idealSet_iff_mem_nonUnits_of_liesOver' K hQ hl2 htU.1 (hAB (coe_mem_toE_of_mem htA))).1 hm).2 htU
  have hnle : ¬ InvariantIdeals.boundaryIdeal (Statement.mapToExtension K A) (piGens K X π A) ≤ P := by
    intro hle
    have hmem : (⟨((t : K) : E), coe_mem_toE_of_mem htA⟩ : Statement.mapToExtension K A) ∈ P := hle (Ideal.subset_span htpi)
    exact htQ ⟨_, hmem, rfl⟩
  have hKDA := hKD h0 ff V La A h hL hTA
  obtain ⟨hGu, hhu⟩ := hKDA.isUnit_localizationAt_of_not_le P hP hnle

  let T : Set E := Set.range (toEFamily ff.equations) ∪ Set.range (fun i => (toEFamily ff.equations i)⁻¹) ∪
    Set.range (toEFamily h) ∪ Set.range (fun a => (toEFamily h a)⁻¹)
  have hTfin : T.Finite :=
    (((Set.finite_range _).union (Set.finite_range _)).union (Set.finite_range _)).union (Set.finite_range _)
  have hTsub : T ⊆ (Desingularization.LogRegularModels.localizationAt (Statement.mapToExtension K A) P : Set E) := by
    rintro x (((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨a, rfl⟩) | ⟨a, rfl⟩)
    · exact localization_le_locAt _ _ (hGu i).1
    · exact localization_le_locAt _ _ (hGu i).2
    · exact localization_le_locAt _ _ (hhu a).1
    · exact localization_le_locAt _ _ (hhu a).2
  obtain ⟨f, hf, hfU, hTf⟩ := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.exists_isUnitIn_subset_away k (⟨P, hP, rfl⟩ : Desingularization.LogRegularModels.localizationAt (Statement.mapToExtension K A) P ∈ spec (Statement.mapToExtension K A))
    hTfin hTsub
  obtain ⟨f₀, hf₀, rfl⟩ := Subalgebra.mem_map.1 hf
  have hf₀0 : f₀ ≠ 0 := fun h' => hfU.2.1 (by rw [h']; rfl)
  have hfE0 : ((f₀ : K) : E) ≠ 0 := hfU.2.1

  have hAle : A ≤ Desingularization.SemistableReduction.BirationalAlgebra.away A f₀ := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hle : Statement.mapToExtension K A ≤ Statement.mapToExtension K (Desingularization.SemistableReduction.BirationalAlgebra.away A f₀) := Subalgebra.map_mono hAle
  have hchf : IsAffineChart (Desingularization.SemistableReduction.BirationalAlgebra.away A f₀) := ((Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k).away_chart hTA.1 hf₀ hf₀0).1
  have hKDf := (KummerCharts.kummerChartBaseChangeOpen K (Statement.mapToExtension K A) (InvariantIdeals.boundaryIdeal (Statement.mapToExtension K A) (piGens K X π A)) (toEFamily ff.equations) ff.rootDegree
    (toEFamily h) La.order hKDA (Statement.mapToExtension K (Desingularization.SemistableReduction.BirationalAlgebra.away A f₀)) hle (mem_of_mem_toE K _) (hchf.1.map _)
    (fun P hP => localizationAt_away_eq hf₀ hf₀0 hle P hP)).1
  have hAfE : Statement.mapToExtension K (Desingularization.SemistableReduction.BirationalAlgebra.away A f₀) = Desingularization.SemistableReduction.BirationalAlgebra.away (Statement.mapToExtension K A) ((f₀ : K) : E) := toE_away_eq_awayE_toE K A f₀
  have hTf' : T ⊆ (Statement.mapToExtension K (Desingularization.SemistableReduction.BirationalAlgebra.away A f₀) : Set E) := by rw [hAfE]; exact hTf
  have hKD0 : KummerCharts.IsKummerDatum K (Statement.mapToExtension K (Desingularization.SemistableReduction.BirationalAlgebra.away A f₀)) ⊤ (Fin.elim0 : Fin 0 → E) ff.rootDegree
      (Fin.elim0 : Fin 0 → E) (Fin.elim0 : Fin 0 → ℕ) :=
    { isAlgClosed_base := hKDf.isAlgClosed_base, charZero_base := hKDf.charZero_base, isAlgClosed_ambient := hKDf.isAlgClosed_ambient,
      fg := hKDf.fg, isIntegrallyClosed := hKDf.isIntegrallyClosed, mem_functionField := hKDf.mem_functionField, exists_eq_div := hKDf.exists_eq_div, rootDegree_pos := hKDf.rootDegree_pos,
      equationOrder_pos := fun a => a.elim0, frame_mem_ne_zero := fun i => i.elim0, equation_mem_ne_zero := fun a => a.elim0,
      isUnit_localizationAt_of_not_le := fun _ _ _ => ⟨fun i => i.elim0, fun a => a.elim0⟩ }
  have hpos : ∀ j, 0 < Fin.append (fun _ : Fin ff.numEquations => ff.rootDegree) La.order j := by
    intro j
    refine Fin.addCases (fun i => ?_) (fun a => ?_) j
    · rw [Fin.append_left]; exact hKDA.rootDegree_pos
    · rw [Fin.append_right]; exact hKDA.equationOrder_pos a
  have hSfin : (KummerCharts.kummerRoots (Fin.elim0 : Fin 0 → E) ff.rootDegree (Fin.append (toEFamily ff.equations) (toEFamily h))
      (Fin.append (fun _ => ff.rootDegree) La.order)).Finite := by
    refine KummerCharts.kummerRoots_finite K _ _ _ _ (fun i => i.elim0) (fun j => ?_) hKDA.rootDegree_pos hpos
    refine Fin.addCases (fun i => ?_) (fun a => ?_) j
    · rw [Fin.append_left]; exact (ff.equations i).2
    · rw [Fin.append_right]; exact (h a).2
  obtain ⟨hle2, hfe⟩ := KummerCharts.isFiniteEtaleOver_kummerChart_adjoin_roots_of_units K (Statement.mapToExtension K (Desingularization.SemistableReduction.BirationalAlgebra.away A f₀)) ⊤ (Fin.elim0 : Fin 0 → E)
    ff.rootDegree (Fin.elim0 : Fin 0 → E) (Fin.elim0 : Fin 0 → ℕ) (Fin.append (toEFamily ff.equations) (toEFamily h))
    (Fin.append (fun _ => ff.rootDegree) La.order) hKD0 _ hSfin (by rw [kummerRoots_elim0, Set.empty_union]) (by
      rintro x (⟨i, -⟩ | ⟨j, hj⟩)
      · exact i.elim0
      · revert hj
        refine Fin.addCases (fun i hj => ?_) (fun a hj => ?_) j
        · rw [Fin.append_left, Fin.append_left] at hj
          exact ⟨ff.rootDegree, hKDA.rootDegree_pos, toEFamily ff.equations i, hTf' (Or.inl (Or.inl (Or.inl ⟨i, rfl⟩))),
            hTf' (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩))), (hKDA.frame_mem_ne_zero i).2, hj⟩
        · rw [Fin.append_right, Fin.append_right] at hj
          exact ⟨La.order a, hKDA.equationOrder_pos a, toEFamily h a, hTf' (Or.inl (Or.inr ⟨a, rfl⟩)),
            hTf' (Or.inr ⟨a, rfl⟩), (hKDA.equation_mem_ne_zero a).2, hj⟩)
  have e2 : InvariantIdeals.IsEtaleOver
      (KummerCharts.kummerChart K (Statement.mapToExtension K (Desingularization.SemistableReduction.BirationalAlgebra.away A f₀)) (Fin.elim0 : Fin 0 → E) ff.rootDegree (Fin.elim0 : Fin 0 → E)
        (Fin.elim0 : Fin 0 → ℕ))
      (KummerCharts.kummerChart K (Statement.mapToExtension K (Desingularization.SemistableReduction.BirationalAlgebra.away A f₀)) (Fin.elim0 : Fin 0 → E) ff.rootDegree (Fin.append (toEFamily ff.equations) (toEFamily h))
        (Fin.append (fun _ => ff.rootDegree) La.order)) := ⟨hle2, hfe.2⟩
  have hflat : KummerCharts.kummerChart K (Statement.mapToExtension K (Desingularization.SemistableReduction.BirationalAlgebra.away A f₀)) (Fin.elim0 : Fin 0 → E) ff.rootDegree
      (Fin.append (toEFamily ff.equations) (toEFamily h)) (Fin.append (fun _ => ff.rootDegree) La.order) =
      KummerCharts.kummerChart K (Statement.mapToExtension K (Desingularization.SemistableReduction.BirationalAlgebra.away A f₀)) (toEFamily ff.equations) ff.rootDegree (toEFamily h) La.order := by
    unfold KummerCharts.kummerChart KummerCharts.kummerField KummerCharts.kummerExtension
    rw [← kummerRoots_eq_kummerRoots_append]
  have hKA : KummerCharts.kummerChart K (Desingularization.SemistableReduction.BirationalAlgebra.away (Statement.mapToExtension K A) ((f₀ : K) : E)) (toEFamily ff.equations) ff.rootDegree (toEFamily h) La.order =
      InvariantIdeals.awayIn (frameKummerChart ff A La h) ((f₀ : K) : E) :=
    kummerChart_awayE K (Statement.mapToExtension K A) (mem_of_mem_toE K A) hf hfE0 _ _ _ _
  rw [kummerChart_elim0_eq K _ hKDf.isIntegrallyClosed hKDf.mem_functionField hKDf.exists_eq_div, hflat, hAfE, hKA] at e2
  rw [← hAfE] at e2
  have e1 : InvariantIdeals.IsEtaleOver (Statement.mapToExtension K A) (Statement.mapToExtension K (Desingularization.SemistableReduction.BirationalAlgebra.away A f₀)) := by
    rw [hAfE]; exact isEtaleOver_awayIn_self _ hf hfE0
  obtain ⟨hh, het⟩ := isEtaleOver_trans e1 e2
  refine ⟨hAB, ((f₀ : K) : E), hAB hf, ?_, ⟨hh, het⟩⟩
  intro hm
  obtain ⟨y, hyQ, hyf⟩ := hm
  have hyP : (⟨((f₀ : K) : E), hf⟩ : Statement.mapToExtension K A) ∈ P := by
    show Subalgebra.inclusion hAB _ ∈ Q
    have : Subalgebra.inclusion hAB ⟨((f₀ : K) : E), hf⟩ = y := Subtype.ext hyf.symm
    rw [this]; exact hyQ
  have hN := div_mem_nonUnits_localizationAt hP (a := ⟨((f₀ : K) : E), hf⟩) (b := 1) hyP
    (fun h1 => hP.ne_top ((Ideal.eq_top_iff_one _).2 h1))
  simp only [OneMemClass.coe_one, div_one] at hN
  exact hN.2 hfU

theorem isCoveredPair_of_isKummerChartSystem_of_good (h0 : FoliationSetting K F X π) (hKD : TrivializedAffineKummerData K F X π) (ff : FrameData K F X π)
    {V : Model k K} {La : DivisorList k K} {af : IdealSheaf k K} {Mb : DivisorList k K} (hD : ListedBlowupData K F X π ff V La af Mb)
    {CS : Stages.ChartSystem k E K} (hK : IsKummerChartSystem K F X π ff V La af Mb CS)
    (hMV : ∃ W, IsNormalizedBlowupModel X π W ∧ IsOpenSubspace V W) (hMY : ∃ W, IsNormalizedBlowupModel X π W ∧ IsOpenSubspace (normalizedBlowup V af) W)
    (hGood : ∀ c, goodAdmissibleCoverFn K F X π (CS.admissibleCover c))
    (hCov : ∀ R ∈ normalizedBlowup V af, ∃ c, ∃ Q : Ideal (CS.chart c), Q.IsPrime ∧ Stages.LiesOverPoint K (CS.chart c) Q R)
    (hRest : KummerCoveredPairSeparatednessClauses K (normalizedBlowup V af) CS) :
    Stages.IsCoveredPair K goodAdmissibleCoverFn F X π V (normalizedBlowup V af) CS := by
  refine isCoveredPair_of_isKummerChartSystem_of_etale_of_good K F X π h0 hKD ff hD hK hMV hMY ?_ hGood hCov hRest
  intro c
  obtain ⟨A, h, A', m, hTA, -, -, -, -, -, hbase, hAc, -⟩ := hK c
  rw [hbase, hAc]
  exact fun Q hQ hoff => isEtaleOverAt_frameKummerChart_of_offZ K F X π h0 hKD ff hD.1.1 hTA Q hQ hoff

end Foliation.AllRanks.Global.FieldCriterion
