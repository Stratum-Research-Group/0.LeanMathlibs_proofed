import Foliation.AllRanks.Global.FieldCriterion.KummerSystemSeparatedChartForm
import Foliation.AllRanks.Global.FieldCriterion.ValuationRingsContainingNormalisations
import Foliation.AllRanks.Global.FieldCriterion.KummerChartGaloisTransitivity
import Foliation.AllRanks.Global.Stages.NormalizationFiniteType

noncomputable section

universe u

set_option linter.style.haveILetI false

namespace Foliation.AllRanks.Global.FieldCriterion

open Desingularization.LogRegularModels Compat.Torification Statement.RationalCharts Curves.GlobalStep LocalGoodness FieldCriterion Classical

section Gen

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem subalgebra_coe_mem_idealSet_iff {B : Subalgebra k E} (Q : Ideal B) (b : B) : (b : E) ∈ Stages.idealSet Q ↔ b ∈ Q := by
  constructor
  · rintro ⟨y, hy, hyb⟩
    have : y = b := Subtype.ext hyb
    rwa [← this]
  · intro hb; exact ⟨b, hb, rfl⟩

theorem idealSet_comap_inclusion {C B : Subalgebra k E} (h : C ≤ B) (Q : Ideal B) :
    Stages.idealSet (Q.comap (Subalgebra.inclusion h)) = Stages.idealSet Q ∩ (C : Set E) := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨⟨Subalgebra.inclusion h y, hy, rfl⟩, y.2⟩
  · rintro ⟨⟨y, hy, rfl⟩, hx⟩
    refine ⟨⟨y, hx⟩, ?_, rfl⟩
    show Subalgebra.inclusion h ⟨y, hx⟩ ∈ Q
    have : Subalgebra.inclusion h ⟨(y : E), hx⟩ = y := Subtype.ext rfl
    rw [this]; exact hy

theorem mem_iff_nonUnits_locAt {B : Subalgebra k E} {Q : Ideal B} (hQ : Q.IsPrime) (b : B) :
    b ∈ Q ↔ (b : E) ∈ nonUnits (Desingularization.LogRegularModels.localizationAt B Q) := by
  constructor
  · intro hb
    refine ⟨InvariantIdeals.self_le_localizationAt B Q b.2, ?_⟩
    rintro ⟨-, hb0, hbi⟩
    exact inv_notMem_localizationAt hQ hb hb0 hbi
  · intro hN
    by_contra hb
    exact hN.2 ⟨InvariantIdeals.self_le_localizationAt B Q b.2, InvariantIdeals.coe_ne_zero_of_not_mem hb, InvariantIdeals.inv_mem_localizationAt_of_not_mem b hb⟩

theorem exists_valuationSubring_dominating_locAt_nonUnits_iff {B : Subalgebra k E} {Q : Ideal B} (hQ : Q.IsPrime) :
    ∃ V : ValuationSubring E, (∀ x ∈ Desingularization.LogRegularModels.localizationAt B Q, x ∈ V) ∧
      ∀ x ∈ Desingularization.LogRegularModels.localizationAt B Q, (x ∈ nonUnits (Desingularization.LogRegularModels.localizationAt B Q) ↔ ¬ (x ≠ 0 ∧ x⁻¹ ∈ V)) := by
  haveI : IsLocalRing (Desingularization.LogRegularModels.localizationAt B Q).toSubring := isLocalRing_localizationAt hQ
  obtain ⟨V, hVle⟩ := LocalSubring.exists_le_valuationSubring
    (LocalSubring.mk (Desingularization.LogRegularModels.localizationAt B Q).toSubring)
  obtain ⟨hsub, hloc⟩ := (LocalSubring.le_def).1 hVle
  have hmem : ∀ x : E, x ∈ Desingularization.LogRegularModels.localizationAt B Q → x ∈ V := fun x hx => hsub hx
  refine ⟨V, hmem, fun x hx => ?_⟩
  constructor
  · rintro ⟨-, hxU⟩ ⟨hx0, hxi⟩
    apply hxU
    have hxV : x ∈ V.toLocalSubring.toSubring := hmem _ hx
    have hU : IsUnit (⟨x, hxV⟩ : V.toLocalSubring.toSubring) :=
      (isUnit_subring_mk_iff hxV).2 ⟨hx0, hxi⟩
    have hU' : IsUnit (⟨x, hx⟩ : (Desingularization.LogRegularModels.localizationAt B Q).toSubring) := hloc.map_nonunit ⟨x, hx⟩ hU
    obtain ⟨h0, hi⟩ := (isUnit_subring_mk_iff hx).1 hU'
    exact ⟨hx, h0, hi⟩
  · intro hn
    refine ⟨hx, fun hU => hn ⟨hU.2.1, hmem _ hU.2.2⟩⟩

theorem valuationSubring_isUnit_iff_inv_mem (V : ValuationSubring E) (y : V) : IsUnit y ↔ ((y : E) ≠ 0 ∧ (y : E)⁻¹ ∈ V) := by
  constructor
  · rintro ⟨w, rfl⟩
    have h1 : ((w : V) : E) * (((w⁻¹ : Vˣ) : V) : E) = 1 := congrArg Subtype.val w.mul_inv
    refine ⟨fun h0 => ?_, ?_⟩
    · rw [h0, zero_mul] at h1; exact zero_ne_one h1
    · rw [← eq_inv_of_mul_eq_one_right h1]; exact ((w⁻¹ : Vˣ) : V).2
  · rintro ⟨h0, hi⟩
    exact isUnit_iff_exists_inv.2 ⟨⟨(y : E)⁻¹, hi⟩, Subtype.ext (mul_inv_cancel₀ h0)⟩

theorem normE_le_normE {C D : Subalgebra k E} (h : C ≤ D) : Stages.normE C ≤ Stages.normE D := by
  rintro x ⟨hxi, hxF⟩
  refine ⟨KummerCharts.isIntegral_mono_subalgebra h hxi, ?_⟩
  have hle : IntermediateField.adjoin k (C : Set E) ≤ IntermediateField.adjoin k (D : Set E) :=
    IntermediateField.adjoin.mono k _ _ h
  exact hle hxF

theorem isNormalDomE_normE_of_fg [Desingularization.PerfectBaseField k] (C : Subalgebra k E) (hC : C.FG) : Stages.IsNormalDomE (Stages.normE C) := by
  refine ⟨Stages.normE_fg C hC, fun x hxF hxi => ?_⟩
  obtain ⟨a, ha, b, hb, -, rfl⟩ := hxF
  refine ⟨?_, ?_⟩
  · show IsIntegral C (a / b)
    exact KummerCharts.isIntegral_trans_subalgebra C (Stages.normE C) (fun c hc => hc.1) hxi
  · show a / b ∈ IntermediateField.adjoin k (C : Set E)
    exact div_mem ha.2 hb.2

theorem fg_adjoin_union_of_fg {B1 B2 : Subalgebra k E} (h1 : B1.FG) (h2 : B2.FG) :
    (Algebra.adjoin k ((B1 : Set E) ∪ (B2 : Set E))).FG := by
  rw [Algebra.adjoin_union, Algebra.adjoin_eq, Algebra.adjoin_eq]
  exact h1.sup h2

end Gen

section Main

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)

theorem frameKummerChart_le_of_le_append (ff : FrameData K F X π) {V : Model k K} {La Mb : DivisorList k K} {A A' : Subalgebra k K}
    (hAA' : A ≤ A') (h : Fin La.length → K) (m : Fin Mb.length → K) :
    frameKummerChart ff A La h ≤ frameKummerChart ff A' (listOnBlowup V La Mb) (Fin.append h m) := by
  have hroots : KummerCharts.kummerRoots (toEFamily ff.equations) ff.rootDegree (toEFamily (Fin.append h m)) (listOnBlowup V La Mb).order =
      KummerCharts.kummerRoots (toEFamily ff.equations) ff.rootDegree (toEFamily h) La.order ∪ {x | ∃ c', x ^ Mb.order c' = toEFamily m c'} := by
    rw [toEFamily_append]; exact KummerCharts.kummerRoots_append _ _ _ _ _ _
  rintro x ⟨hxi, hxF⟩
  exact ⟨KummerCharts.isIntegral_mono_subalgebra (Subalgebra.map_mono hAA') hxi,
    KummerCharts.kummerField_mono K _ _ _ _ _ _ (fun y hy => (Set.ext_iff.1 hroots y).2 (Or.inl hy)) x hxF⟩

theorem exists_frameKummerChart_cover_fibreProduct (h0 : FoliationSetting K F X π) (ff : FrameData K F X π)
    {V : Model k K} {La : DivisorList k K} {af : IdealSheaf k K} {Mb : DivisorList k K} (hD : ListedBlowupData K F X π ff V La af Mb)
    {A1 A'1 A2 A'2 : Subalgebra k K} {h1 h2 : Fin La.length → K} {m1 m2 : Fin Mb.length → K}
    (hTA1 : IsTrivializedAffine V La A1 h1) (hA'1c : IsAffineChart A'1) (hA'1sub : spec A'1 ⊆ normalizedBlowup V af) (hAA'1 : A1 ≤ A'1)
    (hm1 : ∀ c', m1 c' ≠ 0 ∧ ∀ R ∈ spec A'1, Mb.divisor c' R = spanIn R {m1 c'})
    (hTA2 : IsTrivializedAffine V La A2 h2) (hA'2c : IsAffineChart A'2) (hA'2sub : spec A'2 ⊆ normalizedBlowup V af) (hAA'2 : A2 ≤ A'2)
    (hm2 : ∀ c', m2 c' ≠ 0 ∧ ∀ R ∈ spec A'2, Mb.divisor c' R = spanIn R {m2 c'})
    (B1 B2 AA1 AA2 : Subalgebra k E)
    (hB1 : B1 = frameKummerChart ff A'1 (listOnBlowup V La Mb) (Fin.append h1 m1))
    (hB2 : B2 = frameKummerChart ff A'2 (listOnBlowup V La Mb) (Fin.append h2 m2))
    (hAA1 : AA1 = frameKummerChart ff A1 La h1) (hAA2 : AA2 = frameKummerChart ff A2 La h2)
    (Q : Ideal B1) (Q' : Ideal B2) (hQ : Q.IsPrime) (hQ' : Q'.IsPrime) (R : Subalgebra k K) (hRY : R ∈ normalizedBlowup V af)
    (hl : Stages.LiesOverPoint K B1 Q R) (hl' : Stages.LiesOverPoint K B2 Q' R) :
    ∃ σ : E ≃ₐ[K] E, ∃ A'' B'' : Subalgebra k E, ∃ Q'' : Ideal B'', Q''.IsPrime ∧
      AA1 ≤ A'' ∧ Stages.autImage K σ AA2 ≤ A'' ∧ A'' ≤ B'' ∧ B1 ≤ B'' ∧ Stages.autImage K σ B2 ≤ B'' ∧
      Stages.IsNormalDomE A'' ∧ Stages.IsNormalDomE B'' ∧
      Stages.idealSet Q'' ∩ (B1 : Set E) = Stages.idealSet Q ∧
      Stages.idealSet Q'' ∩ (Stages.autImage K σ B2 : Set E) = σ '' Stages.idealSet Q' ∧
      Stages.IsEtaleOverAt B1 B'' (Stages.idealSet Q'') ∧ Stages.IsEtaleOverAt (Stages.autImage K σ B2) B'' (Stages.idealSet Q'') ∧
      Stages.IsEtaleOverAt AA1 A'' (Stages.idealSet Q'' ∩ (A'' : Set E)) ∧
      Stages.IsEtaleOverAt (Stages.autImage K σ AA2) A'' (Stages.idealSet Q'' ∩ (A'' : Set E)) := by
  have : IsAlgClosed k := h0.1
  have : CharZero k := h0.2.1
  have : IsAlgClosed E := h0.2.2.1
  have halg : Algebra.IsAlgebraic K E := h0.2.2.2.1
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  haveI : IsAlgClosure K E := ⟨inferInstance, halg⟩
  have : Normal K E := inferInstance
  obtain ⟨hYo, -, hLY⟩ := nbl_isFrameOpen_isFrameList_listOnBlowup K F X π h0 ff hD
  have T1 := isTrivializedAffine_listOnBlowup K F X π h0 ff hD hTA1 hA'1c hA'1sub hAA'1 hm1
  have T2 := isTrivializedAffine_listOnBlowup K F X π h0 ff hD hTA2 hA'2c hA'2sub hAA'2 hm2
  have hKD2 := EtaleSpreading.isKummerDatum_of_trivAffine h0 ff _ _ A'2 (Fin.append h2 m2) hLY T2
  have hKD1 := EtaleSpreading.isKummerDatum_of_trivAffine h0 ff _ _ A'1 (Fin.append h1 m1) hLY T1
  have hKDa1 := EtaleSpreading.isKummerDatum_of_trivAffine h0 ff _ _ A1 h1 hD.1.1 hTA1
  have hKDa2 := EtaleSpreading.isKummerDatum_of_trivAffine h0 ff _ _ A2 h2 hD.1.1 hTA2
  have hYv : IsNormalVariety (normalizedBlowup V af) := isNormalVariety_of_isFrameOpen' K F X π ff hYo ⟨R, hRY⟩
  have esB2 := autImage_frameKummerChart_eq ff A'2 (listOnBlowup V La Mb) (Fin.append h2 m2)
  have esA2 := autImage_frameKummerChart_eq ff A2 La h2
  have hAB1 : AA1 ≤ B1 := by rw [hAA1, hB1]; exact frameKummerChart_le_of_le_append K F X π ff hAA'1 h1 m1
  have hAB2 : AA2 ≤ B2 := by rw [hAA2, hB2]; exact frameKummerChart_le_of_le_append K F X π ff hAA'2 h2 m2
  have hA'2B2 : Statement.mapToExtension K A'2 ≤ B2 := by
    rw [hB2]; exact KummerCharts.le_kummerChart K (Statement.mapToExtension K A'2) _ _ _ _ (mem_of_mem_toE K A'2)

  obtain ⟨p2, hp2, l2⟩ := exists_liesOver_localizationAt_of_toE_le K hA'2B2 hQ'
  have he2 : Desingularization.LogRegularModels.localizationAt A'2 p2 = R :=
    eq_of_liesOver_of_liesOver K _ hYv _ (hA'2sub ⟨p2, hp2, rfl⟩) R hRY B2 Q' hQ' l2 hl'
  have hA'2R : A'2 ≤ R := he2 ▸ Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras.le_of_mem_spec ⟨p2, hp2, rfl⟩

  obtain ⟨Vv, hOV, hnonU⟩ := exists_valuationSubring_dominating_locAt_nonUnits_iff hQ
  have hRO : ∀ a : K, a ∈ R → ((a : K) : E) ∈ Desingularization.LogRegularModels.localizationAt B1 Q := fun a ha => hl.1 ⟨a, ha, rfl⟩
  have hRV : ∀ a : K, a ∈ R → ((a : K) : E) ∈ Vv := fun a ha => hOV _ (hRO a ha)
  have hB1V : ∀ x ∈ B1, x ∈ Vv := fun x hx => hOV _ (InvariantIdeals.self_le_localizationAt B1 Q hx)
  have hB2V : ∀ x ∈ B2, x ∈ Vv := by
    intro x hx
    have hxi : IsIntegral (Statement.mapToExtension K A'2) x := by rw [hB2] at hx; exact hx.1
    refine isIntegral_mem_valuationSubring Vv ?_ hxi
    rintro _ ⟨a, ha, rfl⟩
    exact hRV a (hA'2R ha)
  set S : Set E := (B1 : Set E) ∪ (B2 : Set E) with hSdef
  let Vs : Subalgebra k E :=
    { Vv.toSubring with algebraMap_mem' := fun c => hOV _ ((Desingularization.LogRegularModels.localizationAt B1 Q).algebraMap_mem c) }
  have hadjV : Algebra.adjoin k S ≤ Vs := by
    rw [Algebra.adjoin_le_iff]
    rintro x (hx | hx)
    · exact hB1V x hx
    · exact hB2V x hx
  have hNV : ∀ x ∈ Stages.normE (Algebra.adjoin k S), x ∈ Vv :=
    normE_subset_valuationSubring Vv (fun c hc => hadjV hc)

  let φ : Stages.normE (Algebra.adjoin k S) →+* Vv :=
    { toFun := fun y => ⟨y, hNV y y.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  set Q1 : Ideal (Stages.normE (Algebra.adjoin k S)) := (IsLocalRing.maximalIdeal Vv).comap φ with hQ1def
  have hQ1 : Q1.IsPrime := Ideal.comap_isPrime φ _
  have hmem1 : ∀ y : Stages.normE (Algebra.adjoin k S), y ∈ Q1 ↔ ¬ ((y : E) ≠ 0 ∧ (y : E)⁻¹ ∈ Vv) := by
    intro y
    show φ y ∈ IsLocalRing.maximalIdeal Vv ↔ _
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, valuationSubring_isUnit_iff_inv_mem]
    rfl
  have hB1N : B1 ≤ Stages.normE (Algebra.adjoin k S) :=
    fun x hx => Stages.self_le_normE _ (Algebra.subset_adjoin (Or.inl hx))
  have hB2N : B2 ≤ Stages.normE (Algebra.adjoin k S) :=
    fun x hx => Stages.self_le_normE _ (Algebra.subset_adjoin (Or.inr hx))

  have htr1 : Stages.idealSet Q1 ∩ (B1 : Set E) = Stages.idealSet Q := by
    ext x
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, hx⟩
      rw [subalgebra_coe_mem_idealSet_iff Q ⟨_, hx⟩, mem_iff_nonUnits_locAt hQ, hnonU _ (InvariantIdeals.self_le_localizationAt B1 Q hx)]
      exact (hmem1 y).1 hy
    · rintro ⟨b, hb, rfl⟩
      refine ⟨⟨⟨b, hB1N b.2⟩, ?_, rfl⟩, b.2⟩
      rw [SetLike.mem_coe, hmem1]
      rw [SetLike.mem_coe, mem_iff_nonUnits_locAt hQ, hnonU _ (InvariantIdeals.self_le_localizationAt B1 Q b.2)] at hb
      exact hb

  set Q1' : Ideal B2 := Q1.comap (Subalgebra.inclusion hB2N) with hQ1'def
  haveI hQ1'p : Q1'.IsPrime := Ideal.comap_isPrime _ _
  have hpsetQ1' : Stages.idealSet Q1' = Stages.idealSet Q1 ∩ (B2 : Set E) := idealSet_comap_inclusion hB2N Q1
  subst hB1 hB2 hAA1 hAA2
  haveI : Q'.IsPrime := hQ'
  have h12 : Q'.comap (Subalgebra.inclusion (KummerCharts.le_kummerChart K _ _ _ _ _ hKD2.mem_functionField)).toRingHom =
      Q1'.comap (Subalgebra.inclusion (KummerCharts.le_kummerChart K _ _ _ _ _ hKD2.mem_functionField)).toRingHom := by
    ext ⟨a, ha⟩
    obtain ⟨a0, ha0, rfl⟩ := Subalgebra.mem_map.1 ha
    have ha0R : a0 ∈ R := hA'2R ha0
    have haB2 : ((a0 : K) : E) ∈ frameKummerChart ff A'2 (listOnBlowup V La Mb) (Fin.append h2 m2) := hA'2B2 ⟨a0, ha0, rfl⟩
    show (⟨((a0 : K) : E), haB2⟩ : frameKummerChart ff A'2 (listOnBlowup V La Mb) (Fin.append h2 m2)) ∈ Q' ↔
      (⟨((a0 : K) : E), haB2⟩ : frameKummerChart ff A'2 (listOnBlowup V La Mb) (Fin.append h2 m2)) ∈ Q1'
    rw [← subalgebra_coe_mem_idealSet_iff Q', ← subalgebra_coe_mem_idealSet_iff Q1', mem_idealSet_iff_mem_nonUnits_of_liesOver' K hQ' hl' ha0R haB2, hpsetQ1']
    constructor
    · intro hN
      refine ⟨⟨⟨_, hB2N haB2⟩, ?_, rfl⟩, haB2⟩
      rw [SetLike.mem_coe, hmem1]
      exact (hnonU _ (hRO a0 ha0R)).1 (hl.2 (coe_mem_nonUnits_toE K hN))
    · rintro ⟨⟨y, hy, hyv⟩, -⟩
      refine ⟨ha0R, fun hU => ?_⟩
      rw [SetLike.mem_coe, hmem1] at hy
      have hyv' : (y : E) = ((a0 : K) : E) := hyv
      apply hy
      rw [hyv']
      refine ⟨fun h0' => hU.2.1 (Subtype.ext h0'), ?_⟩
      rw [show (((a0 : K) : E))⁻¹ = (((a0⁻¹ : K)) : E) from (map_inv₀ K.val a0).symm]
      exact hRV _ hU.2.2
  obtain ⟨σ0, hσ0⟩ := exists_kummerGroup_conj_of_comap_eq (hQ₁ := hQ') (hQ₂ := hQ1'p) K _ _ _ _ _ _ hKD2 Q' Q1' h12
  set σ : E ≃ₐ[K] E := σ0.liftNormal E with hσdef
  have hσ : ∀ x ∈ KummerCharts.kummerExtension K (toEFamily ff.equations) ff.rootDegree (toEFamily (Fin.append h2 m2)) (listOnBlowup V La Mb).order,
      σ x = KummerCharts.kummerAct σ0 x := by
    intro x hx
    rw [KummerCharts.kummerAct_eq_of_mem σ0 hx]
    exact AlgEquiv.liftNormal_commutes σ0 E ⟨x, hx⟩
  have himg : σ '' Stages.idealSet Q' = Stages.idealSet Q1' := by
    ext y
    constructor
    · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
      have h1 := (hσ0 b).1 hb
      rw [hσ _ b.2.2]
      exact ⟨_, h1, rfl⟩
    · rintro ⟨b1, hb1, rfl⟩
      have hxB : σ.symm (b1 : E) ∈ frameKummerChart ff A'2 (listOnBlowup V La Mb) (Fin.append h2 m2) := by
        have e := autImage_frameKummerChart_eq ff A'2 (listOnBlowup V La Mb) (Fin.append h2 m2) σ.symm
        have hmem : σ.symm (b1 : E) ∈ Stages.autImage K σ.symm (frameKummerChart ff A'2 (listOnBlowup V La Mb) (Fin.append h2 m2)) :=
          ⟨_, b1.2, rfl⟩
        rwa [e] at hmem
      have hσx : σ (σ.symm (b1 : E)) = (b1 : E) := σ.apply_symm_apply _
      have hact : KummerCharts.kummerChartAct K _ _ _ _ _ hKD2.mem_functionField σ0 ⟨_, hxB⟩ = b1 := by
        apply Subtype.ext
        show KummerCharts.kummerAct σ0 (σ.symm (b1 : E)) = b1
        rw [← hσ _ hxB.2, hσx]
      have hb : (⟨_, hxB⟩ : frameKummerChart ff A'2 (listOnBlowup V La Mb) (Fin.append h2 m2)) ∈ Q' := by
        exact (hσ0 ⟨_, hxB⟩).2 (by rw [hact]; exact hb1)
      exact ⟨_, ⟨_, hb, rfl⟩, hσx⟩

  set M := Stages.normE (Algebra.adjoin k ((frameKummerChart ff A1 La h1 : Set E) ∪ (frameKummerChart ff A2 La h2 : Set E)))
    with hMdef
  have hMN : M ≤ Stages.normE (Algebra.adjoin k S) := by
    refine normE_le_normE (Algebra.adjoin_mono ?_)
    exact Set.union_subset_union hAB1 hAB2
  set P'' : Ideal M := Q1.comap (Subalgebra.inclusion hMN) with hP''def
  have hP'' : P''.IsPrime := Ideal.comap_isPrime _ _
  have hpP'' : Stages.idealSet P'' = Stages.idealSet Q1 ∩ (M : Set E) := idealSet_comap_inclusion hMN Q1
  have hfg1 := (kummerChart_isNormalDomE K _ _ _ _ _ _ hKD1).1
  have hfg2 := (kummerChart_isNormalDomE K _ _ _ _ _ _ hKD2).1
  have hfga1 := (kummerChart_isNormalDomE K _ _ _ _ _ _ hKDa1).1
  have hfga2 := (kummerChart_isNormalDomE K _ _ _ _ _ _ hKDa2).1
  refine ⟨σ, M, Stages.normE (Algebra.adjoin k S), Q1, hQ1, ?_, ?_, hMN, hB1N, ?_, ?_, ?_, htr1, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun x hx => Stages.self_le_normE _ (Algebra.subset_adjoin (Or.inl hx))
  · rw [esA2]; exact fun x hx => Stages.self_le_normE _ (Algebra.subset_adjoin (Or.inr hx))
  · rw [esB2]; exact hB2N
  · exact isNormalDomE_normE_of_fg _ (fg_adjoin_union_of_fg hfga1 hfga2)
  · exact isNormalDomE_normE_of_fg _ (fg_adjoin_union_of_fg hfg1 hfg2)
  · rw [esB2, ← hpsetQ1', himg]
  · exact frameKummerChart_isEtaleOverAt_normE_adjoin_union_of_eq K F X π h0 ff hLY T1 T2 _ rfl S rfl Q1 hQ1
  · rw [esB2]
    exact frameKummerChart_isEtaleOverAt_normE_adjoin_union_of_eq K F X π h0 ff hLY T2 T1 _ rfl S (Set.union_comm _ _) Q1 hQ1
  · rw [← hpP'']
    exact frameKummerChart_isEtaleOverAt_normE_adjoin_union_of_eq K F X π h0 ff hD.1.1 hTA1 hTA2 _ rfl _ rfl P'' hP''
  · rw [← hpP'', esA2]
    exact frameKummerChart_isEtaleOverAt_normE_adjoin_union_of_eq K F X π h0 ff hD.1.1 hTA2 hTA1 _ rfl _ (Set.union_comm _ _) P'' hP''

theorem isKummerChartSystem_exists_cover_fibreProduct (h0 : FoliationSetting K F X π) (ff : FrameData K F X π)
    {V : Model k K} {La : DivisorList k K} {af : IdealSheaf k K} {Mb : DivisorList k K} (hD : ListedBlowupData K F X π ff V La af Mb)
    {CS : Stages.ChartSystem k E K} (hK : IsKummerChartSystem K F X π ff V La af Mb CS) :
    ∀ c c' (Q : Ideal (CS.chart c)) (Q' : Ideal (CS.chart c')), Q.IsPrime → Q'.IsPrime → ∀ R ∈ normalizedBlowup V af,
    Stages.LiesOverPoint K (CS.chart c) Q R → Stages.LiesOverPoint K (CS.chart c') Q' R →
    ∃ σ : E ≃ₐ[K] E, ∃ A'' B'' : Subalgebra k E, ∃ Q'' : Ideal B'', Q''.IsPrime ∧
      CS.admissibleCover c ≤ A'' ∧ Stages.autImage K σ (CS.admissibleCover c') ≤ A'' ∧ A'' ≤ B'' ∧ CS.chart c ≤ B'' ∧ Stages.autImage K σ (CS.chart c') ≤ B'' ∧
      Stages.IsNormalDomE A'' ∧ Stages.IsNormalDomE B'' ∧
      Stages.idealSet Q'' ∩ (CS.chart c : Set E) = Stages.idealSet Q ∧
      Stages.idealSet Q'' ∩ (Stages.autImage K σ (CS.chart c') : Set E) = σ '' Stages.idealSet Q' ∧
      Stages.IsEtaleOverAt (CS.chart c) B'' (Stages.idealSet Q'') ∧ Stages.IsEtaleOverAt (Stages.autImage K σ (CS.chart c')) B'' (Stages.idealSet Q'') ∧
      Stages.IsEtaleOverAt (CS.admissibleCover c) A'' (Stages.idealSet Q'' ∩ (A'' : Set E)) ∧
      Stages.IsEtaleOverAt (Stages.autImage K σ (CS.admissibleCover c')) A'' (Stages.idealSet Q'' ∩ (A'' : Set E)) := by
  intro c c' Q Q' hQ hQ' R hRY hl hl'
  obtain ⟨A1, h1, A'1, m1, hTA1, -, hA'1c, hA'1sub, hAA'1, hm1, -, hAc, hBc⟩ := hK c
  obtain ⟨A2, h2, A'2, m2, hTA2, -, hA'2c, hA'2sub, hAA'2, hm2, -, hAc', hBc'⟩ := hK c'
  exact exists_frameKummerChart_cover_fibreProduct K F X π h0 ff hD hTA1 hA'1c hA'1sub hAA'1 hm1 hTA2 hA'2c hA'2sub hAA'2 hm2
    (CS.chart c) (CS.chart c') (CS.admissibleCover c) (CS.admissibleCover c') hBc hBc' hAc hAc' Q Q' hQ hQ' R hRY hl hl'

theorem coveredPairSeparated_of_isKummerChartSystem (h0 : FoliationSetting K F X π) (ff : FrameData K F X π)
    {V : Model k K} {La : DivisorList k K} {af : IdealSheaf k K} {Mb : DivisorList k K} (hD : ListedBlowupData K F X π ff V La af Mb)
    {CS : Stages.ChartSystem k E K} (hK : IsKummerChartSystem K F X π ff V La af Mb CS) :
    CoveredPairSeparated K (normalizedBlowup V af) CS :=
  ⟨isKummerChartSystem_isEtaleOverAt_normE_adjoin_union_autImage K F X π h0 ff hD hK, isKummerChartSystem_exists_cover_fibreProduct K F X π h0 ff hD hK⟩

end Main

end Foliation.AllRanks.Global.FieldCriterion
