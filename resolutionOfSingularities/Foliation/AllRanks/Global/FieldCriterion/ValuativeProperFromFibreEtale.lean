import Foliation.AllRanks.Global.FieldCriterion.ValuationCentreOnCharts
import Foliation.AllRanks.Global.FieldCriterion.RootChartBookkeepingGeneric
import Foliation.AllRanks.Global.FieldCriterion.ChartsAreEtaleCharts
import Foliation.AllRanks.Global.FieldCriterion.EtaleChartPrimeOverPoint
import Foliation.AllRanks.Global.FieldCriterion.ReesValuationRingInLocalizationAtCentre
import Foliation.AllRanks.Global.FieldCriterion.EtaleChartFractionFieldFinite
import Foliation.AllRanks.Global.FieldCriterion.AutomorphismsExtendingEmbeddings
import Foliation.AllRanks.Global.FieldCriterion.NormalizationLocalAlongEtaleMap
import Foliation.AllRanks.Global.Stages.ValuativeCentreLastStage
import Foliation.AllRanks.Global.Stages.FibreJoinEtale
import Foliation.AllRanks.Global.Stages.RootChartEtaleBaseChangeProof
import Foliation.AllRanks.Global.Stages.InitialSystemZigzag
import Foliation.AllRanks.Global.Stages.NextSystemPreviousCharts

noncomputable section

universe u

namespace Foliation.AllRanks.Global.FieldCriterion

open Desingularization.LogRegularModels Compat.Torification Statement.RationalCharts Stages Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

section Gen

theorem autImage_le_autImage (K : IntermediateField k E) (σ : E ≃ₐ[K] E) {A B : Subalgebra k E} (h : A ≤ B) :
    autImage K σ A ≤ autImage K σ B := Subalgebra.map_mono h

theorem autImage_trans_le (K : IntermediateField k E) (σ τ : E ≃ₐ[K] E) (A : Subalgebra k E) :
    autImage K (τ.trans σ) A ≤ autImage K σ (autImage K τ A) := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := Subalgebra.mem_map.1 hx
  exact Subalgebra.mem_map.2 ⟨τ y, apply_mem_autImage_of_mem K τ hy, rfl⟩

theorem mem_valuationSubring_of_mem_normE (W : ValuationSubring E) {C : Subalgebra k E} (hCW : ∀ x ∈ C, x ∈ W) :
    ∀ x ∈ normE C, x ∈ W := fun x hx =>
  Stages.mem_valuationSubring_of_isIntegral W (R := C) (fun r => hCW r r.2) hx.1

theorem adjoin_subset_valuationSubring_of_algebraMap_mem (W : ValuationSubring E) {S : Set E} (hS : ∀ x ∈ S, x ∈ W) (hk : ∀ c : k, algebraMap k E c ∈ W) :
    ∀ x ∈ Algebra.adjoin k S, x ∈ W := by
  let WS : Subalgebra k E :=
    { carrier := (W : Set E)
      mul_mem' := fun {a b} ha hb => W.mul_mem a b ha hb
      add_mem' := fun {a b} ha hb => W.add_mem a b ha hb
      algebraMap_mem' := hk }
  have hle : Algebra.adjoin k S ≤ WS := by
    rw [Algebra.adjoin_le_iff]
    exact hS
  exact fun x hx => hle hx

end Gen

variable (K : IntermediateField k E)

theorem isResolutionOutput_chart_contains_autImage_chart {F : Submodule K (Derivation k K K)} {X : Model k K} {π : IdealSheaf k K}
    {Y : Model k K} {CS : ChartSystem k E K} {S : ResolutionSequence k E K} (hR : IsResolutionOutput K F X π Y CS S) :
    ∀ i ≤ S.length, ∀ c : (S.charts i).ι, ∃ (c0 : CS.ι) (τ : E ≃ₐ[K] E), autImage K τ (CS.chart c0) ≤ (S.charts i).chart c := by
  intro i
  induction i with
  | zero =>
    intro _
    rw [hR.2.1]
    intro c
    exact ⟨c, AlgEquiv.refl, by rw [autImage_refl]⟩
  | succ j ih =>
    intro hj c
    obtain ⟨B, -, hSys, ph, -, -, s, -, hc⟩ := (hR.2.2.1 j (by omega)).2.1 c
    obtain ⟨c', σ, g, -, -, hB⟩ := hSys
    obtain ⟨c0, τ, hτ⟩ := ih (by omega) c'
    refine ⟨c0, τ.trans σ, ?_⟩
    rw [hc]
    have h1 : autImage K σ ((S.charts j).chart c') ≤ B := by
      rw [hB]; exact autImage_le_autImage K σ (fun x hx => Algebra.subset_adjoin (Or.inl hx))
    exact ((autImage_trans_le K σ τ _).trans (autImage_le_autImage K σ hτ)).trans
      (h1.trans (base_le_rootChart _ _ _ _))

theorem exists_autImage_lastChart_subset_valuationSubring {F : Submodule K (Derivation k K K)} {X : Model k K} {π : IdealSheaf k K}
    (hS : LocalGoodness.FoliationSetting K F X π) {V Y : Model k K} {CS : ChartSystem k E K}
    (hCP : IsCoveredPair K goodAdmissibleCoverFn F X π V Y CS) {S : ResolutionSequence k E K} (hR : IsResolutionOutput K F X π Y CS S)
    (W : ValuationSubring E) (B0 : Subalgebra k E) (hB0 : IsEtaleChart K (S.charts 0) B0) (hB0W : ∀ x ∈ B0, x ∈ W) :
    ∃ a, ∃ σ : E ≃ₐ[K] E, ∀ x ∈ autImage K σ ((S.charts S.length).chart a), x ∈ W := by
  obtain ⟨hk, h0, hE, halg, hX, -⟩ := hS
  haveI := hk
  haveI := h0
  haveI := halg
  haveI : Desingularization.PerfectBaseField k := Curves.GlobalStep.perfectBaseField_of_charZero k
  have h1p := hR.2.2.2.2.1
  have hzs := hR.2.2.2.2.2.2.2.2
  have hpts : ∀ i ≤ S.length, ∀ R ∈ S.coarseSpace i, IsLocalRing R ∧ IsIntegrallyClosed R ∧ IsFractionRing R K := by
    intro i hi R hR'
    obtain ⟨W', ⟨J', hJ'X, -, hWeq, -⟩, hYW⟩ := (h1p.1 i hi).1
    have hWv : IsNormalVariety W' := by
      rw [hWeq]; exact ((Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupChartDescription k).var hX hJ'X).1
    have hYv : IsNormalVariety (S.coarseSpace i) := (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties k).openVar (↥K) (S.coarseSpace i) W' hWv hYW ⟨R, hR'⟩
    obtain ⟨A, hA, hRA, -⟩ := (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties k).pt hYv hR'
    obtain ⟨hloc, -, -, -, hfr, hic, -⟩ := (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k).pt ⟨A, hA, hRA⟩
    exact ⟨(Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k).loc_iff.1 hloc, hic, hfr⟩
  have hcs : ∀ i < S.length, ∀ R ∈ S.coarseSpace i, ∃ T : Finset K, (∃ f ∈ T, f ≠ 0) ∧ S.coarseIdeal i R = spanIn R (T : Set K) := by
    intro i hi R hR'
    have hI := (h1p.2 i hi).2.1
    obtain ⟨W', -, hYW⟩ := (h1p.1 i hi.le).1
    obtain ⟨A, hA, hRA, hAY⟩ := hYW.2 R hR'
    obtain ⟨T, hTf, -, ⟨f, hfT, hf0⟩, hTR⟩ := hI A hA hAY
    refine ⟨hTf.toFinset, ⟨f, hTf.mem_toFinset.2 hfT, hf0⟩, ?_⟩
    rw [hTR R hRA, Set.Finite.coe_toFinset]
  have hK : ∀ a, ∀ x : K, (x : E) ∈ IntermediateField.adjoin k ((S.charts S.length).chart a : Set E) := fun a x =>
    mem_adjoin_of_mem_fracE (fracE_resolutionSequence_charts K hCP hR S.length le_rfl a x)
  have hFin : ∀ a, FiniteDimensional K (IntermediateField.adjoin K ((S.charts S.length).chart a : Set E)) := fun a =>
    finiteDimensional_adjoin_of_fg K _ ((h1p.1 S.length le_rfl).2.1 a).1
  have hcov := (h1p.1 S.length le_rfl).2.2.1.2
  have hz := (hzs S.length le_rfl).1
  have hP : (valuationCentre W B0 hB0W).IsPrime := Ideal.IsPrime.comap _
  obtain ⟨R, hRY, hRdom⟩ :=
    etaleChartPrimeLiesOverPoint K (S.coarseSpace 0) (S.charts 0) (h1p.1 0 (Nat.zero_le _)).2.2.1 B0 hB0 _ hP
  have hW0 : ∃ R ∈ S.coarseSpace 0, (∀ x ∈ R, ((x : K) : E) ∈ W) ∧ (∀ x ∈ nonUnits R, ((x : K) : E) ∈ W.nonunits) := by
    refine ⟨R, hRY, fun x hx => locE_valuationCentre_subset_valuationSubring W hB0W _ (hRdom.1 ⟨x, hx, rfl⟩), fun x hx => ?_⟩
    have hxloc : ((x : K) : E) ∈ locE B0 (valuationCentre W B0 hB0W) := hRdom.1 ⟨x, hx.1, rfl⟩
    have hxW : ((x : K) : E) ∈ W := locE_valuationCentre_subset_valuationSubring W hB0W _ hxloc
    have hxE : ((x : K) : E) ∈ nonUnits (Statement.mapToExtension K R) := by
      refine ⟨⟨x, hx.1, rfl⟩, fun hU => hx.2 ⟨hx.1, ?_, ?_⟩⟩
      · intro h0'
        apply hU.2.1
        rw [h0']; rfl
      · obtain ⟨y, hy, hyx⟩ := Subalgebra.mem_map.1 hU.2.2
        have hyx' : y = x⁻¹ := by
          apply Subtype.ext
          have : ((y : K) : E) = ((x⁻¹ : K) : E) := by
            rw [IntermediateField.coe_inv]; exact hyx
          exact this
        rw [← hyx']; exact hy
    have hxn := hRdom.2 hxE
    by_contra hnu
    apply hxn.2
    have hunit : IsUnit (⟨((x : K) : E), hxW⟩ : W) := by
      by_contra h'
      exact hnu (ValuationSubring.mem_nonunits_iff_exists_mem_maximalIdeal.2
        ⟨hxW, (IsLocalRing.mem_maximalIdeal _).2 h'⟩)
    obtain ⟨u, hu⟩ := hunit
    have hx0 : ((x : K) : E) ≠ 0 := fun h0' => by
      have h1 : (⟨((x : K) : E), hxW⟩ : W) = 0 := Subtype.ext h0'
      rw [← hu] at h1; exact u.ne_zero h1
    have hinvW : ((x : K) : E)⁻¹ ∈ W := by
      have e := congrArg (fun y : W => (y : E)) u.mul_inv
      simp only [hu, MulMemClass.coe_mul, OneMemClass.coe_one] at e
      have e2 : (((u⁻¹ : Wˣ) : W) : E) = ((x : K) : E)⁻¹ := eq_inv_of_mul_eq_one_right e
      rw [← e2]; exact ((u⁻¹ : Wˣ) : W).2
    exact ⟨hxloc, hx0, inv_mem_locE_valuationCentre_of_inv_mem W B0 hB0W hxloc hx0 hinvW⟩
  exact valuationContainsLastChart h0 hE K halg S.length S.coarseSpace S.coarseIdeal (fun i hi => (h1p.2 i hi).2.2.1) hpts hcs
    (S.charts S.length).chart hK hFin hcov hz W hW0

theorem isEtaleOverAt_fibreProductNormalization_lastChart_of_fibreProductEtaleOverCharts {F : Submodule K (Derivation k K K)} {X : Model k K} {π : IdealSheaf k K}
    (hS : LocalGoodness.FoliationSetting K F X π) {V Y : Model k K} {CS : ChartSystem k E K}
    (hCP : IsCoveredPair K goodAdmissibleCoverFn F X π V Y CS) {S : ResolutionSequence k E K} (hR : IsResolutionOutput K F X π Y CS S)
    (hFib : EtaleChartTransfer.FibreProductEtaleOverCharts (goodAdmissibleCoverFn (k := k) (E := E)))
    (B0 : Subalgebra k E) (hB0 : IsEtaleChart K (S.charts 0) B0) (a : (S.charts S.length).ι) (σ : E ≃ₐ[K] E)
    (P : Ideal (fibreProductNormalization K B0 ((S.charts S.length).chart a) σ)) (hP : P.IsPrime) :
    IsEtaleOverAt (autImage K σ ((S.charts S.length).chart a)) (fibreProductNormalization K B0 ((S.charts S.length).chart a) σ) (idealSet P) := by
  obtain ⟨hk, h0, hE, halg, -⟩ := hS
  haveI := h0
  haveI := hP
  have h1p := hR.2.2.2.2.1
  obtain ⟨c0, τ, hτ⟩ := isResolutionOutput_chart_contains_autImage_chart K hR S.length le_rfl a
  have hαN : autImage K (τ.trans σ) (CS.chart c0) ≤ autImage K σ ((S.charts S.length).chart a) :=
    (autImage_trans_le K σ τ _).trans (autImage_le_autImage K σ hτ)
  have hB0' : IsEtaleChart K CS.toChartFamily B0 := by rw [← hR.2.1]; exact hB0
  have hfib : fibreProductNormalization K B0 (CS.chart c0) (τ.trans σ) ≤ fibreProductNormalization K B0 ((S.charts S.length).chart a) σ :=
    normE_mono (Algebra.adjoin_mono (Set.union_subset_union_right _ (fun x hx => hαN hx)))
  have hP0 : (P.comap (Subalgebra.inclusion hfib)).IsPrime := Ideal.IsPrime.comap _
  obtain ⟨-, g, hg, hgP0, hBCg, hEtg⟩ :=
    (hFib hk h0 hE K halg F X π V Y CS hCP B0 hB0' c0 (τ.trans σ) _ hP0).2
  rw [IdealDescent.idealSet_comap_inclusion] at hgP0
  have hgP : g ∉ idealSet P := fun h => hgP0 ⟨h, hg⟩
  have hNn : IsNormalDomE (autImage K σ ((S.charts S.length).chart a)) :=
    isNormalDomE_autImage K σ ((h1p.1 S.length le_rfl).2.1 a)
  have hND : autImage K σ ((S.charts S.length).chart a) ≤ awayE (fibreProductNormalization K B0 ((S.charts S.length).chart a) σ) g := fun x hx =>
    Algebra.subset_adjoin (Or.inl (subalgebra_le_normE _ (Algebra.subset_adjoin (Or.inr hx))))
  have hCgD : awayE (fibreProductNormalization K B0 (CS.chart c0) (τ.trans σ)) g ≤ awayE (fibreProductNormalization K B0 ((S.charts S.length).chart a) σ) g :=
    Algebra.adjoin_mono (Set.union_subset_union_left _ (fun x hx => hfib hx))
  have hB0Cg : B0 ≤ awayE (fibreProductNormalization K B0 (CS.chart c0) (τ.trans σ)) g := fun x hx =>
    Algebra.subset_adjoin (Or.inl (subalgebra_le_normE _ (Algebra.subset_adjoin (Or.inl hx))))
  have hginv : g⁻¹ ∈ awayE (fibreProductNormalization K B0 (CS.chart c0) (τ.trans σ)) g := Algebra.subset_adjoin (Or.inr rfl)
  have hEt := EtaleBaseChange.isEtaleInclusion_of_integral_compositum (autImage K (τ.trans σ) (CS.chart c0)) (autImage K σ ((S.charts S.length).chart a))
    (awayE (fibreProductNormalization K B0 (CS.chart c0) (τ.trans σ)) g) (awayE (fibreProductNormalization K B0 ((S.charts S.length).chart a) σ) g)
    (IntermediateField.adjoin k (autImage K σ ((S.charts S.length).chart a) : Set E)) hαN hBCg hEtg
    (fun x hx => IntermediateField.subset_adjoin k _ hx)
    (fun x hx hint => hNn.2 x (mem_fracE_of_mem_adjoin hx) hint) hND hCgD
    (by
      intro T hNT hCgT x hx
      refine isIntegral_of_mem_adjoin (fun y hy => ?_) x hx
      rcases hy with hy | hy
      · refine isIntegral_of_mem_normE ?_ y hy
        rw [Algebra.adjoin_le_iff]
        rintro z (hz | hz)
        · exact hCgT (hB0Cg hz)
        · exact hNT hz
      · rw [Set.mem_singleton_iff] at hy
        rw [hy]; exact isIntegral_of_mem_subalgebra (hCgT hginv))
    (by
      intro x hx
      have hsub : Algebra.adjoin k ((fibreProductNormalization K B0 ((S.charts S.length).chart a) σ : Set E) ∪ {g⁻¹}) ≤
          (IntermediateField.adjoin k ((IntermediateField.adjoin k (autImage K σ ((S.charts S.length).chart a) : Set E) : Set E) ∪
            (awayE (fibreProductNormalization K B0 (CS.chart c0) (τ.trans σ)) g : Set E))).toSubalgebra := by
        rw [Algebra.adjoin_le_iff]
        rintro y (hy | hy)
        · have hyF := hy.2
          have hle : IntermediateField.adjoin k ((Algebra.adjoin k ((B0 : Set E) ∪ autImage K σ ((S.charts S.length).chart a)) : Subalgebra k E) : Set E) ≤
              IntermediateField.adjoin k ((IntermediateField.adjoin k (autImage K σ ((S.charts S.length).chart a) : Set E) : Set E) ∪
                (awayE (fibreProductNormalization K B0 (CS.chart c0) (τ.trans σ)) g : Set E)) := by
            rw [IntermediateField.adjoin_le_iff]
            intro z hz
            have hz' : z ∈ Algebra.adjoin k ((B0 : Set E) ∪ autImage K σ ((S.charts S.length).chart a)) := hz
            have hle2 : Algebra.adjoin k ((B0 : Set E) ∪ autImage K σ ((S.charts S.length).chart a)) ≤
                (IntermediateField.adjoin k ((IntermediateField.adjoin k (autImage K σ ((S.charts S.length).chart a) : Set E) : Set E) ∪
                  (awayE (fibreProductNormalization K B0 (CS.chart c0) (τ.trans σ)) g : Set E))).toSubalgebra := by
              rw [Algebra.adjoin_le_iff]
              rintro w (hw | hw)
              · exact IntermediateField.subset_adjoin k _ (Or.inr (hB0Cg hw))
              · exact IntermediateField.subset_adjoin k _ (Or.inl (IntermediateField.subset_adjoin k _ hw))
            exact hle2 hz'
          exact hle hyF
        · rw [Set.mem_singleton_iff] at hy
          rw [hy]
          exact IntermediateField.subset_adjoin k _ (Or.inr hginv)
      exact hsub hx)
  exact ⟨fun x hx => subalgebra_le_normE _ (Algebra.subset_adjoin (Or.inr hx)), g, hfib hg, hgP, hND, hEt⟩

variable (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)

theorem valuativeProperOnEtaleCharts_of_fibreProductEtaleOverCharts (hFib : EtaleChartTransfer.FibreProductEtaleOverCharts (goodAdmissibleCoverFn (k := k) (E := E))) : ValuativeProperOnEtaleCharts K F X π := by
  intro hS ff V La af Mb hD CS hK hCP S hR W B0 hB0 hB0W
  obtain ⟨a, σ, haW⟩ := exists_autImage_lastChart_subset_valuationSubring K hS hCP hR W B0 hB0 hB0W
  have h0 : CharZero k := hS.2.1
  haveI := h0
  have h1p := hR.2.2.2.2.1
  have hBafg := ((h1p.1 S.length le_rfl).2.1 a).1
  have hNorm : IsNormalDomE (fibreProductNormalization K B0 ((S.charts S.length).chart a) σ) := isNormalDomE_fibreProductNormalization K σ hB0.1.1 hBafg
  have hB0le : B0 ≤ fibreProductNormalization K B0 ((S.charts S.length).chart a) σ :=
    fun x hx => subalgebra_le_normE _ (Algebra.subset_adjoin (Or.inl hx))
  have hNle : autImage K σ ((S.charts S.length).chart a) ≤ fibreProductNormalization K B0 ((S.charts S.length).chart a) σ :=
    fun x hx => subalgebra_le_normE _ (Algebra.subset_adjoin (Or.inr hx))
  refine ⟨fibreProductNormalization K B0 ((S.charts S.length).chart a) σ, ⟨hNorm, fun x => mem_fracE_of_le hB0le (hB0.2.1 x), ?_⟩, hB0le, ?_⟩
  · intro Q hQ
    refine ⟨a, σ, fibreProductNormalization K B0 ((S.charts S.length).chart a) σ, Q, hQ, le_rfl, hNle, hNorm, ?_, isEtaleOverAt_idealSet_refl Q hQ,
      isEtaleOverAt_fibreProductNormalization_lastChart_of_fibreProductEtaleOverCharts K hS hCP hR hFib B0 hB0 a σ Q hQ⟩
    apply Set.inter_eq_left.2
    rintro _ ⟨y, -, rfl⟩
    exact y.2
  · refine mem_valuationSubring_of_mem_normE W (adjoin_subset_valuationSubring_of_algebraMap_mem W ?_ (fun c => hB0W _ (B0.algebraMap_mem c)))
    rintro y (hy | hy)
    · exact hB0W y hy
    · exact haW y hy

end Foliation.AllRanks.Global.FieldCriterion

end
