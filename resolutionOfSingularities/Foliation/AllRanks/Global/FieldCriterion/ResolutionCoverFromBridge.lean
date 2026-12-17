import Foliation.AllRanks.Global.FieldCriterion.ClosedPointBelow

noncomputable section

universe u

namespace Foliation.AllRanks.Global.FieldCriterion

open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra LocalGoodness Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)

def InvariantLocalizationHasGoodCover : Prop :=
  FoliationSetting K F X π → ∀ (Y : Model k K), (∃ W, Statement.RationalCharts.IsNormalizedBlowupModel X π W ∧ IsOpenSubspace Y W) →
  ∀ (Bx : Subalgebra k E) (Sx : Subgroup (E ≃ₐ[K] E)) (A₀ : Subalgebra k K) (g : E),
    (∀ a : K, (a : E) ∈ Stages.fracE Bx) →
    (∀ P : Ideal (Stages.fixedSubalgebra K Bx Sx), P.IsPrime →
      Stages.EtaleOverCoarseAt K Y (Stages.fixedSubalgebra K Bx Sx) (Stages.idealSet P)) →
    Stages.IsAdmissibleCoverE K X π (Stages.fixedSubalgebra K Bx Sx) Bx → goodAdmissibleCoverFn K F X π Bx →
    IsAffineChart A₀ → spec A₀ ⊆ Y → g ∈ Stages.fixedSubalgebra K Bx Sx → g ≠ 0 →
    Statement.mapToExtension K A₀ ≤ Stages.awayE (Stages.fixedSubalgebra K Bx Sx) g →
    Stages.IsEtaleOver (Statement.mapToExtension K A₀) (Stages.awayE (Stages.fixedSubalgebra K Bx Sx) g) →
    IsIntegrallyClosed (Stages.awayE (Stages.fixedSubalgebra K Bx Sx) g) ∧
    ∃ A' : Subalgebra k E,
      InvariantIdeals.IsGoodAdmissibleCover K F (Stages.awayE (Stages.fixedSubalgebra K Bx Sx) g) A' (InvariantIdeals.sectionsOnPiece K (pullback X π) A₀) ∧
      InvariantIdeals.fractionFieldIn A' ≤ InvariantIdeals.fractionFieldIn (Stages.awayE (Stages.fixedSubalgebra K Bx Sx) g) ⊔ InvariantIdeals.fractionFieldIn Bx

def restrictK (L : Subalgebra k E) : Subalgebra k K := L.comap K.val

theorem isUnitIn_restrictK_iff {L : Subalgebra k E} (a : K) : IsUnitIn (restrictK K L) a ↔ IsUnitIn L (a : E) := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, fun h0 => h2 (Subtype.val_injective (by rw [h0]; rfl)), ?_⟩
    have : ((a⁻¹ : K) : E) ∈ L := h3
    rwa [IntermediateField.coe_inv] at this
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, fun h0 => h2 (by rw [h0]; rfl), ?_⟩
    show ((a⁻¹ : K) : E) ∈ L
    rw [IntermediateField.coe_inv]; exact h3

theorem isUnitIn_toE_iff {R : Subalgebra k K} (a : K) : IsUnitIn (Statement.mapToExtension K R) (a : E) ↔ IsUnitIn R a := by
  constructor
  · rintro ⟨⟨b, hb, hba⟩, h2, ⟨c, hc, hce⟩⟩
    have hab : a = b := Subtype.val_injective hba.symm
    subst hab
    refine ⟨hb, fun h0 => h2 (by rw [h0]; rfl), ?_⟩
    have : c = a⁻¹ := by
      apply Subtype.val_injective
      rw [IntermediateField.coe_inv]
      exact hce
    rw [← this]; exact hc
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨a, h1, rfl⟩, fun h0 => h2 (Subtype.val_injective (by rw [h0]; rfl)), ⟨a⁻¹, h3, ?_⟩⟩
    show ((a⁻¹ : K) : E) = (a : E)⁻¹
    rw [IntermediateField.coe_inv]

theorem isFrameLocalization_restrictK {L : Subalgebra k E} (hL : IsLocalSubalgebra L) : IsLocalSubalgebra (restrictK K L) := by
  intro a ha
  rcases hL (a : E) ha with h | h
  · exact Or.inl ((isUnitIn_restrictK_iff K a).2 h)
  · right
    apply (isUnitIn_restrictK_iff K (1 - a)).2
    have : ((1 - a : K) : E) = 1 - (a : E) := by push_cast; rfl
    rw [this]; exact h

theorem resolutionCoverAt_of_invariantLocalizationHasGoodCover (h0 : FoliationSetting K F X π) (hBr : InvariantLocalizationHasGoodCover K F X π) (hX : IsNormalVariety X)
    {S : Stages.ResolutionSequence k E K} (h1 : Stages.LastStageGoodPointCharts K goodAdmissibleCoverFn F X π S) (h1p : Stages.StagesAreNormalizedBlowups K X π S) :
    ResolutionCoverAt K F X π S := by
  have : IsAlgClosed k := h0.1
  have : CharZero k := h0.2.1
  have : Desingularization.PerfectBaseField k := Curves.GlobalStep.perfectBaseField_of_charZero k
  intro x hx
  obtain ⟨Bx, Sx, hEt, -, ⟨Q, ⟨hQ, hQx⟩, -⟩, hEOC, hAdm, hG⟩ := h1 x hx
  obtain ⟨W, hW, hYW⟩ := (h1p.1 S.length le_rfl).1
  have hv : IsNormalVariety (S.coarseSpace S.length) := isNormalVariety_of_openIn_model hX hW hYW ⟨x, hx⟩
  have hA₁B : Stages.fixedSubalgebra K Bx Sx ≤ Bx := hAdm.1
  have hP₁ : (Q.comap (Subalgebra.inclusion hA₁B)).IsPrime := Ideal.IsPrime.comap _
  obtain ⟨A₀, hA₀, hA₀Y, g, hgA, hgP, hle, hEtS⟩ := hEOC _ hP₁
  have hg0 : g ≠ 0 := by
    rintro rfl
    exact hgP ⟨0, Ideal.zero_mem _, rfl⟩
  have hgQ : (⟨g, hA₁B hgA⟩ : Bx) ∉ Q := fun hm => hgP ⟨⟨g, hgA⟩, hm, rfl⟩
  obtain ⟨hnorm, A', hA', hfr⟩ :=
    hBr h0 (S.coarseSpace S.length) ⟨W, hW, hYW⟩ Bx Sx A₀ g hEt.2.1 hEOC hAdm hG hA₀ hA₀Y hgA hg0 hle hEtS
  have hLl : IsLocalSubalgebra (localizationAt Bx Q) := Localizations.isLocalSubalgebra_localizationAt hQ
  have hBL : Bx ≤ localizationAt Bx Q := LogCharts.UnitParts.le_localization Bx Q
  have hgU : IsUnitIn (localizationAt Bx Q) g := (AwaySubalgebras.isUnitIn_localizationAt_iff hQ ⟨g, hA₁B hgA⟩).2 hgQ
  have hAL : Stages.awayE (Stages.fixedSubalgebra K Bx Sx) g ≤ localizationAt Bx Q :=
    Algebra.adjoin_le (Set.union_subset (fun y hy => hBL (hA₁B hy))
      (Set.singleton_subset_iff.2 hgU.2.2))
  obtain ⟨hh, het⟩ := hEtS

  have hTl : IsLocalSubalgebra (restrictK K (localizationAt Bx Q)) := isFrameLocalization_restrictK K hLl
  have hA₀T : A₀ ≤ restrictK K (localizationAt Bx Q) := fun b hb => hAL (hle ⟨b, hb, rfl⟩)
  obtain ⟨y, ⟨hyA, hdy⟩, -⟩ := (ChartProperties.subalgebraSpectrumProperties k).centre hTl hA₀T
  have hxT : x ≤ restrictK K (localizationAt Bx Q) := fun a ha => hQx.1 ⟨a, ha, rfl⟩
  have hdx : Dominates (restrictK K (localizationAt Bx Q)) x := by
    refine ⟨hxT, fun a ha => ⟨hxT ha.1, fun hU => ?_⟩⟩
    have hnE : (a : E) ∈ nonUnits (Statement.mapToExtension K x) :=
      ⟨⟨a, ha.1, rfl⟩, fun hU' => ha.2 ((isUnitIn_toE_iff K a).1 hU')⟩
    exact (hQx.2 hnE).2 ((isUnitIn_restrictK_iff K a).1 hU)
  have hyx : y = x := (ChartProperties.normalVarietyProperties k).dom_eq hv (hA₀Y hyA) hx hTl hdy hdx
  rw [hyx] at hyA
  have hA₀x : A₀ ≤ x := ((ChartProperties.subalgebraSpectrumProperties k).spec_iff.1 hyA).2.1
  let N : InvariantIdeals.EtaleNeighborhood K (S.coarseSpace S.length) :=
    { piece := A₀, etaleRing := Stages.awayE (Stages.fixedSubalgebra K Bx Sx) g, isChart_piece := hA₀, spec_piece_subset := hA₀Y, piece_le_etaleRing := hle,
      etale := het, isIntegrallyClosed := hnorm }
  refine ⟨Bx, hEt, Q, hQ, hQx, N, ⟨hyA, Localizations.comapMaximalIdeal hAL hLl, Localizations.isPrime_comapMaximalIdeal hAL hLl, fun b hb => ?_⟩,
    hAL, A', hA', hfr⟩
  rw [Localizations.mem_comapMaximalIdeal_iff hAL hLl]
  show ¬ IsUnitIn (localizationAt Bx Q) (b : E) ↔ b ∈ nonUnits x
  constructor
  · intro hn
    refine ⟨hA₀x hb, fun hU => hn ?_⟩
    exact ⟨hQx.1 ⟨b, hU.1, rfl⟩, ((isUnitIn_toE_iff K b).2 hU).2.1, hQx.1 ((isUnitIn_toE_iff K b).2 hU).2.2⟩
  · intro hb' hU
    exact (hdx.2 hb').2 ((isUnitIn_restrictK_iff K b).2 hU)

theorem lastStepNormalizedBlowup_of_invariantLocalizationHasGoodCover (h0 : FoliationSetting K F X π) (hBr : InvariantLocalizationHasGoodCover K F X π) (ff : FrameData K F X π)
    {V : Model k K} {La : DivisorList k K}
    {af : IdealSheaf k K} {Mb : DivisorList k K} (hD : ListedBlowupData K F X π ff V La af Mb) {CS : Stages.ChartSystem k E K}
    {S : Stages.ResolutionSequence k E K}
    (hCP : Stages.IsCoveredPair K goodAdmissibleCoverFn F X π V (normalizedBlowup V af) CS) (hS : IsResolutionOutput K F X π (normalizedBlowup V af) CS S)
    (hNE : NonEtaleLocusOver K F X π ff V af Mb CS) :
    ResolutionIsNormalizedBlowup K F X π ff V af Mb S :=
  lastStepNormalizedBlowup_of_resolutionCoverAt K F X π h0 ff hD hCP hS hNE
    (resolutionCoverAt_of_invariantLocalizationHasGoodCover K F X π h0 hBr hCP.2.1 hS.2.2.2.1 hS.2.2.2.2.1)

end Foliation.AllRanks.Global.FieldCriterion
