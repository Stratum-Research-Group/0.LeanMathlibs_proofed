import Foliation.Curves.GlobalStep.GluingIdealPrincipalOnSides

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Compat.Patching Statement.CompleteModels GlobalStep

universe u

section

section gen
variable {k K : Type u} [Field k] [Desingularization.PerfectBaseField k] [Field K] [Algebra k K]

theorem div_mem_of_mem_spanIn_singleton {R : Subalgebra k K} {a b : K} (h : a ∈ spanIn R {b}) : a / b ∈ R := by
  unfold spanIn at h
  rw [SetLike.mem_coe, Submodule.mem_span_singleton] at h
  obtain ⟨r, hr⟩ := h
  rw [Subalgebra.smul_def, smul_eq_mul] at hr
  by_cases hb : b = 0
  · rw [hb, div_zero]; exact R.zero_mem
  · rw [← hr, mul_div_assoc, div_self hb, mul_one]; exact r.2

theorem mem_posPart_of_dominating_effective {W W₀ V : Model k K} (hW : IsNormalVariety W) (hW₀ : IsNormalVariety W₀)
    (hO : LiesOver W₀ W) (hV : V ⊆ W₀) {p : IdealQuotientPresentation k K}
    (halt : ∀ R ∈ V, (∃ q : K, IsPresentationLocalEquation W p R q ∧ q ∈ R) ∨ (∃ q : K, IsPresentationLocalEquation W p R q ∧ q⁻¹ ∈ R))
    {R₀ R : Subalgebra k K} (hR₀ : R₀ ∈ V) (hRl : IsLocalSubalgebra R) (hd : Dominates R R₀) {q : K}
    (hq : IsPresentationLocalEquation W p R q) (hqR : q ∈ R) : R₀ ∈ effectiveLocus W p V := by
  rcases halt R₀ hR₀ with h | ⟨q₀, hq₀, hq₀i⟩
  · exact ⟨hR₀, h⟩
  refine ⟨hR₀, q₀, hq₀, ?_⟩
  obtain ⟨e₁, e₂, h1, h2, he1, he2, rfl⟩ := hq₀
  obtain ⟨f₁, f₂, g1, g2, hf1, hf2, rfl⟩ := hq
  have hR₀l : IsLocalSubalgebra R₀ := Seeing.isLocalSubalgebra_of_mem_isVariety hW₀ (hV hR₀)
  obtain ⟨RW, hRW, hdW⟩ := hO R₀ (hV hR₀)
  have he1R : pullback W p.J₁ R = spanIn R {e₁} := Seeing.pull_principal_of_dominates hW _ hRW hR₀l hRl hdW hd he1
  have he2R : pullback W p.J₂ R = spanIn R {e₂} := Seeing.pull_principal_of_dominates hW _ hRW hR₀l hRl hdW hd he2
  have r1 : e₁ / f₁ ∈ R := div_mem_of_mem_spanIn_singleton (by rw [← hf1, he1R]; exact Seeing.mem_spanIn_singleton_self R e₁)
  have r2 : f₂ / e₂ ∈ R := div_mem_of_mem_spanIn_singleton (by rw [← he2R, hf2]; exact Seeing.mem_spanIn_singleton_self R f₂)
  have hq0R : e₁ / e₂ ∈ R := by
    have : e₁ / e₂ = e₁ / f₁ * (f₁ / f₂) * (f₂ / e₂) := by field_simp
    rw [this]; exact R.mul_mem (R.mul_mem r1 hqR) r2
  by_contra hn
  have hnu : ¬ IsUnitIn R₀ (e₁ / e₂)⁻¹ := fun hu => hn (by rw [← inv_inv (e₁ / e₂)]; exact hu.2.2)
  have hnon : (e₁ / e₂)⁻¹ ∈ nonUnits R := hd.2 ⟨hq₀i, hnu⟩
  apply hnon.2
  refine ⟨hd.1 hq₀i, ?_, ?_⟩
  · exact inv_ne_zero (div_ne_zero h1 h2)
  · rw [inv_inv]; exact hq0R

theorem isPreGood_of_open_subset {D : Derivation k K K} {X W V U : Model k K} (h : IsPreGood D X W V) (hU : IsOpenSubspace U W)
    (hUV : U ⊆ V) : IsPreGood D X W U := by
  obtain ⟨-, m, hm, hΔ, hL⟩ := h
  exact ⟨hU, m, hm, fun R hR => hΔ R (hUV hR), fun μ hμ R hR => hL μ hμ R (hUV hR)⟩

theorem isInvariant_congr_on_points {D : Derivation k K K} {X W V : Model k K} {c c' : IdealSheaf k K} (h : IsInvariantIdeal D X W V c)
    (he : ∀ R ∈ V, c R = c' R) : IsInvariantIdeal D X W V c' := by
  intro R hR
  obtain ⟨L, i1, i2, i3, i4, ch, hRA, N, hN, c'', hst, hsm⟩ := h R hR
  refine ⟨L, i1, i2, i3, i4, ch, hRA, N, hN, c'', hst, ?_⟩
  have hs : sections ch.A c = sections ch.A c' := by
    ext f
    constructor <;> rintro ⟨hfA, hf⟩ <;> refine ⟨hfA, fun R' hR' => ?_⟩
    · rw [← he R' (ch.spec_subset hR')]; exact hf R' hR'
    · rw [he R' (ch.spec_subset hR')]; exact hf R' hR'
  have : ch.extendIdeal c = ch.extendIdeal c' := by unfold KummerChart.extendIdeal; rw [hs]
  rw [← this]; exact hsm

end gen

section
variable {k K : Type u} [Field k] [CharZero k] [Field K] [Algebra k K]

theorem middlePart_open_tube_eq {D : Derivation k K K} {X W : Model k K} {β : IdealSheaf k K} (hX : HasCoherentNonGoodLocus D X)
    (hF : IsFrame D X W β) (E : GluingTwoSidedData D X W β) :
    IsOpenSubspace E.side.mergeBlowupOverOverlap E.side.divisorData.blowupData.mergeModel ∧ IsOpenSubspace E.middlePart E.side.divisorData.blowupData.mergeModel ∧ E.middlePart ⊆ E.side.mergeBlowupOverOverlap ∧
    (∀ R ∈ E.side.mergeBlowupOverOverlap, IsLocalSubalgebra R ∧ ∃ R₀ ∈ E.pairData.structureSpace₀, Dominates R R₀) ∧
    tube W β E.middlePart = {w | 0 ≤ E.pairData.χ w ∧ 3 ≤ E.pairData.ψ w ∧ E.pairData.ψ w ≤ 4} := by
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hW : IsNormalVariety W := isVariety_of_isPrincipalizingBlowupModel hX.1 hF.1
  obtain ⟨hBM, hV01o, -, -⟩ := E.side.divisorData.blowupData.mergeBlowupPreGoodInModel
  have hW01 := Seeing.isFrameBlowupModel_isVariety_modif hW hBM
  have hWJv : IsNormalVariety E.pairData.normalizedBlowupMul := ((ChartProperties.normalizedBlowupChartDescription k).var hW (FrameOfVariety.isFrameSupportedIdeal_mulIdeal hW E.pairData.isFrameSupportedIdeal_isStructure₀.1 E.pairData.isFrameSupportedIdeal_isStructure₁.1).1).1
  have hi := E.side.divisorData.blowupData.preimageOpenAndAgreeOverB
  have hv₀ := (ChartProperties.normalizedBlowupChartDescription k).var hW E.pairData.isFrameSupportedIdeal_isStructure₀.1.1
  have hV₀W₀ : E.pairData.structureSpace₀ ⊆ E.pairData.normalizedBlowup₀ := E.pairData.isFrameSupportedIdeal_isStructure₀.2.2.1.1.1
  have hOv : LiesOver E.side.mergeBlowup E.pairData.normalizedBlowupMul := fun R hR => by
    obtain ⟨R₁, hR₁, hd⟩ := over_nbl_self E.pairData.preimageChiNonnegPart₀ (E.pairData.mergeIdeal E.side.divisorData.blowupData.cartierMult E.side.divisorData.blowupData.betaExp) R hR
    exact ⟨R₁, hR₁.1, hd⟩
  have hco : IsOpenSubspace E.side.mergeBlowupOverOverlap E.side.divisorData.blowupData.mergeModel := by
    rcases (E.side.mergeBlowup).eq_empty_or_nonempty with h0 | hne
    · refine ⟨fun R hR => hV01o.1 hR.1, fun R hR => ?_⟩
      exact absurd hR.1 (by rw [h0]; exact Set.notMem_empty R)
    · have hV01v : IsNormalVariety E.side.mergeBlowup := (ChartProperties.normalVarietyProperties k).openVar K _ _ hW01.1 hV01o hne
      have h := ((ChartProperties.normalVarietyProperties k).preim hV01v hWJv hOv hi.2.1).1
      exact ⟨fun R hR => hV01o.1 hR.1, h.2⟩
  have hdom : ∀ R ∈ E.side.mergeBlowupOverOverlap, IsLocalSubalgebra R ∧ ∃ R₀ ∈ E.pairData.structureSpace₀, Dominates R R₀ := by
    rintro R ⟨hRV, R₁, ⟨hR₁0, -⟩, hd⟩
    obtain ⟨-, R₀, hR₀, hd₀⟩ := hR₁0
    exact ⟨Seeing.isLocalSubalgebra_of_mem_isVariety hW01.1 (hV01o.1 hRV), R₀, hR₀.1, Seeing.dominates_trans hd hd₀⟩
  have hss : ∀ V' ⊆ E.side.mergeBlowupOverOverlap, ∀ {p p' : IdealQuotientPresentation k K}, SeesPresentationStrongly W β E.pairData.structureSpace₀ p p' →
      SeesPresentationStrongly W β V' p p' :=
    fun V' hV' p p' hs => seesPresentationStrongly_of_forall_dominates hW hv₀.1 hv₀.2.1.1 hV₀W₀ hs (fun R hR => hdom R (hV' hR))
  have hq3 : (3 : ℚ) ∈ psiThresholds := used_values_mem_psiThresholds.2.2.1
  have hq4 : (4 : ℚ) ∈ psiThresholds := used_values_mem_psiThresholds.2.2.2.1
  have s1 := hss _ subset_rfl (E.pairData.seeψ₀ 4 hq4)
  have a0 := strongSeeingOfNeg k K D X W β hX hF _ _ hBM hco (E.pairData.pψ 4) (E.pairData.pψm 4) (E.pairData.ψ_N 4 hq4) s1
  have t1 := (Seeing.strongSeeingSplitsBySign k K D X W β hX hF _ _ hBM hco _ _ a0.2).2.2
  have o1 : IsOpenSubspace (effectiveLocus W (E.pairData.pψ 4).neg E.side.mergeBlowupOverOverlap) E.side.divisorData.blowupData.mergeModel :=
    GluingDivisorData.isOpenIn_posPart hW hW01.1 hW01.2.1 hco a0.2.1
  have sub1 : effectiveLocus W (E.pairData.pψ 4).neg E.side.mergeBlowupOverOverlap ⊆ E.side.mergeBlowupOverOverlap := fun R hR => hR.1
  have s2 := hss _ sub1 (E.pairData.seeψ₀ 3 hq3)
  have t2 := (Seeing.strongSeeingSplitsBySign k K D X W β hX hF _ _ hBM o1 _ _ s2).2.2
  have o2 := GluingDivisorData.isOpenIn_posPart hW hW01.1 hW01.2.1 o1 s2.1
  have sub2 : effectiveLocus W (E.pairData.pψ 3) (effectiveLocus W (E.pairData.pψ 4).neg E.side.mergeBlowupOverOverlap) ⊆ E.side.mergeBlowupOverOverlap :=
    fun R hR => hR.1.1
  have s3 := hss _ sub2 E.pairData.seeχ₀
  have t3 := (Seeing.strongSeeingSplitsBySign k K D X W β hX hF _ _ hBM o2 _ _ s3).2.2
  have o3 := GluingDivisorData.isOpenIn_posPart hW hW01.1 hW01.2.1 o2 s3.1
  have htc : tube W β E.side.mergeBlowupOverOverlap = {w | 0 ≤ E.pairData.χ w} := tube_mergeBlowup_over_overlap_eq_chi_nonneg k K D X W β hX hF E.side.divisorData.blowupData
  refine ⟨hco, o3, fun R hR => hR.1.1.1, hdom, ?_⟩
  show tube W β (effectiveLocus W E.pairData.pχ (effectiveLocus W (E.pairData.pψ 3) (effectiveLocus W (E.pairData.pψ 4).neg E.side.mergeBlowupOverOverlap))) = _
  rw [t3, t2, t1, htc, a0.1, E.pairData.χ_fn, E.pairData.ψ_fn 3 hq3, E.pairData.ψ_fn 4 hq4]
  ext w
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
  push_cast
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩; exact ⟨h1, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨⟨h1, by linarith⟩, by linarith⟩, h1⟩

theorem middlePart_subset_Sig0_secondBlowup₁ (hL7 : SecondBlowupAgreesWithJoinInMiddle.{u}) {D : Derivation k K K} {X W : Model k K} {β : IdealSheaf k K} (hX : HasCoherentNonGoodLocus D X)
    (hF : IsFrame D X W β) (E : GluingTwoSidedData D X W β) : ∀ R ∈ E.middlePart, R ∈ E.secondBlowup₀ ∧ R ∈ E.secondBlowup₁ := by
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hW : IsNormalVariety W := isVariety_of_isPrincipalizingBlowupModel hX.1 hF.1
  have hmir : E.side.pairData.IsMirror E.mirrorSide.pairData := E.isMirror
  have hq3 : (3 : ℚ) ∈ psiThresholds := used_values_mem_psiThresholds.2.2.1
  obtain ⟨hBM, hV01o, -, -⟩ := E.side.divisorData.blowupData.mergeBlowupPreGoodInModel
  have hW01 := Seeing.isFrameBlowupModel_isVariety_modif hW hBM
  intro R hR
  have hR1 : R ∈ effectiveLocus W (E.pairData.pψ 4).neg E.side.mergeBlowupOverOverlap := hR.1.1
  have hR2 : R ∈ effectiveLocus W (E.pairData.pψ 3) (effectiveLocus W (E.pairData.pψ 4).neg E.side.mergeBlowupOverOverlap) := hR.1
  obtain ⟨hRV, R₁, ⟨hR₁0, hR₁1⟩, hd⟩ := hR1.1
  have hRl : IsLocalSubalgebra R := Seeing.isLocalSubalgebra_of_mem_isVariety hW01.1 (hV01o.1 hRV)

  obtain ⟨-, R₀, hR₀χ, hd₀⟩ := hR₁0
  have hv₀ := (ChartProperties.normalizedBlowupChartDescription k).var hW E.pairData.isFrameSupportedIdeal_isStructure₀.1.1
  have hR₀3 : R₀ ∈ E.pairData.psiGePart 3 := by
    obtain ⟨q, hq, hqR⟩ := hR2.2
    exact mem_posPart_of_dominating_effective hW hv₀.1 hv₀.2.1.1 E.pairData.isFrameSupportedIdeal_isStructure₀.2.2.1.1.1
      (Seeing.strongSeeingSplitsBySign k K D X W β hX hF _ _ ⟨E.pairData.modelIdeal₀, E.pairData.isFrameSupportedIdeal_isStructure₀.1, rfl⟩ E.pairData.isFrameSupportedIdeal_isStructure₀.2.2.1.1 _ _
        (E.pairData.seeψ₀ 3 hq3)).1 hR₀χ.1 hRl (Seeing.dominates_trans hd hd₀) hq hqR
  have h0 : R ∈ preimageModel E.side.mergeBlowup E.side.chiPsiGeThreePart := ⟨hRV, R₀, ⟨hR₀χ, hR₀3⟩, Seeing.dominates_trans hd hd₀⟩
  rw [← (hL7 k K D X W β hX hF E.side).1] at h0

  have hRV' : R ∈ E.mirrorSide.mergeBlowup := by
    have h := hR1.1
    rw [show E.side.mergeBlowupOverOverlap = preimageModel E.side.divisorData.blowupData.mergeBlowup (E.side.divisorData.blowupData.pairData.preimageChiNonnegPart₀ ∩ E.side.divisorData.blowupData.pairData.preimageChiNonnegPart₁) from rfl,
      mergeBlowup_over_overlap_eq_mirror hX hF E.side.divisorData.blowupData E.mirrorSide.divisorData.blowupData hmir] at h
    exact h.1
  obtain ⟨-, R₀', hR₀'χ, hd₀'⟩ := hR₁1
  have hV : E.mirrorSide.pairData.structureSpace₀ = E.pairData.structureSpace₁ := hmir.2.2.2.2.1
  have hpχ : E.mirrorSide.pairData.pχ = E.pairData.pχ := hmir.2.2.2.2.2.2.2.2.1
  have hpψ3 : E.mirrorSide.pairData.pψ 3 = (E.pairData.pψ 4).neg := by
    rw [(hmir.2.2.2.2.2.2.2.2.2.2 3 hq3).1, show (7 : ℚ) - 3 = 4 by norm_num]; rfl
  have hR₀'χ' : R₀' ∈ E.mirrorSide.pairData.chiNonnegPart₀ := by
    show R₀' ∈ effectiveLocus W E.mirrorSide.pairData.pχ E.mirrorSide.pairData.structureSpace₀
    rw [hpχ, hV]; exact hR₀'χ
  have hv₀' := (ChartProperties.normalizedBlowupChartDescription k).var hW E.mirrorSide.pairData.isFrameSupportedIdeal_isStructure₀.1.1
  have hR₀'3 : R₀' ∈ E.mirrorSide.pairData.psiGePart 3 := by
    obtain ⟨q, hq, hqR⟩ := hR1.2
    have hq' : IsPresentationLocalEquation W (E.mirrorSide.pairData.pψ 3) R q := by rw [hpψ3]; exact hq
    exact mem_posPart_of_dominating_effective hW hv₀'.1 hv₀'.2.1.1 E.mirrorSide.pairData.isFrameSupportedIdeal_isStructure₀.2.2.1.1.1
      (Seeing.strongSeeingSplitsBySign k K D X W β hX hF _ _ ⟨E.mirrorSide.pairData.modelIdeal₀, E.mirrorSide.pairData.isFrameSupportedIdeal_isStructure₀.1, rfl⟩ E.mirrorSide.pairData.isFrameSupportedIdeal_isStructure₀.2.2.1.1 _ _
        (E.mirrorSide.pairData.seeψ₀ 3 hq3)).1 hR₀'χ'.1 hRl (Seeing.dominates_trans hd hd₀') hq' hqR
  have h1 : R ∈ preimageModel E.mirrorSide.mergeBlowup E.mirrorSide.chiPsiGeThreePart := ⟨hRV', R₀', ⟨hR₀'χ', hR₀'3⟩, Seeing.dominates_trans hd hd₀'⟩
  rw [← (hL7 k K D X W β hX hF E.mirrorSide).1] at h1
  exact ⟨h0.1, h1.1⟩

end

end

end Foliation.Curves.GlobalStep
