import Foliation.Curves.GlobalStep.MiddlePieceInvariantIdeal

namespace Foliation.Curves.GlobalStep
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Compat.Patching Statement.CompleteModels GlobalStep

universe u

section

variable {k K : Type u} [Field k] [CharZero k] [Field K] [Algebra k K]

theorem ost_preGood_open_in_bModel (hP1 : BlowupOfInvariantIdealPreGood.{u}) (hL1 : InvariantIdealBasicProperties.{u}) (hL7 : SecondBlowupAgreesWithJoinInMiddle.{u}) {D : Derivation k K K}
    {X W : Model k K} {β : IdealSheaf k K} (hX : HasCoherentNonGoodLocus D X) (hF : IsFrame D X W β) (E : GluingTwoSidedData D X W β) :
    ∃ W'' : Model k K, IsFrameBlowupModel W β W'' ∧ IsOpenSubspace E.middleBlowup W'' ∧ IsPreGood D X W'' E.middleBlowup ∧
      tube W β E.middleBlowup = tube W β E.middlePart := by
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  obtain ⟨hmod, hpg, hZ, hinv⟩ := isInvariant_pull_sumIdeal₀_mul_sumIdeal₁_on_middlePart hL1 hL7 hX hF E
  have h := (hP1 k K D X E.side.divisorData.blowupData.mergeModel E.middlePart hX hmod hpg _ hZ hinv).1
  obtain ⟨hBM, -, -, -⟩ := E.side.divisorData.blowupData.mergeBlowupPreGoodInModel
  obtain ⟨-, hO01o, -, -, -⟩ := middlePart_open_tube_eq hX hF E
  obtain ⟨J01, hJ01, hWe⟩ := hBM
  have hO01o' : IsOpenSubspace E.middlePart (normalizedBlowup W J01) := hWe ▸ hO01o
  have hW : IsNormalVariety W := isVariety_of_isPrincipalizingBlowupModel hX.1 hF.1
  have hO01W : LiesOver E.middlePart W := fun R hR =>
    ((ChartProperties.normalizedBlowupChartDescription k).var hW hJ01.1).2.1.1 R (hO01o'.1 hR)
  have hcB : IsCosupportedIn E.middlePart (pullback W (mulIdeal E.sumIdeal₀ E.sumIdeal₁)) (pullback W β) :=
    ((ChartProperties.idealSheafAxioms k).pull_idl hW (Seeing.isOpenIn_self_of_isOpenIn hO01o) hO01W (isFrameSupportedIdeal_sumIdeal₀_sumIdeal₁ hX hF E).2.2.1).2.1 β (isFrameSupportedIdeal_sumIdeal₀_sumIdeal₁ hX hF E).2.2.2
  obtain ⟨J₂, hJ₂, heq, -, -, -, ht⟩ := exists_isFrameSupportedIdeal_nbl_nbl_closeUp hX hF hJ01 hO01o' hZ.1 hcB
  have h' : IsPreGood D X (normalizedBlowup W J₂) E.middleBlowup := by
    unfold IsBlowupPreGood at h
    rw [hWe, heq] at h
    exact h
  exact ⟨normalizedBlowup W J₂, ⟨J₂, hJ₂, rfl⟩, h'.1, h', ht⟩

theorem ost_over_Wst_centres_eq (hL1 : InvariantIdealBasicProperties.{u}) (hL7 : SecondBlowupAgreesWithJoinInMiddle.{u}) {D : Derivation k K K} {X W : Model k K} {β : IdealSheaf k K}
    (hX : HasCoherentNonGoodLocus D X) (hF : IsFrame D X W β) (E : GluingTwoSidedData D X W β) :
    LiesOver E.middleBlowup E.gluedModel ∧
      ∀ w ∈ tube W β E.middlePart, ∀ R ∈ E.middleBlowup, ∀ R' ∈ E.gluedModel, w.pt.HasCenter R → w.pt.HasCenter R' → R = R' := by
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hW : IsNormalVariety W := isVariety_of_isPrincipalizingBlowupModel hX.1 hF.1
  obtain ⟨hn₀, hd₀, hn₁, hd₁, hpr, -, hJst⟩ := (gluingIdealsExist k K D X W β hX hF).2 E
  obtain ⟨hI₀B, hI₁B, hIB⟩ := isFrameSupportedIdeal_sumIdeal₀_sumIdeal₁ hX hF E
  obtain ⟨-, -, hZ, -⟩ := isInvariant_pull_sumIdeal₀_mul_sumIdeal₁_on_middlePart hL1 hL7 hX hF E
  obtain ⟨hBM, -, -, -⟩ := E.side.divisorData.blowupData.mergeBlowupPreGoodInModel
  have hW01 := Seeing.isFrameBlowupModel_isVariety_modif hW hBM
  obtain ⟨-, hO01o, hsub, hdom, ht01⟩ := middlePart_open_tube_eq hX hF E
  have hO01W : LiesOver E.middlePart W := fun R hR => hW01.2.1 R (hO01o.1 hR)
  have hv₀ := (ChartProperties.normalizedBlowupChartDescription k).var hW E.pairData.isFrameSupportedIdeal_isStructure₀.1.1
  have hvst := (ChartProperties.normalizedBlowupChartDescription k).var hW hJst.1

  have hbelow : ∀ R ∈ E.middleBlowup, ∃ R₁ ∈ E.middlePart, Dominates R R₁ := fun R hR => over_nbl_self _ _ R hR
  have hvar : ∀ R₁ ∈ E.middlePart, IsNormalVariety E.middlePart := fun R₁ hR₁ =>
    (ChartProperties.normalVarietyProperties k).openVar K _ _ hW01.1 hO01o ⟨R₁, hR₁⟩

  have hp : ∀ R ∈ E.middleBlowup, IsPrincipalAt (pullback W E.gluingIdeal) R := by
    intro R hR
    obtain ⟨R₁, hR₁, hd₁⟩ := hbelow R hR
    have hOv := hvar R₁ hR₁
    have hvO := (ChartProperties.normalizedBlowupChartDescription k).var hOv hZ.1
    have hRl : IsLocalSubalgebra R := Seeing.isLocalSubalgebra_of_mem_isVariety hvO.1 hR
    obtain ⟨RW, hRW, hdW⟩ := hO01W R₁ hR₁
    have hdRW := Seeing.dominates_trans hd₁ hdW
    obtain ⟨g, hg⟩ := hvO.2.2.1 R hR
    rw [(ChartProperties.idealSheafAxioms k).pull_pull hW hOv hO01W hRl ⟨R₁, hR₁, hd₁⟩] at hg
    have hg0 : g ≠ 0 := Seeing.pull_generator_ne_zero hW hIB.1 hRW hdRW hg
    obtain ⟨⟨a, -, ha⟩, ⟨b, -, hb⟩⟩ := pull_factors_principal_of_pull_mulIdeal_principal hW hRl ⟨RW, hRW, hdRW⟩ hg0 hg
    obtain ⟨hR₁l, R₀, hR₀, hd0⟩ := hdom R₁ (hsub hR₁)
    have hd0' := Seeing.dominates_trans hd₁ hd0
    have up : ∀ J : IdealSheaf k K, IsPrincipalAt (pullback W J) R₀ → IsPrincipalAt (pullback W J) R := fun J h =>
      principal_pull_of_dominates hW hv₀.1 hv₀.2.1.1 (E.pairData.isFrameSupportedIdeal_isStructure₀.2.2.1.1.1 hR₀) hRl hd0' h
    obtain ⟨p1, p2, p3, p4⟩ := hpr R₀ (Or.inl hR₀)
    exact principal_pull_Jst_of_factors hW hRW hRl hdRW ⟨a, ha⟩ ⟨b, hb⟩ (up _ p1) (up _ p2) (up _ p3) (up _ p4)
  have hOstW : LiesOver E.middleBlowup W := fun R hR => by
    obtain ⟨R₁, hR₁, hd₁⟩ := hbelow R hR
    obtain ⟨RW, hRW, hdW⟩ := hO01W R₁ hR₁
    exact ⟨RW, hRW, Seeing.dominates_trans hd₁ hdW⟩
  have hpt : ∀ R ∈ E.middleBlowup, IsPoint R := fun R hR => by
    obtain ⟨R₁, hR₁, -⟩ := hbelow R hR
    exact Seeing.isPoint_of_mem_isVariety ((ChartProperties.normalizedBlowupChartDescription k).var (hvar R₁ hR₁) hZ.1).1 hR
  have hov : LiesOver E.middleBlowup E.gluedModel := ((ChartProperties.normalizedBlowupProperties k).over_iff hW hJst.1 hpt hOstW).1 hp
  refine ⟨hov, fun w hw R hR R' hR' hc hc' => ?_⟩
  obtain ⟨R'', hR'', hd⟩ := hov R hR
  have e1 : R'' = R' := (ChartProperties.valuationPointAxioms k).cen_uniq hvst.1 hR'' hR' (Seeing.centre_of_dominates hc hd) hc'

  have hw' := hw
  rw [ht01] at hw'
  obtain ⟨hχ, h3, h4⟩ := hw'
  obtain ⟨R₈, hc₈, hR₈0, hR₈1, hR₈c, huniq⟩ := commonCentreOnOverlap_of_secondBlowupAgreesWithJoinInMiddle hL7 k K D X W β hX hF E w hχ h3 h4
  obtain ⟨R₃, hR₃, hc₃⟩ := hw
  have e3 : R₃ = R₈ := huniq R₃ (Or.inr (hsub hR₃)) hc₃
  have hi := gluedModel_dominates_sides k K D X W β hX hF E w R' hR' hc'
  have hR₁ : ∃ R₁ ∈ E.middlePart, Dominates R' R₁ := by
    by_cases hψ : E.pairData.ψ w ≤ 18/5
    · obtain ⟨R₁, hR₁, hd₁⟩ := hi.1 hψ
      have hv := (ChartProperties.normalizedBlowupChartDescription k).var hW E.side.secondBlowupOpenInModel.1.1
      have e : R₁ = R₈ := (ChartProperties.valuationPointAxioms k).cen_uniq hv.1 hR₁ (E.side.secondBlowupOpenInModel.2.1.1 hR₈0)
        (Seeing.centre_of_dominates hc' hd₁) hc₈
      exact ⟨R₁, by rw [e, ← e3]; exact hR₃, hd₁⟩
    · obtain ⟨R₁, hR₁, hd₁⟩ := hi.2 (by linarith)
      have hv := (ChartProperties.normalizedBlowupChartDescription k).var hW E.mirrorSide.secondBlowupOpenInModel.1.1
      have e : R₁ = R₈ := (ChartProperties.valuationPointAxioms k).cen_uniq hv.1 hR₁ (E.mirrorSide.secondBlowupOpenInModel.2.1.1 hR₈1)
        (Seeing.centre_of_dominates hc' hd₁) hc₈
      exact ⟨R₁, by rw [e, ← e3]; exact hR₃, hd₁⟩
  obtain ⟨R₁, hR₁, hd₁⟩ := hR₁
  have hOv := hvar R₁ hR₁
  have hvO := (ChartProperties.normalizedBlowupChartDescription k).var hOv hZ.1
  have hb := (ChartProperties.subalgebraSpectrumProperties k).pt (Seeing.isPoint_of_mem_isVariety hvst.1 hR')
  obtain ⟨RW, hRW, hdW⟩ := hO01W R₁ hR₁
  have hR₁l : IsLocalSubalgebra R₁ := Seeing.isLocalSubalgebra_of_mem_isVariety hOv hR₁

  obtain ⟨g, hg⟩ := hvst.2.2.1 R' hR'
  have hdRW := Seeing.dominates_trans hd₁ hdW
  have hg0 : g ≠ 0 := Seeing.pull_generator_ne_zero hW hJst.1 hRW hdRW hg
  obtain ⟨⟨a1, ha1, h1⟩, -⟩ := pull_factors_principal_of_pull_mulIdeal_principal hW hb.1 ⟨RW, hRW, hdRW⟩ hg0 hg
  obtain ⟨⟨a2, ha2, h2⟩, -⟩ := pull_factors_principal_of_pull_mulIdeal_principal hW hb.1 ⟨RW, hRW, hdRW⟩ ha1 h1
  obtain ⟨⟨a3, ha3, h3'⟩, -⟩ := pull_factors_principal_of_pull_mulIdeal_principal hW hb.1 ⟨RW, hRW, hdRW⟩ ha2 h2
  obtain ⟨⟨a4, -, h4'⟩, -⟩ := pull_factors_principal_of_pull_mulIdeal_principal hW hb.1 ⟨RW, hRW, hdRW⟩ ha3 h3'
  have hup : ∃ g', spanIn R' (pullback W (mulIdeal E.sumIdeal₀ E.sumIdeal₁) R₁) = spanIn R' {g'} :=
    ⟨a4, by rw [← Seeing.pull_eq_spanIn_of_dominates hW _ hRW hR₁l hb.1 hdW hd₁]; exact h4'⟩
  obtain ⟨R''', hR''', hd'''⟩ := (ChartProperties.normalizedBlowupChartDescription k).up hOv hZ.1 hR₁ hb.1 hb.2.1 hd₁ hup
  have e2 : R''' = R := (ChartProperties.valuationPointAxioms k).cen_uniq hvO.1 hR''' hR (Seeing.centre_of_dominates hc' hd''') hc
  have hle : R ≤ R' := e2 ▸ hd'''.1
  rw [← e1] at hle ⊢
  exact le_antisymm hle hd.1

end

end Foliation.Curves.GlobalStep
