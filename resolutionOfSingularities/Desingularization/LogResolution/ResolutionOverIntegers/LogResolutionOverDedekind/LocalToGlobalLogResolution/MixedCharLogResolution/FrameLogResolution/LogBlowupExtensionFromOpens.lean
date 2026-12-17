import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.LevelQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.GoodChartSpace
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.DivisorTailReindexing
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.LiesOver
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.OpenSubspaces
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.LogBlowupOpenSubspace
open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates

variable {p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}} [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] {K : Type u} [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K]

theorem isLogBlowup_preimage_of_isOpenSubspace {m : ℕ} {π : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} {D : Fin m → Set (Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K)}
    {V V₁ M : PointSpace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (hV : IsNormalVariety V) (hMV : IsOpenSubspace M V) (h : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsLogBlowup π D V V₁) :
    Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsLogBlowup π D M {R ∈ V₁ | ∃ T ∈ M, Dominates R T} ∧ IsOpenSubspace {R ∈ V₁ | ∃ T ∈ M, Dominates R T} V₁ := by
  obtain ⟨J, hJ, hmono, hcos, rfl⟩ := h
  obtain ⟨he, ho⟩ := (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.normalizedBlowupProperties.{u} p).res hV hJ hMV
  refine ⟨⟨J, fun A hA hAM => hJ A hA (hAM.trans hMV.1), fun R hR => hmono R (hMV.1 hR),
    fun R hR => hcos R (hMV.1 hR), he.symm⟩, ?_⟩
  rw [← he]
  exact ho

theorem isOpenSubspace_of_forall_isNormalAffineChart {V Y : PointSpace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (hsub : V ⊆ Y)
    (hc : ∀ R ∈ V, ∃ A : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A ∧ R ∈ spec A ∧ spec A ⊆ V) : IsOpenSubspace V Y :=
  ⟨hsub, hc⟩

theorem exists_dominates_chain {V₀ Vb Wb Wa : PointSpace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} {J₂ J₃ : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K}
    (hV0 : V₀ ⊆ normalizedBlowup (normalizedBlowup Vb J₂) J₃) (hVb : Vb ⊆ Wb) (hdom : ∀ R' ∈ Wb, ∃ R ∈ Wa, Dominates R' R) :
    ∀ R ∈ V₀, ∃ R₂ ∈ normalizedBlowup Vb J₂, ∃ Rb ∈ Vb, ∃ T ∈ Wa, Dominates R R₂ ∧ Dominates R₂ Rb ∧ Dominates Rb T := by
  intro R hR
  obtain ⟨R₂, hR₂, h₂⟩ := TorsorLogResolution.TorusFrameDescent.exists_dominates_of_mem_normalizedBlowup (hV0 hR)
  obtain ⟨Rb, hRb, hb⟩ := TorsorLogResolution.TorusFrameDescent.exists_dominates_of_mem_normalizedBlowup hR₂
  obtain ⟨T, hT, hT'⟩ := hdom Rb (hVb hRb)
  exact ⟨R₂, hR₂, Rb, hRb, T, hT, h₂, hb, hT'⟩

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.LogBlowupOpenSubspace

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.NormalizedBlowupProperties
open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.LogBlowupOpenSubspace

variable (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))]

theorem extendsOfLogBlowupOpens (hK5 : LogBlowupOfOpenExtendsOnGoodChartSpace.{u} p) (hK6 : LogBlowupCompOnSnc.{u} p) (hK1 : LogBlowupPreservesGoodChartSpace.{u} p) (hSt : GoodSetOfSncOpenInModel.{u} p) :
    ExtendsOfLogBlowupOpens.{u} p := by
  intro K _ _ _ F hF m D hD W V₀ V₁ V₂ Wa Wb Vb N Vs Vs1 C₁ C₂ hW hWa hWb hdom hVb hN hNs hVss hWs hVs1 hNVs1
    hN'' hV2 hV1 hV0W hV0V1 hC1 hC2
  have hVar := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.varietyProperties.{u} p
  have hb := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.chartAxioms.{u} p
  have hMo := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.modelProperties.{u} p
  have hNb := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.normalizedBlowupProperties p
  have hPt := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.valuativePointProperties.{u} p
  have vW : IsNormalVariety W := (hMo.var hW).1
  have vWa : IsNormalVariety Wa := (hMo.var hWa).1
  have vWb : IsNormalVariety Wb := (hMo.var hWb).1
  have hVs1D := (isLogBlowup_of_isLogBlowup_tail p K (pullback F.X F.π) D Vs Vs1).1 hVs1
  obtain ⟨J₂, hJ₂, hm2, hc2, rfl⟩ := hV2
  obtain ⟨J₃, hJ₃, hm3, hc3, rfl⟩ := hV1
  have hch := exists_dominates_chain hV0V1.1 hVb.1 hdom
  set V₀₀ : PointSpace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K := {R ∈ V₀ | ∃ T ∈ N, Dominates R T} with hV₀₀
  have htube : ∀ w, w ∈ F.tube V₀ → w ∈ F.tube N → w ∈ F.tube V₀₀ := by
    rintro w ⟨hX, h1, R, hR, hc⟩ ⟨-, -, T, hT, hcT⟩
    obtain ⟨_R₂, _hR₂, _Rb, _hRb, T', hT', h₂, hb', hT''⟩ := hch R hR
    have hd : Dominates R T' := TorsorLogResolution.TorusFrameDescent.dominates_trans h₂ (TorsorLogResolution.TorusFrameDescent.dominates_trans hb' hT'')
    have he : T = T' := hPt.cen_uniq vWa (hN.1 hT) hT' hcT (TorsorLogResolution.TorusFrameDescent.isCentredAt_of_dominates hc hd)
    subst he
    exact ⟨hX, h1, R, ⟨hR, T, hT, hd⟩, hc⟩
  have hnear : IsTubeNeighborhood F V₀₀ (C₁ ∩ C₂) := by
    obtain ⟨hC1L, O₁, hO₁, hCO₁, hO₁L⟩ := hC1
    obtain ⟨-, O₂, hO₂, hCO₂, hO₂L⟩ := hC2
    refine ⟨fun w hw => hC1L hw.1, O₁ ∩ O₂, ?_, fun w hw => ⟨hCO₁ hw.1, hCO₂ hw.2⟩, ?_⟩
    · let _ := F.topology
      exact hO₁.inter hO₂
    · rintro w ⟨⟨h1, h2⟩, hL⟩
      exact htube w (hO₁L ⟨h1, hL⟩) (hO₂L ⟨h2, hL⟩)
  have hcharts : ∀ R ∈ V₀₀, ∃ A : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A ∧ R ∈ spec A ∧ spec A ⊆ V₀₀ := by
    intro R hR
    have vV₀ : IsNormalVariety V₀ := hVar.openVar K V₀ W vW hV0W ⟨R, hR.1⟩
    have hover : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LiesOver V₀ Wa := fun R hR => by
      obtain ⟨_R₂, _hR₂, _Rb, _hRb, T', hT', h₂, hb', hT''⟩ := hch R hR
      exact ⟨T', hT', TorsorLogResolution.TorusFrameDescent.dominates_trans h₂ (TorsorLogResolution.TorusFrameDescent.dominates_trans hb' hT'')⟩
    exact (hVar.preim vV₀ vWa hover hN).1.2 R hR
  suffices hmain : ∃ Vs', Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsLogBlowup (pullback F.X F.π) D Vs Vs' ∧ V₀₀ ⊆ Vs' by
    obtain ⟨Vs', hlog, hsub⟩ := hmain
    exact ⟨Vs', V₀₀, hlog, isOpenSubspace_of_forall_isNormalAffineChart hsub hcharts, isOpenSubspace_of_forall_isNormalAffineChart (fun R hR => hV0W.1 hR.1) hcharts, hnear⟩
  rcases V₀₀.eq_empty_or_nonempty with hE | ⟨R0, hR0⟩
  · exact ⟨Vs1, hVs1D, by rw [hE]; exact Set.empty_subset _⟩
  obtain ⟨hR0V, T0, hT0, -⟩ := hR0
  obtain ⟨_R20, _hR20, Rb0, hRb0, -⟩ := hch R0 hR0V
  obtain ⟨J₀, hJ₀, hm0, hc0, hVs1eq⟩ := hVs1D
  subst hVs1eq
  obtain ⟨Ws, hWsM, hVsWs⟩ := hWs
  obtain ⟨S0, hS0, -⟩ := TorsorLogResolution.TorusFrameDescent.exists_dominates_of_mem_normalizedBlowup (hNVs1.1 hT0)
  have gVs : IsGoodChartSpace p F D Vs := hSt K F D hF hD Ws Vs hWsM hVsWs ⟨S0, hS0⟩ hVss
  have gVs1 : IsGoodChartSpace p F D (normalizedBlowup Vs J₀) := (hK1 K F D Vs J₀ gVs hJ₀ hm0 hc0).1
  have gN : IsGoodChartSpace p F D N := hSt K F D hF hD Wa N hWa hN ⟨T0, hT0⟩ hNs
  obtain ⟨J₁, hJ₁, hm1, hc1, hN''eq⟩ := hN''
  have gN'' : IsGoodChartSpace p F D (normalizedBlowup N J₁) := (hK1 K F D N J₁ gN hJ₁ hm1 hc1).1
  have hN''o : IsOpenSubspace {R' ∈ Wb | ∃ R ∈ N, Dominates R' R} Wb := (hVar.preim vWb vWa hdom hN).1
  have hMo' : IsOpenSubspace (Vb ∩ {R' ∈ Wb | ∃ R ∈ N, Dominates R' R}) Wb := hVar.inter hVb hN''o
  have hMch : ∀ R ∈ {R ∈ Vb | ∃ T ∈ N, Dominates R T}, ∃ A : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A ∧
      R ∈ spec A ∧ spec A ⊆ {R ∈ Vb | ∃ T ∈ N, Dominates R T} := by
    rintro R ⟨hRb, hRN⟩
    obtain ⟨A, hA, hRA, hAsub⟩ := hMo'.2 R ⟨hRb, hVb.1 hRb, hRN⟩
    exact ⟨A, hA, hRA, fun S hS => ⟨(hAsub hS).1, (hAsub hS).2.2⟩⟩
  have hMVb : IsOpenSubspace {R ∈ Vb | ∃ T ∈ N, Dominates R T} Vb := isOpenSubspace_of_forall_isNormalAffineChart (fun R hR => hR.1) hMch
  have hMN'' : IsOpenSubspace {R ∈ Vb | ∃ T ∈ N, Dominates R T} (normalizedBlowup N J₁) :=
    isOpenSubspace_of_forall_isNormalAffineChart (fun R hR => by rw [← hN''eq]; exact ⟨hVb.1 hR.1, hR.2⟩) hMch
  have vVb : IsNormalVariety Vb := hVar.openVar K Vb Wb vWb hVb ⟨Rb0, hRb0⟩
  obtain ⟨hlog2, ho2⟩ := isLogBlowup_preimage_of_isOpenSubspace vVb hMVb ⟨J₂, hJ₂, hm2, hc2, rfl⟩
  obtain ⟨N₂, hN₂, hN₂eq⟩ := hK5 K F D (normalizedBlowup N J₁) gN'' _ _ hMN'' hlog2
  have hNN₂ : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsLogBlowup (pullback F.X F.π) D N N₂ :=
    hK6 K F D hF hD Wa N hWa hN hNs (normalizedBlowup N J₁) N₂ ⟨J₁, hJ₁, hm1, hc1, rfl⟩ hN₂
  have gN₂ : IsGoodChartSpace p F D N₂ := by
    obtain ⟨J₄, hJ₄, hm4, hc4, rfl⟩ := hNN₂
    exact (hK1 K F D N J₄ gN hJ₄ hm4 hc4).1
  have vV₂ : IsNormalVariety (normalizedBlowup Vb J₂) := (hNb.var vVb hJ₂).1
  obtain ⟨hlog1, -⟩ := isLogBlowup_preimage_of_isOpenSubspace vV₂ ho2 ⟨J₃, hJ₃, hm3, hc3, rfl⟩
  have hlog1D := (isLogBlowup_of_isLogBlowup_tail p K (pullback F.X F.π) D _ _).1 hlog1
  have hV₂'N₂ : IsOpenSubspace {R ∈ normalizedBlowup Vb J₂ | ∃ T ∈ {R ∈ Vb | ∃ T ∈ N, Dominates R T}, Dominates R T} N₂ :=
    ⟨fun R hR => by rw [hN₂eq] at hR; exact hR.1, ho2.2⟩
  obtain ⟨N₃, hN₃, hN₃eq⟩ := hK5 K F D N₂ gN₂ _ _ hV₂'N₂ hlog1D
  have hNN₃ : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsLogBlowup (pullback F.X F.π) D N N₃ :=
    hK6 K F D hF hD Wa N hWa hN hNs N₂ N₃ hNN₂ hN₃
  obtain ⟨Vs2, hVs2, hVs2eq⟩ := hK5 K F D (normalizedBlowup Vs J₀) gVs1 N N₃ hNVs1 hNN₃
  refine ⟨Vs2, hK6 K F D hF hD Ws Vs hWsM hVsWs hVss (normalizedBlowup Vs J₀) Vs2 ⟨J₀, hJ₀, hm0, hc0, rfl⟩ hVs2, ?_⟩
  rintro R ⟨hRV, T, hT, hdRT⟩
  obtain ⟨R₂, hR₂, Rb, hRb, T', hT', h₂, hb', hT''⟩ := hch R hRV
  have vV₁ : IsNormalVariety (normalizedBlowup (normalizedBlowup Vb J₂) J₃) := (hNb.var vV₂ hJ₃).1
  have hloc : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsLocalSubalgebra R := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties.isLocalSubalgebra_of_mem hb vV₁ (hV0V1.1 hRV)
  have he : T = T' :=
    hVar.dom_eq vWa (hN.1 hT) hT' hloc hdRT (TorsorLogResolution.TorusFrameDescent.dominates_trans h₂ (TorsorLogResolution.TorusFrameDescent.dominates_trans hb' hT''))
  subst he
  have hRbM : Rb ∈ {R ∈ Vb | ∃ T ∈ N, Dominates R T} := ⟨hRb, T, hT, hT''⟩
  have hR₂' : R₂ ∈ {R ∈ normalizedBlowup Vb J₂ | ∃ T ∈ {R ∈ Vb | ∃ T ∈ N, Dominates R T}, Dominates R T} :=
    ⟨hR₂, Rb, hRbM, hb'⟩
  have hR₁ : R ∈ {R ∈ normalizedBlowup (normalizedBlowup Vb J₂) J₃ |
      ∃ T ∈ {R ∈ normalizedBlowup Vb J₂ | ∃ T ∈ {R ∈ Vb | ∃ T ∈ N, Dominates R T}, Dominates R T}, Dominates R T} :=
    ⟨hV0V1.1 hRV, R₂, hR₂', h₂⟩
  rw [hN₃eq] at hR₁
  have h3 : R ∈ N₃ := hR₁.1
  rw [hVs2eq] at h3
  exact h3.1

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.NormalizedBlowupProperties
