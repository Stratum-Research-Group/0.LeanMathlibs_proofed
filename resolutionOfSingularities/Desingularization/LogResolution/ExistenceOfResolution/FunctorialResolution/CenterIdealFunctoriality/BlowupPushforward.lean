import Desingularization.HironakaResolution.Blowup.BlowupProper
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentIdealSupport.SupportInZeroLocus
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePushforward.PushforwardEquality
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupAsBlowup.BlowupConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupAsBlowup.BlowupOfIntegralClosure
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupAsBlowup.NoetherianCenters
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupAsBlowup.NormalizationIso
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupAsBlowup.NowhereDenseCenter
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupAsBlowup.NowhereDensePreimage
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupAsBlowup.ZeroLocusComposition
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.ToroidalPairs
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatum
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.AlgebraicPreliminaries.RegularLocalRing
import Desingularization.SemistableReduction.FunctionFieldModels.IntegrallyClosedOfRegular
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterIdealFunctoriality.BlowupPushforward
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterIdealFunctoriality.center_ideal_functorial_of_blowup_pushforward {p : ℕ} [Fact p.Prime] (hPB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupAsBlowup.NormalizedBlowupThenBlowupIsBlowup.{u}) (hJS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupAsBlowup.DescentIdealSupportInZeroLocus.{u} p) (hND : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupAsBlowup.ZeroLocusNowhereDenseInCenter.{u} p) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.DescentCenterResolves.{u} p := by
  intro Tr hTr R hR κ δ E D hFl hD hG
  have hNBl : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup D.πb ((D.weightZeroIdeal δ).comap E.I.subschemeι) := hD.2.2.2.2.2.2.2.2.2.2.2.2
  have : IsNoetherian E.EE := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupAsBlowup.isNoetherian_ambient E
  have : IsNoetherian E.I.subscheme := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupAsBlowup.isNoetherian_centerSubscheme E
  have : IsNoetherian D.Fb := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupAsBlowup.isNoetherian_of_isNormalizedBlowup hNBl
  obtain ⟨hsupR, B₀, π₀, hbl₀, hreg₀⟩ := (hR.1 D.Fb D.boundaryFunction hG)
  have hex : ∃ (B : Scheme.{u}) (π : B ⟶ D.Fb), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong π (R D.Fb D.boundaryFunction) := ⟨B₀, π₀, hbl₀⟩
  have hJF : ∀ Mk, D.outputIdeal δ Mk R = D.outputIdealAlong δ Mk R (Classical.choose (Classical.choose_spec hex)) := by
    intro Mk
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatum.outputIdeal
    rw [dif_pos hex]
  have hπ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong (Classical.choose (Classical.choose_spec hex)) (R D.Fb D.boundaryFunction) :=
    Classical.choose_spec (Classical.choose_spec hex)
  generalize Classical.choose (Classical.choose_spec hex) = π at hJF hπ
  generalize Classical.choose hex = B at π hJF hπ
  have hregB : ∀ b : B, IsRegularLocalRing (B.presheaf.stalk b) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupAsBlowup.regular_of_isBlowup_of_isBlowup hbl₀ hπ hreg₀
  have hZc : IsClosed {z : E.I.subscheme | E.I.subschemeι z ∈ E.EE.zeroLocus (U := ⊤) {E.T}} :=
    (E.EE.zeroLocus_isClosed _).preimage E.I.subschemeι.continuous
  have hJS' := hJS Tr hTr κ δ E D hFl hD
  have hIZ : (((D.weightZeroIdeal δ).comap E.I.subschemeι).support : Set E.I.subscheme) ⊆
      {z | E.I.subschemeι z ∈ E.EE.zeroLocus (U := ⊤) {E.T}} := by
    intro z hz
    rw [Scheme.IdealSheafData.support_comap] at hz
    exact hJS' hz
  have hRZ : ((R D.Fb D.boundaryFunction).support : Set D.Fb) ⊆
      {y | D.πb y ∈ {z : E.I.subscheme | E.I.subschemeι z ∈ E.EE.zeroLocus (U := ⊤) {E.T}}} :=
    fun y hy => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupAsBlowup.mem_zeroLocus_comp D.πb E.I.subschemeι E.T y (hsupR hy)
  obtain ⟨M, k, hBl⟩ := hPB E.I.subscheme D.Fb B D.πb π ((D.weightZeroIdeal δ).comap E.I.subschemeι) (R D.Fb D.boundaryFunction) _
    E.normal hZc (hND E) hIZ hRZ hNBl hπ (fun x => haveI := hregB x;
      ⟨_root_.IsRegularLocalRing.isDomain _, _root_.Desingularization.SemistableReduction.SchemeModels.IntegrallyClosedOfRegular.isIntegrallyClosed_of_isRegularLocalRing _⟩)
  refine ⟨(M, k), ?_⟩
  rw [hJF]
  have hqπ : QuasiCompact π := by
    have := _root_.Desingularization.Blowup.isProper_of_isBlowupAlongIdealSheaf (I := R D.Fb D.boundaryFunction) hπ
    infer_instance
  have hqb : QuasiCompact D.πb := by
    obtain ⟨B', b, ν, hb, hνb, hfin, -⟩ := hNBl
    have := _root_.Desingularization.Blowup.isProper_of_isBlowupAlongIdealSheaf (I := (D.weightZeroIdeal δ).comap E.I.subschemeι) hb
    have : IsFinite ν := hfin
    rw [← hνb]
    infer_instance
  have e1 : D.outputIdealAlong δ (M, k) R π = ((((((D.weightZeroIdeal δ).comap E.I.subschemeι).comap (π ≫ D.πb)) ^ M *
      (R D.Fb D.boundaryFunction).comap π) ^ k).map (π ≫ D.πb)).map E.I.subschemeι := by
    simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatum.outputIdealAlong, ← Scheme.IdealSheafData.map_comp, ← Scheme.IdealSheafData.comap_comp,
      Category.assoc]
  refine ⟨?_, ?_, B, π ≫ D.πb, ?_, hregB⟩
  · rw [e1, Scheme.IdealSheafData.le_map_iff_comap_le, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupAsBlowup.comap_self_eq_bot]
    exact bot_le
  · apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupAsBlowup.support_map_subset _ _ _ (E.EE.zeroLocus_isClosed _)
    intro x hx
    have hx' := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupAsBlowup.support_pow_le _ _ hx
    rw [Scheme.IdealSheafData.support_mul] at hx'
    rcases hx' with hx' | hx'
    · have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupAsBlowup.support_pow_le _ _ hx'
      rw [Scheme.IdealSheafData.support_comap] at h1
      simpa [Scheme.Hom.comp_apply] using hJS' h1
    · rw [Scheme.IdealSheafData.support_comap] at hx'
      simpa [Scheme.Hom.comp_apply] using hRZ hx'
  · rw [e1, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupAsBlowup.comap_map_of_isClosedImmersion]
    exact hBl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterIdealFunctoriality.center_ideal_functorial (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.DescentCenterResolves.{u} p :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterIdealFunctoriality.center_ideal_functorial_of_blowup_pushforward (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupAsBlowup.normalizedBlowupThenBlowup_of_integralClosure _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupAsBlowup.isIso_fromNormalization_of_isNormalizedBlowup _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePushforward.integralClosure_eq_pushforward _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupAsBlowup.preimage_nowhereDense_of_isNormalizedBlowup) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentIdealSupport.descentIdeal_support_subset_zeroLocus p) _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupAsBlowup.zeroLocus_nowhereDense_in_center

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterIdealFunctoriality.BlowupPushforward
