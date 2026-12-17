import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CompositionOfNormalizedBlowups
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DeformationChartRegularity.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DeformationChartRegularity.FromFractionFieldMap
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormModel.OffLocus
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormModel.StrictChartPoints
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.OverBaseConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBases
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.NormalizedBlowupDescent
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFacts.DenseIsomorphismLocus
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFacts.Flatness
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFacts.RegularityOffCenter
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFlatLocalization.PullbackOfNormalizedBlowup
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupModels.EffectiveCartierProducts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupModels.ExistenceOfNormalizedBlowups
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupModels.OpenImmersionComaps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupModels.WindowDataFacts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupUniqueness.IsoOfNormalizedBlowups
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointDescent.CenterOfIdentity
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointDescent.ImagePointComposition
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointDescent.PointsDescend
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointDescent.UntiltPointUniqueness
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.StrictChartExistence
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.ColoredRegularity
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealExistence.ExistenceOfWindowIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.RegularLocalRingNormal
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.StepOverBase
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.normalizedBlowupDescendsToBase (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.NormalizedBlowupDescendsToBase.{u} p := by
  intro sB Bs s X ρ hO _hC V' ν K hν hK
  obtain ⟨-, hπ, -, JJ, Wm, m, ι, hm, hJJ, hι, hιm⟩ := hO
  have : IsOpenImmersion ι := hι
  have : IsNoetherian Bs.X.V := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupModels.windowData_isNoetherian Bs.X
  have : IsReduced Bs.X.V := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupModels.windowData_isReduced Bs.X
  have : IsNoetherian X.V := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupModels.windowData_isNoetherian X
  obtain ⟨-, hlftB, hqcB, -, hregB, -, hndB, -⟩ := Bs.X.crs
  have : IsProper m := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.isProper_of_isNormalizedBlowup hm
  obtain ⟨hflatW, hndW⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFacts.normalized_blowup_flat p sB Bs.X JJ hJJ Wm m hm
  have : LocallyOfFiniteType Bs.X.str := hlftB
  have : QuasiCompact Bs.X.str := hqcB
  have : Flat (m ≫ Bs.X.str) := hflatW
  have : IsLocallyNoetherian Wm := LocallyOfFiniteType.isLocallyNoetherian (m ≫ Bs.X.str)
  have : CompactSpace Wm := QuasiCompact.compactSpace_of_compactSpace (m ≫ Bs.X.str)
  have : IsNoetherian Wm := {}
  have hNW : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalScheme Wm := by obtain ⟨_, _, _, _, _, _, hn, _⟩ := hm; exact hn
  have : IsReduced Wm := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupUniqueness.isReduced_of_normal hNW
  obtain ⟨D0, hD0d, hD0⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFacts.exists_dense_open_stalkMap_isIso hm
  let U₀ : Wm.Opens := m ⁻¹ᵁ JJ.support.compl
  have hU₀d : Dense (U₀ : Set Wm) := Dense.mono (fun w hw => (hD0 w hw).2) hD0d
  have hU₀r : ∀ w ∈ U₀, IsRegularLocalRing (Wm.presheaf.stalk w) := fun w hw =>
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFacts.normalized_blowup_regular_off_center Bs.X.V Wm JJ m hm hregB w hw
  let L : Wm.IdealSheafData := K.map ι
  have hLK : L.comap ι = K := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupModels.comap_map_of_openImmersion ι K
  have hZV : (X.π.support : Set X.V) ⊆ ι ⁻¹' (m ⁻¹' (Bs.X.π.support : Set Bs.X.V)) := by
    intro x hx
    rw [hπ, ← hιm, Scheme.IdealSheafData.support_comap] at hx
    simpa [Scheme.Hom.comp_apply] using hx
  have hLsup : (L.support : Set Wm) ⊆ m ⁻¹' (Bs.X.π.support : Set Bs.X.V) := by
    have e : (L.support : Set Wm) = closure (ι '' (K.support : Set X.V)) := by
      simp [L, Scheme.IdealSheafData.support_map]
    rw [e]
    exact closure_minimal (Set.image_subset_iff.2 (hK.trans hZV))
      (Bs.X.π.support.isClosed.preimage m.continuous)
  obtain ⟨W₂, μ, hμ⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupModels.exists_normalizedBlowup p Wm (m ≫ Bs.X.str) U₀ hU₀d hU₀r L
  have hP := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFlatLocalization.isNormalizedBlowup_pullback_of_flat_preimmersion ι μ L hμ
  rw [hLK] at hP
  have : IsProper ν := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.isProper_of_isNormalizedBlowup hν
  have : IsLocallyNoetherian V' := LocallyOfFiniteType.isLocallyNoetherian ν
  have : IsProper (pullback.snd μ ι) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.isProper_of_isNormalizedBlowup hP
  have : IsLocallyNoetherian (pullback μ ι) := LocallyOfFiniteType.isLocallyNoetherian (pullback.snd μ ι)
  obtain ⟨θ, hθ, hθi⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupUniqueness.exists_iso_of_isNormalizedBlowup hν hP
  have : IsProper μ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.isProper_of_isNormalizedBlowup hμ
  let I : Bs.X.V.IdealSheafData := JJ * Bs.X.π
  have hI : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup m I := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupModels.isNormalizedBlowup_mul_effectiveCartier m JJ Bs.X.π hm Bs.isEffectiveCartier_π
  have hIsup : (I.support : Set Bs.X.V) = Bs.X.π.support := by
    simp only [I, Scheme.IdealSheafData.support_mul, TopologicalSpace.Closeds.coe_sup]
    exact Set.union_eq_right.2 hJJ
  have hnd1 : IsNowhereDense (I.support : Set Bs.X.V) := by rw [hIsup]; exact hndB
  have hmZ : ((Bs.X.π.comap m).support : Set Wm) = m ⁻¹' (Bs.X.π.support : Set Bs.X.V) := by
    simp [Scheme.IdealSheafData.support_comap]
  have hnd2 : IsNowhereDense (L.support : Set Wm) := by
    rw [hmZ] at hndW; exact hndW.mono hLsup
  have hnorm : ∀ x : Bs.X.V, x ∉ I.support →
      IsDomain (Bs.X.V.presheaf.stalk x) ∧ IsIntegrallyClosed (Bs.X.V.presheaf.stalk x) := fun x _ => by
    have : IsRegularLocalRing (Bs.X.V.presheaf.stalk x) := hregB x
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.regularLocalRingIsNormalDomain _
  have hIm : ((I.comap m).support : Set Wm) = m ⁻¹' (Bs.X.π.support : Set Bs.X.V) := by
    rw [Scheme.IdealSheafData.support_comap, TopologicalSpace.Closeds.coe_preimage, hIsup]
  have hsupp : (L.support : Set Wm) ⊆ (I.comap m).support := by rw [hIm]; exact hLsup
  obtain ⟨d₀, hd⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.normalizedBlowup_comp Bs.X.V Wm W₂ m μ I L hnd1 hnd2 hnorm hsupp hI hμ
  refine ⟨(((I.comap m) ^ d₀ * L).subschemeι ≫ m).ker, W₂, μ ≫ m, θ ≫ pullback.fst μ ι, hd d₀ le_rfl,
    ?_, inferInstance, ?_⟩
  · refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupModels.support_ker_subset m _ _ Bs.X.π.support.isClosed ?_
    rw [Scheme.IdealSheafData.support_mul, TopologicalSpace.Closeds.coe_sup]
    refine Set.union_subset ?_ hLsup
    rw [← hIm]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupModels.support_pow_subset _ _
  · rw [Category.assoc, pullback.condition_assoc, ← Category.assoc, hθ, hιm]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.overBase_of_modification {p : ℕ} [Fact p.Prime] {sB s s' : ℕ} {Bs : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBase.{u} p sB} {X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s}
    {ρ : X.V ⟶ Bs.X.V} (hO : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsOverBase Bs X ρ) {X' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s'} (ν : X'.V ⟶ X.V)
    (hπ : X'.π = X.π.comap ν) (hstr : ν ≫ X.str = X'.str)
    (hiso : ∃ U : X.V.Opens, (U : Set X.V) = (X.π.support : Set X.V)ᶜ ∧ IsIso (ν ∣_ U)) :
    (ν ≫ ρ) ≫ Bs.X.str = X'.str ∧ X'.π = Bs.X.π.comap (ν ≫ ρ) ∧
      ∃ U : Bs.X.V.Opens, (U : Set Bs.X.V) = (Bs.X.π.support : Set Bs.X.V)ᶜ ∧ IsIso ((ν ≫ ρ) ∣_ U) := by
  obtain ⟨hsρ, hπρ, ⟨UB, hUB, hisoB⟩, -⟩ := hO
  obtain ⟨UV, hUV, hisoV⟩ := hiso
  refine ⟨?_, ?_, UB, hUB, ?_⟩
  · rw [Category.assoc, hsρ, hstr]
  · rw [hπ, hπρ, Scheme.IdealSheafData.comap_comp]
  · have e : ρ ⁻¹ᵁ UB = UV := by
      apply TopologicalSpace.Opens.ext
      rw [hUV, hπρ]
      simp only [Scheme.Hom.coe_preimage, hUB, Scheme.IdealSheafData.support_comap,
        TopologicalSpace.Closeds.coe_preimage, Set.preimage_compl]
    have hν : IsIso (ν ∣_ ρ ⁻¹ᵁ UB) := by rw [e]; exact hisoV
    rw [morphismRestrict_comp]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ hν hisoB

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.moveClosed_of_properModification {p : ℕ} [Fact p.Prime] (hSC : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.StrictEtaleLogChartsExist.{u} p) {sB s s' : ℕ} {Bs : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBase.{u} p sB}
    {X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s} {ρ : X.V ⟶ Bs.X.V} (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsMoveClosed Bs X ρ) {X' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s'} (ν : X'.V ⟶ X.V)
    (hP : IsProper ν) (hπ : X'.π = X.π.comap ν)
    (hiso : ∃ U : X.V.Opens, (U : Set X.V) = (X.π.support : Set X.V)ᶜ ∧ IsIso (ν ∣_ U)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsMoveClosed Bs X' (ν ≫ ρ) := by
  intro O _ _ _ Vp hAC hF χ L γ hχ j hj χB LB γB jB jB' hχB hoiB hjB hjB' hImg hSCe hd
  obtain ⟨χV, LV, γV, jV, hχV, -, hjV, hIV⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointDescent.pointsDescend_of p hSC s s' X X' ν hπ O Vp hAC hF χ L γ hχ j hj
  have hI1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointLiesOver ρ χV jV χB jB := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointDescent.isImagePoint_of_comp hIV hImg
  have hd' : (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist Vp χB.C jB jB' : ℝ) < _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χV jV X.π ^ Bs.N := by
    rw [hπ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointDescent.untiltIdealNorm_comap Vp ν X.π χ j χV jV hIV] at hd
    exact hd
  obtain ⟨χQ, LQ, γQ, jQ, hχQ, hjQ, hIQ⟩ :=
    hC O Vp hAC hF χV LV γV hχV jV hjV χB LB γB jB jB' hχB hoiB hjB hjB' hI1 hSCe hd'
  obtain ⟨U, hU, hisoU⟩ := hiso
  have : IsIso (ν ∣_ U) := hisoU
  have : IsProper ν := hP
  have hsQ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealExistence.isStrict_of_isStrictL hχQ
  obtain ⟨σ, hσ⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormModel.exists_lift_of_universallyClosed Vp (jQ (χQ.C.equation p)) hjQ.2 ν U (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χQ jQ) (fun x => by
    have h := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormModel.genericPoint_mem_offLocus Vp χQ X.π X.B hsQ jQ hjQ x
    change _ ∈ (U : Set X.V)
    rw [hU]
    exact h)
  obtain ⟨χ', L', γ', j', hχ', -, hj', himg, -⟩ :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormModel.exists_strictChart_point_of_morphism hSC X' X.π ν hπ X.B Vp hAC hF χQ jQ hsQ hjQ σ hσ
  exact ⟨χ', L', γ', j', hχ', hj', _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointDescent.isImagePoint_comp himg hIQ⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.stepOverBase_of_existsStrictCharts (p : ℕ) [Fact p.Prime] (hSC : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.StrictEtaleLogChartsExist.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.OverBaseStableUnderNormalizedBlowup.{u} p := by
  intro sB Bs s X ρ hO hC s' X' ν hK hP hπ hstr hiso
  obtain ⟨K, hNK, hKs⟩ := hK
  obtain ⟨h2, h3, h4⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.overBase_of_modification hO ν hπ hstr hiso
  have hD := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointDescent.pointsDescend_of p hSC
  have hU := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointDescent.untiltPointsUnique p
  refine ⟨⟨h2, h3, h4, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.normalizedBlowupDescendsToBase p sB Bs s X ρ hO hC X'.V ν K hNK hKs⟩, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.moveClosed_of_properModification hSC hC ν hP hπ hiso, ?_⟩
  intro hE O _ _ _ Vp hAC hSF χ L γ hχ χ' L' γ' hχ' j j' hj hj' hmv
  obtain ⟨χV, LV, γV, jV, hχV, -, hjV, hIV⟩ := hD s s' X X' ν hπ O Vp hAC hSF χ L γ hχ j hj
  obtain ⟨χV', LV', γV', jV', hχV', -, hjV', hIV'⟩ := hD s s' X X' ν hπ O Vp hAC hSF χ' L' γ' hχ' j' hj'
  obtain ⟨χB, LB, γB, jB, jB', hB, hoiB, hcB, hcB', hI1, hI2, hsc, hd⟩ := hmv
  have hmvV : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsSmallBaseMove Vp Bs X ρ χV jV χV' jV' := by
    refine ⟨χB, LB, γB, jB, jB', hB, hoiB, hcB, hcB', _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointDescent.isImagePoint_of_comp hIV hI1, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointDescent.isImagePoint_of_comp hIV' hI2, hsc, ?_⟩
    rw [hπ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointDescent.untiltIdealNorm_comap Vp ν X.π χ j χV jV hIV] at hd
    exact hd
  obtain ⟨w, hw1, hw2, hmono⟩ := hE O Vp hAC hSF χV LV γV hχV χV' LV' γV' hχV' jV jV' hjV hjV' hmvV
  have hsep : IsSeparated ν := by have := hP; infer_instance
  refine ⟨w, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointDescent.isCenterOfLift_id ν (hU s s' X X' ν hsep hπ hiso O Vp hAC hSF χ L γ hχ j hj) hIV hw1,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointDescent.isCenterOfLift_id ν (hU s s' X X' ν hsep hπ hiso O Vp hAC hSF χ' L' γ' hχ' j' hj') hIV' hw2, ?_⟩
  intro χW hW jW jW' hjW hjW' hIW hIW' hscW l hl
  have hW' : χW.IsStrict (X.π.comap ν) (fun _ : Unit => ((X.π.comap ν).support : Set X'.V)) := by
    simpa only [Scheme.IdealSheafData.comap_id, hπ] using hW
  have e1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointDescent.isImagePoint_comp hIW hIV
  have e2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointDescent.isImagePoint_comp hIW' hIV'
  rw [Category.id_comp] at e1 e2
  exact hmono χW hW' jW jW' hjW hjW' e1 e2 hscW l hl

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.StepOverBase
