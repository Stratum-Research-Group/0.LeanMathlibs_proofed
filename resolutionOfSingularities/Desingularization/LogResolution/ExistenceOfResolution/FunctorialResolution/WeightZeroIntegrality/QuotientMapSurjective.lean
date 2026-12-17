import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentIdealSupport.SupportInZeroLocus
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormsOnRootTorsor.Lifts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointImages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizationUniqueness.NormalityFromStalks
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupAsBlowup.NowhereDenseCenter
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupLifting.DensePreimages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalkMap.DomainStalks
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalkMap.LocallyNoetherian
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientSurjectivity.PreimagesOfSpecializations
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.NormalizedBlowupIso
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.RootPowerMapFlatness
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.SpecialFiberInput
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.ColoredRegularity
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatum
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumWithBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.RegularLocalRingNormal
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.QuotientMapSurjective
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.quotientMap_surjective {p : ℕ} [Fact p.Prime] {Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s} {κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants} {δ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentExponents} {E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p}
    {X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatumWithBlowup κ E} (hX : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.IsSpecialFiberInput Tr κ δ E X) (qb : X.FS ⟶ X.D.Fb)
    (hqb : qb ≫ X.D.πb ≫ E.I.subschemeι = X.σ ≫ X.D.φ ≫ X.D.ν ≫ X.D.Er.I.subschemeι ≫ X.D.q) (z : X.D.Fb) :
    ∃ x : X.FS, qb.base x = z := by
  have hFbD : ∀ y : X.D.Fb, IsDomain (X.D.Fb.presheaf.stalk y) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalkMap.isDomain_stalk_fiber hX
  obtain ⟨hTr, hFl, ⟨hD, hσ⟩, -, hDOK⟩ := hX
  have hup' := hD.1
  have hI : X.D.Er.I = E.I.comap X.D.q := hup'.1.2.2.2.1
  have hqF : Flat X.D.q := MorphismProperty.of_isPullback (P := @Flat) hup'.1.1.flip
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.flat_surjective_rootPowerMap p X.D.Er.r0 X.D.Er.r0_pos).1
  have hqS : Surjective X.D.q := MorphismProperty.of_isPullback (P := @Surjective) hup'.1.1.flip
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.flat_surjective_rootPowerMap p X.D.Er.r0 X.D.Er.r0_pos).2
  have hν : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup X.D.ν ⊤ := hD.2.2.2.2.2.1
  have hπb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup X.D.πb ((X.D.weightZeroIdeal δ).comap E.I.subschemeι) := hD.2.2.2.2.2.2.2.2.2.2.2.2
  haveI : IsLocallyNoetherian X.D.Er.I.subscheme := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalkMap.isLocallyNoetherian_subscheme _
  haveI : IsLocallyNoetherian X.D.Nu := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalkMap.isLocallyNoetherian_of_isNormalizedBlowup hν
  haveI : IsLocallyNoetherian E.I.subscheme := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.isLocallyNoetherian_idealSubscheme E
  haveI : IsProper (X.σ ≫ X.D.φ) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.isProper_of_isNormalizedBlowup hDOK
  haveI : IsProper X.D.ν := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.isProper_of_isNormalizedBlowup hν
  haveI : IsProper X.D.πb := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.isProper_of_isNormalizedBlowup hπb
  let fP : X.D.Fb ⟶ E.EE := X.D.πb ≫ E.I.subschemeι
  let h : X.FS ⟶ X.D.Er.EE := (X.σ ≫ X.D.φ) ≫ X.D.ν ≫ X.D.Er.I.subschemeι
  have hcomm : qb ≫ fP = h ≫ X.D.q := by
    simp only [fP, h, Category.assoc] at hqb ⊢
    exact hqb
  let m : X.FS ⟶ pullback fP X.D.q := pullback.lift qb h hcomm
  haveI : IsProper h := by dsimp only [h]; infer_instance
  haveI : IsProper fP := by dsimp only [fP]; infer_instance
  haveI : UniversallyClosed (m ≫ pullback.snd fP X.D.q) := by
    rw [pullback.lift_snd]; infer_instance
  haveI : IsSeparated (pullback.snd fP X.D.q) :=
    MorphismProperty.of_isPullback (P := @IsSeparated) (IsPullback.of_hasPullback fP X.D.q) inferInstance
  haveI : UniversallyClosed m := UniversallyClosed.of_comp_of_isSeparated m (pullback.snd fP X.D.q)
  have hmf : ∀ x, (pullback.fst fP X.D.q).base (m.base x) = qb.base x := fun x => by
    rw [← Scheme.Hom.comp_apply, pullback.lift_fst]
  have hms : ∀ x, (pullback.snd fP X.D.q).base (m.base x) = h.base x := fun x => by
    rw [← Scheme.Hom.comp_apply, pullback.lift_snd]
  obtain ⟨e0, he0⟩ := hqS.surj (fP.base z)
  obtain ⟨p0, hp0f, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := fP) (g := X.D.q) z e0 he0.symm
  let O : E.I.subscheme.Opens := E.I.subscheme.basicOpen (E.I.subschemeι.appTop E.T)
  have hOd : Dense (O : Set E.I.subscheme) := by
    have hZc : IsClosed {z : E.I.subscheme | E.I.subschemeι z ∈ E.EE.zeroLocus (U := ⊤) {E.T}} :=
      (E.EE.zeroLocus_isClosed _).preimage E.I.subschemeι.continuous
    have hZ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupAsBlowup.zeroLocus_nowhereDense_in_center.{u} (p := p) E
    rw [IsNowhereDense, hZc.closure_eq, interior_eq_empty_iff_dense_compl] at hZ
    refine hZ.mono ?_
    intro x hx
    have hx' : E.I.subschemeι x ∉ E.EE.zeroLocus (U := ⊤) {E.T} := hx
    rw [Scheme.zeroLocus_singleton] at hx'
    simp only [Set.mem_compl_iff, not_not, SetLike.mem_coe] at hx'
    have h3 : x ∈ E.I.subschemeι ⁻¹ᵁ E.EE.basicOpen E.T := hx'
    rw [Scheme.preimage_basicOpen_top] at h3
    exact h3
  let W : X.D.Fb.Opens := X.D.πb ⁻¹ᵁ O
  have hWeq : W = X.D.Fb.basicOpen X.D.boundaryFunction := by
    simp only [W, O, Scheme.preimage_basicOpen_top, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatum.boundaryFunction, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
  have hWd : Dense (W : Set X.D.Fb) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupLifting.dense_preimage_of_isNormalizedBlowup hπb O hOd
  have hne := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientSurjectivity.germ_ne_zero_of_dense_basicOpen hFbD X.D.boundaryFunction (by rw [← hWeq]; exact hWd) z
  obtain ⟨ζ, hζz, hζu, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalkMap.exists_generization_isUnit_isField hFbD X.D.boundaryFunction z hne
  have hζW : ζ ∈ W := by rw [hWeq]; exact (Scheme.mem_basicOpen_top _ _ _).mpr hζu
  have hfF : Flat (pullback.fst fP X.D.q) :=
    MorphismProperty.of_isPullback (P := @Flat) (IsPullback.of_hasPullback fP X.D.q).flip hqF
  obtain ⟨pp, hpp, hppf⟩ := Flat.generalizingMap (pullback.fst fP X.D.q)
    (show ζ ⤳ (pullback.fst fP X.D.q).base p0 by rw [hp0f]; exact hζz)
  have hWiff : ∀ b : X.D.Fb, b ∈ W ↔ fP.base b ∈ E.EE.basicOpen E.T := by
    intro b
    have e1 : O = E.I.subschemeι ⁻¹ᵁ E.EE.basicOpen E.T := (Scheme.preimage_basicOpen_top _ _).symm
    show X.D.πb.base b ∈ O ↔ _
    rw [e1]
    rfl
  set e := (pullback.snd fP X.D.q).base pp with he
  have hqe : X.D.q.base e = fP.base ζ := by
    rw [← hppf, he, ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, pullback.condition]
  have heT : e ∈ X.D.Er.EE.basicOpen X.D.Er.T' := by
    have h1 : e ∈ X.D.q ⁻¹ᵁ E.EE.basicOpen E.T := by
      rw [Scheme.Hom.mem_preimage, hqe]; exact (hWiff ζ).1 hζW
    rw [Scheme.preimage_basicOpen_top, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormsOnRootTorsor.rootTorsor_pulls_back_boundary_equation E X.D.Er X.D.q X.D.t hup'.1, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.boundaryFunction,
      Scheme.basicOpen_mul, Scheme.basicOpen_pow _ _ X.D.Er.r0_pos] at h1
    exact h1.1
  have hmem : e ∈ Set.range X.D.Er.I.subschemeι.base := by
    rw [Scheme.IdealSheafData.range_subschemeι, hI, Scheme.IdealSheafData.support_comap]
    show X.D.q.base e ∈ (E.I.support : Set E.EE)
    rw [hqe, ← Scheme.IdealSheafData.range_subschemeι]
    exact ⟨X.D.πb.base ζ, rfl⟩
  obtain ⟨y, hy⟩ := hmem
  let O2 : X.D.Er.I.subscheme.Opens := X.D.Er.I.subscheme.basicOpen (X.D.Er.I.subschemeι.appTop X.D.Er.T')
  have hO2n : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalScheme O2 := by
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizationUniqueness.isNormal_opens_of_stalks O2 (fun x hx => ?_)
    have hx1 : X.D.Er.I.subschemeι x ∈ X.D.Er.EE.basicOpen X.D.Er.T' := by
      have : x ∈ X.D.Er.I.subschemeι ⁻¹ᵁ X.D.Er.EE.basicOpen X.D.Er.T' := by
        rw [Scheme.preimage_basicOpen_top]; exact hx
      exact this
    have hx2 : X.D.Er.I.subschemeι x ∉ X.D.Er.EE.zeroLocus (U := ⊤) {X.D.Er.T'} := by
      rw [Scheme.zeroLocus_singleton]; simpa using hx1
    have := X.D.Er.regOff x hx2
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.regularLocalRingIsNormalDomain _
  have hO2s : ∀ x ∈ O2, x ∉ ((⊤ : X.D.Er.I.subscheme.IdealSheafData).support : Set _) := by
    intro x _ hs
    simp at hs
  haveI hiso2 : IsIso (X.D.ν ∣_ O2) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.isIso_restrict_of_isNormalizedBlowup_of_isNormal hν O2 hO2n hO2s
  have hyO2 : y ∈ O2 := by
    have : y ∈ X.D.Er.I.subschemeι ⁻¹ᵁ X.D.Er.EE.basicOpen X.D.Er.T' := by
      rw [Scheme.Hom.mem_preimage, hy]; exact heT
    rwa [Scheme.preimage_basicOpen_top] at this
  obtain ⟨n, hn⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientSurjectivity.exists_preimage_of_isIso_restrict X.D.ν O2 y hyO2
  have hNu : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalScheme X.D.Nu := by
    obtain ⟨-, -, -, -, -, -, hN, -⟩ := hν
    exact hN
  let O1 : X.D.Nu.Opens := X.D.Nu.basicOpen ((X.D.ν ≫ X.D.Er.I.subschemeι).appTop X.D.Er.T')
  have hO1n : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalScheme O1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizationUniqueness.isNormal_opens_of_stalks O1 (fun x _ => hNu x)
  have hO1s : ∀ x ∈ O1, x ∉ ((X.D.pushforwardWeightedIdeal δ).support : Set X.D.Nu) := by
    intro x hx hs
    have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalkMap.support_centerIdeal_subset_zeroLocus hTr hFl hD hs
    have hx' : x ∈ (X.D.ν ≫ X.D.Er.I.subschemeι) ⁻¹ᵁ X.D.Er.EE.basicOpen X.D.Er.T' := by
      rw [Scheme.preimage_basicOpen_top]; exact hx
    rw [Set.mem_preimage, Scheme.zeroLocus_singleton] at h1
    exact h1 hx'
  haveI hiso1 : IsIso ((X.σ ≫ X.D.φ) ∣_ O1) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.isIso_restrict_of_isNormalizedBlowup_of_isNormal hDOK O1 hO1n hO1s
  have hnO1 : n ∈ O1 := by
    have : n ∈ (X.D.ν ≫ X.D.Er.I.subschemeι) ⁻¹ᵁ X.D.Er.EE.basicOpen X.D.Er.T' := by
      rw [Scheme.Hom.mem_preimage, Scheme.Hom.comp_apply, hn, hy]; exact heT
    rwa [Scheme.preimage_basicOpen_top] at this
  obtain ⟨x, hx⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientSurjectivity.exists_preimage_of_isIso_restrict (X.σ ≫ X.D.φ) O1 n hnO1
  have hhx : h.base x = e := by
    simp only [h, Scheme.Hom.comp_apply] at hx ⊢
    rw [hx, hn, hy]
  have hπbS := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentIdealSupport.descentIdeal_support_subset_zeroLocus p Tr hTr κ δ E X.D hFl hD
  have hOn : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalScheme O := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizationUniqueness.isNormal_opens_of_stalks O (fun x _ => E.normal x)
  have hOs : ∀ x ∈ O, x ∉ (((X.D.weightZeroIdeal δ).comap E.I.subschemeι).support : Set E.I.subscheme) := by
    intro x hx hs
    rw [Scheme.IdealSheafData.support_comap] at hs
    have h1 := hπbS hs
    rw [Scheme.zeroLocus_singleton] at h1
    have hx' : x ∈ E.I.subschemeι ⁻¹ᵁ E.EE.basicOpen E.T := by
      rw [Scheme.preimage_basicOpen_top]; exact hx
    exact h1 hx'
  haveI hiso : IsIso (X.D.πb ∣_ O) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.isIso_restrict_of_isNormalizedBlowup_of_isNormal hπb O hOn hOs
  have hjeq : W.ι ≫ fP = (X.D.πb ∣_ O) ≫ O.ι ≫ E.I.subschemeι := by
    simp only [fP, W]
    rw [← Category.assoc, ← morphismRestrict_ι, Category.assoc]
  haveI : IsImmersion (W.ι ≫ fP) := by rw [hjeq]; infer_instance
  have sq := (IsPullback.of_hasPullback W.ι (pullback.fst fP X.D.q)).paste_vert
    (IsPullback.of_hasPullback fP X.D.q)
  haveI hImm : IsImmersion (pullback.snd W.ι (pullback.fst fP X.D.q) ≫ pullback.snd fP X.D.q) :=
    MorphismProperty.of_isPullback (P := @IsImmersion) sq inferInstance
  have hinj := (pullback.snd W.ι (pullback.fst fP X.D.q) ≫ pullback.snd fP X.D.q).isEmbedding.injective
  have hrange : ∀ a : (pullback fP X.D.q : Scheme.{u}), (pullback.fst fP X.D.q).base a ∈ W →
      a ∈ Set.range (pullback.snd W.ι (pullback.fst fP X.D.q)).base := by
    intro a ha
    rw [IsOpenImmersion.range_pullbackSnd, Scheme.Opens.opensRange_ι]
    exact ha
  have hqx : fP.base (qb.base x) = fP.base ζ := by
    rw [← Scheme.Hom.comp_apply, hcomm, Scheme.Hom.comp_apply, hhx, hqe]
  obtain ⟨a1, ha1⟩ := hrange pp (by rw [hppf]; exact hζW)
  obtain ⟨a2, ha2⟩ := hrange (m.base x) (by rw [hmf]; exact (hWiff _).2 (by rw [hqx]; exact (hWiff ζ).1 hζW))
  have h12 : a1 = a2 := by
    apply hinj
    rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, ha1, ha2, hms, hhx]
  have hppm : pp ∈ Set.range m.base := ⟨x, by rw [← ha2, ← h12, ha1]⟩
  obtain ⟨x0, hx0⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientSurjectivity.mem_range_of_specializes m hpp hppm
  exact ⟨x0, by rw [← hmf, hx0, hp0f]⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.QuotientMapSurjective
