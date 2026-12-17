import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDataPullback.PullbackConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentModel.NormalizedBlowupOfUnitIdeal
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullback.PullbackConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.HomogeneousBasicOpens
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealPullbackComparison.WeightZeroGeneration
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.NormalSchemeSections
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FlatBaseChangeSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatum
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstructionSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.FlatPullbackGeometry

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

section
variable {X Y S T : Scheme.{u}} {f : T ⟶ S} {g : Y ⟶ X} {iX : X ⟶ S} {iY : Y ⟶ T}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.generation_of_pullback (H : IsPullback g iY iX f) {US : S.Opens} {UT : T.Opens} {UX : X.Opens}
    (hUST : UT ≤ f ⁻¹ᵁ US) (hUSX : UX ≤ iX ⁻¹ᵁ US) (hUS : IsAffineOpen US) (hUT : IsAffineOpen UT)
    (hUX : IsAffineOpen UX) (t : Γ(Y, g ⁻¹ᵁ UX ⊓ iY ⁻¹ᵁ UT)) :
    ∃ (n : ℕ) (a : Fin n → Γ(X, UX)) (b : Fin n → Γ(T, UT)),
      t = ∑ k, (g.appLE UX (g ⁻¹ᵁ UX ⊓ iY ⁻¹ᵁ UT) inf_le_left).hom (a k) *
        (iY.appLE UT (g ⁻¹ᵁ UX ⊓ iY ⁻¹ᵁ UT) inf_le_right).hom (b k) := by
  have P := Scheme.Hom.isPullback_resLE H hUST hUSX (UY := g ⁻¹ᵁ UX ⊓ iY ⁻¹ᵁ UT) rfl
  have hUY : IsAffineOpen (g ⁻¹ᵁ UX ⊓ iY ⁻¹ᵁ UT) := by
    have : IsAffine ↑UX := hUX
    have : IsAffine ↑UT := hUT
    have : IsAffine ↑US := hUS
    exact IsAffine.of_isIso P.isoPullback.hom
  have PS : IsPullback (Spec.map (g.appLE UX (g ⁻¹ᵁ UX ⊓ iY ⁻¹ᵁ UT) inf_le_left))
      (Spec.map (iY.appLE UT (g ⁻¹ᵁ UX ⊓ iY ⁻¹ᵁ UT) inf_le_right))
      (Spec.map (iX.appLE US UX hUSX)) (Spec.map (f.appLE US UT hUST)) := by
    refine P.of_iso hUY.isoSpec hUX.isoSpec hUT.isoSpec hUS.isoSpec ?_ ?_ ?_ ?_ <;>
      · simp only [IsAffineOpen.isoSpec_hom]
        exact (Scheme.Opens.toSpecΓ_SpecMap_appLE _ _ _ _).symm
  have hw : iX.appLE US UX hUSX ≫ g.appLE UX (g ⁻¹ᵁ UX ⊓ iY ⁻¹ᵁ UT) inf_le_left =
      f.appLE US UT hUST ≫ iY.appLE UT (g ⁻¹ᵁ UX ⊓ iY ⁻¹ᵁ UT) inf_le_right := by
    have h0 := PS.w
    rw [← Spec.map_comp, ← Spec.map_comp] at h0
    exact Spec.map_injective h0
  have RP : IsPullback (g.appLE UX (g ⁻¹ᵁ UX ⊓ iY ⁻¹ᵁ UT) inf_le_left).op
      (iY.appLE UT (g ⁻¹ᵁ UX ⊓ iY ⁻¹ᵁ UT) inf_le_right).op
      (iX.appLE US UX hUSX).op (f.appLE US UT hUST).op :=
    IsPullback.of_map Scheme.Spec (by rw [← op_comp, ← op_comp, hw]) PS
  letI : Algebra Γ(S, US) Γ(T, UT) := (f.appLE US UT hUST).hom.toAlgebra
  letI : Algebra Γ(S, US) Γ(X, UX) := (iX.appLE US UX hUSX).hom.toAlgebra
  have PO : IsPushout (CommRingCat.ofHom (algebraMap Γ(S, US) Γ(T, UT)))
      (CommRingCat.ofHom (algebraMap Γ(S, US) Γ(X, UX)))
      (iY.appLE UT (g ⁻¹ᵁ UX ⊓ iY ⁻¹ᵁ UT) inf_le_right)
      (g.appLE UX (g ⁻¹ᵁ UX ⊓ iY ⁻¹ᵁ UT) inf_le_left) := RP.unop
  have TP := CommRingCat.isPushout_tensorProduct Γ(S, US) Γ(T, UT) Γ(X, UX)
  have hl := IsPushout.inl_isoIsPushout_hom _ _ TP PO
  have hr := IsPushout.inr_isoIsPushout_hom _ _ TP PO
  generalize IsPushout.isoIsPushout _ _ TP PO = e at hl hr
  have key : ∀ x : TensorProduct Γ(S, US) Γ(T, UT) Γ(X, UX), ∃ (n : ℕ) (a : Fin n → Γ(X, UX))
      (b : Fin n → Γ(T, UT)), e.hom.hom x = ∑ k, (g.appLE UX (g ⁻¹ᵁ UX ⊓ iY ⁻¹ᵁ UT) inf_le_left).hom (a k) *
        (iY.appLE UT (g ⁻¹ᵁ UX ⊓ iY ⁻¹ᵁ UT) inf_le_right).hom (b k) := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => exact ⟨0, Fin.elim0, Fin.elim0, by simp⟩
    | tmul c b' =>
      refine ⟨1, fun _ => b', fun _ => c, ?_⟩
      have hl' := congrArg (fun φ => φ.hom c) hl
      have hr' := congrArg (fun φ => φ.hom b') hr
      simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom,
        Algebra.TensorProduct.includeLeftRingHom_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Algebra.TensorProduct.includeRight_apply] at hl' hr'
      have hsplit : c ⊗ₜ[Γ(S, US)] b' = (c ⊗ₜ[Γ(S, US)] (1 : Γ(X, UX))) * ((1 : Γ(T, UT)) ⊗ₜ[Γ(S, US)] b') := by
        simp [Algebra.TensorProduct.tmul_mul_tmul]
      rw [hsplit, map_mul, hl', hr', Fin.sum_univ_one, mul_comm]
    | add x y hx hy =>
      obtain ⟨n, a, b, h⟩ := hx
      obtain ⟨m, a', b', h'⟩ := hy
      refine ⟨n + m, Fin.append a a', Fin.append b b', ?_⟩
      rw [map_add, h, h', Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right]
  obtain ⟨n, a, b, h⟩ := key (e.inv.hom t)
  refine ⟨n, a, b, ?_⟩
  rw [← h]
  simp

end

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.isOpenMap_restrict_comp {N Z : Scheme.{u}} (ν : N ⟶ Z) (U : Z.Opens) [IsIso (ν ∣_ U)] :
    IsOpenMap ((ν ⁻¹ᵁ U).ι ≫ ν).base := by
  rw [← morphismRestrict_ι]
  exact ((ν ∣_ U) ≫ U.ι).isOpenEmbedding.isOpenMap

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.dense_preimage {N Z : Scheme.{u}} (c : N ⟶ Z) (U : N.Opens) (hU : Dense (U : Set N))
    (hc : IsOpenMap (U.ι ≫ c).base) (V : Z.Opens) (hV : Dense (V : Set Z)) :
    Dense ((c ⁻¹ᵁ V : N.Opens) : Set N) := by
  rw [dense_iff_inter_open] at hU hV ⊢
  intro W hW hWne
  obtain ⟨x, hxW, hxU⟩ := hU W hW hWne
  have hx : x ∈ Set.range U.ι.base := by rw [Scheme.Opens.range_ι]; exact hxU
  obtain ⟨y, rfl⟩ := hx
  have hO : IsOpen ((U.ι ≫ c).base '' (U.ι.base ⁻¹' W)) :=
    hc _ (hW.preimage U.ι.continuous)
  obtain ⟨z, ⟨y', hy'W, rfl⟩, hzV⟩ := hV _ hO ⟨_, y, hxW, rfl⟩
  exact ⟨U.ι.base y', hy'W, hzV⟩

private lemma ec_top (Z : Scheme.{u}) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor (⊤ : Z.IdealSheafData) := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor
  intro x
  obtain ⟨V, hxV⟩ : ∃ V : Z.affineOpens, x ∈ (V : Z.Opens) := by
    obtain ⟨V, hV, hxV, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := x) (by simp)
    exact ⟨⟨V, hV⟩, hxV⟩
  refine ⟨V, 1, hxV, one_mem _, ?_⟩
  simp

private lemma isIso_of_isBlowup_top {B Z : Scheme.{u}} (b : B ⟶ Z) (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong b ⊤) : IsIso b := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong at h
  obtain ⟨s, hs, -⟩ := h.2 Z (𝟙 Z) (by rw [Scheme.IdealSheafData.comap_top]; exact ec_top Z)
  have h2 : b ≫ s = 𝟙 B :=
    (h.2 B b (by rw [Scheme.IdealSheafData.comap_top]; exact ec_top B)).unique
      (by rw [Category.assoc, hs, Category.comp_id]) (Category.id_comp b)
  exact ⟨⟨s, h2, hs⟩⟩

private lemma isReduced_of_normalSch {N : Scheme.{u}} (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalScheme N) : IsReduced N := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalScheme at h
  have : ∀ x : N, _root_.IsReduced (N.presheaf.stalk x) := fun x => by
    have := (h x).1
    infer_instance
  exact isReduced_of_isReduced_stalk N

private lemma isOpenMap_base_comp {A B C : Scheme.{u}} (x : A ⟶ B) (y : B ⟶ C) (hx : IsOpenMap x.base)
    (hy : IsOpenMap y.base) : IsOpenMap (x ≫ y).base :=
  hy.comp hx

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.eq_of_isNormalizedBlowup {Z N Z' N' : Scheme.{u}} {ν : N ⟶ Z} (hν : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup ν ⊤) {ν' : N' ⟶ Z'} (hν' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup ν' ⊤)
    (g : Z' ⟶ Z) (hg : IsOpenMap g.base) (a b : N' ⟶ N) (ha : a ≫ ν = ν' ≫ g) (hb : b ≫ ν = ν' ≫ g) : a = b := by
  obtain ⟨B, b₀, ν₁, hb₀, rfl, hfin, -, U, hUd, hiso, -⟩ := hν
  obtain ⟨B', b₀', ν₁', hb₀', rfl, -, hnorm', U', -, hiso', hpd'⟩ := hν'
  have := isIso_of_isBlowup_top b₀ hb₀
  have := isIso_of_isBlowup_top b₀' hb₀'
  have := hiso'
  have := hiso
  have := hfin
  have hab : a ≫ ν₁ = b ≫ ν₁ := by
    rw [← cancel_mono b₀, Category.assoc, Category.assoc, ha, hb]
  have hc_eq : (ν₁' ⁻¹ᵁ U').ι ≫ a ≫ ν₁ = ((ν₁' ⁻¹ᵁ U').ι ≫ ν₁') ≫ b₀' ≫ g ≫ inv b₀ := by
    rw [← cancel_mono b₀]
    simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id, ha]
  have hopen : IsOpenMap ((ν₁' ⁻¹ᵁ U').ι ≫ a ≫ ν₁).base := by
    rw [hc_eq]
    refine isOpenMap_base_comp _ _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.isOpenMap_restrict_comp ν₁' U') ?_
    refine isOpenMap_base_comp _ _ b₀'.isOpenEmbedding.isOpenMap ?_
    exact isOpenMap_base_comp _ _ hg (inv b₀).isOpenEmbedding.isOpenMap
  have hWd := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.dense_preimage (a ≫ ν₁) (ν₁' ⁻¹ᵁ U') hpd' hopen U hUd
  obtain ⟨W, hWdef⟩ : ∃ W : N'.Opens, W = (a ≫ ν₁) ⁻¹ᵁ U := ⟨_, rfl⟩
  have ea : W ≤ a ⁻¹ᵁ (ν₁ ⁻¹ᵁ U) := by
    rw [hWdef]
    exact fun x hx => hx
  have eb : W ≤ b ⁻¹ᵁ (ν₁ ⁻¹ᵁ U) := by
    rw [hWdef, hab]
    exact fun x hx => hx
  have hres : a.resLE (ν₁ ⁻¹ᵁ U) W ea = b.resLE (ν₁ ⁻¹ᵁ U) W eb := by
    rw [← cancel_mono ((ν₁ ∣_ U) ≫ U.ι)]
    simp only [morphismRestrict_ι, Scheme.Hom.resLE_comp_ι_assoc]
    exact congrArg (W.ι ≫ ·) hab
  have hW : W.ι ≫ a = W.ι ≫ b := by
    rw [← Scheme.Hom.resLE_comp_ι a ea, ← Scheme.Hom.resLE_comp_ι b eb, hres]
  have : IsReduced N' := isReduced_of_normalSch hnorm'
  have : IsDominant W.ι := Opens.isDominant_ι (hWdef ▸ hWd)
  exact ext_of_isDominant_of_isSeparated ν₁ hab W.ι hW

end

section

variable {p : ℕ} [Fact p.Prime]

private lemma isLN_subEr (Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) : IsLocallyNoetherian Er.I.subscheme := by
  have : IsNoetherianRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) :=
    IsLocalization.isNoetherianRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.intPrimeToSubmonoid.{u} p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)
      (isNoetherianRing_of_ringEquiv ℤ ULift.ringEquiv.symm)
  have := Er.lft
  have : IsLocallyNoetherian Er.EE := LocallyOfFiniteType.isLocallyNoetherian Er.s
  exact LocallyOfFiniteType.isLocallyNoetherian Er.I.subschemeι

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.faithfullyFlat_pullback (hU : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDataPullback.NormalizedBlowupUnique.{u}) (hNS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupSmoothBaseChange.{u}) {Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s} {κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants}
    {δ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentExponents} {E E' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p} {f : E'.EE ⟶ E.EE} {D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatum κ E} {D' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatum κ E'}
    (hD : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.IsDescentDatum Tr κ δ E D) (hD' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.IsDescentDatum Tr κ δ E' D') (f' : D'.Er.EE ⟶ D.Er.EE) (hf' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullback.IsLiftedPullbackMap f D D' f')
    (h : D'.Nu ⟶ D.Nu) (hh : h ≫ D.ν ≫ D.Er.I.subschemeι = D'.ν ≫ D'.Er.I.subschemeι ≫ f')
    (hY : D'.U.Ifff.subscheme ⟶ D.U.Ifff.subscheme) (hpb : IsPullback hY D'.φ D.φ h) :
    IsPullback hY (D'.U.Ifff.subschemeι ≫ D'.U.secondTowerToBase ≫ D'.q) (D.U.Ifff.subschemeι ≫ D.U.secondTowerToBase ≫ D.q) f := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.IsDescentDatum at hD hD'
  obtain ⟨-, -, -, -, -, hnu, hphi, -⟩ := hD
  obtain ⟨-, -, -, -, -, hnu', hphi', -⟩ := hD'
  obtain ⟨hq, ⟨hsm, -, -, hI⟩, -⟩ := hf'
  have : Smooth f' := hsm
  have : IsLocallyNoetherian D.Er.I.subscheme := isLN_subEr D.Er
  have : IsLocallyNoetherian D'.Er.I.subscheme := isLN_subEr D'.Er
  obtain ⟨Zf, hZf⟩ : ∃ Zf : D'.Er.I.subscheme ⟶ D.Er.I.subscheme,
      D'.Er.I.subschemeι ≫ f' = Zf ≫ D.Er.I.subschemeι :=
    ⟨Scheme.IdealSheafData.inclusion hI.ge ≫ (D.Er.I.comapIso f').hom ≫
        pullback.snd f' D.Er.I.subschemeι, by
      simp only [Category.assoc, ← pullback.condition,
        Scheme.IdealSheafData.comapIso_hom_fst_assoc,
        Scheme.IdealSheafData.inclusion_subschemeι_assoc]⟩
  have Psub : IsPullback Zf D'.Er.I.subschemeι D.Er.I.subschemeι f' :=
    (isPullback_of_isClosedImmersion D'.Er.I.subschemeι D.Er.I.subschemeι Zf f' hZf
      (by rw [Scheme.IdealSheafData.ker_subschemeι, Scheme.IdealSheafData.ker_subschemeι, hI])).flip
  have : Smooth Zf := MorphismProperty.of_isPullback (P := @Smooth) Psub.flip hsm
  have hnb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup (pullback.snd D.ν Zf) ⊤ := by
    have h1 := hNS _ _ _ D.ν ⊤ Zf hnu
    rwa [Scheme.IdealSheafData.comap_top] at h1
  obtain ⟨e, he⟩ := hU _ _ _ (pullback.snd D.ν Zf) D'.ν ⊤ hnb hnu'
  have hc : h ≫ D.ν = D'.ν ≫ Zf := by
    rw [← cancel_mono D.Er.I.subschemeι]
    simp only [Category.assoc]
    rw [hh, hZf]
  have hheq : h = e.hom ≫ pullback.fst D.ν Zf :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.eq_of_isNormalizedBlowup hnu hnu' Zf Zf.isOpenMap h _ hc
      (by rw [Category.assoc, pullback.condition, ← Category.assoc, he])
  have Q1 : IsPullback h D'.ν D.ν Zf := by
    have E1 : IsPullback e.hom D'.ν (pullback.snd D.ν Zf) (𝟙 _) :=
      IsPullback.of_horiz_isIso ⟨by rw [he, Category.comp_id]⟩
    have E2 := E1.paste_horiz (IsPullback.of_hasPullback D.ν Zf)
    rw [Category.id_comp, ← hheq] at E2
    exact E2
  have Q := hpb.paste_vert ((Q1.paste_vert Psub).paste_vert hq)
  have e1 : D'.U.Ifff.subschemeι ≫ D'.U.secondTowerToBase ≫ D'.q = D'.φ ≫ (D'.ν ≫ D'.Er.I.subschemeι) ≫ D'.q := by
    rw [← Category.assoc, ← hphi']
    simp only [Category.assoc]
  have e2 : D.U.Ifff.subschemeι ≫ D.U.secondTowerToBase ≫ D.q = D.φ ≫ (D.ν ≫ D.Er.I.subschemeι) ≫ D.q := by
    rw [← Category.assoc, ← hphi]
    simp only [Category.assoc]
  rw [e1, e2]
  exact Q

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.FlatPullbackGeometry
