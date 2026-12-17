import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupStalks.ChartModel
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupStalks.GermRestriction
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupStalks.IntegralityOfBirational
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupStalks.OpenModel
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupStalks.Restriction
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.ColoredRegularity
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.BlowupIsoOverDenseOpenSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.BirationalModel
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.ChartOfOpen
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.FunctionFieldModel
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.IdealSheafLocalGenerators
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.NormalStalkPoints
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.StalkImageRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupStalks.ValuationRingStalks
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

universe u

section

set_option backward.isDefEq.respectTransparency false in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupStalks.exists_stalk_equiv_normalizedBlowup_valuation_ring (k K : Type u) [CommRing k] [IsNoetherianRing k] [Field K] [Algebra k K] [FaithfulSMul k K]
    (S W : Scheme.{u}) (I : S.IdealSheafData) (π : W ⟶ S) (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup π I) (V : S.affineOpens)
    (A : Subalgebra k K) (ψ : Γ(S, V.1) ≃+* A) (hA : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A) (x : W) (hx : x ∈ π ⁻¹ᵁ V.1) :
    ∃ R ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A, ∃ R'' ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowup {R} (fun R0 => _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R0 ((fun a => ((ψ a : A) : K)) ''
        (I.ideal V : Set Γ(S, V.1)))),
      ∃ e : W.presheaf.stalk x ≃+* R'', ∀ a : Γ(S, V.1),
        ((e (W.presheaf.germ (π ⁻¹ᵁ V.1) x hx (π.app V.1 a)) : R'') : K) = ((ψ a : A) : K) := by
  obtain ⟨U, hU⟩ := V
  haveI : IsAffine U.toScheme := hU
  let τ : Γ(U.toScheme, ⊤) ≃+* Γ(S, U) := U.topIso.commRingCatIsoToRingEquiv
  let ψ0 : Γ(U.toScheme, ⊤) ≃+* A := τ.trans ψ
  haveI : Nonempty U.toScheme := ⟨⟨π.base x, hx⟩⟩
  haveI : IsDomain Γ(U.toScheme, ⊤) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupStalks.isDomain_global_sections _ A ψ0
  haveI : IsIntegral U.toScheme := isIntegral_of_isAffine_of_isDomain _
  let MB := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupStalks.modelOfChart U.toScheme A hA ψ0
  have hMB : ∀ c : Γ(U.toScheme, ⊤),
      MB.φ ((U.toScheme.presheaf.germ ⊤ (genericPoint _) trivial).hom c) = (ψ0 c : K) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupStalks.modelOfChart_map_germ _ A hA ψ0
  haveI := MB.ft
  haveI : IsLocallyNoetherian U.toScheme := LocallyOfFiniteType.isLocallyNoetherian MB.s
  set J' := I.comap U.ι with hJ'def
  have hJtop : J'.ideal ⟨⊤, isAffineOpen_top _⟩ =
      (I.ideal ⟨U, hU⟩).comap (τ : Γ(U.toScheme, ⊤) →+* Γ(S, U)) := by
    rw [_root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_ideal_eq_map_appLE I U.ι ⟨U, hU⟩ ⟨⊤, isAffineOpen_top _⟩
      (fun y _ => y.2), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupStalks.appLE_opens_ι_eq]
    have h1 : U.topIso.inv.hom = (τ.symm : Γ(S, U) →+* Γ(U.toScheme, ⊤)) := rfl
    rw [h1, Ideal.map_comap_of_equiv, RingEquiv.symm_symm]
    rfl
  have hJ : J' ≠ ⊥ := by
    intro h
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupStalks.ideal_ne_bot_of_isNormalizedBlowup hN ⟨U, hU⟩ x hx
    rw [eq_bot_iff]
    intro a ha
    have h2 : τ.symm a ∈ J'.ideal ⟨⊤, isAffineOpen_top _⟩ := by
      rw [hJtop, Ideal.mem_comap]
      simpa using ha
    rw [h, Scheme.IdealSheafData.ideal_bot] at h2
    have h3 : τ.symm a = 0 := h2
    rw [Submodule.mem_bot]
    simpa using congrArg τ h3
  have hidl : ∀ y, MB.idealOfSheaf J' (MB.point y) =
      _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn (MB.point y) ((fun a => ((ψ a : A) : K)) '' (I.ideal ⟨U, hU⟩ : Set Γ(S, U))) := by
    intro y
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.AffineCharts.idealOfSheaf_point MB J' ⟨⊤, isAffineOpen_top _⟩ y trivial]
    congr 1
    ext z
    simp only [Set.mem_image, SetLike.mem_coe]
    constructor
    · rintro ⟨c, hc, rfl⟩
      rw [hJtop, Ideal.mem_comap] at hc
      refine ⟨τ c, hc, ?_⟩
      show _ = MB.φ ((U.toScheme.presheaf.germ ⊤ (genericPoint _) trivial).hom c)
      rw [hMB]
      rfl
    · rintro ⟨a, ha, rfl⟩
      refine ⟨τ.symm a, ?_, ?_⟩
      · rw [hJtop, Ideal.mem_comap]
        simpa using ha
      · show MB.φ ((U.toScheme.presheaf.germ ⊤ (genericPoint _) trivial).hom (τ.symm a)) = _
        rw [hMB]
        simp [ψ0]
  have hAeq : ∀ h, _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.VarietyCharts.chartOfOpen MB ⊤ h = A := by
    intro h
    ext z
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.VarietyCharts.mem_chartOfOpen_iff]
    constructor
    · rintro ⟨c, rfl⟩
      show MB.φ ((U.toScheme.presheaf.germ ⊤ (genericPoint _) trivial).hom c) ∈ A
      rw [hMB]
      exact (ψ0 c).2
    · intro hz
      obtain ⟨c, hc⟩ := ψ0.surjective ⟨z, hz⟩
      refine ⟨c, ?_⟩
      show MB.φ ((U.toScheme.presheaf.germ ⊤ (genericPoint _) trivial).hom c) = z
      rw [hMB, hc]
  have hspecA : ∀ y, MB.point y ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A := fun y => by
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.VarietyCharts.point_mem_spec_chartOfOpen MB (isAffineOpen_top U.toScheme) y trivial
    rwa [hAeq] at this
  have hNU := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupStalks.isNormalizedBlowup_restrict hN U
  have hdense : Dense ((J'.support : Set U.toScheme)ᶜ) :=
    J'.support.isClosed.isOpen_compl.dense ⟨genericPoint _, _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.DominatingMorphisms.genericPoint_not_mem_support hJ⟩
  obtain ⟨V1, hV1iso, hV1d, hV1pre, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.exists_dense_open_isIso_restrict_of_isNormalizedBlowup hNU hdense
  haveI := hV1iso
  haveI : IsProper (π ∣_ U) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.isProper_of_isNormalizedBlowup hNU
  haveI : Nonempty (π ⁻¹ᵁ U).toScheme := ⟨⟨x, hx⟩⟩
  have hNT : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalScheme (π ⁻¹ᵁ U).toScheme := by
    obtain ⟨_, _, _, _, _, _, hn, _⟩ := hNU
    exact hn
  haveI : IsIntegral (π ⁻¹ᵁ U).toScheme := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupStalks.isIntegral_of_normal_birational (π ∣_ U) hNT V1 hV1d hV1pre
  let MV := _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.DominatingMorphisms.birationalModel MB (π ∣_ U) V1 hV1d
  have hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsFunctionFieldCompatible MB MV (π ∣_ U) := _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.DominatingMorphisms.isFunctionFieldCompatible_birationalModel MB (π ∣_ U) V1 hV1d
  have hOpen := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupStalks.isOpen_normalizedBlowup_model k S I W π hN W (𝟙 W) π (Category.id_comp π) U K MB MV hC hJ
  let x' : (π ⁻¹ᵁ U).toScheme := ⟨x, hx⟩
  obtain ⟨R0, ⟨y0, rfl⟩, j, hj, hj0, N, hNeq, hspec, hdom⟩ := hOpen.1 ⟨x', rfl⟩
  let e : W.presheaf.stalk x ≃+* MV.point x' :=
    ((π ⁻¹ᵁ U).stalkIso x').commRingCatIsoToRingEquiv.symm.trans (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.VarietyCharts.stalkEquivImage MV x')
  refine ⟨MB.point y0, hspecA y0, MV.point x', ⟨MB.point y0, rfl, j, ?_, hj0, N, ?_, hspec, hdom⟩, e, ?_⟩
  · show j ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn _ _
    rw [← hidl]
    exact hj
  · rw [hidl] at hNeq
    exact hNeq
  · intro a
    have hg : ((π ⁻¹ᵁ U).stalkIso x').hom ((π ∣_ U).stalkMap x'
        (U.toScheme.presheaf.germ ⊤ ((π ∣_ U) x') trivial (U.topIso.inv a))) =
        W.presheaf.germ (π ⁻¹ᵁ U) x hx (π.app U a) := by
      have := congrArg (fun φ => (ConcreteCategory.hom φ) a) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupStalks.germ_restrict_stalkMap π U x hx)
      simp only [ConcreteCategory.comp_apply] at this
      exact this
    have h1 : e (W.presheaf.germ (π ⁻¹ᵁ U) x hx (π.app U a)) = _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.VarietyCharts.stalkEquivImage MV x'
        ((π ∣_ U).stalkMap x' (U.toScheme.presheaf.germ ⊤ ((π ∣_ U) x') trivial (U.topIso.inv a))) := by
      rw [← hg]
      show _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.VarietyCharts.stalkEquivImage MV x' (((π ⁻¹ᵁ U).stalkIso x').inv (((π ⁻¹ᵁ U).stalkIso x').hom _)) = _
      rw [Iso.hom_inv_id_apply]
    rw [h1]
    show MV.φ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField x').hom _) = _
    rw [hC x' _, _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.NormalizationModel.stalkToFunctionField_germ, hMB]
    exact congrArg (fun b => ((ψ b : A) : K)) (τ.apply_symm_apply a)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupStalks.ValuationRingStalks
