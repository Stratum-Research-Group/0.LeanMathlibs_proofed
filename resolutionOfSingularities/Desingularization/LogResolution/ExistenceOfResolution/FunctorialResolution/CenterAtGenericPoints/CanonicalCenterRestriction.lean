import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterAtGenericPoints.FlatKernelComparison
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalCenterChoice
import Desingularization.LogResolution.ResolutionOverIntegers.ExistenceOfResolution
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverInt
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverIntSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.AlgebraicGeometry.Morphisms.Preimmersion
import Mathlib.AlgebraicGeometry.Stalk
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterAtGenericPoints.CanonicalCenterRestriction
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology

universe u

section

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterAtGenericPoints.flat_fromSpecStalk (X : Scheme.{u}) (x : X) : Flat (X.fromSpecStalk x) := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  rw [← IsAffineOpen.fromSpecStalk_eq_fromSpecStalk (hU := hU) hxU]
  dsimp only [IsAffineOpen.fromSpecStalk]
  have : Flat (Spec.map (X.presheaf.germ U x hxU)) := by
    rw [Flat.SpecMap_iff]
    let _ : Algebra Γ(X, U) (X.presheaf.stalk x) := (X.presheaf.germ U x hxU).hom.toAlgebra
    have := hU.isLocalization_stalk ⟨x, hxU⟩
    have : Module.Flat Γ(X, U) (X.presheaf.stalk x) :=
      IsLocalization.flat _ (hU.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl
    exact this
  have : IsOpenImmersion hU.fromSpec := IsAffineOpen.isOpenImmersion_fromSpec hU
  have : Flat hU.fromSpec := inferInstance
  exact MorphismProperty.comp_mem _ _ _ ‹Flat (Spec.map _)› this

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterAtGenericPoints.ker_pullbackSnd_comp_mono {W L Y : Scheme.{u}} (g : W ⟶ L) (ι : L ⟶ Y) [Mono ι] :
    Scheme.Hom.ker (pullback.snd (g ≫ ι) ι) = Scheme.Hom.ker g := by
  have hp : IsPullback (𝟙 W) g (g ≫ ι) ι := IsPullback.of_horiz_isIso_mono ⟨by simp⟩
  rw [← hp.isoPullback_inv_snd, Scheme.Hom.ker_comp_of_isIso]

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterAtGenericPoints.isEmpty_pullback_of_not_specializes {X Y : Scheme.{u}} (p : Y ⟶ X) (ξ ξ' : X)
    (I : (pullback p (X.fromSpecStalk ξ')).IdealSheafData)
    (hI : (I.support : Set ((pullback p (X.fromSpecStalk ξ') : Scheme.{u}) : Type u)) ⊆
      pullback.snd p (X.fromSpecStalk ξ') ⁻¹' {IsLocalRing.closedPoint (X.presheaf.stalk ξ')})
    (hne : ¬ ξ' ⤳ ξ) :
    IsEmpty ((pullback (I.subschemeι ≫ pullback.fst p (X.fromSpecStalk ξ'))
      (pullback.fst p (X.fromSpecStalk ξ)) : Scheme.{u}) : Type u) := by
  constructor
  intro z
  apply hne
  set a := I.subschemeι (pullback.fst (I.subschemeι ≫ pullback.fst p (X.fromSpecStalk ξ'))
    (pullback.fst p (X.fromSpecStalk ξ)) z) with ha
  set b := pullback.snd (I.subschemeι ≫ pullback.fst p (X.fromSpecStalk ξ'))
    (pullback.fst p (X.fromSpecStalk ξ)) z with hb
  have e0 : pullback.fst p (X.fromSpecStalk ξ') a = pullback.fst p (X.fromSpecStalk ξ) b := by
    have := congrArg (fun m => m z)
      (pullback.condition (f := I.subschemeι ≫ pullback.fst p (X.fromSpecStalk ξ'))
        (g := pullback.fst p (X.fromSpecStalk ξ)))
    simpa only [Scheme.Hom.comp_apply] using this
  have e1 : p (pullback.fst p (X.fromSpecStalk ξ') a) =
      X.fromSpecStalk ξ' (pullback.snd p (X.fromSpecStalk ξ') a) := by
    rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply]
  have e2 : p (pullback.fst p (X.fromSpecStalk ξ) b) =
      X.fromSpecStalk ξ (pullback.snd p (X.fromSpecStalk ξ) b) := by
    rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply]
  have hs : a ∈ (I.support : Set _) := by
    rw [← Scheme.IdealSheafData.range_subschemeι]
    exact ⟨_, rfl⟩
  have hc : pullback.snd p (X.fromSpecStalk ξ') a =
      IsLocalRing.closedPoint (X.presheaf.stalk ξ') := hI hs
  have h' : p (pullback.fst p (X.fromSpecStalk ξ') a) = ξ' := by
    rw [e1, hc, Scheme.fromSpecStalk_closedPoint]
  have hr : X.fromSpecStalk ξ (pullback.snd p (X.fromSpecStalk ξ) b) ∈
      Set.range (X.fromSpecStalk ξ) := ⟨_, rfl⟩
  rw [Scheme.range_fromSpecStalk, ← e2, ← e0, h'] at hr
  exact hr

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterAtGenericPoints.ker_comp_pullbackFst_comap_eq_self {X Y : Scheme.{u}} (p : Y ⟶ X) [IsLocallyNoetherian X] (ξ : X)
    (I : (pullback p (X.fromSpecStalk ξ)).IdealSheafData) :
    (Scheme.Hom.ker (I.subschemeι ≫ pullback.fst p (X.fromSpecStalk ξ))).comap
      (pullback.fst p (X.fromSpecStalk ξ)) = I := by
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterAtGenericPoints.flat_fromSpecStalk X ξ
  have : Flat (pullback.fst p (X.fromSpecStalk ξ)) :=
    MorphismProperty.of_isPullback (P := @Flat) (IsPullback.of_hasPullback _ _).flip inferInstance
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterAtGenericPoints.quasiCompact_subschemeι_comp_pullbackFst p ξ I
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterAtGenericPoints.ker_comap_of_flat, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterAtGenericPoints.ker_pullbackSnd_comp_mono, Scheme.IdealSheafData.ker_subschemeι]

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterAtGenericPoints.ker_comp_pullbackFst_comap_eq_top_of_not_specializes {X Y : Scheme.{u}} (p : Y ⟶ X) [IsLocallyNoetherian X] (ξ ξ' : X)
    (I : (pullback p (X.fromSpecStalk ξ')).IdealSheafData)
    (hI : (I.support : Set ((pullback p (X.fromSpecStalk ξ') : Scheme.{u}) : Type u)) ⊆
      pullback.snd p (X.fromSpecStalk ξ') ⁻¹' {IsLocalRing.closedPoint (X.presheaf.stalk ξ')})
    (hne : ¬ ξ' ⤳ ξ) :
    (Scheme.Hom.ker (I.subschemeι ≫ pullback.fst p (X.fromSpecStalk ξ'))).comap
      (pullback.fst p (X.fromSpecStalk ξ)) = ⊤ := by
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterAtGenericPoints.flat_fromSpecStalk X ξ
  have : Flat (pullback.fst p (X.fromSpecStalk ξ)) :=
    MorphismProperty.of_isPullback (P := @Flat) (IsPullback.of_hasPullback _ _).flip inferInstance
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterAtGenericPoints.quasiCompact_subschemeι_comp_pullbackFst p ξ' I
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterAtGenericPoints.isEmpty_pullback_of_not_specializes p ξ ξ' I hI hne
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterAtGenericPoints.ker_comap_of_flat, Scheme.ker_eq_top_of_isEmpty]

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterAtGenericPoints.isNoetherian_intVariety (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) : IsNoetherian V.X := by
  have := V.lft
  have := V.qc
  have : IsNoetherianRing (ULift.{u} ℤ) := isNoetherianRing_of_ringEquiv ℤ ULift.ringEquiv.symm
  have : IsLocallyNoetherian (Spec _root_.Desingularization.LogResolution.ExistenceOfResolution.uliftInt.{u}) := inferInstance
  have : IsLocallyNoetherian V.X := LocallyOfFiniteType.isLocallyNoetherian V.s
  have : CompactSpace V.X := QuasiCompact.compactSpace_of_compactSpace V.s
  exact {}

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterAtGenericPoints.finite_genericSingular {j : ℕ} (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerRule.{u} j) (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (hc : IsClosed (R.singularImage V)) :
    Set.Finite {ξ : V.X | R.IsGenericSingular V ξ} := by
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterAtGenericPoints.isNoetherian_intVariety V
  obtain ⟨S, hSf, hSc, hSi, hS⟩ :=
    TopologicalSpace.NoetherianSpace.exists_finite_set_isClosed_irreducible hc
  refine (hSf.biUnion fun t _ => (show ({ξ : V.X | IsGenericPoint ξ t}).Subsingleton from
    fun x hx y hy => hx.eq hy).finite).subset ?_
  intro ξ hξ
  have hmem : ξ ∈ ⋃₀ S := hS ▸ hξ.1
  obtain ⟨t, ht, hξt⟩ := Set.mem_sUnion.mp hmem
  obtain ⟨η, hη⟩ := QuasiSober.sober (hSi t ht) (hSc t ht)
  have hηs : η ∈ R.singularImage V := by
    rw [hS]
    exact Set.mem_sUnion.mpr ⟨t, ht, hη.mem⟩
  have he : η = ξ := hξ.2 η hηs (hη.specializes hξt)
  subst he
  exact Set.mem_biUnion ht hη

end

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.canonical_center_restricts_to_local_choice (hSC : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SingularLocusClosed.{u}) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterOfLocalChoiceRestrictsToStalks.{u} := by
  intro j R J _ hOK V ξ h
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterAtGenericPoints.isNoetherian_intVariety V
  have : Finite {ξ : V.X // R.IsGenericSingular V ξ} := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterAtGenericPoints.finite_genericSingular R V (hSC j R V)).to_subtype
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterAtGenericPoints.flat_fromSpecStalk V.X ξ
  have : Flat (pullback.fst ((R.T V).p j) (V.X.fromSpecStalk ξ)) :=
    MorphismProperty.of_isPullback (P := @Flat) (IsPullback.of_hasPullback _ _).flip inferInstance
  have hself : ∀ h' : R.IsGenericSingular V ξ, (Scheme.Hom.ker ((J V ξ h').subschemeι ≫ pullback.fst ((R.T V).p j)
      (V.X.fromSpecStalk ξ))).comap (pullback.fst ((R.T V).p j) (V.X.fromSpecStalk ξ)) = J V ξ h :=
    fun h' => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterAtGenericPoints.ker_comp_pullbackFst_comap_eq_self _ ξ _
  have hother : ∀ (ξ' : V.X) (h' : R.IsGenericSingular V ξ'), ξ' ≠ ξ → (Scheme.Hom.ker ((J V ξ' h').subschemeι ≫
      pullback.fst ((R.T V).p j) (V.X.fromSpecStalk ξ'))).comap
        (pullback.fst ((R.T V).p j) (V.X.fromSpecStalk ξ)) = ⊤ := by
    intro ξ' h' e
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterAtGenericPoints.ker_comp_pullbackFst_comap_eq_top_of_not_specializes _ ξ ξ' _ (hOK V ξ' h').1 (fun hs => e (h.2 ξ' h'.1 hs))
  have hinf := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterAtGenericPoints.comap_iInf_of_finite (pullback.fst ((R.T V).p j) (V.X.fromSpecStalk ξ))
    (fun ξ' : {ξ : V.X // R.IsGenericSingular V ξ} => Scheme.Hom.ker ((J V ξ'.1 ξ'.2).subschemeι ≫
      pullback.fst ((R.T V).p j) (V.X.fromSpecStalk ξ'.1)))
  change (⨅ ξ' : {ξ : V.X // R.IsGenericSingular V ξ}, Scheme.Hom.ker ((J V ξ'.1 ξ'.2).subschemeι ≫
      pullback.fst ((R.T V).p j) (V.X.fromSpecStalk ξ'.1))).comap
        (pullback.fst ((R.T V).p j) (V.X.fromSpecStalk ξ)) = J V ξ h
  rw [hinf]
  refine le_antisymm ?_ (le_iInf ?_)
  · exact (iInf_le _ (⟨ξ, h⟩ : {ξ : V.X // R.IsGenericSingular V ξ})).trans (hself h).le
  rintro ⟨ξ', h'⟩
  by_cases e : ξ' = ξ
  · subst e
    exact (hself h').ge
  · exact (hother ξ' h' e).symm ▸ le_top

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterAtGenericPoints.CanonicalCenterRestriction
