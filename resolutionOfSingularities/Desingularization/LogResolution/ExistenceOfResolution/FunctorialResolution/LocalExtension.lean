import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleLiftAlongClosed.StandardEtalePushout
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.Defs
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.RingTheory.Unramified.LocalStructure
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalExtension
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleLiftAlongClosed.exists_etale_pullback_of_etale_over_closed (X F : Scheme.{u}) (I : X.IdealSheafData) (a : F ⟶ I.subscheme) [Etale a]
    (z : F) : ∃ (V : Scheme.{u}) (f : V ⟶ X) (P : Scheme.{u}) (fst : P ⟶ V) (ι : P ⟶ F),
      IsAffine V ∧ Etale f ∧ IsOpenImmersion ι ∧ z ∈ Set.range ι ∧
      IsPullback fst (ι ≫ a) f I.subschemeι := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (I.subschemeι (a z))) isOpen_univ
  let U' : X.affineOpens := ⟨U, hU⟩
  have hU' : IsAffineOpen (U : X.Opens) := hU
  let c : Spec (.of (Γ(X, U) ⧸ I.ideal U')) ⟶ I.subscheme := I.subschemeCover.f U'
  have hc : IsOpenImmersion c := I.subschemeCover.map_prop U'
  have t : IsPullback (Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U) (Γ(X, U) ⧸ I.ideal U'))))
      c hU'.fromSpec I.subschemeι := by
    refine @IsOpenImmersion.isPullback _ _ _ _ _ c hU'.fromSpec I.subschemeι hc inferInstance ?_ ?_
    · exact (I.subschemeCover_map_subschemeι U').trans (I.glueDataObjι_ι U')
    · rw [hU'.opensRange_fromSpec]; exact (I.opensRange_subschemeCover_map U').symm
  have hzc : a z ∈ c.opensRange := by
    have h2 : (c.opensRange : Set I.subscheme) = I.subschemeι ⁻¹' (U : Set X) :=
      congrArg (fun O : I.subscheme.Opens => (O : Set I.subscheme)) (I.opensRange_subschemeCover_map U')
    show a z ∈ (c.opensRange : Set I.subscheme)
    rw [h2]; exact hxU
  obtain ⟨_, ⟨W, hW, rfl⟩, hzW, hWc⟩ :=
    F.isBasis_affineOpens.exists_subset_of_mem_open (show z ∈ a ⁻¹ᵁ c.opensRange from hzc)
      (a ⁻¹ᵁ c.opensRange).2
  let W' : F.Opens := W
  let a' : W'.toScheme ⟶ _ := IsOpenImmersion.lift c (W'.ι ≫ a) (by
    rintro _ ⟨w, rfl⟩
    exact hWc w.2)
  have ha' : a' ≫ c = W'.ι ≫ a := IsOpenImmersion.lift_fac _ _ _
  have : Etale a' := MorphismProperty.of_postcomp (W := @Etale) (W' := @Etale) a' c inferInstance
    (by rw [ha']; infer_instance)
  have hW' : IsAffineOpen W' := hW
  let φ' : Spec Γ(F, W') ⟶ Spec (.of (Γ(X, U) ⧸ I.ideal U')) := hW'.isoSpec.inv ≫ a'
  let ψ0 := Spec.preimage φ'
  have hE : RingHom.Etale ψ0.hom := by
    have : Etale φ' := inferInstanceAs (Etale (hW'.isoSpec.inv ≫ a'))
    have : Etale (Spec.map ψ0) := by rw [Spec.map_preimage]; infer_instance
    exact (HasRingHomProperty.Spec_iff (P := @Etale)).mp this
  let := ψ0.hom.toAlgebra
  have : Algebra.Etale (Γ(X, U) ⧸ I.ideal U') Γ(F, W') := hE
  let Q := hW'.primeIdealOf ⟨z, hzW⟩
  have : Nontrivial Γ(F, W') := PrimeSpectrum.nonempty_iff_nontrivial.mp ⟨Q⟩
  have : Nontrivial (Γ(X, U) ⧸ I.ideal U') := RingHom.domain_nontrivial ψ0.hom
  obtain ⟨s, hsQ, hstd⟩ := Algebra.IsEtaleAt.exists_isStandardEtale (R := Γ(X, U) ⧸ I.ideal U') Q.asIdeal
  let Bs := Localization.Away s
  let : Algebra Γ(X, U) Bs :=
    ((algebraMap (Γ(X, U) ⧸ I.ideal U') Bs).comp (algebraMap Γ(X, U) _)).toAlgebra
  have : IsScalarTower Γ(X, U) (Γ(X, U) ⧸ I.ideal U') Bs := .of_algebraMap_eq' rfl
  obtain ⟨A', _, _, ψ, hA'E, hPO⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleLiftAlongClosed.exists_etale_pushout_of_standardEtale (A := Γ(X, U)) (C := Γ(X, U) ⧸ I.ideal U') (B := Bs)
    Ideal.Quotient.mk_surjective
  have H := (isPullback_SpecMap_of_isPushout _ _ _ _ hPO).flip.paste_vert t
  let ι : Spec (.of Bs) ⟶ F := Spec.map (CommRingCat.ofHom (algebraMap Γ(F, W') Bs)) ≫ hW'.isoSpec.inv ≫ W'.ι
  have hι : Spec.map (CommRingCat.ofHom (algebraMap (Γ(X, U) ⧸ I.ideal U') Bs)) ≫ c = ι ≫ a := by
    have : CommRingCat.ofHom (algebraMap (Γ(X, U) ⧸ I.ideal U') Bs) =
        ψ0 ≫ CommRingCat.ofHom (algebraMap Γ(F, W') Bs) := by
      ext x; exact IsScalarTower.algebraMap_apply (Γ(X, U) ⧸ I.ideal U') Γ(F, W') Bs x
    rw [this, Spec.map_comp, Category.assoc, Spec.map_preimage]
    simp only [φ', Category.assoc, ha']
    rfl
  have hf : Etale (Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U) A'))) :=
    HasRingHomProperty.Spec_iff.mpr (RingHom.etale_algebraMap.mpr hA'E)
  refine ⟨_, _, _, _, ι, inferInstance, inferInstance, inferInstance, ?_, hι ▸ H⟩
  have hQ : Q ∈ (PrimeSpectrum.basicOpen s : Set (PrimeSpectrum Γ(F, W'))) := hsQ
  rw [← PrimeSpectrum.localization_away_comap_range Bs s] at hQ
  obtain ⟨p, hp⟩ := hQ
  refine ⟨p, ?_⟩
  have hp' : (Spec.map (CommRingCat.ofHom (algebraMap Γ(F, W') Bs))) p = Q := hp
  have e1 : ι p = W'.ι (hW'.isoSpec.inv ((Spec.map (CommRingCat.ofHom (algebraMap Γ(F, W') Bs))) p)) := rfl
  rw [e1, hp']
  exact hW'.fromSpec_primeIdealOf ⟨z, hzW⟩

end

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.etale_over_closed_extends_locally : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.EtaleOverClosedSubschemeExtends.{u} := by
  intro X F I a ha z
  obtain ⟨V, f, P, fst, ι, hV, hf, hι, hz, H⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleLiftAlongClosed.exists_etale_pullback_of_etale_over_closed X F I a z
  refine ⟨V, f, (I.comapIso f).hom ≫ H.isoPullback.inv ≫ ι, hV, hf, inferInstance, ?_, ?_⟩
  · obtain ⟨p, rfl⟩ := hz
    refine ⟨(H.isoPullback.hom ≫ (I.comapIso f).inv) p, ?_⟩
    rw [← Scheme.Hom.comp_apply]
    simp
  · rw [← I.comapIso_hom_fst f, Category.assoc, pullback.condition]
    simp only [Category.assoc]
    rw [← H.isoPullback_inv_snd_assoc, Category.assoc]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalExtension
