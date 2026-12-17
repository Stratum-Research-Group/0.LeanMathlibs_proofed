import Desingularization.KummerCovers.ToricChart

open AlgebraicGeometry CategoryTheory Limits TensorProduct

universe u
namespace Desingularization.SemistableModelConstruction.ToricModels.KummerCovers

theorem isReduced_of_etale_field {K : Type u} [Field K] {Z : Scheme.{u}} (p : Z ⟶ Spec (CommRingCat.of K))
    [Etale p] : IsReduced Z := by
  have H : ∀ (R : CommRingCat.{u}) (φ : Spec R ⟶ Spec (CommRingCat.of K)), Etale φ → IsReduced (Spec R) := by
    intro R φ hφ
    rw [← Spec.map_preimage φ] at hφ
    have h1 : (Spec.preimage φ).hom.Etale := (HasRingHomProperty.Spec_iff (P := @Etale)).1 hφ
    let := (Spec.preimage φ).hom.toAlgebra
    have : Algebra.Etale K R := h1
    have : _root_.IsReduced R := Algebra.FormallyUnramified.isReduced_of_field K R
    infer_instance
  have : ∀ i, IsReduced (Z.affineCover.X i) := fun i => by
    have : Etale (Z.affineCover.f i) := inferInstance
    exact H _ (Z.affineCover.f i ≫ p) (Etale.etale_comp (Z.affineCover.f i) p)
  exact IsReduced.of_openCover (𝒰 := Z.affineCover)

instance instGeometricallyReducedOfEtale {X Y : Scheme.{u}} (f : X ⟶ Y) [Etale f] : GeometricallyReduced f := by
  constructor
  intro K _ y Z fst snd hP
  have : Etale snd := MorphismProperty.of_isPullback hP ‹Etale f›
  exact isReduced_of_etale_field snd

theorem isReduced_of_forall_openImmersion {X : Scheme.{u}}
    (H : ∀ x : X, ∃ (P : Scheme.{u}) (j : P ⟶ X), IsOpenImmersion j ∧ IsReduced P ∧ x ∈ Set.range j) :
    IsReduced X := by
  have (x : X) : _root_.IsReduced (X.presheaf.stalk x) := by
    obtain ⟨P, j, _, _, p, rfl⟩ := H x
    exact isReduced_of_injective _ (asIso <| j.stalkMap p).commRingCatIsoToRingEquiv.injective
  exact isReduced_of_isReduced_stalk _

theorem isReduced_pullback_comp_of_etale {U Y S Z : Scheme.{u}} (h : U ⟶ Y) [Etale h] (s : Y ⟶ S) (ι : Z ⟶ S)
    [IsReduced (pullback s ι)] [IsLocallyNoetherian (pullback s ι)] : IsReduced (pullback (h ≫ s) ι) := by
  have : IsReduced (pullback h (pullback.fst s ι)) :=
    GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian (pullback.snd h (pullback.fst s ι))
  exact isReduced_of_isOpenImmersion (pullbackRightPullbackFstIso s ι h).inv

def ToricSpecialFiberReduced : Prop :=
  ∀ (O' : Type u) [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] (n k s : ℕ)
    (nr : Fin k → (Fin n → ℤ) →+ ℤ) (q₀ : Fin n → ℤ) (hq : ∀ i, nr i q₀ = 1) (ϖ : O'),
    (∀ a, (∀ i, nr i a = 0) → a = 0) → Irreducible ϖ →
    _root_.IsReduced (ToricModel O' (monomialCone nr) ⟨q₀, Desingularization.SemistableModelConstruction.ToricModels.mem_monomialCone_of_forall_eq_one hq⟩ s ϖ ⊗[O'] IsLocalRing.ResidueField O') ∧
    IsNoetherianRing (ToricModel O' (monomialCone nr) ⟨q₀, Desingularization.SemistableModelConstruction.ToricModels.mem_monomialCone_of_forall_eq_one hq⟩ s ϖ ⊗[O'] IsLocalRing.ResidueField O')

theorem toricModel_reduced_of_toricSpecialFiber_reduced (HA : ToricSpecialFiberReduced.{u}) : ReducedSpecialFiberOfLocallyToric.{u} := by
  intro O' _ _ _ V g hT
  set ι := Spec.map (CommRingCat.ofHom (IsLocalRing.residue O'))
  apply isReduced_of_forall_openImmersion
  intro z
  obtain ⟨U, n, k, s, nr, q₀, hq, ϖ, h, hv, hsh, hirr, het, hcomm⟩ := hT (pullback.fst g ι z)
  set T := ToricModel O' (monomialCone nr) ⟨q₀, Desingularization.SemistableModelConstruction.ToricModels.mem_monomialCone_of_forall_eq_one hq⟩ s ϖ
  obtain ⟨hred, hnoeth⟩ := HA O' n k s nr q₀ hq ϖ hsh hirr
  have hU : IsReduced (pullback (U.ι ≫ g) ι) := by
    have : ∀ φ : (U : Scheme.{u}) ⟶ Spec (CommRingCat.of O'),
        φ = h ≫ Spec.map (CommRingCat.ofHom (algebraMap O' T)) → IsReduced (pullback φ ι) := by
      rintro φ rfl
      have e : ι = Spec.map (CommRingCat.ofHom (algebraMap O' (IsLocalRing.ResidueField O'))) := by
        rw [IsLocalRing.ResidueField.algebraMap_eq]
      have : IsReduced (pullback (Spec.map (CommRingCat.ofHom (algebraMap O' T))) ι) := by
        rw [e]; exact isReduced_of_isOpenImmersion (pullbackSpecIso O' T (IsLocalRing.ResidueField O')).hom
      have : IsLocallyNoetherian (pullback (Spec.map (CommRingCat.ofHom (algebraMap O' T))) ι) := by
        rw [e]
        exact isLocallyNoetherian_of_isOpenImmersion (pullbackSpecIso O' T (IsLocalRing.ResidueField O')).hom
      have := het
      exact Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.isReduced_pullback_comp_of_etale h _ ι
    exact this _ hcomm.symm
  refine ⟨(pullback.fst g ι ⁻¹ᵁ U : Scheme.{u}), (pullback.fst g ι ⁻¹ᵁ U).ι, inferInstance, ?_, ⟨⟨z, hv⟩, rfl⟩⟩
  have : IsReduced (pullback U.ι (pullback.fst g ι)) :=
    isReduced_of_isOpenImmersion (pullbackRightPullbackFstIso g ι U.ι).hom
  have : IsReduced (pullback (pullback.fst g ι) U.ι) :=
    isReduced_of_isOpenImmersion (pullbackSymmetry _ _).hom
  exact isReduced_of_isOpenImmersion (pullbackRestrictIsoRestrict (pullback.fst g ι) U).inv

end Desingularization.SemistableModelConstruction.ToricModels.KummerCovers
