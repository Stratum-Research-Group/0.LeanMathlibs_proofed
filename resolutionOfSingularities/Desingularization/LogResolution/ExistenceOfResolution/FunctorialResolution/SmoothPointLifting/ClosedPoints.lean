import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothPointLifting.LiftWithKernel
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothPointLifting.UntiltRing
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowPointLift.Definitions
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.RelativeChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothPointLifting.ClosedPoints
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothPointLifting.sectionsToRing {R : Type u} [CommRing R] {X : Scheme.{u}} (ψ : Spec (CommRingCat.of R) ⟶ X) (U : X.Opens)
    (h : ⊤ ≤ ψ ⁻¹ᵁ U) : Γ(X, U) →+* R :=
  (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom.comp (ψ.appLE U ⊤ h).hom

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothPointLifting.spec_map_sectionsToRing_comp_fromSpec {R : Type u} [CommRing R] {X : Scheme.{u}} (ψ : Spec (CommRingCat.of R) ⟶ X) {U : X.Opens}
    (hU : IsAffineOpen U) (h : ⊤ ≤ ψ ⁻¹ᵁ U) : Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothPointLifting.sectionsToRing ψ U h)) ≫ hU.fromSpec = ψ := by
  have h1 := IsAffineOpen.SpecMap_appLE_fromSpec ψ hU (isAffineOpen_top _) h
  rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv] at h1
  have : CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothPointLifting.sectionsToRing ψ U h) = ψ.appLE U ⊤ h ≫ (Scheme.ΓSpecIso (CommRingCat.of R)).hom := rfl
  rw [this, Spec.map_comp, Category.assoc, h1, ← Category.assoc, ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id,
    Category.id_comp]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothPointLifting.essFiniteType_int_localization (p : ℕ) [Fact p.Prime] : Algebra.EssFiniteType ℤ (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) := by
  have : Algebra.FiniteType ℤ (ULift.{u} ℤ) :=
    Algebra.FiniteType.of_surjective (Algebra.ofId ℤ (ULift.{u} ℤ)) (fun x => ⟨x.down, by ext; simp⟩)
  have : Algebra.EssFiniteType (ULift.{u} ℤ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) :=
    Algebra.EssFiniteType.of_isLocalization (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intPrimeToSubmonoid.{u} p)
  have : @IsScalarTower ℤ (ULift.{u} ℤ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  exact Algebra.EssFiniteType.comp ℤ (ULift.{u} ℤ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothPointLifting.essFiniteType_int_of_finiteType_localization (p : ℕ) [Fact p.Prime] {A : Type u} [CommRing A] (ψ : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p →+* A) (hψ : ψ.FiniteType) :
    Algebra.EssFiniteType ℤ A := by
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothPointLifting.essFiniteType_int_localization.{u} p
  let _ : Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) A := ψ.toAlgebra
  have : Algebra.EssFiniteType (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) A := by
    have : Algebra.FiniteType (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) A := hψ
    infer_instance
  have : @IsScalarTower ℤ (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) A Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  exact Algebra.EssFiniteType.comp ℤ (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) A

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothPointLifting.closedPointsLiftAlongSmoothPullback (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowPointLift.ClosedPointsLiftAlongSmoothPullback.{u} p := by
  intro V V' W W' f ν ν' g hpb hf hν ⟨sV, hsV⟩ O _ _ _ Vp hAC hF1 ξ hξ P₀ w w' hP₀ hw'
  let R := WittVector p O ⧸ Ideal.span {ξ}
  have : IsLocalRing R := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothPointLifting.isLocalRing_untiltRing Vp ξ hξ
  have : IsAlgClosed (IsLocalRing.ResidueField R) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothPointLifting.isAlgClosed_residueField_untiltRing Vp hAC ξ hξ
  have : CharP (IsLocalRing.ResidueField R) p := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothPointLifting.charP_residueField_untiltRing Vp ξ hξ
  have hroot := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltRingMonicHasRoot Vp hAC ξ hξ
  have hind := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothPointLifting.exists_algebraicIndependent_residueField Vp hF1 ξ
  have hg : Smooth g := MorphismProperty.of_isPullback (P := @Smooth) hpb.flip hf
  let x₀ : PrimeSpectrum R := ⟨IsLocalRing.maximalIdeal R, inferInstance⟩
  have hx₀ : IsClosed ({x₀} : Set (PrimeSpectrum R)) :=
    (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).2 (IsLocalRing.maximalIdeal.isMaximal R)
  have hcl : ∀ x : PrimeSpectrum R, IsClosed ({x} : Set (PrimeSpectrum R)) → x = x₀ := fun x hx =>
    PrimeSpectrum.ext (IsLocalRing.eq_maximalIdeal ((PrimeSpectrum.isClosed_singleton_iff_isMaximal _).1 hx))
  have hw : P₀.base x₀ = w := hP₀ x₀ hx₀
  obtain ⟨_, ⟨U, hU, rfl⟩, hwU, -⟩ := W.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ w) isOpen_univ
  have hU : IsAffineOpen U := hU
  have hw'U : w' ∈ (g ⁻¹ᵁ U : Set W') := by
    show g.base w' ∈ U; rw [hw']; exact hwU
  obtain ⟨_, ⟨U', hU', rfl⟩, hwU', hU'le⟩ :=
    W'.isBasis_affineOpens.exists_subset_of_mem_open hw'U (g ⁻¹ᵁ U).isOpen
  have hU' : IsAffineOpen U' := hU'
  have e : U' ≤ g ⁻¹ᵁ U := hU'le
  have hP₀U : ⊤ ≤ P₀ ⁻¹ᵁ U := by
    intro x _
    have hsp : x ⤳ x₀ := (PrimeSpectrum.le_iff_specializes x x₀).1 (IsLocalRing.le_maximalIdeal x.2.ne_top)
    exact (hsp.map P₀.base.hom.continuous).mem_open U.isOpen (hw ▸ hwU)
  let φ₀ : Γ(W, U) →+* R := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothPointLifting.sectionsToRing P₀ U hP₀U
  have hφ₀ : Spec.map (CommRingCat.ofHom φ₀) ≫ hU.fromSpec = P₀ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothPointLifting.spec_map_sectionsToRing_comp_fromSpec P₀ hU hP₀U
  let _ : Algebra Γ(W, U) Γ(W', U') := (g.appLE U U' e).hom.toAlgebra
  have : Algebra.Smooth Γ(W, U) Γ(W', U') := HasRingHomProperty.appLE (P := @Smooth) g hg ⟨U, hU⟩ ⟨U', hU'⟩ e
  have := hν
  have := hsV
  have hft := HasRingHomProperty.appLE (P := @LocallyOfFiniteType) (ν ≫ sV) inferInstance
    ⟨⊤, isAffineOpen_top _⟩ ⟨U, hU⟩ (fun _ _ => trivial)
  have : Algebra.EssFiniteType ℤ Γ(W, U) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothPointLifting.essFiniteType_int_of_finiteType_localization p
    (((ν ≫ sV).appLE ⊤ U (fun _ _ => trivial)).hom.comp (Scheme.ΓSpecIso (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p))).inv.hom)
    (hft.comp (RingHom.FiniteType.of_surjective _
      (Scheme.ΓSpecIso (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p))).commRingCatIsoToRingEquiv.symm.surjective))
  let q := (hU'.primeIdealOf ⟨w', hwU'⟩).asIdeal
  have hinj := hU.fromSpec.isOpenEmbedding.injective
  have hq : q.comap (algebraMap Γ(W, U) Γ(W', U')) = (IsLocalRing.maximalIdeal R).comap φ₀ := by
    have h0 : hU'.fromSpec.base (hU'.primeIdealOf ⟨w', hwU'⟩) = w' := hU'.fromSpec_primeIdealOf ⟨w', hwU'⟩
    have h1 : hU.fromSpec.base ((Spec.map (g.appLE U U' e)).base (hU'.primeIdealOf ⟨w', hwU'⟩)) =
        g.base (hU'.fromSpec.base (hU'.primeIdealOf ⟨w', hwU'⟩)) :=
      congrArg (fun h : Spec Γ(W', U') ⟶ W => h.base (hU'.primeIdealOf ⟨w', hwU'⟩))
        (IsAffineOpen.SpecMap_appLE_fromSpec g hU hU' e)
    have h2 : hU.fromSpec.base ((Spec.map (CommRingCat.ofHom φ₀)).base x₀) = P₀.base x₀ :=
      congrArg (fun h : Spec (CommRingCat.of R) ⟶ W => h.base x₀) hφ₀
    have h3 : hU.fromSpec.base ((Spec.map (g.appLE U U' e)).base (hU'.primeIdealOf ⟨w', hwU'⟩)) =
        hU.fromSpec.base ((Spec.map (CommRingCat.ofHom φ₀)).base x₀) := by
      rw [h1, h2, hw, h0, hw']
    exact congrArg PrimeSpectrum.asIdeal (hinj h3)
  obtain ⟨φ₁, h1, h2⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothPointLifting.exists_lift_with_kernel_of_smooth p hroot hind φ₀ q hq
  refine ⟨Spec.map (CommRingCat.ofHom φ₁) ≫ hU'.fromSpec, ?_, ?_⟩
  · have h4 : g.appLE U U' e ≫ CommRingCat.ofHom φ₁ = CommRingCat.ofHom φ₀ := by
      ext a
      exact RingHom.congr_fun h1 a
    rw [Category.assoc, ← IsAffineOpen.SpecMap_appLE_fromSpec g hU hU' e, ← Category.assoc, ← Spec.map_comp, h4,
      hφ₀]
  · intro x hx
    rw [hcl x hx]
    have h5 : (Spec.map (CommRingCat.ofHom φ₁)).base x₀ = hU'.primeIdealOf ⟨w', hwU'⟩ :=
      PrimeSpectrum.ext h2
    show hU'.fromSpec.base ((Spec.map (CommRingCat.ofHom φ₁)).base x₀) = w'
    rw [h5]
    exact hU'.fromSpec_primeIdealOf ⟨w', hwU'⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothPointLifting.ClosedPoints
