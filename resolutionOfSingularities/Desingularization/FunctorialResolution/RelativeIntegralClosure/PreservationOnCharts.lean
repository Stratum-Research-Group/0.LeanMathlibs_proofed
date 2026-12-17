import Desingularization.FunctorialResolution.RelativeIntegralClosure.Preservation
import Desingularization.FunctorialResolution.IntegralClosureOfIdeals.AwayCover
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
universe u

open AlgebraicGeometry CategoryTheory TensorProduct

namespace Desingularization.FunctorialResolution.RelativeIntegralClosure

theorem preservesIntegralClosure_of_isPushout {R T A S : Type u} [CommRing R] [CommRing T] [CommRing A] [CommRing S]
    [Algebra R T] [Algebra R A] [Algebra A S] [Algebra T S] [Algebra R S]
    [IsScalarTower R A S] [IsScalarTower R T S] [Algebra.IsPushout R T A S] [IsNoetherianRing A]
    [IsReduced A] (H : Desingularization.FunctorialResolution.IntegralClosureOfIdeals.IsEssentiallySmooth (algebraMap R T)) : PreservesIntegralClosure (algebraMap A S) := by
  obtain ⟨C, _, g, h, M, hg, hM, hc⟩ := H
  let : Algebra R C := g.toAlgebra
  let : Algebra C T := h.toAlgebra
  have : Algebra.Smooth R C := hg
  have : IsLocalization M T := hM
  have : IsScalarTower R C T := IsScalarTower.of_algebraMap_eq' hc.symm
  let : Algebra C S := ((algebraMap T S).comp (algebraMap C T)).toAlgebra
  have : IsScalarTower C T S := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower R C S := IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply R T S, IsScalarTower.algebraMap_apply R C T]
    rfl
  let : Algebra C (A ⊗[R] C) := Algebra.TensorProduct.rightAlgebra
  have : IsScalarTower R C (A ⊗[R] C) := Algebra.TensorProduct.right_isScalarTower
  have : Algebra.IsPushout R C A (A ⊗[R] C) := Algebra.IsPushout.symm inferInstance
  let φ : A ⊗[R] C →ₐ[A] S :=
    Algebra.TensorProduct.lift (Algebra.ofId A S) (IsScalarTower.toAlgHom R C S) fun _ _ => Commute.all _ _
  let : Algebra (A ⊗[R] C) S := φ.toRingHom.toAlgebra
  have : IsScalarTower A (A ⊗[R] C) S := IsScalarTower.of_algebraMap_eq fun x => (φ.commutes x).symm
  have : IsScalarTower C (A ⊗[R] C) S := IsScalarTower.of_algebraMap_eq fun x => by
    change algebraMap C S x = φ (1 ⊗ₜ x)
    simp [φ, Algebra.TensorProduct.lift_tmul]
  have : IsScalarTower R (A ⊗[R] C) S := IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply R A (A ⊗[R] C), ← IsScalarTower.algebraMap_apply A (A ⊗[R] C) S,
      ← IsScalarTower.algebraMap_apply R A S]
  have : Algebra.IsPushout C T (A ⊗[R] C) S :=
    (Algebra.IsPushout.comp_iff R C A (S' := A ⊗[R] C) (T := T) (T' := S)).mp inferInstance
  have : Algebra.IsPushout C (A ⊗[R] C) T S := Algebra.IsPushout.symm inferInstance
  have : IsLocalization (Algebra.algebraMapSubmonoid (A ⊗[R] C) M) S :=
    (Algebra.isLocalization_iff_isPushout M T).mpr inferInstance
  have : IsNoetherianRing (A ⊗[R] C) := Algebra.FiniteType.isNoetherianRing A (A ⊗[R] C)
  have : IsReduced (A ⊗[R] C) :=
    Desingularization.FunctorialResolution.ReducednessUnderSmoothMaps.isReduced_of_smooth (A := A)
  have h₁ : PreservesIntegralClosure (algebraMap A (A ⊗[R] C)) := preservesIntegralClosure_of_smooth
  have h₂ : PreservesIntegralClosure (algebraMap (A ⊗[R] C) S) :=
    preservesIntegralClosure_localization (Algebra.algebraMapSubmonoid (A ⊗[R] C) M)
  rw [IsScalarTower.algebraMap_eq A (A ⊗[R] C) S]
  exact h₁.comp h₂

theorem preservesIntegralClosure_appLE_of_isPullback {X Y S T : Scheme.{u}} {f : T ⟶ S} {g : Y ⟶ X} {iX : X ⟶ S}
    {iY : Y ⟶ T} (H : IsPullback g iY iX f) [IsAffine S] [IsAffine T] (U : X.affineOpens)
    [IsNoetherianRing Γ(X, U)] [IsReduced Γ(X, U)]
    (hf : Desingularization.FunctorialResolution.IntegralClosureOfIdeals.IsEssentiallySmooth (f.appLE ⊤ ⊤ (by simp)).hom) :
    PreservesIntegralClosure (g.appLE U (g ⁻¹ᵁ U ⊓ iY ⁻¹ᵁ ⊤) inf_le_left).hom := by
  have hV : g ⁻¹ᵁ (U : X.Opens) ⊓ iY ⁻¹ᵁ ⊤ = g ⁻¹ᵁ (U : X.Opens) := by simp
  refine (Scheme.Hom.appLE_congr g inf_le_left (rfl : (U : X.Opens) = U) hV
    (fun φ => PreservesIntegralClosure φ.hom)).mpr ?_
  have : IsAffine (U : X.Opens).toScheme := U.2
  have H₁ : IsPullback (g ∣_ (U : X.Opens)) ((g ⁻¹ᵁ (U : X.Opens)).ι ≫ iY)
      ((U : X.Opens).ι ≫ iX) f :=
    (isPullback_morphismRestrict g (U : X.Opens)).paste_vert H
  have H₂ : IsPushout (f.appLE ⊤ ⊤ (by simp)) (iX.appLE ⊤ (U : X.Opens) (by simp))
      (iY.appLE ⊤ (g ⁻¹ᵁ (U : X.Opens)) (by simp)) (g.appLE (U : X.Opens) (g ⁻¹ᵁ (U : X.Opens)) le_rfl) := by
    refine (isPushout_appTop_of_isPullback H₁).flip.of_iso' (Iso.refl _) (Iso.refl _)
      (asIso ((U : X.Opens).ι.appLE (U : X.Opens) ⊤ (U : X.Opens).ι_preimage_self.ge))
      (asIso ((g ⁻¹ᵁ (U : X.Opens)).ι.appLE (g ⁻¹ᵁ (U : X.Opens)) ⊤
        (g ⁻¹ᵁ (U : X.Opens)).ι_preimage_self.ge)) ?_ ?_ ?_ ?_
    all_goals
      simp only [Iso.refl_hom, asIso_hom, Category.id_comp, Category.comp_id, Scheme.Hom.appTop,
        Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE, Scheme.Hom.preimage_top]
    · exact (Scheme.Hom.appLE_comp_appLE (U : X.Opens).ι iX ⊤ (U : X.Opens) ⊤ _ _).symm
    · exact (Scheme.Hom.appLE_comp_appLE (g ⁻¹ᵁ (U : X.Opens)).ι iY ⊤ (g ⁻¹ᵁ (U : X.Opens)) ⊤ _ _).symm
    · refine (Scheme.Hom.appLE_comp_appLE (g ∣_ (U : X.Opens)) (U : X.Opens).ι (U : X.Opens) ⊤ ⊤ _ _).trans ?_
      congr 1
      exact morphismRestrict_ι g _
  let : Algebra Γ(S, ⊤) Γ(T, ⊤) := (f.appLE ⊤ ⊤ (by simp)).hom.toAlgebra
  let : Algebra Γ(S, ⊤) Γ(X, U) := (iX.appLE ⊤ (U : X.Opens) (by simp)).hom.toAlgebra
  let : Algebra Γ(X, U) Γ(Y, g ⁻¹ᵁ (U : X.Opens)) :=
    (g.appLE (U : X.Opens) (g ⁻¹ᵁ (U : X.Opens)) le_rfl).hom.toAlgebra
  let : Algebra Γ(T, ⊤) Γ(Y, g ⁻¹ᵁ (U : X.Opens)) :=
    (iY.appLE ⊤ (g ⁻¹ᵁ (U : X.Opens)) (by simp)).hom.toAlgebra
  let : Algebra Γ(S, ⊤) Γ(Y, g ⁻¹ᵁ (U : X.Opens)) :=
    (iX.appLE ⊤ (U : X.Opens) (by simp) ≫ g.appLE (U : X.Opens) (g ⁻¹ᵁ (U : X.Opens)) le_rfl).hom.toAlgebra
  have : IsScalarTower Γ(S, ⊤) Γ(X, U) Γ(Y, g ⁻¹ᵁ (U : X.Opens)) := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower Γ(S, ⊤) Γ(T, ⊤) Γ(Y, g ⁻¹ᵁ (U : X.Opens)) :=
    IsScalarTower.of_algebraMap_eq' (congrArg CommRingCat.Hom.hom H₂.w).symm
  have : Algebra.IsPushout Γ(S, ⊤) Γ(T, ⊤) Γ(X, U) Γ(Y, g ⁻¹ᵁ (U : X.Opens)) :=
    CommRingCat.isPushout_iff_isPushout.mp H₂
  exact preservesIntegralClosure_of_isPushout (R := Γ(S, ⊤)) (T := Γ(T, ⊤)) (A := Γ(X, U))
    (S := Γ(Y, g ⁻¹ᵁ (U : X.Opens))) hf

theorem preservesIntegralClosure_appLE_basicOpen {X Y : Scheme.{u}} (g : Y ⟶ X) (U : X.Opens) {V : Y.Opens} (hV : IsAffineOpen V)
    (e : V ≤ g ⁻¹ᵁ U) [IsNoetherianRing Γ(Y, V)] [IsReduced Γ(Y, V)] (h : Γ(Y, V))
    (H : PreservesIntegralClosure (g.appLE U V e).hom) :
    PreservesIntegralClosure (g.appLE U (Y.basicOpen h) ((Y.basicOpen_le h).trans e)).hom := by
  have : IsLocalization.Away h Γ(Y, Y.basicOpen h) := hV.isLocalization_basicOpen h
  have hl : PreservesIntegralClosure (algebraMap Γ(Y, V) Γ(Y, Y.basicOpen h)) :=
    preservesIntegralClosure_localization (Submonoid.powers h)
  have hc : g.appLE U (Y.basicOpen h) ((Y.basicOpen_le h).trans e) =
      g.appLE U V e ≫ Y.presheaf.map (homOfLE (Y.basicOpen_le h)).op := by
    rw [Scheme.Hom.appLE_map]
  rw [hc, CommRingCat.hom_comp]
  exact PreservesIntegralClosure.comp H hl

theorem preservesIntegralClosure_appLE_congr {X Y : Scheme.{u}} (g : Y ⟶ X) (U : X.Opens) {V₁ V₂ : Y.Opens} (hV : V₁ = V₂)
    (e₁ : V₁ ≤ g ⁻¹ᵁ U) (e₂ : V₂ ≤ g ⁻¹ᵁ U) (H : PreservesIntegralClosure (g.appLE U V₂ e₂).hom) :
    PreservesIntegralClosure (g.appLE U V₁ e₁).hom := by
  subst hV
  exact H

end Desingularization.FunctorialResolution.RelativeIntegralClosure
