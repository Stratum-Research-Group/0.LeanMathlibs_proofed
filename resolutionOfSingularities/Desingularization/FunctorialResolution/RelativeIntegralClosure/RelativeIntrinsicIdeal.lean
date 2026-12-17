import Desingularization.FunctorialResolution.RelativeIntegralClosure.PreservationOnCharts
import Desingularization.FunctorialResolution.IntegralClosureOfIdeals.IntrinsicIdeal
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Desingularization.FunctorialResolution.Ingredients Desingularization.FunctorialResolution.IntegralClosureOfIdeals

namespace Desingularization.FunctorialResolution.RelativeIntegralClosure

def relativeIntrinsicIdeal {A : Type u} [CommRing A] (I₀ K Lb : Ideal A) (s d : ℕ) : Ideal A :=
  Ideal.comap (algebraMap A (integralClosure A (FractionRing A)))
    ((I₀.map (algebraMap A (integralClosure A (FractionRing A)))) ^ s *
      Ideal.span (integralClosureSet (((K.map (algebraMap A (integralClosure A (FractionRing A)))).colon
        ((Lb.map (algebraMap A (integralClosure A (FractionRing A))) :
          Ideal (integralClosure A (FractionRing A))) : Set (integralClosure A (FractionRing A)))) ^ d)))

theorem coe_relativeIntrinsicIdeal {A : Type u} [CommRing A] (I₀ K Lb : Ideal A) (s d : ℕ) :
    (relativeIntrinsicIdeal I₀ K Lb s d : Set A) = powMulIntegralClosureColonPowPreimage I₀ K Lb s d := rfl

theorem isRelativeIntrinsicIdeal_comap_of {X Y : Scheme.{u}} (g : Y ⟶ X) [IsLocallyNoetherian Y] [IsReduced Y]
    (W : X.affineOpens → Y.Opens) (hW : ∀ U, W U ≤ g ⁻¹ᵁ U) (hWa : ∀ U, IsAffineOpen (W U))
    (hcov : ∀ y : Y, ∃ U : X.affineOpens, y ∈ W U)
    (hRL : ∀ U : X.affineOpens, PreservesIntegralClosure (g.appLE (U : X.Opens) (W U) (hW U)).hom)
    (J I₀ K Lb : X.IdealSheafData) (s d : ℕ) (hJ : IsPowMulIntegralClosureColonPow J I₀ K Lb s d) :
    IsPowMulIntegralClosureColonPow (J.comap g) (I₀.comap g) (K.comap g) (Lb.comap g) s d := by
  classical
  let P : ∀ V : Y.affineOpens, Ideal Γ(Y, V) := fun V =>
    relativeIntrinsicIdeal ((I₀.comap g).ideal V) ((K.comap g).ideal V) ((Lb.comap g).ideal V) s d
  have hloc : ∀ (V : Y.affineOpens) (f : Γ(Y, V)),
      Ideal.map (Y.presheaf.map (homOfLE (Y.basicOpen_le f)).op).hom (P V) = P (Y.affineBasicOpen f) := by
    intro V f
    have : IsNoetherianRing Γ(Y, V) := IsLocallyNoetherian.component_noetherian V
    let _ : Algebra Γ(Y, V) Γ(Y, Y.basicOpen f) := (Y.presheaf.map (homOfLE (Y.basicOpen_le f)).op).hom.toAlgebra
    have : IsLocalization.Away f Γ(Y, Y.basicOpen f) := V.2.isLocalization_basicOpen f
    have hP := preservesIntegralClosure_localization (A := Γ(Y, V)) (B := Γ(Y, Y.basicOpen f))
      (Submonoid.powers f) ((I₀.comap g).ideal V) ((K.comap g).ideal V) ((Lb.comap g).ideal V) s d
    apply SetLike.coe_injective
    show _ = powMulIntegralClosureColonPowPreimage ((I₀.comap g).ideal (Y.affineBasicOpen f))
      ((K.comap g).ideal (Y.affineBasicOpen f)) ((Lb.comap g).ideal (Y.affineBasicOpen f)) s d
    rw [← (I₀.comap g).map_ideal_basicOpen V f, ← (K.comap g).map_ideal_basicOpen V f,
      ← (Lb.comap g).map_ideal_basicOpen V f]
    exact hP.symm
  let B : Y.IdealSheafData := Scheme.IdealSheafData.mk P hloc (⋂ U : Y.affineOpens, Y.zeroLocus (P U : Set Γ(Y, U)))
  have hsup : ⨆ U : X.affineOpens, ((⟨W U, hWa U⟩ : Y.affineOpens) : Y.Opens) = ⊤ := by
    refine eq_top_iff.mpr fun y _ => ?_
    obtain ⟨U, hU⟩ := hcov y
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨U, hU⟩
  have hA : J.comap g = B := by
    refine Scheme.IdealSheafData.ext_of_iSup_eq_top (fun U : X.affineOpens => (⟨W U, hWa U⟩ : Y.affineOpens))
      hsup fun U => ?_
    apply SetLike.coe_injective
    show _ = powMulIntegralClosureColonPowPreimage ((I₀.comap g).ideal ⟨W U, hWa U⟩)
      ((K.comap g).ideal ⟨W U, hWa U⟩) ((Lb.comap g).ideal ⟨W U, hWa U⟩) s d
    rw [Scheme.IdealSheafData.comap_ideal_eq_map_appLE J g U ⟨W U, hWa U⟩ (hW U),
      Scheme.IdealSheafData.comap_ideal_eq_map_appLE I₀ g U ⟨W U, hWa U⟩ (hW U),
      Scheme.IdealSheafData.comap_ideal_eq_map_appLE K g U ⟨W U, hWa U⟩ (hW U),
      Scheme.IdealSheafData.comap_ideal_eq_map_appLE Lb g U ⟨W U, hWa U⟩ (hW U),
      hRL U (I₀.ideal U) (K.ideal U) (Lb.ideal U) s d, ← hJ U]
    rfl
  intro V
  exact congrArg SetLike.coe (congrFun (congrArg Scheme.IdealSheafData.ideal hA) V)

end Desingularization.FunctorialResolution.RelativeIntegralClosure

namespace Desingularization.FunctorialResolution

open Desingularization.FunctorialResolution.IntegralClosureOfIdeals Desingularization.FunctorialResolution.RelativeIntegralClosure

private lemma isLocallyNoetherian_localScheme' {k : Type u} [Field k] {j : ℕ} (R : FunctorialBlowupTower k j)
    (V : Desingularization.Functorial.Variety k) (ξ : V.scheme) : IsLocallyNoetherian (R.localScheme V ξ) := by
  have := SmoothBaseChangeOfTower.variety_noetherian V
  have := SmoothBaseChangeOfTower.tower_proper R V
  unfold FunctorialBlowupTower.localScheme
  infer_instance

private lemma isReduced_pullback_fromSpecStalk' {X Y : Scheme.{u}} (f : X ⟶ Y) (y : Y) [IsReduced X] :
    IsReduced (pullback f (Y.fromSpecStalk y)) := by
  have h : ∀ x : ↥(pullback f (Y.fromSpecStalk y)),
      _root_.IsReduced ((pullback f (Y.fromSpecStalk y)).presheaf.stalk x) := by
    intro x
    let φ := (pullback.fst f (Y.fromSpecStalk y)).stalkMap x
    have hs : Function.Surjective φ.hom :=
      SurjectiveOnStalks.stalkMap_surjective (pullback.fst f (Y.fromSpecStalk y)) x
    have hi : Function.Injective φ.hom := by
      let _ := φ.hom.toAlgebra
      have : Module.Flat _ _ := Flat.stalkMap (pullback.fst f (Y.fromSpecStalk y)) x
      have : IsLocalHom (algebraMap (X.presheaf.stalk ((pullback.fst f (Y.fromSpecStalk y)) x))
          ((pullback f (Y.fromSpecStalk y)).presheaf.stalk x)) := by
        show IsLocalHom φ.hom
        infer_instance
      have := Module.FaithfullyFlat.of_flat_of_isLocalHom (A := X.presheaf.stalk ((pullback.fst f (Y.fromSpecStalk y)) x))
        (B := (pullback f (Y.fromSpecStalk y)).presheaf.stalk x)
      exact RingHom.FaithfullyFlat.injective this
    have := isReduced_stalk_of_isReduced X ((pullback.fst f (Y.fromSpecStalk y)) x)
    let e := RingEquiv.ofBijective φ.hom ⟨hi, hs⟩
    exact isReduced_of_injective e.symm e.symm.injective
  exact isReduced_of_isReduced_stalk _

private lemma isReduced_localScheme' {k : Type u} [Field k] {j : ℕ} (R : FunctorialBlowupTower k j)
    (V : Desingularization.Functorial.Variety k) (ξ : V.scheme) : IsReduced (R.localScheme V ξ) := by
  have := SmoothBaseChangeOfTower.tower_reduced R V
  exact isReduced_pullback_fromSpecStalk' _ ξ

theorem integral_closure_relative_localization : Desingularization.FunctorialResolution.Ingredients.PowMulIntegralClosureColonPowStableUnderLocalization.{u} := by
  intro k _ j R W Y w y a ha J I₀ K Lb s d hJ
  subst ha
  rw [FunctorialBlowupTower.localMapAt_eq_localMap]
  have := a.smooth
  have := isLocallyNoetherian_localScheme' R Y y
  have := isReduced_localScheme' R Y y
  have := isLocallyNoetherian_localScheme' R W (a.f y)
  have := isReduced_localScheme' R W (a.f y)
  have := FunctorialBlowupTower.isAffineHom_localMap R a y
  have hpb := FunctorialBlowupTower.localMap_isPullback R a y
  have hes := IntegralClosureOfIdeals.isEssentiallySmooth_specMap_appLE (a.f.stalkMap y)
    (IntegralClosureOfIdeals.isEssentiallySmooth_stalkMap a.f y) (by simp)
  refine RelativeIntegralClosure.isRelativeIntrinsicIdeal_comap_of (R.localSchemeMap a y)
    (fun U => R.localSchemeMap a y ⁻¹ᵁ (U : Scheme.Opens _)) (fun U => le_rfl)
    (fun U => U.2.preimage (R.localSchemeMap a y)) ?_ ?_ J I₀ K Lb s d hJ
  · intro x
    obtain ⟨U', hU', hxU', -⟩ := (TopologicalSpace.Opens.isBasis_iff_nbhd.mp (Scheme.isBasis_affineOpens _))
      (show R.localSchemeMap a y x ∈ (⊤ : Scheme.Opens _) from trivial)
    exact ⟨⟨U', hU'⟩, hxU'⟩
  · intro U
    have : IsNoetherianRing Γ(R.localScheme W (a.f y), (U : Scheme.Opens _)) :=
      IsLocallyNoetherian.component_noetherian U
    exact preservesIntegralClosure_appLE_congr _ _ (by simp) _ _
      (preservesIntegralClosure_appLE_of_isPullback hpb U hes)

end Desingularization.FunctorialResolution
