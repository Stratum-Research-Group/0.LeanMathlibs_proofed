import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionCompatibility.LocalWeights
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.LaurentCoactions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.WeightSpaces
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionCompatibility.TwistCoordinates
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionCompatibility.twist_coordinates_mul_eq_one : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorMk.{u} p (MvPolynomial.X 1) * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorMk p (MvPolynomial.X 2) = 1 := by
  rw [← map_mul, ← sub_eq_zero, ← map_one (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorMk.{u} p), ← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionCompatibility.localizedIntegers_ext {S : Type u} [CommRing S] (f g : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p →+* S) : f = g := by
  apply IsLocalization.ringHom_ext (_root_.Desingularization.LogResolution.ExistenceOfResolution.intPrimeToSubmonoid.{u} p)
  ext n
  obtain ⟨k⟩ := n
  have hk : (ULift.up k : ULift.{u} ℤ) = (k : ULift.{u} ℤ) := by ext; simp
  simp only [RingHom.comp_apply, hk, map_intCast]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionCompatibility.twistRing_ext {S : Type u} [CommRing S] (f g : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootTorsorRing.{u} p →+* S)
    (h0 : f (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorMk p (MvPolynomial.X 0)) = g (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorMk p (MvPolynomial.X 0)))
    (h1 : f (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorMk p (MvPolynomial.X 1)) = g (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorMk p (MvPolynomial.X 1))) : f = g := by
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro r
    exact congrArg (fun φ : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p →+* S => φ r)
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionCompatibility.localizedIntegers_ext ((f.comp (Ideal.Quotient.mk _)).comp MvPolynomial.C)
        ((g.comp (Ideal.Quotient.mk _)).comp MvPolynomial.C))
  · intro i
    change f (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorMk p (MvPolynomial.X i)) = g (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorMk p (MvPolynomial.X i))
    fin_cases i
    · exact h0
    · exact h1
    · have e := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionCompatibility.twist_coordinates_mul_eq_one (p := p)
      have ef := congrArg f e
      have eg := congrArg g e
      rw [map_mul, map_one] at ef eg
      change f (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorMk p (MvPolynomial.X 2)) = g (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorMk p (MvPolynomial.X 2))
      calc f (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorMk p (MvPolynomial.X 2)) = f (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorMk p (MvPolynomial.X 2)) *
            (g (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorMk p (MvPolynomial.X 1)) * g (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorMk p (MvPolynomial.X 2))) := by rw [eg, mul_one]
        _ = (f (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorMk p (MvPolynomial.X 1)) * f (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorMk p (MvPolynomial.X 2))) *
              g (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorMk p (MvPolynomial.X 2)) := by
          rw [h1]; ring
        _ = g (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorMk p (MvPolynomial.X 2)) := by rw [ef, one_mul]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionCompatibility.mapRingHom_single {R S : Type u} [CommRing R] [CommRing S] (ψ : R →+* S) (k : ℤ) (x : R) :
    AddMonoidAlgebra.mapRingHom ℤ ψ (AddMonoidAlgebra.single k x : LaurentPolynomial R) =
      AddMonoidAlgebra.single k (ψ x) := by
  refine LaurentPolynomial.ext fun m => ?_
  rw [AddMonoidAlgebra.coeff_mapRingHom, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.coeff_single_eq_ite, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.coeff_single_eq_ite]
  split_ifs <;> simp

end

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionCompatibility.coaction_map_of_weight {Nu Y : Scheme.{u}} (cN : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction Nu) (cY : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction Y) (U : Nu.affineOpens) (V : Y.affineOpens)
    (ψ : Γ(Nu, U.1) →+* Γ(Y, V.1)) (x : Γ(Nu, U.1)) (k : ℤ) (hx : x ∈ cN.weight U k) (hψx : ψ x ∈ cY.weight V k) :
    cY.coaction V (ψ x) = AddMonoidAlgebra.mapRingHom ℤ ψ (cN.coaction U x) := by
  rw [hψx, hx, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionCompatibility.mapRingHom_single]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionCompatibility.coaction_eq_of_pullback {E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p} {Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p} {q : Er.EE ⟶ E.EE}
    {t : Er.EE ⟶ Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootTorsorRing.{u} p))}
    (hP : IsPullback q t (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.paramToAffineLine E) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootPowerMap p Er.r0))
    {Nu Y : Scheme.{u}} (ν : Nu ⟶ Er.I.subscheme) (φ : Y ⟶ Nu)
    (O : Er.I.subscheme.Opens) [IsIso (ν ∣_ O)]
    (cN : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction Nu) (cY : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction Y) (U0 : E.EE.affineOpens)
    (U : Nu.affineOpens) (hUO : U.1 ≤ ν ⁻¹ᵁ O) (hU0 : U.1 ≤ (ν ≫ Er.I.subschemeι) ⁻¹ᵁ (q ⁻¹ᵁ U0.1))
    (V : Y.affineOpens) (hVU : V.1 ≤ φ ⁻¹ᵁ U.1)
    (hU0w : ∀ g : Γ(E.EE, U0.1), (ν ≫ Er.I.subschemeι ≫ q).appLE U0.1 U.1 hU0 g ∈ cN.weight U 0)
    (hU1w : (ν ≫ Er.I.subschemeι ≫ t).appLE ⊤ U.1 le_top (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorCoord p 0) ∈ cN.weight U 1)
    (hU2w : (ν ≫ Er.I.subschemeι ≫ t).appLE ⊤ U.1 le_top (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorCoord p 1) ∈ cN.weight U (-(Er.r0 : ℤ)))
    (hV0w : ∀ g : Γ(E.EE, U0.1), (φ ≫ ν ≫ Er.I.subschemeι ≫ q).appLE U0.1 V.1 (hVU.trans (fun x hx => hU0 hx)) g ∈ cY.weight V 0)
    (hV1w : (φ ≫ ν ≫ Er.I.subschemeι ≫ t).appLE ⊤ V.1 le_top (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorCoord p 0) ∈ cY.weight V 1)
    (hV2w : (φ ≫ ν ≫ Er.I.subschemeι ≫ t).appLE ⊤ V.1 le_top (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorCoord p 1) ∈ cY.weight V (-(Er.r0 : ℤ))) :
    (cY.coaction V).comp (φ.appLE U.1 V.1 hVU).hom =
      (AddMonoidAlgebra.mapRingHom ℤ (φ.appLE U.1 V.1 hVU).hom).comp (cN.coaction U) := by
  set ψ := (φ.appLE U.1 V.1 hVU).hom with hψ
  set α := (cY.coaction V).comp ψ with hα
  set β := (AddMonoidAlgebra.mapRingHom ℤ ψ).comp (cN.coaction U) with hβ
  have hcomp : ∀ {Z : Scheme.{u}} (f : Nu ⟶ Z) (W : Z.Opens) (h : U.1 ≤ f ⁻¹ᵁ W) (z : Γ(Z, W)),
      ψ (f.appLE W U.1 h z) = (φ ≫ f).appLE W V.1 (hVU.trans (fun x hx => h hx)) z := by
    intro Z f W h z
    rw [hψ, ← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE]
  have hUa : IsAffineOpen U.1 := U.2
  have hU0a : IsAffineOpen U0.1 := U0.2
  have hmain : Spec.map (CommRingCat.ofHom α) ≫ hUa.fromSpec ≫ ν ≫ Er.I.subschemeι =
      Spec.map (CommRingCat.ofHom β) ≫ hUa.fromSpec ≫ ν ≫ Er.I.subschemeι := by
    apply hP.hom_ext
    · have hU0' : U.1 ≤ (ν ≫ Er.I.subschemeι ≫ q) ⁻¹ᵁ U0.1 := hU0
      simp only [Category.assoc]
      rw [← IsAffineOpen.SpecMap_appLE_fromSpec (ν ≫ Er.I.subschemeι ≫ q) hU0a hUa hU0',
        ← Spec.map_comp_assoc, ← Spec.map_comp_assoc]
      congr 2
      refine CommRingCat.hom_ext (RingHom.ext fun g => ?_)
      change α ((ν ≫ Er.I.subschemeι ≫ q).appLE U0.1 U.1 hU0' g) =
        β ((ν ≫ Er.I.subschemeι ≫ q).appLE U0.1 U.1 hU0' g)
      exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionCompatibility.coaction_map_of_weight cN cY U V ψ _ 0 (hU0w g) (by rw [hcomp]; exact hV0w g)
    · have hUt : U.1 ≤ (ν ≫ Er.I.subschemeι ≫ t) ⁻¹ᵁ ⊤ := le_top
      simp only [Category.assoc]
      rw [← IsAffineOpen.SpecMap_appLE_fromSpec (ν ≫ Er.I.subschemeι ≫ t) (isAffineOpen_top _) hUa hUt,
        ← Spec.map_comp_assoc, ← Spec.map_comp_assoc]
      congr 2
      rw [← cancel_epi (Scheme.ΓSpecIso (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootTorsorRing.{u} p))).inv]
      ext1
      refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionCompatibility.twistRing_ext _ _ ?_ ?_
      · change α ((ν ≫ Er.I.subschemeι ≫ t).appLE ⊤ U.1 hUt (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorCoord p 0)) =
          β ((ν ≫ Er.I.subschemeι ≫ t).appLE ⊤ U.1 hUt (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorCoord p 0))
        exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionCompatibility.coaction_map_of_weight cN cY U V ψ _ 1 hU1w (by rw [hcomp]; exact hV1w)
      · change α ((ν ≫ Er.I.subschemeι ≫ t).appLE ⊤ U.1 hUt (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorCoord p 1)) =
          β ((ν ≫ Er.I.subschemeι ≫ t).appLE ⊤ U.1 hUt (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorCoord p 1))
        exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionCompatibility.coaction_map_of_weight cN cY U V ψ _ _ hU2w (by rw [hcomp]; exact hV2w)
  have hO' : Set.range hUa.fromSpec ⊆ Set.range (ν ⁻¹ᵁ O).ι := by
    rw [hUa.range_fromSpec, Scheme.Opens.range_ι]; exact fun x hx => hUO hx
  let F' := IsOpenImmersion.lift (ν ⁻¹ᵁ O).ι hUa.fromSpec hO'
  have hF' : F' ≫ (ν ⁻¹ᵁ O).ι = hUa.fromSpec := IsOpenImmersion.lift_fac _ _ _
  have hM : Mono ((ν ⁻¹ᵁ O).ι ≫ ν ≫ Er.I.subschemeι) := by
    rw [← Category.assoc, ← morphismRestrict_ι]; infer_instance
  have h2 : Spec.map (CommRingCat.ofHom α) ≫ F' = Spec.map (CommRingCat.ofHom β) ≫ F' := by
    rw [← cancel_mono ((ν ⁻¹ᵁ O).ι ≫ ν ≫ Er.I.subschemeι)]
    rw [← hF'] at hmain
    simpa only [Category.assoc] using hmain
  have h3 : Spec.map (CommRingCat.ofHom α) = Spec.map (CommRingCat.ofHom β) := by
    rw [← cancel_mono hUa.fromSpec, ← hF', reassoc_of% h2]
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective h3)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionCompatibility.TwistCoordinates
