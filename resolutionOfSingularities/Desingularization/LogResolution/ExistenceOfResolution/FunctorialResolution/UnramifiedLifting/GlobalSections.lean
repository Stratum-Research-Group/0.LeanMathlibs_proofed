import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.NodeRing
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.GlobalSections
open AlgebraicGeometry CategoryTheory MvPolynomial

universe u

section

variable {p : ℕ} [Fact p.Prime] {R : ℕ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.intLocalizationAtPrime_ringHom_ext {S : Type*} [Ring S] (f g : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p →+* S) : f = g :=
  IsLocalization.ringHom_ext (_root_.Desingularization.LogResolution.ExistenceOfResolution.intPrimeToSubmonoid.{u} p) (RingHom.ext fun n => by
    obtain ⟨k⟩ := n
    rw [show (ULift.up k : ULift ℤ) = (k : ULift ℤ) from by ext; simp, map_intCast, map_intCast])

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.nodeRing_ringHom_ext {S : Type*} [CommRing S] (f g : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.NodeRing.{u} p R →+* S)
    (h : ∀ j, f (Ideal.Quotient.mk _ (X j)) = g (Ideal.Quotient.mk _ (X j))) : f = g := by
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro r
    exact congrArg (fun φ : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p →+* S => φ r)
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.intLocalizationAtPrime_ringHom_ext ((f.comp (Ideal.Quotient.mk _)).comp C) ((g.comp (Ideal.Quotient.mk _)).comp C))
  · exact h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.nodeBaseRing_ringHom_ext {S : Type*} [CommRing S] (f g : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.NodeBaseRing.{u} p →+* S)
    (h : ∀ k, f (Ideal.Quotient.mk _ (X k)) = g (Ideal.Quotient.mk _ (X k))) : f = g := by
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro r
    exact congrArg (fun φ : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p →+* S => φ r)
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.intLocalizationAtPrime_ringHom_ext ((f.comp (Ideal.Quotient.mk _)).comp C) ((g.comp (Ideal.Quotient.mk _)).comp C))
  · exact h

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.toGlobalSections {T : Scheme.{u}} (f : T ⟶ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.{u} p R) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.NodeRing.{u} p R →+* Γ(T, ⊤) :=
  f.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.NodeRing.{u} p R))).inv.hom

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.toGlobalSections_coord {T : Scheme.{u}} (f : T ⟶ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.{u} p R) (k : Fin 2) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.toGlobalSections f (Ideal.Quotient.mk _ (X (Sum.inr k))) = f.appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.coord p R k) := rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.toGlobalSections_comp {T Y : Scheme.{u}} (m : T ⟶ Y) (f : Y ⟶ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.{u} p R) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.toGlobalSections (m ≫ f) = m.appTop.hom.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.toGlobalSections f) := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.toGlobalSections; rw [Scheme.Hom.comp_appTop]; rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.etale_toGlobalSections {T : Scheme.{u}} [IsAffine T] (f : T ⟶ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.{u} p R) [Etale f] :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.toGlobalSections f).Etale := by
  have h : (f.appTop.hom).Etale := (HasRingHomProperty.iff_of_isAffine (P := @Etale)).mp inferInstance
  exact RingHom.Etale.respectsIso.2 _
    (Scheme.ΓSpecIso (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.NodeRing.{u} p R))).symm.commRingCatIsoToRingEquiv h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.formallyUnramified_toGlobalSections {T : Scheme.{u}} [IsAffine T] (f : T ⟶ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.{u} p R)
    [FormallyUnramified f] : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.toGlobalSections f).FormallyUnramified := by
  have h : (f.appTop.hom).FormallyUnramified :=
    (HasRingHomProperty.iff_of_isAffine (P := @FormallyUnramified)).mp inferInstance
  exact RingHom.FormallyUnramified.respectsIso.2 _
    (Scheme.ΓSpecIso (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.NodeRing.{u} p R))).symm.commRingCatIsoToRingEquiv h

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.GlobalSections
