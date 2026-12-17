import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.FormallyEtaleLocalizationLift
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.GlobalSections
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.NodeRing
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.NodeRingMaps
open MvPolynomial

universe u

section

variable {p : ℕ} [Fact p.Prime] {R : ℕ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.nodeRing_ringHom_eq_of_gen_eq {A S : Type u} [CommRing A] [CommRing S] (g : A →+* S) (ψa : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.NodeRing.{u} p R →+* A)
    (f a b : Fin R → A) (hb : ∀ i, IsUnit (g (b i))) (φ₁ φ₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.NodeRing.{u} p R →+* S)
    (h₁ : ∀ i, φ₁ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.nodeRingGen (Sum.inl i)) * g (b i) = g (f i) * g (b i) + g (a i))
    (h₂ : ∀ i, φ₂ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.nodeRingGen (Sum.inl i)) * g (b i) = g (f i) * g (b i) + g (a i))
    (k₁ : ∀ k, φ₁ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.nodeRingGen (Sum.inr k)) = g (ψa (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.nodeRingGen (Sum.inr k))))
    (k₂ : ∀ k, φ₂ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.nodeRingGen (Sum.inr k)) = g (ψa (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.nodeRingGen (Sum.inr k)))) : φ₁ = φ₂ := by
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.nodeRing_ringHom_ext
  rintro (i | k)
  · exact (hb i).mul_left_inj.mp ((h₁ i).trans (h₂ i).symm)
  · exact (k₁ k).trans (k₂ k).symm

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.nodeRingMap {A B : Type u} [CommRing A] [CommRing B] (g : A →+* B) (ψa : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.NodeRing.{u} p R →+* A)
    (v : Fin R → B) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.NodeRing.{u} p R →+* B :=
  (eval₂Hom ((g.comp ψa).comp ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.nodeRingEquivMvPolynomial.{u} p R).symm.toRingHom.comp C)) v).comp
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.nodeRingEquivMvPolynomial.{u} p R).toRingHom

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.nodeRingMap_inl {A B : Type u} [CommRing A] [CommRing B] (g : A →+* B) (ψa : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.NodeRing.{u} p R →+* A)
    (v : Fin R → B) (i : Fin R) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.nodeRingMap g ψa v (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.nodeRingGen (Sum.inl i)) = v i := by
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.nodeRingMap, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.nodeRingEquivMvPolynomial_inl]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.nodeRingMap_inr {A B : Type u} [CommRing A] [CommRing B] (g : A →+* B) (ψa : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.NodeRing.{u} p R →+* A)
    (v : Fin R → B) (k : Fin 2) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.nodeRingMap g ψa v (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.nodeRingGen (Sum.inr k)) = g (ψa (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.nodeRingGen (Sum.inr k))) := by
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.nodeRingMap, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.nodeRingEquivMvPolynomial_inr, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.nodeRingEquivMvPolynomial_symm_C]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.NodeRingMaps
