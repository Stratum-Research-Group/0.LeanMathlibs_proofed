import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.TorsorRingLifts
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.localizationInt_ringHom_ext {R : Type*} [Semiring R] (f g : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p →+* R) : f = g := by
  apply IsLocalization.ringHom_ext (_root_.Desingularization.LogResolution.ExistenceOfResolution.intPrimeToSubmonoid.{u} p)
  have h : ∀ h' : ULift.{u} ℤ →+* R, h' = (h'.comp (ULift.ringEquiv (R := ℤ)).symm.toRingHom).comp
      (ULift.ringEquiv (R := ℤ)).toRingHom := fun h' => by
    ext x; simp only [RingHom.coe_comp, Function.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      RingEquiv.symm_apply_apply]
  rw [h (f.comp _), h (g.comp _), RingHom.ext_int ((f.comp _).comp _) ((g.comp _).comp _)]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootTorsorMk_unit_mul_inv : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorMk.{u} p (MvPolynomial.X 1) * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorMk p (MvPolynomial.X 2) = 1 := by
  rw [← map_mul, ← map_one (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorMk.{u} p)]
  exact Ideal.Quotient.eq.mpr (Ideal.subset_span rfl)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.torsorRingLift {R : Type u} [CommRing R] (φ : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p →+* R) (a0 : R) (a1 : Rˣ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootTorsorRing.{u} p →+* R :=
  Ideal.Quotient.lift _ (MvPolynomial.eval₂Hom φ ![a0, (a1 : R), ((a1⁻¹ : Rˣ) : R)]) (by
    intro x hx
    rw [Ideal.mem_span_singleton] at hx
    obtain ⟨c, rfl⟩ := hx
    simp)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.torsorRingLift_X {R : Type u} [CommRing R] (φ : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p →+* R) (a0 : R) (a1 : Rˣ) (i : Fin 3) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.torsorRingLift φ a0 a1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorMk p (MvPolynomial.X i)) = ![a0, (a1 : R), ((a1⁻¹ : Rˣ) : R)] i := by
  change MvPolynomial.eval₂ φ _ (MvPolynomial.X i) = _
  rw [MvPolynomial.eval₂_X]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.torsorRing_ringHom_ext {R : Type*} [CommRing R] (ψ₁ ψ₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootTorsorRing.{u} p →+* R)
    (h0 : ψ₁ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorMk p (MvPolynomial.X 0)) = ψ₂ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorMk p (MvPolynomial.X 0)))
    (h1 : ψ₁ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorMk p (MvPolynomial.X 1)) = ψ₂ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorMk p (MvPolynomial.X 1))) : ψ₁ = ψ₂ := by
  have h2 : ψ₁ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorMk p (MvPolynomial.X 2)) = ψ₂ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorMk p (MvPolynomial.X 2)) := by
    have e1 : ψ₁ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorMk p (MvPolynomial.X 1)) * ψ₁ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorMk p (MvPolynomial.X 2)) = 1 := by
      rw [← map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootTorsorMk_unit_mul_inv, map_one]
    have e2 : ψ₂ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorMk p (MvPolynomial.X 1)) * ψ₂ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorMk p (MvPolynomial.X 2)) = 1 := by
      rw [← map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootTorsorMk_unit_mul_inv, map_one]
    rw [h1] at e1
    calc ψ₁ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorMk p (MvPolynomial.X 2)) = ψ₁ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorMk p (MvPolynomial.X 2)) *
          (ψ₂ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorMk p (MvPolynomial.X 1)) * ψ₂ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorMk p (MvPolynomial.X 2))) := by rw [e2, mul_one]
      _ = (ψ₂ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorMk p (MvPolynomial.X 1)) * ψ₁ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorMk p (MvPolynomial.X 2))) * ψ₂ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorMk p (MvPolynomial.X 2)) := by ring
      _ = _ := by rw [e1, one_mul]
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro r
    exact DFunLike.congr_fun (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.localizationInt_ringHom_ext ((ψ₁.comp (Ideal.Quotient.mk _)).comp MvPolynomial.C)
      ((ψ₂.comp (Ideal.Quotient.mk _)).comp MvPolynomial.C)) r
  · intro i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.globalSections_spec_map_specGlobalSectionsIso_inv {A B : CommRingCat.{u}} (ψ : A ⟶ B) (a : A) :
    (Spec.map ψ).appTop ((Scheme.ΓSpecIso A).inv a) = (Scheme.ΓSpecIso B).inv (ψ a) := by
  have h1 := congrArg (fun f => f.hom a) (Scheme.ΓSpecIso_inv_naturality ψ)
  simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] at h1
  exact h1.symm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.globalSections_toSpecΓ_comp_spec_map {Z : Scheme.{u}} {A : CommRingCat.{u}} (ψ : A ⟶ Γ(Z, ⊤)) (a : A) :
    (Z.toSpecΓ ≫ Spec.map ψ).appTop ((Scheme.ΓSpecIso A).inv a) = ψ a := by
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.globalSections_spec_map_specGlobalSectionsIso_inv, Scheme.toSpecΓ_appTop]
  exact (Scheme.ΓSpecIso Γ(Z, ⊤)).inv_hom_id_apply (ψ a)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.globalSectionsHom {Z : Scheme.{u}} {A : CommRingCat.{u}} (g : Z ⟶ Spec A) : A →+* Γ(Z, ⊤) :=
  ((Scheme.ΓSpecIso A).inv ≫ g.appTop).hom

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.globalSectionsHom_apply {Z : Scheme.{u}} {A : CommRingCat.{u}} (g : Z ⟶ Spec A) (a : A) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.globalSectionsHom g a = g.appTop ((Scheme.ΓSpecIso A).inv a) := rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.spec_hom_ext {Z : Scheme.{u}} {A : CommRingCat.{u}} {g₁ g₂ : Z ⟶ Spec A} (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.globalSectionsHom g₁ = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.globalSectionsHom g₂) : g₁ = g₂ := by
  apply ext_of_isAffine
  have : (Scheme.ΓSpecIso A).inv ≫ g₁.appTop = (Scheme.ΓSpecIso A).inv ≫ g₂.appTop := by
    ext1; exact h
  exact (cancel_epi _).mp this

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.torsorMorphism (Z : Scheme.{u}) (φ : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p →+* Γ(Z, ⊤)) (a0 : Γ(Z, ⊤)) (a1 : Γ(Z, ⊤)ˣ) :
    Z ⟶ Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootTorsorRing.{u} p)) :=
  Z.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.torsorRingLift φ a0 a1))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.torsorMorphism_rootCoord (Z : Scheme.{u}) (φ : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p →+* Γ(Z, ⊤)) (a0 : Γ(Z, ⊤)) (a1 : Γ(Z, ⊤)ˣ) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.torsorMorphism Z φ a0 a1).appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorCoord p 0) = a0 := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.torsorMorphism, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorCoord, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.globalSections_toSpecΓ_comp_spec_map]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.torsorRingLift_X φ a0 a1 0

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.torsorMorphism_unitCoord (Z : Scheme.{u}) (φ : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p →+* Γ(Z, ⊤)) (a0 : Γ(Z, ⊤)) (a1 : Γ(Z, ⊤)ˣ) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.torsorMorphism Z φ a0 a1).appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorCoord p 1) = a1 := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.torsorMorphism, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorCoord, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.globalSections_toSpecΓ_comp_spec_map]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.torsorRingLift_X φ a0 a1 1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootTorsor_hom_ext {Z : Scheme.{u}} {g₁ g₂ : Z ⟶ Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootTorsorRing.{u} p))}
    (h0 : g₁.appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorCoord p 0) = g₂.appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorCoord p 0)) (h1 : g₁.appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorCoord p 1) = g₂.appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorCoord p 1)) :
    g₁ = g₂ :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.spec_hom_ext (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.torsorRing_ringHom_ext (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.globalSectionsHom g₁) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.globalSectionsHom g₂) h0 h1)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootTorsorCoord_unit_mul_inv : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorCoord.{u} p 1 * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorCoord p 2 = 1 := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorCoord, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorCoord, ← map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootTorsorMk_unit_mul_inv, map_one]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.torsorUnit {Z : Scheme.{u}} (g : Z ⟶ Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootTorsorRing.{u} p))) : Γ(Z, ⊤)ˣ :=
  ⟨g.appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorCoord p 1), g.appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorCoord p 2), by rw [← map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootTorsorCoord_unit_mul_inv, map_one],
    by rw [← map_mul, mul_comm, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootTorsorCoord_unit_mul_inv, map_one]⟩

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.twist {Z : Scheme.{u}} (g : Z ⟶ Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootTorsorRing.{u} p))) (u : Γ(Z, ⊤)ˣ) :
    Z ⟶ Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootTorsorRing.{u} p)) :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.torsorMorphism Z ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.globalSectionsHom g).comp (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootTorsorRing.{u} p))) (g.appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorCoord p 0)) (u * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.torsorUnit g)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.twist_rootCoord {Z : Scheme.{u}} (g : Z ⟶ Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootTorsorRing.{u} p))) (u : Γ(Z, ⊤)ˣ) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.twist g u).appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorCoord p 0) = g.appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorCoord p 0) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.torsorMorphism_rootCoord _ _ _ _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.twist_unitCoord {Z : Scheme.{u}} (g : Z ⟶ Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootTorsorRing.{u} p))) (u : Γ(Z, ⊤)ˣ) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.twist g u).appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorCoord p 1) = u * g.appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorCoord p 1) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.torsorMorphism_unitCoord _ _ _ _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.twist_one {Z : Scheme.{u}} (g : Z ⟶ Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootTorsorRing.{u} p))) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.twist g 1 = g :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootTorsor_hom_ext (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.twist_rootCoord g 1) (by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.twist_unitCoord, Units.val_one, one_mul])

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.twist_twist {Z : Scheme.{u}} (g : Z ⟶ Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootTorsorRing.{u} p))) (u u' : Γ(Z, ⊤)ˣ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.twist (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.twist g u) u' = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.twist g (u' * u) :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootTorsor_hom_ext (by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.twist_rootCoord, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.twist_rootCoord, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.twist_rootCoord]) (by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.twist_unitCoord, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.twist_unitCoord, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.twist_unitCoord, Units.val_mul, mul_assoc])

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.unitsPullback {Y Z : Scheme.{u}} (h : Y ⟶ Z) (u : Γ(Z, ⊤)ˣ) : Γ(Y, ⊤)ˣ :=
  Units.map h.appTop.hom.toMonoidHom u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.unitsPullback_val {Y Z : Scheme.{u}} (h : Y ⟶ Z) (u : Γ(Z, ⊤)ˣ) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.unitsPullback h u : Γ(Y, ⊤)) = h.appTop (u : Γ(Z, ⊤)) := rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.comp_twist {Y Z : Scheme.{u}} (h : Y ⟶ Z) (g : Z ⟶ Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootTorsorRing.{u} p))) (u : Γ(Z, ⊤)ˣ) :
    h ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.twist g u = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.twist (h ≫ g) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.unitsPullback h u) := by
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootTorsor_hom_ext
  · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.twist_rootCoord, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.twist_rootCoord, Scheme.Hom.comp_appTop,
      CommRingCat.comp_apply]
  · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.twist_unitCoord, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.twist_unitCoord, Scheme.Hom.comp_appTop,
      CommRingCat.comp_apply, map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.unitsPullback_val]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.unitsPullback_comp {X Y Z : Scheme.{u}} (h : X ⟶ Y) (k : Y ⟶ Z) (u : Γ(Z, ⊤)ˣ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.unitsPullback h (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.unitsPullback k u) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.unitsPullback (h ≫ k) u := by
  ext; rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.unitsPullback_val, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.unitsPullback_val, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.unitsPullback_val, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.affineLineCoord : Γ(Spec (CommRingCat.of (Polynomial (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p))), ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of (Polynomial (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)))).inv Polynomial.X

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.affineLine_hom_ext {Z : Scheme.{u}} {g₁ g₂ : Z ⟶ Spec (CommRingCat.of (Polynomial (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)))}
    (h : g₁.appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.affineLineCoord (p := p)) = g₂.appTop _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.affineLineCoord) : g₁ = g₂ := by
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.spec_hom_ext
  apply Polynomial.ringHom_ext
  · intro r
    exact DFunLike.congr_fun (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.localizationInt_ringHom_ext ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.globalSectionsHom g₁).comp Polynomial.C) ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.globalSectionsHom g₂).comp Polynomial.C)) r
  · exact h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootPowerMap_globalSections_affineLineCoord {Z : Scheme.{u}} (g : Z ⟶ Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootTorsorRing.{u} p))) (r0 : ℕ) :
    (g ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootPowerMap p r0).appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.affineLineCoord (p := p)) = g.appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorCoord p 0) ^ r0 * g.appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorCoord p 1) := by
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootPowerMap, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.affineLineCoord, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.globalSections_spec_map_specGlobalSectionsIso_inv]
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorCoord, Polynomial.eval₂_X]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.paramToAffineLine_globalSections_affineLineCoord {Y : Scheme.{u}} (E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p) (h : Y ⟶ E.EE) :
    (h ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.paramToAffineLine E).appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.affineLineCoord (p := p)) = h.appTop E.T := by
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.paramToAffineLine, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.affineLineCoord, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.globalSections_toSpecΓ_comp_spec_map]
  simp [Polynomial.eval₂_X]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.TorsorRingLifts
