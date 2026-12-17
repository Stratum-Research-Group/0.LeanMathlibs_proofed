import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.TorusGradedCharts
import Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.MonomialFractionField
import Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.PolynomialEmbedding
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
namespace Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.BigradedEmbedding
universe u

section

open AddMonoidAlgebra

noncomputable section

section

variable {R S : Type u} [CommRing R] [CommRing S]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.counit_mapRingHom (φ : R →+* S) (F : AddMonoidAlgebra R (ℤ × ℤ)) :
    _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.augmentation (mapRingHom (ℤ × ℤ) φ F) = φ (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.augmentation F) := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single g c => rw [mapRingHom_single, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.augmentation_single, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.augmentation_single]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.comultiplication_mapRingHom (φ : R →+* S) (F : AddMonoidAlgebra R (ℤ × ℤ)) :
    mapRingHom (ℤ × ℤ) (mapRingHom (ℤ × ℤ) φ) (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.diagonalCoaction F) = _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.diagonalCoaction (mapRingHom (ℤ × ℤ) φ F) := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single g c => simp only [_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.diagonalCoaction_single, mapRingHom_single]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.mapRingHom_injective {φ : R →+* S} (h : Function.Injective φ) {G : Type*} [AddMonoid G] :
    Function.Injective (mapRingHom G φ) := by
  intro x y hxy
  refine AddMonoidAlgebra.ext (Finsupp.ext fun g => h ?_)
  have := congrArg (fun F => F.coeff g) hxy
  simpa only [AddMonoidAlgebra.coeff_mapRingHom] using this

end

variable {A : Type u} [CommRing A] [IsDomain A] {r : ℕ}

abbrev _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.FractionLaurent (A : Type u) [CommRing A] [IsDomain A] (r : ℕ) : Type u := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r

abbrev _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.BigradedFractionLaurent (A : Type u) [CommRing A] [IsDomain A] (r : ℕ) : Type u := AddMonoidAlgebra (_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.FractionLaurent A r) (ℕ × ℕ)

abbrev _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.BigradedMonomialFractionField (A : Type u) [CommRing A] (r : ℕ) : Type u := AddMonoidAlgebra (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (ℕ × ℕ)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.laurentToMonomialFractionField_injective : Function.Injective (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r) := _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentEmbedding_injective (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r) _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField_constant _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField_laurentVariable_mul

def _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.bigradedEmbedding (A : Type u) [CommRing A] [IsDomain A] (r : ℕ) : _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.BigradedFractionLaurent A r →+* _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.BigradedMonomialFractionField A r := mapRingHom (ℕ × ℕ) (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.bigradedEmbedding_injective : Function.Injective (_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.bigradedEmbedding A r) := _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.mapRingHom_injective _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.laurentToMonomialFractionField_injective

def _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.divisorCharacter (A : Type u) [CommRing A] [IsDomain A] (r : ℕ) (D : Fin r) :
    Multiplicative (Fin r → ℤ) →* AddMonoidAlgebra (_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.BigradedFractionLaurent A r) (ℤ × ℤ) where
  toFun n := single ((Multiplicative.toAdd n) D, 0) (single 0 (single (Multiplicative.toAdd n) 1))
  map_one' := by simp only [toAdd_one, Pi.zero_apply]; rfl
  map_mul' a b := by
    simp only [toAdd_mul, single_mul_single, mul_one, Pi.add_apply, Prod.mk_add_mk, add_zero]

def _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.bigradingCharacter (A : Type u) [CommRing A] [IsDomain A] (r : ℕ) :
    Multiplicative (ℕ × ℕ) →* AddMonoidAlgebra (_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.BigradedFractionLaurent A r) (ℤ × ℤ) where
  toFun ν := single 0 (single (Multiplicative.toAdd ν) 1)
  map_one' := by simp [AddMonoidAlgebra.one_def]
  map_mul' a b := by simp only [toAdd_mul, single_mul_single, mul_one, add_zero]

def _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.divisorCoactionLaurent (A : Type u) [CommRing A] [IsDomain A] (r : ℕ) (D : Fin r) : _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.FractionLaurent A r →+* AddMonoidAlgebra (_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.BigradedFractionLaurent A r) (ℤ × ℤ) :=
  liftNCRingHom ((singleZeroRingHom : _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.BigradedFractionLaurent A r →+* AddMonoidAlgebra (_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.BigradedFractionLaurent A r) (ℤ × ℤ)).comp
    ((singleZeroRingHom : _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.FractionLaurent A r →+* _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.BigradedFractionLaurent A r).comp (singleZeroRingHom : FractionRing A →+* _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.FractionLaurent A r)))
    (_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.divisorCharacter A r D) fun _ _ => Commute.all _ _

def _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.divisorCoaction (A : Type u) [CommRing A] [IsDomain A] (r : ℕ) (D : Fin r) : _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.BigradedFractionLaurent A r →+* AddMonoidAlgebra (_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.BigradedFractionLaurent A r) (ℤ × ℤ) :=
  liftNCRingHom (_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.divisorCoactionLaurent A r D) (_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.bigradingCharacter A r) fun _ _ => Commute.all _ _

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.divisorCoactionLaurent_single (D : Fin r) (n : Fin r → ℤ) (c : FractionRing A) :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.divisorCoactionLaurent A r D (single n c) = single (n D, 0) (single 0 (single n c)) := by
  rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.divisorCoactionLaurent, liftNCRingHom_single]
  show single 0 (single 0 (single 0 c)) * single (n D, 0) (single 0 (single n 1)) = _
  simp only [single_mul_single, zero_add, mul_one]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.divisorCoaction_single (D : Fin r) (ν : ℕ × ℕ) (n : Fin r → ℤ) (c : FractionRing A) :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.divisorCoaction A r D (single ν (single n c)) = single (n D, 0) (single ν (single n c)) := by
  rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.divisorCoaction, liftNCRingHom_single, _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.divisorCoactionLaurent_single]
  simp only [_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.bigradingCharacter, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, single_mul_single, add_zero, zero_add, mul_one]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.counit_divisorCoaction (D : Fin r) (x : _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.BigradedFractionLaurent A r) : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.augmentation (_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.divisorCoaction A r D x) = x := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single ν p =>
    induction p using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add p q hp hq => simp only [single_add, map_add, hp, hq]
    | single n c => rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.divisorCoaction_single, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.augmentation_single]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.divisorCoaction_coassoc (D : Fin r) (x : _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.BigradedFractionLaurent A r) :
    mapRingHom (ℤ × ℤ) (_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.divisorCoaction A r D) (_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.divisorCoaction A r D x) = _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.diagonalCoaction (_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.divisorCoaction A r D x) := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single ν p =>
    induction p using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add p q hp hq => simp only [single_add, map_add, hp, hq]
    | single n c => rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.divisorCoaction_single, mapRingHom_single, _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.divisorCoaction_single, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.diagonalCoaction_single]

end

end

end Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.BigradedEmbedding
