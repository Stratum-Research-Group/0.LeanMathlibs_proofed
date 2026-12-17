import Desingularization.FunctorialResolution.FormalTubes.EtaleCoordinateChart.FamilyData
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.TorusGradedCharts
import Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.BigradedEmbedding
import Desingularization.FunctorialResolution.SmoothPairIndependence.CoactionStableIdeals
namespace Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.AwayCoaction
universe u

section

open AddMonoidAlgebra Polynomial

noncomputable section

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.mapRingHom_mapRingHom {R S T : Type u} [CommRing R] [CommRing S] [CommRing T] (φ : R →+* S) (ψ : S →+* T) {G : Type*}
    [AddMonoid G] (F : AddMonoidAlgebra R G) :
    mapRingHom G ψ (mapRingHom G φ F) = mapRingHom G (ψ.comp φ) F := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single g c => simp only [mapRingHom_single, RingHom.comp_apply]

section

variable {S R : Type u} [CommRing S] [CommRing R] [Algebra S R] (s : S) [IsLocalization.Away s R]
  (ψ : S →+* AddMonoidAlgebra S (ℤ × ℤ)) (w : ℤ × ℤ) (hs : ψ s = single w s)

include hs in
theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.isUnit_coaction_algebraMap : IsUnit (((mapRingHom (ℤ × ℤ) (algebraMap S R)).comp ψ) s) := by
  rw [RingHom.comp_apply, hs, mapRingHom_single]
  exact _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.isUnit_single_of_isUnit _ (IsLocalization.Away.algebraMap_isUnit s)

def _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.awayCoaction : R →+* AddMonoidAlgebra R (ℤ × ℤ) :=
  IsLocalization.Away.lift s (_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.isUnit_coaction_algebraMap s ψ w hs)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.awayCoaction_algebraMap_eq_comp (f : S) :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.awayCoaction (R := R) s ψ w hs (algebraMap S R f) = ((mapRingHom (ℤ × ℤ) (algebraMap S R)).comp ψ) f := by
  unfold _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.awayCoaction
  exact IsLocalization.lift_eq _ _

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.awayCoaction_algebraMap (f : S) : _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.awayCoaction (R := R) s ψ w hs (algebraMap S R f) = mapRingHom (ℤ × ℤ) (algebraMap S R) (ψ f) := by
  rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.awayCoaction_algebraMap_eq_comp, RingHom.comp_apply]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.awayCoaction_isCoaction (hψ : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.IsTorusCoaction ψ) : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.IsTorusCoaction (_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.awayCoaction (R := R) s ψ w hs) := by
  have hc1 : (_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.awayCoaction (R := R) s ψ w hs).comp (algebraMap S R) = (mapRingHom (ℤ × ℤ) (algebraMap S R)).comp ψ :=
    RingHom.ext fun f => by rw [RingHom.comp_apply, RingHom.comp_apply, _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.awayCoaction_algebraMap]
  constructor
  · have e : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.augmentation.comp (_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.awayCoaction (R := R) s ψ w hs) = RingHom.id R := by
      apply IsLocalization.ringHom_ext (Submonoid.powers s)
      refine RingHom.ext fun f => ?_
      rw [RingHom.comp_apply, RingHom.comp_apply, _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.awayCoaction_algebraMap, _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.counit_mapRingHom, hψ.augmentation_comp]
      rfl
    intro x
    exact RingHom.congr_fun e x
  · have e : (mapRingHom (ℤ × ℤ) (_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.awayCoaction (R := R) s ψ w hs)).comp (_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.awayCoaction (R := R) s ψ w hs) =
        _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.diagonalCoaction.comp (_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.awayCoaction (R := R) s ψ w hs) := by
      apply IsLocalization.ringHom_ext (Submonoid.powers s)
      refine RingHom.ext fun f => ?_
      rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.awayCoaction_algebraMap, _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.mapRingHom_mapRingHom, hc1,
        ← _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.mapRingHom_mapRingHom, hψ.coassoc, _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.comultiplication_mapRingHom]
    intro x
    exact RingHom.congr_fun e x

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.awayCoaction_invSelf : _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.awayCoaction (R := R) s ψ w hs (IsLocalization.Away.invSelf s) =
    single (-w) (IsLocalization.Away.invSelf (S := R) s) := by
  refine _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.coaction_inverse_homogeneous (a := algebraMap S R s) ?_ (IsLocalization.Away.mul_invSelf _)
  rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.awayCoaction_algebraMap, hs, mapRingHom_single]

end

section

variable {k R : Type u} [Field k] [CommRing R] (ι : k →+* R) (T : R) (γ : R →+* AddMonoidAlgebra R (ℤ × ℤ))

abbrev _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.fieldAlgebra : Algebra k R := ι.toAlgebra

abbrev _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.polynomialAlgebra : Algebra k[X] R := letI := _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.fieldAlgebra ι; (Polynomial.aeval T).toRingHom.toAlgebra

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.fittingIdeal_differentials_stable (hγ : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.IsTorusCoaction γ) (hT : γ T = single 0 T) (hk : ∀ a, γ (ι a) = single 0 (ι a)) (j : ℕ)
    (hfin : letI := _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.fieldAlgebra ι; letI := _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.polynomialAlgebra ι T; Module.Finite R (Ω[R⁄k[X]])) :
    letI := _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.fieldAlgebra ι; letI := _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.polynomialAlgebra ι T; _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.IsCoactionStable γ (_root_.Desingularization.FunctorialResolution.FormalTubes.fittingIdeal R (Ω[R⁄k[X]]) j) := by
  letI := _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.fieldAlgebra ι
  letI := _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.polynomialAlgebra ι T
  have hX : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.gradedDerivation (P := k[X]) (γ (algebraMap k[X] R X)) = 0 := by
    have e : algebraMap k[X] R X = T := Polynomial.aeval_X _
    rw [e, hT, ← e, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.gradedDerivation_single_algebraMap]
  have hP : ∀ p : k[X], _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.gradedDerivation (P := k[X]) (γ (algebraMap k[X] R p)) = 0 := by
    intro p
    induction p using Polynomial.induction_on with
    | C a =>
      have e : algebraMap k[X] R (Polynomial.C a) = ι a := Polynomial.aeval_C _ _
      rw [e, hk, ← e, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.gradedDerivation_single_algebraMap]
    | add p q hp hq => rw [map_add, map_add, map_add, hp, hq, add_zero]
    | monomial n a ih =>
      rw [pow_succ, ← mul_assoc, map_mul, map_mul]
      exact _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.gradedDerivation_mul_eq_zero ih hX
  exact _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.fittingIdeal_map_coaction_le' hγ hP j hfin

end

end

end

end Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.AwayCoaction
