import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSubalgebraEvaluation.UntiltNormOfMonomials
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.ClosedPolydisc
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.ClosedPolydiscSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.EvaluationToField
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.LaurentSubalgebraPresentation
namespace Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.LaurentSubalgebraPresentationSupplement
open scoped BigOperators
section
universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSubalgebraEvaluation.exists_lift_of_surjective_of_ker_le_ker {S A C : Type u} [CommRing S] [CommRing A] [CommRing C] (σ : S →+* A)
    (hσ : Function.Surjective σ) (φS : S →+* C) (h : ∀ s ∈ RingHom.ker σ, φS s = 0) :
    ∃ φA : A →+* C, ∀ s, φA (σ s) = φS s :=
  ⟨σ.liftOfSurjective hσ ⟨φS, fun s hs => RingHom.mem_ker.mpr (h s hs)⟩,
    fun s => σ.liftOfSurjective_comp_apply hσ _ s⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSubalgebraEvaluation.exists_algHom_toRingHom_eq_of_isLocalization_int {k R C : Type u} [CommRing k] [CommRing R] [CommRing C] [Algebra k R] [Algebra k C]
    (hk : ∃ M : Submonoid ℤ, IsLocalization M k) (e : R →+* C) : ∃ e' : R →ₐ[k] C, e'.toRingHom = e := by
  obtain ⟨M, hM⟩ := hk
  have hcomm : e.comp (algebraMap k R) = algebraMap k C :=
    IsLocalization.ringHom_ext M (RingHom.ext_int _ _)
  exact ⟨{ toRingHom := e, commutes' := fun r => RingHom.congr_fun hcomm r }, rfl⟩

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSubalgebraEvaluation.range_sectionToField {p : ℕ} {π : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf k K} {U : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace k K} (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart p π U) :
    Set.range (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.sectionToField (K' := K') c) = Set.range (fun a : c.A => algebraMap K K' (a : K)) := by
  ext x; constructor
  · rintro ⟨s, rfl⟩; exact ⟨_, rfl⟩
  · rintro ⟨a, rfl⟩; obtain ⟨s, rfl⟩ := c.surj a; exact ⟨s, rfl⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSubalgebraEvaluation.laurentSubalgebra_eq_presentation_boundaryMonomial {p : ℕ} {π : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf k K} {U : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace k K} (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart p π U) {l : ℕ} (v : Fin l → K') :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.laurentSubalgebra (k := k) c v = _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSubalgebraEvaluation.laurentSubalgebra c.A (c.σ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.boundaryMonomial c)) v := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.laurentSubalgebra _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSubalgebraEvaluation.laurentSubalgebra; rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSubalgebraEvaluation.range_sectionToField]; rfl

end
end

end Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.LaurentSubalgebraPresentationSupplement
