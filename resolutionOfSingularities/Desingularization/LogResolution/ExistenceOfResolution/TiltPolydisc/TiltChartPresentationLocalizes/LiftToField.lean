import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.RegularityAway
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocalizationAtPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.LiftToField
section
open IsLocalRing
universe u

section
variable {kb Kb : Type u} [Field kb] [Field Kb] [Algebra kb Kb] {S' : Type u} [CommRing S']

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.le_away (A : Subalgebra kb Kb) (f : Kb) : A ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away A f :=
  fun _ hx => Algebra.subset_adjoin (Or.inl hx)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.inv_mem_away (A : Subalgebra kb Kb) (f : Kb) : f⁻¹ ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away A f :=
  Algebra.subset_adjoin (Or.inr rfl)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.isUnitIn_one (R : Subalgebra kb Kb) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R 1 :=
  ⟨one_mem R, one_ne_zero, by rw [inv_one]; exact one_mem R⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.isUnitIn_pow {R : Subalgebra kb Kb} {x : Kb} (hx : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R x) (e : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R (x ^ e) := by
  induction e with
  | zero => rw [pow_zero]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.isUnitIn_one R
  | succ e ih => rw [pow_succ]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.IsUnitIn.mul ih hx

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.liftToField (A' : Subalgebra kb Kb) (σ' : S' →+* A') (h : S') (hh0 : ((σ' h : A') : Kb) ≠ 0) :
    Localization.Away h →+* Kb :=
  IsLocalization.Away.lift (g := A'.val.toRingHom.comp σ') h (isUnit_iff_ne_zero.2 hh0)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.liftToField_algebraMap (A' : Subalgebra kb Kb) (σ' : S' →+* A') (h : S') (hh0 : ((σ' h : A') : Kb) ≠ 0) (s : S') :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.liftToField A' σ' h hh0 (algebraMap S' _ s) = ((σ' s : A') : Kb) :=
  IsLocalization.Away.lift_eq _ _ s

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.exists_liftToField_mul_pow_eq (A' : Subalgebra kb Kb) (σ' : S' →+* A') (h : S') (hh0 : ((σ' h : A') : Kb) ≠ 0)
    (x : Localization.Away h) : ∃ (s : S') (e : ℕ), x * algebraMap S' _ (h ^ e) = algebraMap S' _ s ∧
      _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.liftToField A' σ' h hh0 x * ((σ' h : A') : Kb) ^ e = ((σ' s : A') : Kb) := by
  obtain ⟨⟨s, ⟨_, e, rfl⟩⟩, hs⟩ := IsLocalization.surj (Submonoid.powers h) x
  refine ⟨s, e, hs, ?_⟩
  have := congrArg (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.liftToField A' σ' h hh0) hs
  rw [map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.liftToField_algebraMap, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.liftToField_algebraMap] at this
  rw [← this, map_pow]; push_cast; rfl

variable [FaithfulSMul kb Kb]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.liftToField_mem_away (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms kb) (A' : Subalgebra kb Kb) (σ' : S' →+* A') (h : S') (hh0 : ((σ' h : A') : Kb) ≠ 0)
    (x : Localization.Away h) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.liftToField A' σ' h hh0 x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away A' ((σ' h : A') : Kb) := by
  obtain ⟨s, e, -, he⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.exists_liftToField_mul_pow_eq A' σ' h hh0 x
  refine (hB.mem_away (σ' h).2 hh0).2 ⟨e, ?_⟩
  rw [mul_comm, he]; exact (σ' s).2

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.awayLift (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms kb) (A' : Subalgebra kb Kb) (σ' : S' →+* A') (h : S')
    (hh0 : ((σ' h : A') : Kb) ≠ 0) : Localization.Away h →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away A' ((σ' h : A') : Kb) :=
  (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.liftToField A' σ' h hh0).codRestrict (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away A' ((σ' h : A') : Kb)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.liftToField_mem_away hB A' σ' h hh0)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.awayLift_coe (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms kb) (A' : Subalgebra kb Kb) (σ' : S' →+* A') (h : S') (hh0 : ((σ' h : A') : Kb) ≠ 0)
    (x : Localization.Away h) : ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.awayLift hB A' σ' h hh0 x : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away A' ((σ' h : A') : Kb)) : Kb) = _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.liftToField A' σ' h hh0 x := rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.awayLift_surjective (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms kb) (A' : Subalgebra kb Kb) (σ' : S' →+* A') (hσ : Function.Surjective σ') (h : S')
    (hh0 : ((σ' h : A') : Kb) ≠ 0) : Function.Surjective (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.awayLift hB A' σ' h hh0) := by
  rintro ⟨x, hx⟩
  obtain ⟨e, he⟩ := (hB.mem_away (σ' h).2 hh0).1 hx
  obtain ⟨s, hs⟩ := hσ ⟨_, he⟩
  refine ⟨algebraMap S' _ s * IsLocalization.Away.invSelf h ^ e, Subtype.ext ?_⟩
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.awayLift_coe, map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.liftToField_algebraMap, hs, map_pow]
  have hi : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.liftToField A' σ' h hh0 (IsLocalization.Away.invSelf h) = ((σ' h : A') : Kb)⁻¹ := by
    have := congrArg (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.liftToField A' σ' h hh0) (IsLocalization.Away.mul_invSelf (S := Localization.Away h) h)
    rw [map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.liftToField_algebraMap, map_one] at this
    exact eq_inv_of_mul_eq_one_right this
  rw [hi]
  show ((σ' h : A') : Kb) ^ e * x * ((σ' h : A') : Kb)⁻¹ ^ e = x
  rw [mul_comm, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hh0, one_pow, one_mul]

end
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.LiftToField
