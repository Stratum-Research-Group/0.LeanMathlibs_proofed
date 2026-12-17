import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.LocalizationMembership
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.DescentConditions
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.IntegralSubalgebra
section
section
open IsLocalRing
universe u

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] {B LL : Type u} [CommRing B] [IsDomain B]
  [Field LL] [Algebra B LL] [IsFractionRing B LL] (ιK : K →+* LL)
  (h0 : ∀ r : Λ, ∃ b : B, ιK (algebraMap Λ K r) = algebraMap B LL b)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.integralSubalgebra : Subalgebra Λ K where
  carrier := {x | ∃ b : B, ιK x = algebraMap B LL b}
  mul_mem' := by
    rintro x y ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a * b, by rw [map_mul, ha, hb, map_mul]⟩
  add_mem' := by
    rintro x y ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a + b, by rw [map_add, ha, hb, map_add]⟩
  algebraMap_mem' := h0

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.integralSubalgebraHom : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.integralSubalgebra ιK h0 →+* B where
  toFun x := Classical.choose x.2
  map_one' := by
    apply IsFractionRing.injective B LL
    rw [← Classical.choose_spec (1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.integralSubalgebra ιK h0).2]
    simp
  map_mul' x y := by
    apply IsFractionRing.injective B LL
    rw [← Classical.choose_spec (x * y).2, map_mul, ← Classical.choose_spec x.2, ← Classical.choose_spec y.2]
    simp
  map_zero' := by
    apply IsFractionRing.injective B LL
    rw [← Classical.choose_spec (0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.integralSubalgebra ιK h0).2]
    simp
  map_add' x y := by
    apply IsFractionRing.injective B LL
    rw [← Classical.choose_spec (x + y).2, map_add, ← Classical.choose_spec x.2, ← Classical.choose_spec y.2]
    simp

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.algebraMap_integralSubalgebraHom (x : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.integralSubalgebra ιK h0) : algebraMap B LL (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.integralSubalgebraHom ιK h0 x) = ιK x :=
  (Classical.choose_spec x.2).symm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.integralSubalgebraHom_eq {x : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.integralSubalgebra ιK h0} {b : B} (h : ιK x = algebraMap B LL b) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.integralSubalgebraHom ιK h0 x = b :=
  IsFractionRing.injective B LL (by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.algebraMap_integralSubalgebraHom, h])

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.mem_integralSubalgebra_of_isIntegral [IsIntegrallyClosed B] {A₀ : Subalgebra Λ K} (hA : A₀ ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.integralSubalgebra ιK h0) {x : K}
    (hx : IsIntegral A₀ x) : x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.integralSubalgebra ιK h0 := by
  have hc : (algebraMap B LL).comp ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.integralSubalgebraHom ιK h0).comp (Subalgebra.inclusion hA).toRingHom) = ιK.comp (algebraMap A₀ K) := by
    ext a
    simp only [RingHom.comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.algebraMap_integralSubalgebraHom]
    rfl
  have hi := IsIntegral.map_of_comp_eq _ ιK hc hx
  obtain ⟨b, hb⟩ := IsIntegrallyClosed.isIntegral_iff.1 hi
  exact ⟨b, hb.symm⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.normalization_le_integralSubalgebra [IsIntegrallyClosed B] {A₀ : Subalgebra Λ K} (hA : A₀ ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.integralSubalgebra ιK h0) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization A₀ ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.integralSubalgebra ιK h0 :=
  Algebra.adjoin_le (fun _ hx => _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.mem_integralSubalgebra_of_isIntegral ιK h0 hA hx)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.localizationAt_le_integralSubalgebra [IsLocalRing B] {A₀ : Subalgebra Λ K} (hA : A₀ ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.integralSubalgebra ιK h0) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A₀ ((maximalIdeal B).comap ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.integralSubalgebraHom ιK h0).comp (Subalgebra.inclusion hA).toRingHom)) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.integralSubalgebra ιK h0 := by
  intro x hx
  haveI : ((maximalIdeal B).comap ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.integralSubalgebraHom ιK h0).comp (Subalgebra.inclusion hA).toRingHom)).IsPrime :=
    Ideal.comap_isPrime _ _
  obtain ⟨a, b, hb, rfl⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.mem_localizationAt_iff A₀ _ x).1 hx
  have hu : IsUnit (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.integralSubalgebraHom ιK h0 (Subalgebra.inclusion hA b)) := by
    by_contra h
    exact hb ((mem_maximalIdeal _).2 h)
  obtain ⟨c, hc⟩ := hu.exists_right_inv
  refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.integralSubalgebraHom ιK h0 (Subalgebra.inclusion hA a) * c, ?_⟩
  have hb0 : ιK (b : K) ≠ 0 := by
    rw [map_ne_zero]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.coe_ne_zero_of_notMem hb
  rw [map_div₀, div_eq_iff hb0, map_mul]
  have e1 : ιK (a : K) = algebraMap B LL (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.integralSubalgebraHom ιK h0 (Subalgebra.inclusion hA a)) :=
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.algebraMap_integralSubalgebraHom ιK h0 (Subalgebra.inclusion hA a)).symm
  have e2 : ιK (b : K) = algebraMap B LL (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.integralSubalgebraHom ιK h0 (Subalgebra.inclusion hA b)) :=
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.algebraMap_integralSubalgebraHom ιK h0 (Subalgebra.inclusion hA b)).symm
  rw [e1, e2, mul_assoc, ← map_mul, mul_comm c, hc, map_one, mul_one]

end
end
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.IntegralSubalgebra
