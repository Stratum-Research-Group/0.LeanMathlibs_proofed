import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.RelativeSpanRadical
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.GaussDescent
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.TorusInvariantNormalization Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.GaussPointCoaction
universe u

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] {j : ℕ}

theorem exists_units_map_eq_chartUnits_mul (hP1 : GaussExtensionPrincipalDescent k) (R : Subalgebra k K) [IsLocalRing R] (hN : IsNoetherianRing R)
    (hI : IsIntegrallyClosed R) (hF : IsFractionRing R K) {πO : Set (RationalFunctionField K j)} (C : LogCoordinates (gaussPoint (j := j) R) πO)
    {f₀ : K} (hf₀ : f₀ ∈ R) (hf0 : f₀ ≠ 0) (hrad : algebraMap K (RationalFunctionField K j) f₀ ∈ radicalIn (gaussPoint (j := j) R) πO) :
    ∃ (e' : Fin C.r → Kˣ) (v : Fin C.r → (RationalFunctionField K j)ˣ), (∀ i, v i ∈ unitsSubgroup (gaussPoint (j := j) R)) ∧
      ∀ i, Units.map ((algebraMap K (RationalFunctionField K j) : K →+* RationalFunctionField K j) : K →* RationalFunctionField K j) (e' i) = C.e i * v i := by
  have hd : ∀ a ∈ C.Q, ∃ f ∈ R, ∃ w, IsUnitIn (gaussPoint (j := j) R) w ∧
      ((unitMonomial C.e a : (RationalFunctionField K j)ˣ) : RationalFunctionField K j) = w * algebraMap K (RationalFunctionField K j) f :=
    fun a ha => hP1 K j R inferInstance hN hI hF _ (C.mem a ha) (Units.ne_zero _) ⟨f₀, hf₀, hf0, mem_radicalIn_unitMonomial_of_mem_monoid C hrad ha⟩
  choose! F hFR W hW hFW using hd
  choose! A hA B hB hAB using fun i => exists_sub_eq_of_closure_eq_top C.gen (Pi.single i 1)
  have hFne : ∀ a ∈ C.Q, F a ≠ 0 := fun a ha h =>
    (unitMonomial C.e a).ne_zero (by rw [hFW a ha, h, map_zero, mul_zero])
  refine ⟨fun i => Units.mk0 (F (A i) / F (B i)) (div_ne_zero (hFne _ (hA i)) (hFne _ (hB i))),
    fun i => Units.mk0 (W (B i) / W (A i)) (div_ne_zero (hW _ (hB i)).2.1 (hW _ (hA i)).2.1),
    fun i => ?_, fun i => ?_⟩
  · refine ⟨?_, ?_⟩
    · rw [Units.val_mk0, div_eq_mul_inv]
      exact (gaussPoint (j := j) R).mul_mem (hW _ (hB i)).1 (hW _ (hA i)).2.2
    · rw [Units.val_inv_eq_inv_val, Units.val_mk0, inv_div, div_eq_mul_inv]
      exact (gaussPoint (j := j) R).mul_mem (hW _ (hA i)).1 (hW _ (hB i)).2.2
  · apply Units.ext
    rw [Units.coe_map, Units.val_mk0, Units.val_mul, Units.val_mk0]
    have hAi : A i = Pi.single i 1 + B i := by rw [hAB i]; abel
    have he : ((unitMonomial C.e (A i) : (RationalFunctionField K j)ˣ) : RationalFunctionField K j) = (C.e i : RationalFunctionField K j) * ((unitMonomial C.e (B i) : (RationalFunctionField K j)ˣ) : RationalFunctionField K j) := by
      rw [hAi, unitMonomial_add, unitMonomial_single, Units.val_mul]
    have h1 := hFW _ (hA i)
    have h2 := hFW _ (hB i)
    have hwa := (hW _ (hA i)).2.1
    have hwb := (hW _ (hB i)).2.1
    have hfb : algebraMap K (RationalFunctionField K j) (F (B i)) ≠ 0 := (map_ne_zero _).2 (hFne _ (hB i))
    show algebraMap K (RationalFunctionField K j) (F (A i) / F (B i)) = _
    rw [map_div₀, div_eq_iff hfb]
    rw [h1, h2] at he
    field_simp
    linear_combination he
end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.GaussDescent
