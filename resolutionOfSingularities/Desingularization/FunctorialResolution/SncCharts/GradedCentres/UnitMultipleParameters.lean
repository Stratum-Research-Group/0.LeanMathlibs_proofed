import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.MonomialCharts
namespace Desingularization.FunctorialResolution.SncCharts.GradedCentres.UnitMultipleParameters
open IsLocalRing

universe u

section

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.regularParameters_ringEquiv {A A' : Type u} [CommRing A] [IsLocalRing A] [CommRing A'] [IsLocalRing A'] (e : A ≃+* A')
    {p : ℕ} (w : Fin p → A) (hw : Ideal.span (Set.range w) = maximalIdeal A) (hd : ringKrullDim A = p) :
    Ideal.span (Set.range (fun l => e (w l))) = maximalIdeal A' ∧ ringKrullDim A' = p := by
  refine ⟨?_, by rw [← hd, ringKrullDim_eq_of_ringEquiv e]⟩
  have hr : Set.range (fun l => e (w l)) = (e : A →+* A') '' Set.range w := (Set.range_comp _ _)
  rw [hr, ← Ideal.map_span, hw]
  exact IsLocalRing.map_maximalIdeal_of_surjective _ e.surjective

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.span_range_unit_mul {A : Type u} [CommRing A] {p : ℕ} (w u : Fin p → A) (hu : ∀ l, IsUnit (u l)) :
    Ideal.span (Set.range (fun l => u l * w l)) = Ideal.span (Set.range w) := by
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨l, rfl⟩
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨l, rfl⟩)
  · rw [Ideal.span_le]
    rintro _ ⟨l, rfl⟩
    obtain ⟨v, hv⟩ := hu l
    have key : w l = (↑v⁻¹ : A) * (u l * w l) := by
      rw [← hv, ← mul_assoc, Units.inv_mul, one_mul]
    rw [key]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨l, rfl⟩)

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.exists_algebraMap_eq_unit_mul {C : Type u} [CommRing C] (Q : Ideal C) [Q.IsPrime] (x : Localization.AtPrime Q) :
    ∃ (c : C) (u : Localization.AtPrime Q), IsUnit u ∧ algebraMap C _ c = u * x := by
  obtain ⟨c, d, rfl⟩ := IsLocalization.exists_mk'_eq Q.primeCompl x
  refine ⟨c, algebraMap C _ d, IsLocalization.map_units _ d, ?_⟩
  rw [mul_comm, IsLocalization.mk'_spec]

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.isRegularParametersAt_of_unit_mul {C : Type u} [CommRing C] (Q : Ideal C) [Q.IsPrime] {p : ℕ} (w : Fin p → Localization.AtPrime Q)
    (hw : Ideal.span (Set.range w) = maximalIdeal (Localization.AtPrime Q))
    (hd : ringKrullDim (Localization.AtPrime Q) = p) (v : Fin p → C) (u : Fin p → Localization.AtPrime Q)
    (hu : ∀ l, IsUnit (u l)) (h : ∀ l, algebraMap C _ (v l) = u l * w l) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsRegularParametersAt Q v := by
  refine ⟨?_, hd⟩
  have hf : (fun j => algebraMap C (Localization.AtPrime Q) (v j)) = fun l => u l * w l := funext h
  rw [hf, _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.span_range_unit_mul w u hu, hw]

end

end Desingularization.FunctorialResolution.SncCharts.GradedCentres.UnitMultipleParameters
