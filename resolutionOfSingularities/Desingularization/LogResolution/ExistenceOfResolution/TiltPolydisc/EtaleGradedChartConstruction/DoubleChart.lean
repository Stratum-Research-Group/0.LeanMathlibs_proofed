import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.EtaleChartConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.EtaleGradedChartConstruction.DoubleChart
section
section
universe u

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.EtaleGradedChartConstruction.formallyEtale_of_bijective {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    (hf : Function.Bijective f) : f.FormallyEtale := by
  algebraize [f]
  exact Algebra.FormallyEtale.of_equiv (AlgEquiv.ofBijective (Algebra.ofId A B) hf)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.EtaleGradedChartConstruction.surjective_mod_and_dvd_pow_of_bijective {A Q S : Type*} [CommRing A] [CommRing Q] [CommRing S] (ι : A →+* Q)
    (hι : Function.Bijective ι) (q : S →+* Q) (π : A) (t : S) (hπ : ι π = q t) (m : ℕ) :
    (∀ s : S, ∃ x : A, ∃ y : S, q s - ι x = q (t ^ m * y)) ∧
      ∀ x : A, (∃ y : S, ι x = q (t ^ m * y)) → ∃ z : A, x = π ^ m * z := by
  refine ⟨fun s => ?_, fun x ⟨y, hy⟩ => ?_⟩
  · obtain ⟨x, hx⟩ := hι.2 (q s)
    exact ⟨x, 0, by rw [hx, sub_self, mul_zero, map_zero]⟩
  · obtain ⟨z, hz⟩ := hι.2 (q y)
    refine ⟨z, hι.1 ?_⟩
    rw [hy, map_mul, map_pow, map_mul, map_pow, hπ, hz]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.EtaleGradedChartConstruction.doubleChart {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb] [Field Kb]
    [Algebra kb Kb] {n : ℕ} (S : Type u) [CommRing S] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (R : Subalgebra Λ K) (Rb : Subalgebra kb Kb)
    (πR : R) (πRb : Rb) (algΛ : Λ →+* S)
    (Φ : (S ⧸ Ideal.span {C.equation p}) ≃+* R) (Φb : (S ⧸ Ideal.span {(p : S)}) ≃+* Rb)
    (hΛ : ∀ a : Λ, Φ.symm (algebraMap Λ R a) = Ideal.Quotient.mk _ (algΛ a))
    (hπ : Φ.symm πR = Ideal.Quotient.mk _ (∏ i, C.coord i ^ C.α i))
    (hπb : Φb.symm πRb = Ideal.Quotient.mk _ (∏ i, C.coord i ^ C.α i)) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb where
  n := n
  S := S
  instCommRingCarrier := inferInstance
  algΛ := algΛ
  algkb := Φb.symm.toRingHom.comp (algebraMap kb Rb)
  C := C
  R := R
  Rb := Rb
  πR := πR
  πRb := πRb
  ι := Φ.symm.toRingHom
  ιb := Φb.symm.toRingHom
  ιΛ := hΛ
  ιkb := fun _ => rfl
  etale := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.EtaleGradedChartConstruction.formallyEtale_of_bijective _ Φ.symm.bijective
  etaleb := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.EtaleGradedChartConstruction.formallyEtale_of_bijective _ Φb.symm.bijective
  hπ := hπ
  hπb := hπb
  modπ := fun m => _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.EtaleGradedChartConstruction.surjective_mod_and_dvd_pow_of_bijective Φ.symm.toRingHom Φ.symm.bijective (Ideal.Quotient.mk _) πR _ hπ m
  modπb := fun m => _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.EtaleGradedChartConstruction.surjective_mod_and_dvd_pow_of_bijective Φb.symm.toRingHom Φb.symm.bijective (Ideal.Quotient.mk _) πRb _ hπb m

end
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.EtaleGradedChartConstruction.DoubleChart
