import Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation.BigradedDataAndJets
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ReesData
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.SmoothCharts
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.DegreeZeroSubring
import Desingularization.FunctorialResolution.SmoothnessOfRegularAlgebras.OverPerfectFields
namespace Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.DegreeZeroSmoothness
universe u

section

section
set_option synthInstance.maxHeartbeats 400000
variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K) {n n' : ℕ} {m₁ m₂ : K}
  (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1)) {z : K} {s : A}
  (hy : z * algebraMap A K s ∈ Q.piece (0, 1))

noncomputable def _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.baseToDegreeZero : A →+* _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.degreeZeroSubring Q h₁ h₂ hy :=
  RingHom.codRestrict ((algebraMap K (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.ChartLocalization m₁ m₂ z s)).comp (algebraMap A K)) _ (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.algebraMap_base_mem_degreeZeroSubring Q h₁ h₂ hy)

noncomputable def _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.augmentation : AddMonoidAlgebra (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.degreeZeroSubring Q h₁ h₂ hy) (ℤ × ℤ) →+* _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.degreeZeroSubring Q h₁ h₂ hy :=
  (AddMonoidAlgebra.lift (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.degreeZeroSubring Q h₁ h₂ hy) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.degreeZeroSubring Q h₁ h₂ hy) (ℤ × ℤ) 1).toRingHom

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.augmentation_single (g : ℤ × ℤ) (e : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.degreeZeroSubring Q h₁ h₂ hy) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.augmentation Q h₁ h₂ hy (AddMonoidAlgebra.single g e) = e := by
  simp [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.augmentation, AddMonoidAlgebra.lift_single]

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.augmentation_surjective : Function.Surjective (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.augmentation Q h₁ h₂ hy) :=
  fun e => ⟨AddMonoidAlgebra.single 0 e, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.augmentation_single Q h₁ h₂ hy 0 e⟩

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.augmentation_comp_equivLaurent_algebraMap (hz : z ∈ Q.piece (1, 0)) :
    ((_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.augmentation Q h₁ h₂ hy).comp (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.equivLaurent Q h₁ h₂ hy hz).toRingHom).comp (algebraMap A (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.LocalizedChartRing Q h₁ h₂ hy)) =
      _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.baseToDegreeZero Q h₁ h₂ hy := by
  refine RingHom.ext fun a => ?_
  rw [RingHom.comp_apply, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.equivLaurent_algebraMap_base,
    _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.augmentation_single]
  rfl

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.baseToDegreeZero_comp_finiteType (hz : z ∈ Q.piece (1, 0)) (k : Type u) [CommRing k] [Algebra k A] [Algebra.FiniteType k A]
    (hSS : Q.bigradedAlgebra.FG) : ((_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.baseToDegreeZero Q h₁ h₂ hy).comp (algebraMap k A)).FiniteType := by
  have h1 : (algebraMap k A).FiniteType := RingHom.finiteType_algebraMap.2 inferInstance
  have h2 : (algebraMap A Q.bigradedAlgebra).FiniteType :=
    RingHom.finiteType_algebraMap.2 ((Subalgebra.fg_iff_finiteType _).1 hSS)
  have h3 : RingHom.FiniteType (A := Q.bigradedAlgebra) (B := _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.LocalizedChartRing Q h₁ h₂ hy)
      (algebraMap Q.bigradedAlgebra (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.LocalizedChartRing Q h₁ h₂ hy)) := by
    haveI := IsLocalization.Away.finitePresentation (R := Q.bigradedAlgebra) (S := _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.LocalizedChartRing Q h₁ h₂ hy) (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.chartProductElement Q h₁ h₂ hy)
    exact RingHom.finiteType_algebraMap.2 inferInstance
  have h4 := (h3.comp h2).comp h1
  have e : (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.baseToDegreeZero Q h₁ h₂ hy).comp (algebraMap k A) = ((_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.augmentation Q h₁ h₂ hy).comp (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.equivLaurent Q h₁ h₂ hy hz).toRingHom).comp
      (((algebraMap Q.bigradedAlgebra (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.LocalizedChartRing Q h₁ h₂ hy)).comp (algebraMap A Q.bigradedAlgebra)).comp (algebraMap k A)) := by
    rw [← _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.augmentation_comp_equivLaurent_algebraMap Q h₁ h₂ hy hz, ← IsScalarTower.algebraMap_eq A Q.bigradedAlgebra (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.LocalizedChartRing Q h₁ h₂ hy)]; rfl
  rw [e]
  exact h4.comp_surjective ((_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.augmentation_surjective Q h₁ h₂ hy).comp (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.equivLaurent Q h₁ h₂ hy hz).surjective)

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.baseToDegreeZero_comp_smooth (hz : z ∈ Q.piece (1, 0)) (k : Type u) [Field k] [PerfectField k] [Algebra k A]
    [Algebra.FiniteType k A] (hSS : Q.bigradedAlgebra.FG)
    (hreg : ∀ (P : Ideal (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.degreeZeroSubring Q h₁ h₂ hy)) [P.IsPrime], IsRegularLocalRing (Localization.AtPrime P)) :
    ((_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.baseToDegreeZero Q h₁ h₂ hy).comp (algebraMap k A)).Smooth := by
  letI : Algebra k (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.degreeZeroSubring Q h₁ h₂ hy) := ((_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.baseToDegreeZero Q h₁ h₂ hy).comp (algebraMap k A)).toAlgebra
  haveI : Algebra.FiniteType k (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.degreeZeroSubring Q h₁ h₂ hy) := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.baseToDegreeZero_comp_finiteType Q h₁ h₂ hy hz k hSS
  exact _root_.Desingularization.FunctorialResolution.SmoothnessOfRegularAlgebras.smooth_of_regular_over_perfect k (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.degreeZeroSubring Q h₁ h₂ hy) hreg

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.equivLaurent_chartRing_algebraMap (hz : z ∈ Q.piece (1, 0)) (x : A) :
    _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.equivLaurent Q h₁ h₂ hy hz (algebraMap _ (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.LocalizedChartRing Q h₁ h₂ hy) (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.toChartRing Q h₁ h₂ (algebraMap A Q.bigradedAlgebra x))) =
      AddMonoidAlgebra.single 0 (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.baseToDegreeZero Q h₁ h₂ hy x) := by
  have e0 : algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.ChartRing Q h₁ h₂) (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.LocalizedChartRing Q h₁ h₂ hy) (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.toChartRing Q h₁ h₂ (algebraMap A Q.bigradedAlgebra x)) =
      algebraMap A (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.LocalizedChartRing Q h₁ h₂ hy) x := by
    rw [IsScalarTower.algebraMap_apply A Q.bigradedAlgebra (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.LocalizedChartRing Q h₁ h₂ hy), _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.algebraMap_localizedChartRing_eq_comp]; rfl
  rw [e0, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.equivLaurent_algebraMap_base]; rfl

end

section
set_option synthInstance.maxHeartbeats 400000
variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K) {n n' : ℕ} {m₁ m₂ : K}
  (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1)) {z : K} {s : A}
  (hy : z * algebraMap A K s ∈ Q.piece (0, 1))

noncomputable abbrev _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.chartAlgebra (k : Type u) [CommRing k] [Algebra k A] : Algebra k (Q.Chart h₁ h₂) :=
  ((algebraMap A (Q.Chart h₁ h₂)).comp (algebraMap k A)).toAlgebra

attribute [local instance] _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.chartAlgebra

set_option maxHeartbeats 800000 in
theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.smooth_polynomial_to_away_of_smooth_degreeZero (hz : z ∈ Q.piece (1, 0)) (k : Type u) [CommRing k] [Algebra k A]
    (hφ : ((_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.baseToDegreeZero Q h₁ h₂ hy).comp (algebraMap k A)).Smooth) :
    RingHom.Smooth (R := Polynomial k) (S := _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.LocalizedChartRing Q h₁ h₂ hy)
      ((algebraMap (Localization.Away (Q.chartParameter h₁ h₂)) (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.LocalizedChartRing Q h₁ h₂ hy)).comp
      (Polynomial.aeval (R := k) ((algebraMap (Q.Chart h₁ h₂) (Localization.Away (Q.chartParameter h₁ h₂)))
        (Q.chartParameter h₁ h₂))).toRingHom) := by
  have hL := _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.smooth_laurentPolynomial_evalRingHom _ hφ
  have hA := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.equivLaurent_chartRing_algebraMap Q h₁ h₂ hy hz
  have key : ((_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.equivLaurent Q h₁ h₂ hy hz : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.LocalizedChartRing Q h₁ h₂ hy ≃+* AddMonoidAlgebra (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.degreeZeroSubring Q h₁ h₂ hy) (ℤ × ℤ)) :
      _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.LocalizedChartRing Q h₁ h₂ hy →+* AddMonoidAlgebra (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.degreeZeroSubring Q h₁ h₂ hy) (ℤ × ℤ)).comp
      ((algebraMap (Localization.Away (Q.chartParameter h₁ h₂)) (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.LocalizedChartRing Q h₁ h₂ hy)).comp
      (Polynomial.aeval (R := k) ((algebraMap (Q.Chart h₁ h₂) (Localization.Away (Q.chartParameter h₁ h₂)))
        (Q.chartParameter h₁ h₂))).toRingHom) =
      Polynomial.eval₂RingHom ((algebraMap (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.degreeZeroSubring Q h₁ h₂ hy) (AddMonoidAlgebra (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.degreeZeroSubring Q h₁ h₂ hy) (ℤ × ℤ))).comp
        ((_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.baseToDegreeZero Q h₁ h₂ hy).comp (algebraMap k A))) (AddMonoidAlgebra.single ((1, 0) : ℤ × ℤ) 1) := by
    apply Polynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, Polynomial.aeval_C,
        Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, RingEquiv.coe_toRingHom]
      exact hA (algebraMap k A c)
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, Polynomial.aeval_X,
        Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, RingEquiv.coe_toRingHom]
      exact _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.equivLaurent_chartVariable Q h₁ h₂ hy hz
  have e2 : (algebraMap (Localization.Away (Q.chartParameter h₁ h₂)) (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.LocalizedChartRing Q h₁ h₂ hy)).comp
      (Polynomial.aeval (R := k) ((algebraMap (Q.Chart h₁ h₂) (Localization.Away (Q.chartParameter h₁ h₂)))
        (Q.chartParameter h₁ h₂))).toRingHom =
      ((_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.equivLaurent Q h₁ h₂ hy hz).symm : AddMonoidAlgebra (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.degreeZeroSubring Q h₁ h₂ hy) (ℤ × ℤ) →+* _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.LocalizedChartRing Q h₁ h₂ hy).comp
      (Polynomial.eval₂RingHom ((algebraMap (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.degreeZeroSubring Q h₁ h₂ hy) (AddMonoidAlgebra (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.degreeZeroSubring Q h₁ h₂ hy) (ℤ × ℤ))).comp
        ((_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.baseToDegreeZero Q h₁ h₂ hy).comp (algebraMap k A))) (AddMonoidAlgebra.single ((1, 0) : ℤ × ℤ) 1)) := by
    rw [← key, ← RingHom.comp_assoc]
    refine RingHom.ext fun x => ?_
    exact ((_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.equivLaurent Q h₁ h₂ hy hz).symm_apply_apply _).symm
  show RingHom.Smooth (R := Polynomial k)
    (S := _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.LocalizedChartRing Q h₁ h₂ hy)
    ((algebraMap (Localization.Away (Q.chartParameter h₁ h₂)) (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.LocalizedChartRing Q h₁ h₂ hy)).comp
      (Polynomial.aeval (R := k) ((algebraMap (Q.Chart h₁ h₂) (Localization.Away (Q.chartParameter h₁ h₂)))
        (Q.chartParameter h₁ h₂))).toRingHom)
  rw [e2]
  exact hL.comp (RingHom.Smooth.of_bijective (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.equivLaurent Q h₁ h₂ hy hz).symm.bijective)

end

end

end Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.DegreeZeroSmoothness
