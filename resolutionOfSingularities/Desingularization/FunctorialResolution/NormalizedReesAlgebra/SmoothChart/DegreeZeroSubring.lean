import Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation.BigradedDataAndJets
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.HomogeneousGenerators
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.SmoothCharts
namespace Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.DegreeZeroSubring
universe u

section

section
set_option synthInstance.maxHeartbeats 400000
variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K) {n n' : ℕ} {m₁ m₂ : K}
  (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1)) {z : K} {s : A}
  (hy : z * algebraMap A K s ∈ Q.piece (0, 1))

abbrev _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.ChartLocalization (m₁ m₂ z : K) (s : A) : Type u := Localization.Away (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.chartProduct m₁ m₂ (z * algebraMap A K s))

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.generator_dvd_chartProduct (m₁ m₂ z : K) (s : A) : z ∣ _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.chartProduct m₁ m₂ (z * algebraMap A K s) :=
  ⟨m₁ * m₂ * (m₂ * m₁) * algebraMap A K s, by unfold _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.chartProduct; ring⟩

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.baseElement_dvd_chartProduct (m₁ m₂ z : K) (s : A) : algebraMap A K s ∣ _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.chartProduct m₁ m₂ (z * algebraMap A K s) :=
  ⟨m₁ * m₂ * (m₂ * m₁) * z, by unfold _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.chartProduct; ring⟩

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.isUnit_algebraMap_of_dvd_chartProduct {m₁ m₂ z : K} {s : A} {x : K} (h : x ∣ _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.chartProduct m₁ m₂ (z * algebraMap A K s)) :
    IsUnit (algebraMap K (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.ChartLocalization m₁ m₂ z s) x) :=
  IsLocalization.Away.isUnit_of_dvd _ h

noncomputable def _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.invGenerator (m₁ m₂ z : K) (s : A) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.ChartLocalization m₁ m₂ z s := ((_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.awayUnitOfDvd (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.generator_dvd_chartProduct m₁ m₂ z s))⁻¹ : (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.ChartLocalization m₁ m₂ z s)ˣ)

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.invGenerator_isUnit (m₁ m₂ z : K) (s : A) : IsUnit (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.invGenerator m₁ m₂ z s) := Units.isUnit _

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.invGenerator_mul_generator (m₁ m₂ z : K) (s : A) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.invGenerator m₁ m₂ z s * algebraMap K _ z = 1 := by
  rw [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.invGenerator, ← _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.coe_awayUnitOfDvd (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.generator_dvd_chartProduct m₁ m₂ z s), Units.inv_mul]

noncomputable def _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLaurent : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.LocalizedChartRing Q h₁ h₂ hy →+* _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.LaurentTarget m₁ m₂ (z * algebraMap A K s) :=
  _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.localizedChartToLaurent Q h₁ h₂ hy (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.invGenerator_isUnit m₁ m₂ z s)

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLaurent_injective : Function.Injective (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLaurent Q h₁ h₂ hy) := _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.localizedChartToLaurent_injective Q h₁ h₂ hy _

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLaurent_algebraMap (σ : Q.bigradedAlgebra) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLaurent Q h₁ h₂ hy (algebraMap Q.bigradedAlgebra (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.LocalizedChartRing Q h₁ h₂ hy) σ) =
    _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.laurentTwist (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.invGenerator m₁ m₂ z s) (σ : AddMonoidAlgebra K (ℕ × ℕ)) :=
  _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.localizedChartToLaurent_algebraMap Q h₁ h₂ hy _ σ

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLaurent_homogeneousElement {ν : ℕ × ℕ} {x : K} (hx : x ∈ Q.piece ν) :
    _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLaurent Q h₁ h₂ hy (algebraMap Q.bigradedAlgebra (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.LocalizedChartRing Q h₁ h₂ hy) (Q.generator hx)) =
      AddMonoidAlgebra.single (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.laurentDegree ν) (algebraMap K (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.ChartLocalization m₁ m₂ z s) x * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.invGenerator m₁ m₂ z s ^ (ν.1 + ν.2)) := by
  rw [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLaurent, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.localizedChartToLaurent_algebraMap]; exact _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.laurentEmbedding_bigradedGenerator Q _ hx

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLaurent_algebraMap_base (a : A) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLaurent Q h₁ h₂ hy (algebraMap A (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.LocalizedChartRing Q h₁ h₂ hy) a) =
    AddMonoidAlgebra.single 0 (algebraMap K (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.ChartLocalization m₁ m₂ z s) (algebraMap A K a)) := by
  rw [IsScalarTower.algebraMap_apply A Q.bigradedAlgebra (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.LocalizedChartRing Q h₁ h₂ hy), _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLaurent_algebraMap]
  change _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.laurentTwist _ (AddMonoidAlgebra.single 0 (algebraMap A K a)) = _
  rw [_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.laurentTwist_single]
  simp [_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.laurentDegree]
  rfl

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLaurent_chartVariable : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLaurent Q h₁ h₂ hy (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.chartVariable h₁ h₂ hy) = AddMonoidAlgebra.single ((1, 0) : ℤ × ℤ) 1 := by
  have h := congrArg (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLaurent Q h₁ h₂ hy) (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.chartVariable_mul h₁ h₂ hy)
  rw [map_mul (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLaurent Q h₁ h₂ hy), map_mul (algebraMap Q.bigradedAlgebra _), map_mul (algebraMap Q.bigradedAlgebra _), map_mul,
    map_mul, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLaurent_homogeneousElement, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLaurent_homogeneousElement, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLaurent_homogeneousElement] at h
  rw [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single] at h
  have hu : IsUnit (algebraMap K (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.ChartLocalization m₁ m₂ z s) m₁ * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.invGenerator m₁ m₂ z s ^ (n + 1 + 0) *
      (algebraMap K (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.ChartLocalization m₁ m₂ z s) m₂ * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.invGenerator m₁ m₂ z s ^ (0 + (n' + 1)))) := by
    have h1 := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.isUnit_algebraMap_of_dvd_chartProduct (m₁ := m₁) (m₂ := m₂) (z := z) (s := s) (x := m₁)
      ⟨m₂ * (m₂ * m₁) * (z * algebraMap A K s), by unfold _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.chartProduct; ring⟩
    have h2 := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.isUnit_algebraMap_of_dvd_chartProduct (m₁ := m₁) (m₂ := m₂) (z := z) (s := s) (x := m₂)
      ⟨m₁ * (m₂ * m₁) * (z * algebraMap A K s), by unfold _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.chartProduct; ring⟩
    exact (h1.mul ((_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.invGenerator_isUnit _ _ _ _).pow _)).mul (h2.mul ((_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.invGenerator_isUnit _ _ _ _).pow _))
  refine (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.isUnit_single_of_isUnit (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.laurentDegree (n + 1, 0) + _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.laurentDegree (0, n' + 1)) hu).mul_right_cancel ?_
  rw [h, AddMonoidAlgebra.single_mul_single, one_mul]
  congr 1
  · simp only [_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.laurentDegree, Prod.mk_add_mk, Prod.mk.injEq]; push_cast; constructor <;> ring
  · ring

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLaurent_generator (hz : z ∈ Q.piece (1, 0)) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLaurent Q h₁ h₂ hy (algebraMap Q.bigradedAlgebra (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.LocalizedChartRing Q h₁ h₂ hy) (Q.generator hz)) =
    AddMonoidAlgebra.single ((0, 1) : ℤ × ℤ) 1 := by
  rw [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLaurent_homogeneousElement]
  congr 1
  show _ * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.invGenerator m₁ m₂ z s ^ 1 = 1
  rw [pow_one]
  linear_combination _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.invGenerator_mul_generator m₁ m₂ z s

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.isUnit_algebraMap_secondGenerator : IsUnit (algebraMap Q.bigradedAlgebra (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.LocalizedChartRing Q h₁ h₂ hy) (Q.generator hy)) := by
  rw [_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.algebraMap_localizedChartRing_eq_comp]
  exact IsLocalization.Away.algebraMap_isUnit (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.toChartRing Q h₁ h₂ (Q.generator hy))

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.chartVariable_mul_eq (hz : z ∈ Q.piece (1, 0)) : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.chartVariable h₁ h₂ hy * algebraMap Q.bigradedAlgebra (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.LocalizedChartRing Q h₁ h₂ hy) (Q.generator hy) =
    algebraMap Q.bigradedAlgebra (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.LocalizedChartRing Q h₁ h₂ hy) (Q.generator hz) * algebraMap A (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.LocalizedChartRing Q h₁ h₂ hy) s := by
  apply _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLaurent_injective Q h₁ h₂ hy
  rw [map_mul, map_mul, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLaurent_chartVariable, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLaurent_homogeneousElement, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLaurent_generator, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLaurent_algebraMap_base, AddMonoidAlgebra.single_mul_single,
    AddMonoidAlgebra.single_mul_single]
  congr 1
  simp only [map_mul, one_mul, mul_one, zero_add, pow_one]
  linear_combination (algebraMap K (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.ChartLocalization m₁ m₂ z s) (algebraMap A K s)) * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.invGenerator_mul_generator m₁ m₂ z s

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.isUnit_algebraMap_generator (hz : z ∈ Q.piece (1, 0)) : IsUnit (algebraMap Q.bigradedAlgebra (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.LocalizedChartRing Q h₁ h₂ hy) (Q.generator hz)) := by
  have h := (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.isUnit_chartVariable h₁ h₂ hy).mul (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.isUnit_algebraMap_secondGenerator Q h₁ h₂ hy)
  rw [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.chartVariable_mul_eq Q h₁ h₂ hy hz] at h
  exact isUnit_of_mul_isUnit_left h

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.isUnit_algebraMap_baseElement (hz : z ∈ Q.piece (1, 0)) : IsUnit (algebraMap A (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.LocalizedChartRing Q h₁ h₂ hy) s) := by
  have h := (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.isUnit_chartVariable h₁ h₂ hy).mul (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.isUnit_algebraMap_secondGenerator Q h₁ h₂ hy)
  rw [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.chartVariable_mul_eq Q h₁ h₂ hy hz] at h
  exact isUnit_of_mul_isUnit_right h

private noncomputable abbrev toLaurentRange : Subring (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.LaurentTarget m₁ m₂ (z * algebraMap A K s)) :=
  RingHom.range (R := _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.LocalizedChartRing Q h₁ h₂ hy)
    (S := _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.LaurentTarget m₁ m₂ (z * algebraMap A K s))
    (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLaurent Q h₁ h₂ hy)

noncomputable def _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.degreeZeroSubring : Subring (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.ChartLocalization m₁ m₂ z s) :=
  (toLaurentRange Q h₁ h₂ hy).comap (AddMonoidAlgebra.singleZeroRingHom (M := ℤ × ℤ))

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.single_neg_inv_mem_range {u : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.LocalizedChartRing Q h₁ h₂ hy} (hu : IsUnit u) {g : ℤ × ℤ} {c : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.ChartLocalization m₁ m₂ z s} (hc : IsUnit c)
    (h : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLaurent Q h₁ h₂ hy u = AddMonoidAlgebra.single g c) :
    AddMonoidAlgebra.single (-g) (↑hc.unit⁻¹ : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.ChartLocalization m₁ m₂ z s) ∈ toLaurentRange Q h₁ h₂ hy := by
  refine ⟨↑hu.unit⁻¹, ?_⟩
  have h1 : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLaurent Q h₁ h₂ hy ↑hu.unit⁻¹ * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLaurent Q h₁ h₂ hy u = 1 := by
    rw [← map_mul, IsUnit.val_inv_mul, map_one]
  have h2 : AddMonoidAlgebra.single (-g) (↑hc.unit⁻¹ : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.ChartLocalization m₁ m₂ z s) * AddMonoidAlgebra.single g c = 1 := by
    rw [AddMonoidAlgebra.single_mul_single, neg_add_cancel, IsUnit.val_inv_mul]; rfl
  rw [h] at h1
  exact (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.isUnit_single_of_isUnit g hc).mul_right_cancel (h1.trans h2.symm)

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.single_one_mem_range_toLaurent (hz : z ∈ Q.piece (1, 0)) (g : ℤ × ℤ) : AddMonoidAlgebra.single g (1 : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.ChartLocalization m₁ m₂ z s) ∈ toLaurentRange Q h₁ h₂ hy := by
  have hT : AddMonoidAlgebra.single ((1, 0) : ℤ × ℤ) (1 : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.ChartLocalization m₁ m₂ z s) ∈ toLaurentRange Q h₁ h₂ hy :=
    ⟨_, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLaurent_chartVariable Q h₁ h₂ hy⟩
  have hT' : AddMonoidAlgebra.single (-((1, 0) : ℤ × ℤ)) (1 : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.ChartLocalization m₁ m₂ z s) ∈ toLaurentRange Q h₁ h₂ hy := by
    have := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.single_neg_inv_mem_range Q h₁ h₂ hy (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.isUnit_chartVariable h₁ h₂ hy) isUnit_one (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLaurent_chartVariable Q h₁ h₂ hy)
    simpa using this
  have hZ : AddMonoidAlgebra.single ((0, 1) : ℤ × ℤ) (1 : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.ChartLocalization m₁ m₂ z s) ∈ toLaurentRange Q h₁ h₂ hy :=
    ⟨_, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLaurent_generator Q h₁ h₂ hy hz⟩
  have hZ' : AddMonoidAlgebra.single (-((0, 1) : ℤ × ℤ)) (1 : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.ChartLocalization m₁ m₂ z s) ∈ toLaurentRange Q h₁ h₂ hy := by
    have := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.single_neg_inv_mem_range Q h₁ h₂ hy (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.isUnit_algebraMap_generator Q h₁ h₂ hy hz) isUnit_one (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLaurent_generator Q h₁ h₂ hy hz)
    simpa using this
  have hmul : ∀ g g' : ℤ × ℤ, AddMonoidAlgebra.single g (1 : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.ChartLocalization m₁ m₂ z s) ∈ toLaurentRange Q h₁ h₂ hy →
      AddMonoidAlgebra.single g' (1 : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.ChartLocalization m₁ m₂ z s) ∈ toLaurentRange Q h₁ h₂ hy →
      AddMonoidAlgebra.single (g + g') (1 : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.ChartLocalization m₁ m₂ z s) ∈ toLaurentRange Q h₁ h₂ hy := by
    intro g g' hg hg'
    have := Subring.mul_mem _ hg hg'
    rwa [AddMonoidAlgebra.single_mul_single, one_mul] at this
  have h0 : AddMonoidAlgebra.single (0 : ℤ × ℤ) (1 : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.ChartLocalization m₁ m₂ z s) ∈ toLaurentRange Q h₁ h₂ hy := by
    rw [← AddMonoidAlgebra.one_def]; exact Subring.one_mem _
  have hA : ∀ a : ℤ, AddMonoidAlgebra.single ((a, 0) : ℤ × ℤ) (1 : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.ChartLocalization m₁ m₂ z s) ∈ toLaurentRange Q h₁ h₂ hy := by
    intro a
    induction a using Int.induction_on with
    | zero => exact h0
    | succ i ih => have := hmul _ _ ih hT; simpa using this
    | pred i ih =>
      have := hmul _ _ ih hT'
      simpa [sub_eq_add_neg] using this
  have hB : ∀ b : ℤ, AddMonoidAlgebra.single ((0, b) : ℤ × ℤ) (1 : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.ChartLocalization m₁ m₂ z s) ∈ toLaurentRange Q h₁ h₂ hy := by
    intro b
    induction b using Int.induction_on with
    | zero => exact h0
    | succ i ih => have := hmul _ _ ih hZ; simpa using this
    | pred i ih =>
      have := hmul _ _ ih hZ'
      simpa [sub_eq_add_neg] using this
  have := hmul _ _ (hA g.1) (hB g.2)
  simpa using this

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.single_mem_range_toLaurent_of_mem {w : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.ChartLocalization m₁ m₂ z s} (hz : z ∈ Q.piece (1, 0)) (hw : w ∈ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.degreeZeroSubring Q h₁ h₂ hy) (g : ℤ × ℤ) :
    AddMonoidAlgebra.single g w ∈ toLaurentRange Q h₁ h₂ hy := by
  have := Subring.mul_mem _ (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.single_one_mem_range_toLaurent Q h₁ h₂ hy hz g) hw
  change AddMonoidAlgebra.single g 1 * AddMonoidAlgebra.single 0 w ∈ _ at this
  rwa [AddMonoidAlgebra.single_mul_single, add_zero, one_mul] at this

end

section
set_option synthInstance.maxHeartbeats 400000
variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K) {n n' : ℕ} {m₁ m₂ : K}
  (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1)) {z : K} {s : A}
  (hy : z * algebraMap A K s ∈ Q.piece (0, 1))

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLaurent_inv_eq_single_neg {u : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.LocalizedChartRing Q h₁ h₂ hy} (hu : IsUnit u) {g : ℤ × ℤ} {c : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.ChartLocalization m₁ m₂ z s} (hc : IsUnit c)
    (h : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLaurent Q h₁ h₂ hy u = AddMonoidAlgebra.single g c) :
    _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLaurent Q h₁ h₂ hy ↑hu.unit⁻¹ = AddMonoidAlgebra.single (-g) (↑hc.unit⁻¹ : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.ChartLocalization m₁ m₂ z s) := by
  have h1 : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLaurent Q h₁ h₂ hy ↑hu.unit⁻¹ * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLaurent Q h₁ h₂ hy u = 1 := by
    rw [← map_mul, IsUnit.val_inv_mul, map_one]
  have h2 : AddMonoidAlgebra.single (-g) (↑hc.unit⁻¹ : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.ChartLocalization m₁ m₂ z s) * AddMonoidAlgebra.single g c = 1 := by
    rw [AddMonoidAlgebra.single_mul_single, neg_add_cancel, IsUnit.val_inv_mul]; rfl
  rw [h] at h1
  exact (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.isUnit_single_of_isUnit g hc).mul_right_cancel (h1.trans h2.symm)

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.mem_degreeZeroSubring_of_single_mem_range (hz : z ∈ Q.piece (1, 0)) {g : ℤ × ℤ} {w : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.ChartLocalization m₁ m₂ z s}
    (h : AddMonoidAlgebra.single g w ∈ toLaurentRange Q h₁ h₂ hy) : w ∈ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.degreeZeroSubring Q h₁ h₂ hy := by
  have := Subring.mul_mem _ (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.single_one_mem_range_toLaurent Q h₁ h₂ hy hz (-g)) h
  rw [AddMonoidAlgebra.single_mul_single, neg_add_cancel, one_mul] at this
  exact this

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.scaled_mem_degreeZeroSubring (hz : z ∈ Q.piece (1, 0)) {ν : ℕ × ℕ} {x : K} (hx : x ∈ Q.piece ν) :
    algebraMap K (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.ChartLocalization m₁ m₂ z s) x * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.invGenerator m₁ m₂ z s ^ (ν.1 + ν.2) ∈ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.degreeZeroSubring Q h₁ h₂ hy :=
  _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.mem_degreeZeroSubring_of_single_mem_range Q h₁ h₂ hy hz ⟨_, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLaurent_homogeneousElement Q h₁ h₂ hy hx⟩

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.algebraMap_base_mem_degreeZeroSubring (a : A) : algebraMap K (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.ChartLocalization m₁ m₂ z s) (algebraMap A K a) ∈ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.degreeZeroSubring Q h₁ h₂ hy :=
  ⟨_, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLaurent_algebraMap_base Q h₁ h₂ hy a⟩

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.inv_baseElement_mem_degreeZeroSubring (hz : z ∈ Q.piece (1, 0)) :
    (↑(_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.isUnit_algebraMap_of_dvd_chartProduct (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.baseElement_dvd_chartProduct m₁ m₂ z s)).unit⁻¹ : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.ChartLocalization m₁ m₂ z s) ∈ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.degreeZeroSubring Q h₁ h₂ hy := by
  have h := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLaurent_inv_eq_single_neg Q h₁ h₂ hy (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.isUnit_algebraMap_baseElement Q h₁ h₂ hy hz) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.isUnit_algebraMap_of_dvd_chartProduct (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.baseElement_dvd_chartProduct m₁ m₂ z s)) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLaurent_algebraMap_base Q h₁ h₂ hy s)
  rw [neg_zero] at h
  exact ⟨_, h⟩

noncomputable def _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.chartUnitValue (n n' : ℕ) (m₁ m₂ z : K) (s : A) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.ChartLocalization m₁ m₂ z s :=
  algebraMap K _ (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.chartProduct m₁ m₂ (z * algebraMap A K s)) * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.invGenerator m₁ m₂ z s ^ ((_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.chartProductDegree n n').1 + (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.chartProductDegree n n').2)

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.chartUnitValue_isUnit (n n' : ℕ) (m₁ m₂ z : K) (s : A) : IsUnit (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.chartUnitValue n n' m₁ m₂ z s) :=
  (IsLocalization.Away.algebraMap_isUnit _).mul ((_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.invGenerator_isUnit _ _ _ _).pow _)

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLaurent_chartUnit : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLaurent Q h₁ h₂ hy (algebraMap Q.bigradedAlgebra (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.LocalizedChartRing Q h₁ h₂ hy) (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.chartProductElement Q h₁ h₂ hy)) =
    AddMonoidAlgebra.single (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.laurentDegree (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.chartProductDegree n n')) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.chartUnitValue n n' m₁ m₂ z s) := by
  rw [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLaurent_algebraMap, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.coe_chartProductElement, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.laurentTwist_single]; rfl

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.isUnit_algebraMap_chartUnit : IsUnit (algebraMap Q.bigradedAlgebra (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.LocalizedChartRing Q h₁ h₂ hy) (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.chartProductElement Q h₁ h₂ hy)) :=
  IsLocalization.Away.algebraMap_isUnit _

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.inv_chartUnitValue_mem_degreeZeroSubring (hz : z ∈ Q.piece (1, 0)) :
    (↑(_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.chartUnitValue_isUnit n n' m₁ m₂ z s).unit⁻¹ : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.ChartLocalization m₁ m₂ z s) ∈ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.degreeZeroSubring Q h₁ h₂ hy :=
  _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.mem_degreeZeroSubring_of_single_mem_range Q h₁ h₂ hy hz ⟨_, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLaurent_inv_eq_single_neg Q h₁ h₂ hy (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.isUnit_algebraMap_chartUnit Q h₁ h₂ hy) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.chartUnitValue_isUnit _ _ _ _ _ _)
    (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLaurent_chartUnit Q h₁ h₂ hy)⟩

noncomputable def _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.degreeZeroLaurentMap : AddMonoidAlgebra (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.degreeZeroSubring Q h₁ h₂ hy) (ℤ × ℤ) →+* _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.LaurentTarget m₁ m₂ (z * algebraMap A K s) :=
  AddMonoidAlgebra.mapRingHom (ℤ × ℤ) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.degreeZeroSubring Q h₁ h₂ hy).subtype

private noncomputable abbrev degreeZeroLaurentMapRange : Subring (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.LaurentTarget m₁ m₂ (z * algebraMap A K s)) :=
  RingHom.range (R := AddMonoidAlgebra (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.degreeZeroSubring Q h₁ h₂ hy) (ℤ × ℤ))
    (S := _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.LaurentTarget m₁ m₂ (z * algebraMap A K s))
    (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.degreeZeroLaurentMap Q h₁ h₂ hy)

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.degreeZeroLaurentMap_single (g : ℤ × ℤ) (e : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.degreeZeroSubring Q h₁ h₂ hy) :
    _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.degreeZeroLaurentMap Q h₁ h₂ hy (AddMonoidAlgebra.single g e) = AddMonoidAlgebra.single g (e : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.ChartLocalization m₁ m₂ z s) :=
  AddMonoidAlgebra.mapRingHom_single _ _ _

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.degreeZeroLaurentMap_injective : Function.Injective (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.degreeZeroLaurentMap Q h₁ h₂ hy) := by
  intro p q hpq
  apply AddMonoidAlgebra.coeff_injective
  ext g
  have := congrArg (fun r => AddMonoidAlgebra.coeff r g) hpq
  simp only [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.degreeZeroLaurentMap, AddMonoidAlgebra.coeff_mapRingHom] at this
  exact this

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.range_degreeZeroLaurentMap_le (hz : z ∈ Q.piece (1, 0)) : degreeZeroLaurentMapRange Q h₁ h₂ hy ≤ toLaurentRange Q h₁ h₂ hy := by
  rintro _ ⟨p, rfl⟩
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => rw [map_zero]; exact Subring.zero_mem _
  | add p q hp hq => rw [map_add]; exact Subring.add_mem _ hp hq
  | single g e => rw [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.degreeZeroLaurentMap_single]; exact _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.single_mem_range_toLaurent_of_mem Q h₁ h₂ hy hz e.2 g

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.laurentTwist_mem_range_degreeZeroLaurentMap (hz : z ∈ Q.piece (1, 0)) {σ : AddMonoidAlgebra K (ℕ × ℕ)} (hσ : σ ∈ Q.bigradedAlgebra) :
    _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.laurentTwist (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.invGenerator m₁ m₂ z s) σ ∈ degreeZeroLaurentMapRange Q h₁ h₂ hy := by
  induction hσ using Algebra.adjoin_induction with
  | mem p hp =>
    obtain ⟨ν, x, hx, rfl⟩ := hp
    refine ⟨AddMonoidAlgebra.single (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.laurentDegree ν) ⟨_, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.scaled_mem_degreeZeroSubring Q h₁ h₂ hy hz hx⟩, ?_⟩
    rw [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.degreeZeroLaurentMap_single, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.bigradedMonomial, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.laurentTwist_single]
  | algebraMap r =>
    refine ⟨AddMonoidAlgebra.single 0 ⟨_, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.algebraMap_base_mem_degreeZeroSubring Q h₁ h₂ hy r⟩, ?_⟩
    rw [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.degreeZeroLaurentMap_single, AddMonoidAlgebra.coe_algebraMap, Function.comp_apply, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.laurentTwist_single]
    simp [_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.laurentDegree]
    rfl
  | add x y _ _ hx' hy' => rw [map_add]; exact Subring.add_mem _ hx' hy'
  | mul x y _ _ hx' hy' => rw [map_mul]; exact Subring.mul_mem _ hx' hy'

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.range_toLaurent_le (hz : z ∈ Q.piece (1, 0)) : toLaurentRange Q h₁ h₂ hy ≤ degreeZeroLaurentMapRange Q h₁ h₂ hy := by
  rintro _ ⟨x, rfl⟩
  obtain ⟨k, σ, hσ⟩ := IsLocalization.Away.surj (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.chartProductElement Q h₁ h₂ hy) x
  have hu := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.isUnit_algebraMap_chartUnit Q h₁ h₂ hy
  have hx : x = algebraMap Q.bigradedAlgebra (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.LocalizedChartRing Q h₁ h₂ hy) σ * (↑hu.unit⁻¹) ^ k := by
    rw [← hσ, mul_assoc, ← mul_pow, IsUnit.mul_val_inv, one_pow, mul_one]
  rw [hx, map_mul, map_pow, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLaurent_algebraMap]
  refine Subring.mul_mem _ (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.laurentTwist_mem_range_degreeZeroLaurentMap Q h₁ h₂ hy hz σ.2) (Subring.pow_mem _ ?_ _)
  rw [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLaurent_inv_eq_single_neg Q h₁ h₂ hy hu (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.chartUnitValue_isUnit _ _ _ _ _ _) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLaurent_chartUnit Q h₁ h₂ hy)]
  exact ⟨AddMonoidAlgebra.single _ ⟨_, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.inv_chartUnitValue_mem_degreeZeroSubring Q h₁ h₂ hy hz⟩, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.degreeZeroLaurentMap_single _ _ _ _ _ _⟩

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.range_toLaurent_eq (hz : z ∈ Q.piece (1, 0)) : toLaurentRange Q h₁ h₂ hy = degreeZeroLaurentMapRange Q h₁ h₂ hy :=
  le_antisymm (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.range_toLaurent_le Q h₁ h₂ hy hz) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.range_degreeZeroLaurentMap_le Q h₁ h₂ hy hz)

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLaurent_rangeRestrict_bijective : Function.Bijective (RingHom.rangeRestrict
    (R := _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.LocalizedChartRing Q h₁ h₂ hy)
    (S := _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.LaurentTarget m₁ m₂ (z * algebraMap A K s))
    (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLaurent Q h₁ h₂ hy)) :=
  ⟨fun _ _ h => _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLaurent_injective Q h₁ h₂ hy (congrArg Subtype.val h), RingHom.rangeRestrict_surjective _⟩

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.degreeZeroLaurentMap_rangeRestrict_bijective : Function.Bijective (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.degreeZeroLaurentMap Q h₁ h₂ hy).rangeRestrict :=
  ⟨fun _ _ h => _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.degreeZeroLaurentMap_injective Q h₁ h₂ hy (congrArg Subtype.val h), RingHom.rangeRestrict_surjective _⟩

noncomputable def _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.equivLaurent (hz : z ∈ Q.piece (1, 0)) : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.LocalizedChartRing Q h₁ h₂ hy ≃+* AddMonoidAlgebra (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.degreeZeroSubring Q h₁ h₂ hy) (ℤ × ℤ) :=
  (RingEquiv.ofBijective _ (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLaurent_rangeRestrict_bijective Q h₁ h₂ hy)).trans ((RingEquiv.subringCongr (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.range_toLaurent_eq Q h₁ h₂ hy hz)).trans
    (RingEquiv.ofBijective _ (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.degreeZeroLaurentMap_rangeRestrict_bijective Q h₁ h₂ hy)).symm)

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.degreeZeroLaurentMap_equivLaurent (hz : z ∈ Q.piece (1, 0)) (x : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.LocalizedChartRing Q h₁ h₂ hy) :
    _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.degreeZeroLaurentMap Q h₁ h₂ hy (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.equivLaurent Q h₁ h₂ hy hz x) = _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLaurent Q h₁ h₂ hy x := by
  have key := congrArg Subtype.val ((RingEquiv.ofBijective _ (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.degreeZeroLaurentMap_rangeRestrict_bijective Q h₁ h₂ hy)).apply_symm_apply
    ((RingEquiv.subringCongr (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.range_toLaurent_eq Q h₁ h₂ hy hz)) ((RingEquiv.ofBijective _ (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLaurent_rangeRestrict_bijective Q h₁ h₂ hy)) x)))
  exact key

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.equivLaurent_chartVariable (hz : z ∈ Q.piece (1, 0)) :
    _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.equivLaurent Q h₁ h₂ hy hz (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.chartVariable h₁ h₂ hy) = AddMonoidAlgebra.single ((1, 0) : ℤ × ℤ) 1 := by
  apply _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.degreeZeroLaurentMap_injective Q h₁ h₂ hy
  rw [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.degreeZeroLaurentMap_equivLaurent, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLaurent_chartVariable, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.degreeZeroLaurentMap_single]; rfl

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.equivLaurent_algebraMap_base (hz : z ∈ Q.piece (1, 0)) (a : A) :
    _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.equivLaurent Q h₁ h₂ hy hz (algebraMap A (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.LocalizedChartRing Q h₁ h₂ hy) a) =
      AddMonoidAlgebra.single 0 ⟨_, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.algebraMap_base_mem_degreeZeroSubring Q h₁ h₂ hy a⟩ := by
  apply _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.degreeZeroLaurentMap_injective Q h₁ h₂ hy
  rw [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.degreeZeroLaurentMap_equivLaurent, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLaurent_algebraMap_base, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.degreeZeroLaurentMap_single]

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.laurentDegree_nsmul (k : ℕ) (ν : ℕ × ℕ) : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.laurentDegree (k • ν) = k • _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.laurentDegree ν := by
  induction k with
  | zero => simp [_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.laurentDegree]
  | succ k ih => rw [succ_nsmul, succ_nsmul, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.laurentDegree_add, ih]

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.exists_homogeneous_of_mem_degreeZeroSubring {w : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.ChartLocalization m₁ m₂ z s} (hw : w ∈ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.degreeZeroSubring Q h₁ h₂ hy) : ∃ k : ℕ, ∃ x ∈ Q.piece (k • _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.chartProductDegree n n'),
    w * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.chartUnitValue n n' m₁ m₂ z s ^ k =
      algebraMap K _ x * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.invGenerator m₁ m₂ z s ^ ((k • _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.chartProductDegree n n').1 + (k • _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.chartProductDegree n n').2) := by
  obtain ⟨r, hr⟩ := hw
  change _ = AddMonoidAlgebra.single 0 w at hr
  obtain ⟨k, σ, hσ⟩ := IsLocalization.Away.surj (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.chartProductElement Q h₁ h₂ hy) r
  have h := congrArg (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLaurent Q h₁ h₂ hy) hσ
  rw [map_mul, map_pow, hr, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLaurent_chartUnit, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLaurent_algebraMap, AddMonoidAlgebra.single_pow,
    AddMonoidAlgebra.single_mul_single, zero_add] at h
  refine ⟨k, (σ : AddMonoidAlgebra K (ℕ × ℕ)).coeff (k • _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.chartProductDegree n n'), _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.coeff_mem_gradedPiece Q σ.2 _, ?_⟩
  have hc := congrArg (fun p => AddMonoidAlgebra.coeff p (k • _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.laurentDegree (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.chartProductDegree n n'))) h
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same, ← _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.laurentDegree_nsmul, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.laurentTwist_coeff] at hc
  exact hc

end

end

end Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.DegreeZeroSubring
