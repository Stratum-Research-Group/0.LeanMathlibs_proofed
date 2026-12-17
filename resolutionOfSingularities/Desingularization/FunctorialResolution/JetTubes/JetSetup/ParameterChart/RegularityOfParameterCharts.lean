import Desingularization.FunctorialResolution.JetTubes.JetSetup.PatchAtlas.Defs
import Desingularization.SemistableReduction.FunctionFieldModels.RegularParameters
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartProperties
import Desingularization.Statements
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RegularParametersSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.SemistableReduction.SeriesFamilies.DeformationDefs
import Desingularization.StatementDefinitionsSupplement
universe u

namespace Desingularization.FunctorialResolution.JetTubes

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra

noncomputable section

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m)

def polynomialChart : Subalgebra k S.AmbientFunctionField :=
  (IsScalarTower.toAlgHom k (MvPolynomial (Fin S.L ⊕ Unit ⊕ Fin S.jetData.rank) k) S.AmbientFunctionField).range

def torusChart : Subalgebra k S.AmbientFunctionField :=
  Algebra.adjoin k (Set.range S.ambientCoordinate ∪ {(S.ambientCoordinate (Sum.inr (Sum.inl ())))⁻¹})

namespace ParameterChart

theorem parameter_ne_zero : S.tCoordinate ≠ 0 := by
  rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective _ _)]
  exact MvPolynomial.X_ne_zero _

theorem parameter_mem_polynomialChart : S.tCoordinate ∈ S.polynomialChart := ⟨MvPolynomial.X _, rfl⟩

theorem polynomialChart_le_torusChart : S.polynomialChart ≤ S.torusChart := by
  intro x hx
  obtain ⟨p, rfl⟩ := (AlgHom.mem_range _).1 hx
  clear hx
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
    exact Subalgebra.algebraMap_mem _ c
  | add p q hp hq =>
    rw [map_add]
    exact add_mem hp hq
  | mul_X p v hp =>
    rw [map_mul]
    exact mul_mem hp (Algebra.subset_adjoin (Or.inl ⟨v, rfl⟩))

theorem exists_parameter_pow_mul_mem_polynomialChart {x : S.AmbientFunctionField} (hx : x ∈ S.torusChart) : ∃ n : ℕ, S.tCoordinate ^ n * x ∈ S.polynomialChart := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨v, rfl⟩ | hx
    · exact ⟨0, by rw [pow_zero, one_mul]; exact ⟨MvPolynomial.X v, rfl⟩⟩
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      exact ⟨1, by rw [pow_one, mul_inv_cancel₀ (_root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.ParameterChart.parameter_ne_zero S)]; exact one_mem _⟩
  | algebraMap c => exact ⟨0, by rw [pow_zero, one_mul]; exact Subalgebra.algebraMap_mem _ c⟩
  | add x y _ _ hx hy =>
    obtain ⟨n, hn⟩ := hx
    obtain ⟨m, hm⟩ := hy
    refine ⟨n + m, ?_⟩
    have e : S.tCoordinate ^ (n + m) * (x + y) = S.tCoordinate ^ m * (S.tCoordinate ^ n * x) + S.tCoordinate ^ n * (S.tCoordinate ^ m * y) := by
      ring
    rw [e]
    exact add_mem (mul_mem (pow_mem (parameter_mem_polynomialChart S) _) hn) (mul_mem (pow_mem (parameter_mem_polynomialChart S) _) hm)
  | mul x y _ _ hx hy =>
    obtain ⟨n, hn⟩ := hx
    obtain ⟨m, hm⟩ := hy
    refine ⟨n + m, ?_⟩
    have e : S.tCoordinate ^ (n + m) * (x * y) = (S.tCoordinate ^ n * x) * (S.tCoordinate ^ m * y) := by ring
    rw [e]
    exact mul_mem hn hm

theorem isUnitIn_mul {R : Subalgebra k S.AmbientFunctionField} {x y : S.AmbientFunctionField} (hx : _root_.Desingularization.LogRegularModels.IsUnitIn R x) (hy : _root_.Desingularization.LogRegularModels.IsUnitIn R y) : _root_.Desingularization.LogRegularModels.IsUnitIn R (x * y) :=
  ⟨mul_mem hx.1 hy.1, mul_ne_zero hx.2.1 hy.2.1, by rw [mul_inv]; exact mul_mem hx.2.2 hy.2.2⟩

theorem isUnitIn_pow {R : Subalgebra k S.AmbientFunctionField} {x : S.AmbientFunctionField} (hx : _root_.Desingularization.LogRegularModels.IsUnitIn R x) (n : ℕ) : _root_.Desingularization.LogRegularModels.IsUnitIn R (x ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact ⟨one_mem _, one_ne_zero, by rw [inv_one]; exact one_mem _⟩
  | succ n ih =>
    rw [pow_succ]
    exact isUnitIn_mul S ih hx

variable [Desingularization.PerfectBaseField k]

theorem mem_spec_polynomialChart_of_mem_spec_torusChart {R₀ : Subalgebra k S.AmbientFunctionField} (h : R₀ ∈ _root_.Desingularization.LogRegularModels.spec S.torusChart) : R₀ ∈ _root_.Desingularization.LogRegularModels.spec S.polynomialChart := by
  have hB := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k
  obtain ⟨hloc, hle, hfr⟩ := hB.spec_iff.1 h
  refine hB.spec_iff.2 ⟨hloc, (polynomialChart_le_torusChart S).trans hle, fun x hx => ?_⟩
  obtain ⟨a, ha, b, hb, hbu, rfl⟩ := hfr x hx
  obtain ⟨n, hn⟩ := exists_parameter_pow_mul_mem_polynomialChart S ha
  obtain ⟨m, hm⟩ := exists_parameter_pow_mul_mem_polynomialChart S hb
  have hTu : _root_.Desingularization.LogRegularModels.IsUnitIn R₀ S.tCoordinate :=
    ⟨hle (Algebra.subset_adjoin (Or.inl ⟨_, rfl⟩)), _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.ParameterChart.parameter_ne_zero S, hle (Algebra.subset_adjoin (Or.inr rfl))⟩
  refine ⟨S.tCoordinate ^ m * (S.tCoordinate ^ n * a), mul_mem (pow_mem (parameter_mem_polynomialChart S) _) hn,
    S.tCoordinate ^ n * (S.tCoordinate ^ m * b), mul_mem (pow_mem (parameter_mem_polynomialChart S) _) hm,
    isUnitIn_mul S (_root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.ParameterChart.isUnitIn_pow S hTu n) (isUnitIn_mul S (_root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.ParameterChart.isUnitIn_pow S hTu m) hbu), ?_⟩
  have hc : S.tCoordinate ^ m * S.tCoordinate ^ n ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (_root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.ParameterChart.parameter_ne_zero S)) (pow_ne_zero _ (_root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.ParameterChart.parameter_ne_zero S))
  rw [← mul_div_mul_left a b hc]
  congr 1 <;> ring

theorem isRegularLocalRing_of_mem_spec_torusChart {R₀ : Subalgebra k S.AmbientFunctionField} (h : R₀ ∈ _root_.Desingularization.LogRegularModels.spec S.torusChart) : IsRegularLocalRing R₀ := by
  have hB := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k
  have hP := mem_spec_polynomialChart_of_mem_spec_torusChart S h
  have hle : S.polynomialChart ≤ R₀ := (hB.spec_iff.1 hP).2.1
  obtain ⟨p, hp, -, -, hloc⟩ := hB.atPrime hle hP
  let _ : Algebra S.polynomialChart R₀ := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  have hk : IsRegularRing k := inferInstance
  have hM : IsRegularRing (MvPolynomial (Fin S.L ⊕ Unit ⊕ Fin S.jetData.rank) k) :=
    MvPolynomial.isRegularRing_of_isRegularRing k
  have hPr : IsRegularRing S.polynomialChart := IsRegularRing.of_ringEquiv
    (AlgEquiv.ofInjective (IsScalarTower.toAlgHom k (MvPolynomial (Fin S.L ⊕ Unit ⊕ Fin S.jetData.rank) k) S.AmbientFunctionField)
      (IsFractionRing.injective _ _)).toRingEquiv
  have hL : IsRegularLocalRing (Localization.AtPrime p) := hPr.isRegularLocalRing_localization p
  exact IsRegularLocalRing.of_ringEquiv
    (IsLocalization.algEquiv p.primeCompl (Localization.AtPrime p) R₀).toRingEquiv

end ParameterChart

namespace PatchAtlas

variable {S} (D : S.PatchAtlas)

theorem ambient_le_affineChart (i : D.ChartIndex) : S.baseAlgebra ≤ D.affineChart i :=
  (Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupChartDescription.le_normalize _).trans ((Desingularization.SemistableReduction.BirationalAlgebra.ChartGradings.le_away _ _).trans ((Desingularization.SemistableReduction.BirationalAlgebra.ChartGradings.le_away _ _).trans
    ((Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupComp.le_normalizedBlowupChart _ _ _).trans ((Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupComp.le_normalizedBlowupChart _ _ _).trans
      (Desingularization.SemistableReduction.BirationalAlgebra.ChartGradings.le_away _ _)))))

theorem coordinate_mem_affineChart (i : D.ChartIndex) (v : Fin S.L ⊕ Unit ⊕ Fin S.jetData.rank) : S.ambientCoordinate v ∈ D.affineChart i :=
  D.ambient_le_affineChart i (Algebra.subset_adjoin (Or.inl ⟨v, rfl⟩))

variable [Desingularization.PerfectBaseField k]

theorem coordinate_mem_of_mem_totalSpace {R : Subalgebra k S.AmbientFunctionField} (hR : R ∈ D.resolvedSpace) (v : Fin S.L ⊕ Unit ⊕ Fin S.jetData.rank) :
    S.ambientCoordinate v ∈ R := by
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hR
  exact ((Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k).spec_iff.1 hi).2.1 (D.coordinate_mem_affineChart i v)

theorem isRegularLocalRing_of_span_parameter (hvar : _root_.Desingularization.LogRegularModels.IsNormalVariety D.resolvedSpace) (hall : ∀ R ∈ _root_.Desingularization.LogRegularModels.spec S.torusChart, R ∈ D.resolvedSpace) {R : Subalgebra k S.AmbientFunctionField}
    (hR : R ∈ D.resolvedSpace) (h1 : (1 : S.AmbientFunctionField) ∈ _root_.Desingularization.LogRegularModels.spanIn R {S.tCoordinate}) : IsRegularLocalRing R := by
  have hB := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hR
  have hloc : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R := (hB.spec_iff.1 hi).1
  have hTinv : S.tCoordinate⁻¹ ∈ R := by
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (SetLike.mem_coe.1 h1)
    have ha' : (a : S.AmbientFunctionField) * S.tCoordinate = 1 := ha
    rw [← eq_inv_of_mul_eq_one_left ha']
    exact a.2
  have hBR : S.torusChart ≤ R := Algebra.adjoin_le (Set.union_subset
    (Set.range_subset_iff.2 fun v => D.coordinate_mem_of_mem_totalSpace hR v) (Set.singleton_subset_iff.2 hTinv))
  obtain ⟨R₀, ⟨hR₀, hdom⟩, -⟩ := hB.centre hloc hBR
  have e : R = R₀ := (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties k).dom_eq hvar hR (hall R₀ hR₀) hloc ⟨le_rfl, subset_rfl⟩ hdom
  rw [e]
  exact ParameterChart.isRegularLocalRing_of_mem_spec_torusChart S hR₀

end PatchAtlas

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
