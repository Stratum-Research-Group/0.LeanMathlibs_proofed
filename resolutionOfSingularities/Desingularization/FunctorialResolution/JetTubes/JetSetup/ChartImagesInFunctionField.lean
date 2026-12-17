import Desingularization.FunctorialResolution.JetTubes.JetSetup.MapsToFunctionField
import Desingularization.Statements
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.SemistableReduction.SeriesFamilies.DeformationDefs
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

universe u

namespace Desingularization.FunctorialResolution.JetTubes

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra

noncomputable section

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] {S : JetSetup k A K Q q m}

def localizedRingToField {h : MvPolynomial (Fin S.L) k} (hh : S.baseEmbedding h ≠ 0) (b : S.DilatationPolynomialRing h) (hb : toField hh b ≠ 0) :
    S.ParameterAwayLocalization h b →+* S.AmbientFunctionField :=
  IsLocalization.Away.lift (b * S.chartParameter h) (g := toField hh)
    (by rw [map_mul, toField_parameter]; exact (mul_ne_zero hb S.parameter_ne_zero).isUnit)

theorem localizedRingToField_algebraMap {h : MvPolynomial (Fin S.L) k} (hh : S.baseEmbedding h ≠ 0) (b : S.DilatationPolynomialRing h) (hb : toField hh b ≠ 0)
    (z : S.DilatationPolynomialRing h) : localizedRingToField hh b hb (algebraMap _ _ z) = toField hh z := by
  unfold localizedRingToField
  exact IsLocalization.lift_eq _ z

theorem localizedRingToField_invSelf {h : MvPolynomial (Fin S.L) k} (hh : S.baseEmbedding h ≠ 0) (b : S.DilatationPolynomialRing h) (hb : toField hh b ≠ 0) :
    localizedRingToField hh b hb (IsLocalization.Away.invSelf (b * S.chartParameter h)) = (toField hh b * S.tCoordinate)⁻¹ := by
  have hmul : localizedRingToField hh b hb (algebraMap _ (Localization.Away (b * S.chartParameter h)) (b * S.chartParameter h) *
      IsLocalization.Away.invSelf (b * S.chartParameter h)) = 1 := by
    rw [IsLocalization.Away.mul_invSelf, map_one]
  rw [map_mul, localizedRingToField_algebraMap, map_mul, toField_parameter] at hmul
  exact eq_inv_of_mul_eq_one_right hmul

def blowupRingToField {h : MvPolynomial (Fin S.L) k} (hh : S.baseEmbedding h ≠ 0) (𝔞 : Ideal (S.DilatationPolynomialRing h)) (b : S.DilatationPolynomialRing h)
    (hb : toField hh b ≠ 0) : S.normalizedChart h 𝔞 b →+* S.AmbientFunctionField :=
  (localizedRingToField hh b hb).comp (S.normalizedChart h 𝔞 b).val.toRingHom

def localizedChart {h : MvPolynomial (Fin S.L) k} (hh : S.baseEmbedding h ≠ 0) (b : S.DilatationPolynomialRing h) : Subalgebra k S.AmbientFunctionField :=
  Desingularization.SemistableReduction.BirationalAlgebra.away (Desingularization.SemistableReduction.BirationalAlgebra.away S.normalizedBaseAlgebra (S.baseEmbedding h)) (toField hh b)

def adjoinedBlowupChart {h : MvPolynomial (Fin S.L) k} (hh : S.baseEmbedding h ≠ 0) (𝔞 : Ideal (S.DilatationPolynomialRing h)) (b : S.DilatationPolynomialRing h) :
    Subalgebra k S.AmbientFunctionField :=
  Algebra.adjoin k ((localizedChart hh b : Set S.AmbientFunctionField) ∪
    (fun f => f / S.tCoordinate ^ S.innerBound) '' insert (S.tCoordinate ^ S.innerBound) (toField hh '' (𝔞 : Set (S.DilatationPolynomialRing h))))

def idealBlowupChart {h : MvPolynomial (Fin S.L) k} (hh : S.baseEmbedding h ≠ 0) (𝔞 : Ideal (S.DilatationPolynomialRing h)) (b : S.DilatationPolynomialRing h) :
    Subalgebra k S.AmbientFunctionField :=
  Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart (localizedChart hh b) (insert (S.tCoordinate ^ S.innerBound) (toField hh '' (𝔞 : Set (S.DilatationPolynomialRing h)))) (S.tCoordinate ^ S.innerBound)

theorem localizedAmbient_le_localizedChart {h : MvPolynomial (Fin S.L) k} (hh : S.baseEmbedding h ≠ 0) (b : S.DilatationPolynomialRing h) :
    localizedAmbient (S := S) h ≤ localizedChart hh b := by
  unfold localizedAmbient localizedChart Desingularization.SemistableReduction.BirationalAlgebra.away
  refine Algebra.adjoin_le ?_
  rintro x (hx | hx)
  · refine Algebra.subset_adjoin (Or.inl (Algebra.subset_adjoin (Or.inl ?_)))
    unfold JetSetup.normalizedBaseAlgebra Desingularization.LogRegularModels.normalization
    exact Algebra.subset_adjoin (isIntegral_algebraMap (R := S.baseAlgebra) (x := ⟨x, hx⟩))
  · exact Algebra.subset_adjoin (Or.inl (Algebra.subset_adjoin (Or.inr hx)))

theorem toField_mem_localizedChart {h : MvPolynomial (Fin S.L) k} (hh : S.baseEmbedding h ≠ 0) (b z : S.DilatationPolynomialRing h) :
    toField hh z ∈ localizedChart hh b := by
  exact localizedAmbient_le_localizedChart hh b (toField_mem_localizedAmbient hh z)

theorem mul_pow_mul_inv_mul_pow {F : Type*} [Field F] (x y t : F) (n : ℕ) (hy : y ≠ 0) (ht : t ≠ 0) :
    x * y ^ n * ((y * t)⁻¹) ^ n = x / t ^ n := by
  rw [inv_pow, mul_pow, div_eq_mul_inv, mul_assoc, mul_inv, ← mul_assoc (y ^ n),
    mul_inv_cancel₀ (pow_ne_zero n hy), one_mul]

theorem localizedChart_le_adjoinedBlowupChart {h : MvPolynomial (Fin S.L) k} (hh : S.baseEmbedding h ≠ 0) (𝔞 : Ideal (S.DilatationPolynomialRing h)) (b : S.DilatationPolynomialRing h) :
    localizedChart hh b ≤ adjoinedBlowupChart hh 𝔞 b := by
  intro x hx
  exact Algebra.subset_adjoin (Or.inl hx)

theorem div_parameter_pow_mem_adjoinedBlowupChart {h : MvPolynomial (Fin S.L) k} (hh : S.baseEmbedding h ≠ 0) (𝔞 : Ideal (S.DilatationPolynomialRing h)) (b : S.DilatationPolynomialRing h)
    (a : S.DilatationPolynomialRing h) (ha : a ∈ 𝔞) : toField hh a / S.tCoordinate ^ S.innerBound ∈ adjoinedBlowupChart hh 𝔞 b := by
  exact Algebra.subset_adjoin (Or.inr ⟨toField hh a, Set.mem_insert_of_mem _ ⟨a, ha, rfl⟩, rfl⟩)

set_option maxHeartbeats 4000000 in
theorem localizedRingToField_mem_adjoinedBlowupChart {h : MvPolynomial (Fin S.L) k} (hh : S.baseEmbedding h ≠ 0) (𝔞 : Ideal (S.DilatationPolynomialRing h)) (b : S.DilatationPolynomialRing h)
    (hb : toField hh b ≠ 0) (x : S.ParameterAwayLocalization h b) (hx : x ∈ S.adjoinedChart h 𝔞 b) : localizedRingToField hh b hb x ∈ adjoinedBlowupChart hh 𝔞 b := by
  have hloc : ∀ z, toField hh z ∈ adjoinedBlowupChart hh 𝔞 b := fun z =>
    localizedChart_le_adjoinedBlowupChart hh 𝔞 b (toField_mem_localizedChart hh b z)
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | ⟨a, ha, rfl⟩
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      rw [map_mul, localizedRingToField_algebraMap, localizedRingToField_invSelf, toField_parameter,
        mul_inv, mul_comm, mul_assoc, inv_mul_cancel₀ S.parameter_ne_zero, mul_one]
      refine localizedChart_le_adjoinedBlowupChart hh 𝔞 b ?_
      exact Algebra.subset_adjoin (Or.inr rfl)
    · rw [map_mul, map_pow, localizedRingToField_algebraMap, localizedRingToField_invSelf, map_mul, map_pow,
        mul_pow_mul_inv_mul_pow _ _ _ _ hb S.parameter_ne_zero]
      exact div_parameter_pow_mem_adjoinedBlowupChart hh 𝔞 b a ha
  | algebraMap r =>
    rw [localizedRingToField_algebraMap]
    exact hloc r
  | add x y _ _ hx hy =>
    rw [map_add]
    exact add_mem hx hy
  | mul x y _ _ hx hy =>
    rw [map_mul]
    exact mul_mem hx hy

theorem blowupRingToField_mem {h : MvPolynomial (Fin S.L) k} (hh : S.baseEmbedding h ≠ 0) (𝔞 : Ideal (S.DilatationPolynomialRing h)) (b : S.DilatationPolynomialRing h)
    (hb : toField hh b ≠ 0) (z : S.normalizedChart h 𝔞 b) : blowupRingToField hh 𝔞 b hb z ∈ idealBlowupChart hh 𝔞 b := by
  letI : CommRing (S.ParameterAwayLocalization h b) := OreLocalization.instCommRing
  have hz : IsIntegral (S.adjoinedChart h 𝔞 b) (z : S.ParameterAwayLocalization h b) := by
    have hmem := z.2
    unfold JetSetup.normalizedChart at hmem
    rwa [Subalgebra.mem_restrictScalars, mem_integralClosure_iff] at hmem
  have hint : IsIntegral (adjoinedBlowupChart hh 𝔞 b) (blowupRingToField hh 𝔞 b hb z) :=
    IsIntegral.map_of_comp_eq
      (RingHom.codRestrict ((localizedRingToField hh b hb).comp (S.adjoinedChart h 𝔞 b).val.toRingHom)
        (adjoinedBlowupChart hh 𝔞 b) (fun x => localizedRingToField_mem_adjoinedBlowupChart hh 𝔞 b hb x x.2))
      (localizedRingToField hh b hb) (by ext x; rfl) hz
  unfold idealBlowupChart Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart
    Desingularization.LogRegularModels.normalization
  exact Algebra.subset_adjoin hint

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
