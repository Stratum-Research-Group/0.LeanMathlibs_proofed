import Desingularization.SemistableReduction.PolydiscInvariance.MonomialUnits
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.DirectionConclusionOfNotInvariantBall.MonomialLocalization
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.CubeTranslations
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem hasCoeffsIn_C {σ : Type} {Z : Subalgebra k K} {a : K} (ha : a ∈ Z) : HasCoeffsIn (Z : Set K) (C a : MvPowerSeries σ K) := by
  classical
  intro d
  rw [coeff_C]
  split_ifs
  · exact ha
  · exact Z.zero_mem

theorem hasCoeffsIn_mul {σ : Type} {Z : Subalgebra k K} {a b : MvPowerSeries σ K} (ha : HasCoeffsIn (Z : Set K) a)
    (hb : HasCoeffsIn (Z : Set K) b) : HasCoeffsIn (Z : Set K) (a * b) := by
  classical
  intro d
  rw [coeff_mul]
  exact Subalgebra.sum_mem _ fun q _ => Subalgebra.mul_mem _ (ha _) (hb _)

def seriesCoeffsIn {σ : Type} (Z : Subalgebra k K) (τ : SeriesAlgHom k K σ) : Subalgebra k K where
  carrier := {f | HasCoeffsIn (Z : Set K) (τ f)}
  mul_mem' := by
    intro a b ha hb; simp only [Set.mem_setOf_eq, map_mul]; exact hasCoeffsIn_mul ha hb
  add_mem' := by
    intro a b ha hb d; simp only [Set.mem_setOf_eq, map_add]; exact Z.add_mem (ha d) (hb d)
  algebraMap_mem' := by
    intro c; simp only [Set.mem_setOf_eq, AlgHom.commutes, MvPowerSeries.algebraMap_apply]
    exact hasCoeffsIn_C (Z.algebraMap_mem c)

theorem mem_seriesCoeffsIn {σ : Type} {Z : Subalgebra k K} {τ : SeriesAlgHom k K σ} {f : K} : f ∈ seriesCoeffsIn Z τ ↔ HasCoeffsIn (Z : Set K) (τ f) :=
  Iff.rfl

theorem inv_mem_seriesCoeffsIn (hS : CoeffSpanProperties k) {σ : Type} {Z : Subalgebra k K} {τ : SeriesAlgHom k K σ} (hτ : IsDeformation τ) {f : K}
    (hf : f ∈ seriesCoeffsIn Z τ) (hu : Desingularization.LogRegularModels.IsUnitIn Z f) : f⁻¹ ∈ seriesCoeffsIn Z τ := by
  have h := hS.coefIn_inv (R := Z) (F := τ f) hf (by rw [hτ f]; exact hu)
  have h1 : τ f * τ f⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hu.2.1, map_one]
  have e : τ f⁻¹ = (τ f)⁻¹ := by
    calc τ f⁻¹ = (τ f)⁻¹ * (τ f * τ f⁻¹) := by rw [← mul_assoc, mul_comm (τ f)⁻¹, h.2, one_mul]
      _ = (τ f)⁻¹ := by rw [h1, mul_one]
  show HasCoeffsIn (Z : Set K) (τ f⁻¹)
  rw [e]
  exact h.1

theorem le_of_mem_spec_of_inv_mem (hB : SubalgebraSpectrumProperties k) {D R Z T : Subalgebra k K} (hRsp : R ∈ Desingularization.LogRegularModels.spec D) (hRZ : R ≤ Z) (hDT : D ≤ T)
    (hinv : ∀ f ∈ T, Desingularization.LogRegularModels.IsUnitIn Z f → f⁻¹ ∈ T) : R ≤ T := by
  intro x hx
  obtain ⟨a, ha, b, hb, hbu, rfl⟩ := ((hB.spec_iff).1 hRsp).2.2 x hx
  rw [div_eq_mul_inv]
  exact T.mul_mem (hDT ha) (hinv b (hDT hb) (isUnitIn_mono hRZ hbu))

theorem le_away (z : Subalgebra k K) (p : K) : z ≤ away z p := fun x hx => Algebra.subset_adjoin (Or.inl hx)

end Desingularization.SemistableReduction.CubeTranslations.DirectionConclusionOfNotInvariantBall.MonomialLocalization
