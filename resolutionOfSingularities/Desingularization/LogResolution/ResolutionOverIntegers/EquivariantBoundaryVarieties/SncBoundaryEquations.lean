import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.SncOfRegularSystemOfParameters
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.OpenLogRegularLocus
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxiomsOfNoetherian
open scoped BigOperators
open IsLocalRing
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

namespace LogRegularLocus
variable {k K : Type u} [CommRing k] [IsNoetherianRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem radicalIn_mul_isUnitIn {R : Subalgebra k K} (g w : K) (hw : IsUnitIn R w) : radicalIn R {g * w} = radicalIn R {g} := by
  have hspan : spanIn R {g * w} = spanIn R {g} := by
    unfold spanIn
    have hu : IsUnit (⟨w, hw.1⟩ : R) := (NormalAffineChart.isUnitIn_iff_isUnit _).1 hw
    have e : g * w = (⟨w, hw.1⟩ : R) • g := by
      rw [Subalgebra.smul_def]; simp [mul_comm]
    rw [e, Submodule.span_singleton_smul_eq hu g]
  unfold radicalIn; rw [hspan]

theorem isSncAt_of_boundaryEquations {π : IdealSheaf k K} {R : Subalgebra k K} (hpt : IsChartPoint R) {r : ℕ} (x : Fin r → K)
    (hxR : ∀ i, x i ∈ R) (hx0 : ∀ i, x i ≠ 0) (hrad : radicalIn R (π R) = radicalIn R {∏ i, x i}) {c : ℕ} (y : Fin c → K)
    (hyR : ∀ j, y j ∈ R) (hmax : nonUnitsIn R = spanIn R (x '' {i | x i ∈ nonUnitsIn R} ∪ Set.range y))
    (hdim : ringKrullDim R = ((Nat.card {i // x i ∈ nonUnitsIn R} + c : ℕ) : WithBot ℕ∞)) : IsSncAt π R := by
  classical
  set T := {i // x i ∈ nonUnitsIn R}
  set σ := (Fintype.equivFin T).symm
  let x' : Fin (Fintype.card T) → K := fun l => x (σ l)
  have hx'R : ∀ l, x' l ∈ R := fun l => hxR _
  have hx'0 : ∀ l, x' l ≠ 0 := fun l => hx0 _
  have hrange : Set.range x' = x '' {i | x i ∈ nonUnitsIn R} := by
    ext z; constructor
    · rintro ⟨l, rfl⟩; exact ⟨σ l, (σ l).2, rfl⟩
    · rintro ⟨i, hi, rfl⟩; exact ⟨σ.symm ⟨i, hi⟩, by simp [x']⟩
  have hprod : (∏ i, x i) = (∏ l, x' l) * ∏ i : {i // ¬ x i ∈ nonUnitsIn R}, x i := by
    rw [← Fintype.prod_subtype_mul_prod_subtype (fun i => x i ∈ nonUnitsIn R) x]
    congr 1
    exact (Fintype.prod_equiv σ _ _ (fun l => rfl)).symm
  have hw : IsUnitIn R (∏ i : {i // ¬ x i ∈ nonUnitsIn R}, x i) := by
    have : ∀ s : Finset {i // ¬ x i ∈ nonUnitsIn R}, IsUnitIn R (∏ i ∈ s, x i) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp only [Finset.prod_empty]; exact isUnitIn_one R
      | insert a s ha ih =>
        rw [Finset.prod_insert ha]
        have : IsUnitIn R (x a) := by
          by_contra h; exact a.2 ⟨hxR a, h⟩
        exact isUnitIn_mul this ih
    exact this Finset.univ
  refine isSncAt_of_regularSystemOfParameters hpt x' y hx'R hyR hx'0 (by rw [hrange]; exact hmax) ?_ ?_
  · rw [hdim, Nat.card_eq_fintype_card]
  · rw [hrad, hprod, radicalIn_mul_isUnitIn _ _ hw]

end LogRegularLocus

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
