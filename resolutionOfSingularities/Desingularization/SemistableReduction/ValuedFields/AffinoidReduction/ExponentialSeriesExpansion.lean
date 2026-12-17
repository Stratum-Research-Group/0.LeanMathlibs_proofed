import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.OrthogonalFamilyApproximation
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.RamificationExpansion
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

section
variable {p n j : ℕ} {P H : Type u} [NormedField P] [NormedField H] (hj : j ≤ n) (G : GlobalFrame p j P)
  (Gn : GlobalFrame p n P) (f' : G.E →+* H)

noncomputable def coordinateValuationSubring (F : Gn.O) (I : valuationVector n j →₀ ℕ) : G.O :=
  ⟨coordinateValuation hj (F : series n P) I, (G.O_eq _).2 (hasBoundedCoeffs_coeffMap hj ((Gn.O_eq _).1 F.2) I)⟩

noncomputable def expansionSupport (F : Gn.O) : MvPowerSeries (valuationVector n j) H := fun I => f' (G.ψ (coordinateValuationSubring hj G Gn F I))

lemma coeff_expSeries (F : Gn.O) (I : valuationVector n j →₀ ℕ) : coeff I (expansionSupport hj G Gn f' F) = f' (G.ψ (coordinateValuationSubring hj G Gn F I)) :=
  rfl

lemma norm_coeff_expSeries (hf' : ∀ x, ‖f' x‖ = ‖x‖) (F : Gn.O) (I : valuationVector n j →₀ ℕ) :
    ‖coeff I (expansionSupport hj G Gn f' F)‖ = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (coordinateValuation hj (F : series n P) I) := by
  rw [coeff_expSeries, hf', G.iso]
  rfl

lemma hasBoundedCoeffs_expSeries (hf' : ∀ x, ‖f' x‖ = ‖x‖) (F : Gn.O) : IsBounded (expansionSupport hj G Gn f' F) :=
  ⟨Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (F : series n P), fun I => by
    rw [norm_coeff_expSeries hj G Gn f' hf']
    exact supNorm_coeffMap_le hj ((Gn.O_eq _).1 F.2) I⟩

lemma supNorm_expSeries (hf' : ∀ x, ‖f' x‖ = ‖x‖) (F : Gn.O) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (expansionSupport hj G Gn f' F) = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (F : series n P) := by
  rw [supNorm_eq_iSup hj ((Gn.O_eq _).1 F.2)]
  show (⨆ I, ‖coeff I (expansionSupport hj G Gn f' F)‖) = _
  simp_rw [norm_coeff_expSeries hj G Gn f' hf']

lemma coeffMapIntegers_add (F F' : Gn.O) (I : valuationVector n j →₀ ℕ) : coordinateValuationSubring hj G Gn (F + F') I = coordinateValuationSubring hj G Gn F I + coordinateValuationSubring hj G Gn F' I :=
  Subtype.ext (coeffMap_add hj _ _ I)

lemma coeffMapIntegers_mul (F F' : Gn.O) (I : valuationVector n j →₀ ℕ) : coordinateValuationSubring hj G Gn (F * F') I =
    ∑ q ∈ Finset.HasAntidiagonal.antidiagonal I, coordinateValuationSubring hj G Gn F q.1 * coordinateValuationSubring hj G Gn F' q.2 := by
  apply Subtype.ext
  show coordinateValuation hj ((F : series n P) * (F' : series n P)) I = _
  rw [coeffMap_mul]
  push_cast
  rfl

lemma coeffMapIntegers_one (I : valuationVector n j →₀ ℕ) : coordinateValuationSubring hj G Gn 1 I = if I = 0 then 1 else 0 := by
  apply Subtype.ext
  show coordinateValuation hj (1 : series n P) I = _
  rw [coeffMap_one]
  split_ifs <;> rfl

lemma coeffMapIntegers_zero (I : valuationVector n j →₀ ℕ) : coordinateValuationSubring hj G Gn 0 I = 0 :=
  Subtype.ext (coeffMap_zero hj I)

noncomputable def expand (hf' : ∀ x, ‖f' x‖ = ‖x‖) (O2 : Subring (MvPowerSeries (valuationVector n j) H))
    (hO2 : ∀ f, f ∈ O2 ↔ IsBounded f) : Gn.O →+* O2 where
  toFun F := ⟨expansionSupport hj G Gn f' F, (hO2 _).2 (hasBoundedCoeffs_expSeries hj G Gn f' hf' F)⟩
  map_one' := by
    apply Subtype.ext
    refine MvPowerSeries.ext fun I => ?_
    show f' (G.ψ (coordinateValuationSubring hj G Gn 1 I)) = coeff I (1 : MvPowerSeries (valuationVector n j) H)
    rw [coeffMapIntegers_one, coeff_one]; split_ifs <;> simp
  map_mul' F F' := by
    apply Subtype.ext
    refine MvPowerSeries.ext fun I => ?_
    show f' (G.ψ (coordinateValuationSubring hj G Gn (F * F') I)) = coeff I (expansionSupport hj G Gn f' F * expansionSupport hj G Gn f' F')
    rw [coeffMapIntegers_mul, coeff_mul, map_sum, map_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [map_mul, map_mul]; rfl
  map_zero' := by
    apply Subtype.ext
    refine MvPowerSeries.ext fun I => ?_
    show f' (G.ψ (coordinateValuationSubring hj G Gn 0 I)) = coeff I (0 : MvPowerSeries (valuationVector n j) H)
    rw [coeffMapIntegers_zero]; simp
  map_add' F F' := by
    apply Subtype.ext
    refine MvPowerSeries.ext fun I => ?_
    show f' (G.ψ (coordinateValuationSubring hj G Gn (F + F') I)) = coeff I (expansionSupport hj G Gn f' F + expansionSupport hj G Gn f' F')
    rw [coeffMapIntegers_add, map_add, map_add, map_add]; rfl

lemma expand_coe (hf' : ∀ x, ‖f' x‖ = ‖x‖) (O2 : Subring (MvPowerSeries (valuationVector n j) H))
    (hO2 : ∀ f, f ∈ O2 ↔ IsBounded f) (F : Gn.O) :
    ((expand hj G Gn f' hf' O2 hO2 F : O2) : MvPowerSeries (valuationVector n j) H) = expansionSupport hj G Gn f' F := rfl

lemma expSeries_lift (F : Gn.O) (g : G.O) (h : (F : series n P) = chartLift hj (g : series j P)) :
    expansionSupport hj G Gn f' F = C (f' (G.ψ g)) := by
  refine MvPowerSeries.ext fun I => ?_
  rw [coeff_expSeries, coeff_C]
  have key : coordinateValuationSubring hj G Gn F I = if I = 0 then g else 0 := by
    apply Subtype.ext
    show coordinateValuation hj (F : series n P) I = _
    rw [h, coeffMap_lift]
    split_ifs <;> rfl
  rw [key]
  split_ifs <;> simp

lemma expSeries_X (F : Gn.O) (v : valuationVector n j) (h : (F : series n P) = X v.1) :
    expansionSupport hj G Gn f' F = X v := by
  refine MvPowerSeries.ext fun I => ?_
  rw [coeff_expSeries, coeff_X]
  have key : coordinateValuationSubring hj G Gn F I = if I = Finsupp.single v 1 then 1 else 0 := by
    apply Subtype.ext
    show coordinateValuation hj (F : series n P) I = _
    rw [h, coeffMap_X_highPart]
    split_ifs <;> rfl
  rw [key]
  split_ifs <;> simp

end

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.RamificationExpansion
