import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.ArtinSchreierGenerator
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.WittSeriesCorrection
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.HullDynamics Desingularization.SemistableReduction.RegularModels.UniversalSplitting.ExpansionDerivation Desingularization.SemistableReduction.RegularModels.UniversalSplitting

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {j : ℕ} (p : ℕ)

noncomputable def truncatedGraph (T : Twist j P) (l : ℕ) : Fin j → series j P := Graph p (T.v (l + 1)) (T.a l) (T.π l)

noncomputable def truncatedSeries (T : Twist j P) : ℕ → ℕ → Fin j → series j P
  | _, 0 => fun m => X m
  | l, n + 1 => fun m => subst (truncatedGraph p T l) (truncatedSeries T (l + 1) n m)

variable {p}

lemma wittSeries_succ (T : Twist j P) (l : ℕ) (m : Fin j) : T.invariantDomain p (l + 1) m = subst (T.invariantDomain p l) (truncatedGraph p T l m) := rfl

lemma unitSeries_constantCoeff (T : Twist j P) (l : ℕ) (m : Fin j) : constantCoeff (T.v l m) = 0 := (T.aut l).2 m

lemma unitSeries_isIntegral (T : Twist j P) (l : ℕ) (m : Fin j) : IntegralityCondition (T.v l m) := fun I => ((T.aut l).1.1 m).1 I

lemma valuation_uniformizer_le (T : Twist j P) (l : ℕ) : ‖T.π l‖ ≤ 1 := (T.π_lt l).2.le

lemma correction_constantCoeff (hp : 0 < p) (T : Twist j P) (l : ℕ) (m : Fin j) : constantCoeff (truncatedGraph p T l m) = 0 :=
  generator_constantCoeff hp (unitSeries_constantCoeff T (l + 1)) _ _ m

lemma correction_isIntegral (hp : 0 < p) (T : Twist j P) (l : ℕ) (m : Fin j) : IntegralityCondition (truncatedGraph p T l m) :=
  generator_isIntegral hp (unitSeries_isIntegral T (l + 1)) _ (valuation_uniformizer_le T l) m

lemma wittSeries_constantCoeff (hp : 0 < p) (T : Twist j P) : ∀ (l : ℕ) (m : Fin j), constantCoeff (T.invariantDomain p l m) = 0
  | 0, m => unitSeries_constantCoeff T 0 m
  | l + 1, m => by rw [wittSeries_succ]; exact constantCoeff_subst (wittSeries_constantCoeff hp T l) (correction_constantCoeff hp T l m)

lemma wittSeries_isIntegral (hp : 0 < p) (T : Twist j P) : ∀ (l : ℕ) (m : Fin j), IntegralityCondition (T.invariantDomain p l m)
  | 0, m => unitSeries_isIntegral T 0 m
  | l + 1, m => by rw [wittSeries_succ]; exact sub_mem_ideal (wittSeries_constantCoeff hp T l) (wittSeries_isIntegral hp T l) (correction_isIntegral hp T l m)

lemma series_constantCoeff (hp : 0 < p) (T : Twist j P) : ∀ (n l : ℕ) (m : Fin j), constantCoeff (truncatedSeries p T l n m) = 0
  | 0, l, m => by simp [truncatedSeries]
  | n + 1, l, m => constantCoeff_subst (correction_constantCoeff hp T l) (series_constantCoeff hp T n (l + 1) m)

lemma series_isIntegral (hp : 0 < p) (T : Twist j P) : ∀ (n l : ℕ) (m : Fin j), IntegralityCondition (truncatedSeries p T l n m)
  | 0, l, m => isIntegral_X m
  | n + 1, l, m => sub_mem_ideal (correction_constantCoeff hp T l) (correction_isIntegral hp T l) (series_isIntegral hp T n (l + 1) m)

lemma wittSeries_series (hp : 0 < p) (T : Twist j P) : ∀ (n l : ℕ) (m : Fin j),
    T.invariantDomain p (l + n) m = subst (T.invariantDomain p l) (truncatedSeries p T l n m)
  | 0, l, m => by simp only [truncatedSeries, Nat.add_zero]; exact (subst_X (wittSeries_constantCoeff hp T l) m).symm
  | n + 1, l, m => by
    show T.invariantDomain p (l + (n + 1)) m = subst (T.invariantDomain p l) (subst (truncatedGraph p T l) (truncatedSeries p T (l + 1) n m))
    rw [subst_subst (correction_constantCoeff hp T l) (wittSeries_constantCoeff hp T l), show l + (n + 1) = (l + 1) + n by omega, wittSeries_series hp T n (l + 1) m]
    rfl

end
end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.WittSeriesCorrection
