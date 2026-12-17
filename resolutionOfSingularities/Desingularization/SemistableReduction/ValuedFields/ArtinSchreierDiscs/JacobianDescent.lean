import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.UniformBound
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.LeafAutomorphism
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.WittSeriesCorrection
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.HullDynamics Desingularization.SemistableReduction.RegularModels.UniversalSplitting.ExpansionDerivation Desingularization.SemistableReduction.RegularModels.UniversalSplitting Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {j : ℕ}

lemma constantCoeff_jacobian (v : Fin j → series j P) : constantCoeff (jacobian v) = (linearMap v).det := by
  unfold jacobian
  rw [RingHom.map_det]
  congr 1
  ext a b
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, linearMap]
  rw [← coeff_zero_eq_constantCoeff_apply, SeriesComposition.coeff_pderiv]
  simp

lemma valuation_inv {p : ℕ} (T : Twist j P) (l : ℕ) : ∃ d : Fin j → series j P, (∀ m, IntegralityCondition (d m) ∧ constantCoeff (d m) = 0) ∧
    (∀ m, subst (T.v l) (d m) = X m) ∧ ∀ m, subst d (T.v l m) = X m := by
  obtain ⟨d, hd, h1, h2, -⟩ := exists_inv (T.v l) (fun m => ⟨unitSeries_isIntegral T l m, unitSeries_constantCoeff T l m⟩)
    (by rw [← constantCoeff_jacobian]; exact (T.aut l).1.2)
  exact ⟨d, hd, h2, h1⟩

variable [CompleteSpace P]

theorem descent {k : Type u} [Field k] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] (hA : SplitsUniversallyAtPoints k p)
    (hTL : towerOfExtensions.{u} p) (hP : LargeAction k P) (T : Twist j P)
    {β β' : Fin j → series j P} (hβ' : ∀ m, IsBounded (β' m)) (hββ : ∀ m, β m = subst (T.invariantDomain p T.r) (β' m))
    (hβ : ∀ m, IsBounded (β m)) (hJ : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsLocallyConstant (jacobian β)) (hFO : T.HasFiniteOrbits p β) {i : Fin j} {lam : P} (hlam : lam ≠ 0)
    {U : Fin j → PowerSeries P} (hU : ∀ m, IntegralityCondition (U m) ∧ PowerSeries.constantCoeff (U m) = 0)
    (hline : ∀ m, (subst U (β' m) : PowerSeries P) =
      PowerSeries.C (constantCoeff (β' m)) + if m = i then PowerSeries.C lam * PowerSeries.X else 0) :
    ∀ n l, l + n = T.r → ∃ u A, IsAdmissible (truncatedSeries p T l n) U u A := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hM : IsMaximallyComplete P := ⟨hP.ac, hP.sph, hP.onto⟩
  intro n
  induction n with
  | zero => intro l _; exact ⟨U, PowerSeries.X, isAdmissible_X hU⟩
  | succ n ih =>
    intro l hln
    obtain ⟨u, A, hG⟩ := ih (l + 1) (by omega)
    obtain ⟨d, hd, hvd, hdv⟩ := valuation_inv (p := p) T (l + 1)
    have hk : T.r - (l + 1) = n := by omega
    have hG' : IsAdmissible (truncatedSeries p T (l + 1) (T.r - (l + 1))) U u A := by rw [hk]; exact hG
    have hfin := fin_sum_split hTL hM T hβ' hββ hβ hJ hFO hlam hU hline (by omega) hG' hd hvd hdv
    have hu0 : ∀ m, constantCoeff (u m) = 0 := fun m => (hG.1 m).2
    have hHI : IntegralityCondition (subst u (d (T.a l)) : PowerSeries P) := sub_mem_ideal hu0 (fun m => (hG.1 m).1) (hd _).1
    have hH0 : PowerSeries.constantCoeff (subst u (d (T.a l)) : PowerSeries P) = 0 := constantCoeff_subst hu0 (hd _).2
    obtain ⟨e, y, he0, hy0, hE⟩ := hA P hP (T.π l) 0 (subst u (d (T.a l))) (T.π_lt l).1 hHI
      (by rw [hH0, zero_pow hp.ne', mul_zero, sub_zero]) (T.π_lt l).2 (by simp) hfin
    exact ⟨_, _, inductive_step (T.π_lt l).2 (fun m => ⟨series_isIntegral hp T n (l + 1) m, series_constantCoeff hp T n (l + 1) m⟩)
      (fun m => ⟨unitSeries_isIntegral T (l + 1) m, unitSeries_constantCoeff T (l + 1) m⟩) hd hvd hdv hU hG he0 hy0 hE⟩

end
end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.WittSeriesCorrection
