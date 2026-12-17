import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.TaylorJacobianInclusion
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BestApproximation
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : UnitData k p η j)

noncomputable def valuation {s : ℕ} (c : Fin s → U.O) (m : Fin s → U.AA) : U.OO := ∑ i, U.jO (c i) * U.jA (m i)

noncomputable def evalVector (ψ0 : U.O →+* P) (x : U.AA →+* P) {s : ℕ} (c : Fin s → U.O) (m : Fin s → U.AA) : P :=
  ∑ i, ψ0 (c i) * x (m i)

def Representative (f : U.OO) : Prop := ∃ (s : ℕ) (c : Fin s → U.O) (m : Fin s → U.AA), f = valuation U c m

variable {U}

lemma valuation_append {s t : ℕ} (c : Fin s → U.O) (m : Fin s → U.AA) (c' : Fin t → U.O)
    (m' : Fin t → U.AA) : valuation U (Fin.append c c') (Fin.append m m') = valuation U c m + valuation U c' m' := by
  simp [valuation, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

lemma eval_append (ψ0 : U.O →+* P) (x : U.AA →+* P) {s t : ℕ} (c : Fin s → U.O) (m : Fin s → U.AA)
    (c' : Fin t → U.O) (m' : Fin t → U.AA) :
    evalVector U ψ0 x (Fin.append c c') (Fin.append m m') = evalVector U ψ0 x c m + evalVector U ψ0 x c' m' := by
  simp [evalVector, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

lemma valuation_neg {s : ℕ} (c : Fin s → U.O) (m : Fin s → U.AA) :
    valuation U (fun i => -c i) m = -valuation U c m := by
  simp [valuation, Finset.sum_neg_distrib]

lemma eval_neg (ψ0 : U.O →+* P) (x : U.AA →+* P) {s : ℕ} (c : Fin s → U.O) (m : Fin s → U.AA) :
    evalVector U ψ0 x (fun i => -c i) m = -evalVector U ψ0 x c m := by
  simp [evalVector, Finset.sum_neg_distrib]

lemma valuation_mul {s t : ℕ} (c : Fin s → U.O) (m : Fin s → U.AA) (c' : Fin t → U.O)
    (m' : Fin t → U.AA) :
    valuation U (fun k => c (finProdFinEquiv.symm k).1 * c' (finProdFinEquiv.symm k).2)
      (fun k => m (finProdFinEquiv.symm k).1 * m' (finProdFinEquiv.symm k).2) =
      valuation U c m * valuation U c' m' := by
  simp only [valuation, map_mul]
  rw [Finset.sum_mul_sum, ← Finset.sum_product', Finset.univ_product_univ]
  exact Fintype.sum_equiv finProdFinEquiv.symm _ _ fun k => by ring

lemma eval_mul (ψ0 : U.O →+* P) (x : U.AA →+* P) {s t : ℕ} (c : Fin s → U.O) (m : Fin s → U.AA)
    (c' : Fin t → U.O) (m' : Fin t → U.AA) :
    evalVector U ψ0 x (fun k => c (finProdFinEquiv.symm k).1 * c' (finProdFinEquiv.symm k).2)
      (fun k => m (finProdFinEquiv.symm k).1 * m' (finProdFinEquiv.symm k).2) =
      evalVector U ψ0 x c m * evalVector U ψ0 x c' m' := by
  simp only [evalVector, map_mul]
  rw [Finset.sum_mul_sum, ← Finset.sum_product', Finset.univ_product_univ]
  exact Fintype.sum_equiv finProdFinEquiv.symm _ _ fun k => by ring
end

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BestApproximation
