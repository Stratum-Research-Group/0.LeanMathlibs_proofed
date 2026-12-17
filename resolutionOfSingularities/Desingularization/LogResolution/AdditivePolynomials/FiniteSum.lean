import Desingularization.LogResolution.AdditivePolynomials.SubfieldRestriction
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames.ContractiveFiniteSums
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : FramedSeriesSetting k p η j)

noncomputable def finSum {s : ℕ} (c : Fin s → U.O) (m : Fin s → U.AA) : U.OO := ∑ i, U.jO (c i) * U.jA (m i)

noncomputable def finSumValue (ψ0 : U.O →+* P) (x : U.AA →+* P) {s : ℕ} (c : Fin s → U.O) (m : Fin s → U.AA) : P :=
  ∑ i, ψ0 (c i) * x (m i)

def IsFiniteSum (f : U.OO) : Prop := ∃ (s : ℕ) (c : Fin s → U.O) (m : Fin s → U.AA), f = finSum U c m

variable {U}

lemma finSum_append {s t : ℕ} (c : Fin s → U.O) (m : Fin s → U.AA) (c' : Fin t → U.O)
    (m' : Fin t → U.AA) : finSum U (Fin.append c c') (Fin.append m m') = finSum U c m + finSum U c' m' := by
  simp [finSum, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

lemma finSumValue_append (ψ0 : U.O →+* P) (x : U.AA →+* P) {s t : ℕ} (c : Fin s → U.O) (m : Fin s → U.AA)
    (c' : Fin t → U.O) (m' : Fin t → U.AA) :
    finSumValue U ψ0 x (Fin.append c c') (Fin.append m m') = finSumValue U ψ0 x c m + finSumValue U ψ0 x c' m' := by
  simp [finSumValue, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

lemma finSum_neg {s : ℕ} (c : Fin s → U.O) (m : Fin s → U.AA) :
    finSum U (fun i => -c i) m = -finSum U c m := by
  simp [finSum, Finset.sum_neg_distrib]

lemma finSumValue_neg (ψ0 : U.O →+* P) (x : U.AA →+* P) {s : ℕ} (c : Fin s → U.O) (m : Fin s → U.AA) :
    finSumValue U ψ0 x (fun i => -c i) m = -finSumValue U ψ0 x c m := by
  simp [finSumValue, Finset.sum_neg_distrib]

lemma finSum_mul {s t : ℕ} (c : Fin s → U.O) (m : Fin s → U.AA) (c' : Fin t → U.O)
    (m' : Fin t → U.AA) :
    finSum U (fun k => c (finProdFinEquiv.symm k).1 * c' (finProdFinEquiv.symm k).2)
      (fun k => m (finProdFinEquiv.symm k).1 * m' (finProdFinEquiv.symm k).2) =
      finSum U c m * finSum U c' m' := by
  simp only [finSum, map_mul]
  rw [Finset.sum_mul_sum, ← Finset.sum_product', Finset.univ_product_univ]
  exact Fintype.sum_equiv finProdFinEquiv.symm _ _ fun k => by ring

lemma finSumValue_mul (ψ0 : U.O →+* P) (x : U.AA →+* P) {s t : ℕ} (c : Fin s → U.O) (m : Fin s → U.AA)
    (c' : Fin t → U.O) (m' : Fin t → U.AA) :
    finSumValue U ψ0 x (fun k => c (finProdFinEquiv.symm k).1 * c' (finProdFinEquiv.symm k).2)
      (fun k => m (finProdFinEquiv.symm k).1 * m' (finProdFinEquiv.symm k).2) =
      finSumValue U ψ0 x c m * finSumValue U ψ0 x c' m' := by
  simp only [finSumValue, map_mul]
  rw [Finset.sum_mul_sum, ← Finset.sum_product', Finset.univ_product_univ]
  exact Fintype.sum_equiv finProdFinEquiv.symm _ _ fun k => by ring
end

end Desingularization.LogResolution.AnalyticFrames.ContractiveFiniteSums
