import Desingularization.SemistableReduction.LevelSubgroups.BaseRestriction
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.ContractiveEvaluation
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : FrameSetting k p η j)

noncomputable def finiteSum {s : ℕ} (c : Fin s → U.O) (m : Fin s → U.AA) : U.OO := ∑ i, U.jO (c i) * U.jA (m i)

noncomputable def finiteSumValue (ψ0 : U.O →+* P) (x : U.AA →+* P) {s : ℕ} (c : Fin s → U.O) (m : Fin s → U.AA) : P :=
  ∑ i, ψ0 (c i) * x (m i)

def HasFiniteSumRep (f : U.OO) : Prop := ∃ (s : ℕ) (c : Fin s → U.O) (m : Fin s → U.AA), f = finiteSum U c m

variable {U}

lemma finiteSum_append {s t : ℕ} (c : Fin s → U.O) (m : Fin s → U.AA) (c' : Fin t → U.O)
    (m' : Fin t → U.AA) : finiteSum U (Fin.append c c') (Fin.append m m') = finiteSum U c m + finiteSum U c' m' := by
  simp [finiteSum, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

lemma finiteSumValue_append (ψ0 : U.O →+* P) (x : U.AA →+* P) {s t : ℕ} (c : Fin s → U.O) (m : Fin s → U.AA)
    (c' : Fin t → U.O) (m' : Fin t → U.AA) :
    finiteSumValue U ψ0 x (Fin.append c c') (Fin.append m m') = finiteSumValue U ψ0 x c m + finiteSumValue U ψ0 x c' m' := by
  simp [finiteSumValue, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

lemma finiteSum_neg {s : ℕ} (c : Fin s → U.O) (m : Fin s → U.AA) :
    finiteSum U (fun i => -c i) m = -finiteSum U c m := by
  simp [finiteSum, Finset.sum_neg_distrib]

lemma finiteSumValue_neg (ψ0 : U.O →+* P) (x : U.AA →+* P) {s : ℕ} (c : Fin s → U.O) (m : Fin s → U.AA) :
    finiteSumValue U ψ0 x (fun i => -c i) m = -finiteSumValue U ψ0 x c m := by
  simp [finiteSumValue, Finset.sum_neg_distrib]

lemma finiteSum_mul {s t : ℕ} (c : Fin s → U.O) (m : Fin s → U.AA) (c' : Fin t → U.O)
    (m' : Fin t → U.AA) :
    finiteSum U (fun k => c (finProdFinEquiv.symm k).1 * c' (finProdFinEquiv.symm k).2)
      (fun k => m (finProdFinEquiv.symm k).1 * m' (finProdFinEquiv.symm k).2) =
      finiteSum U c m * finiteSum U c' m' := by
  simp only [finiteSum, map_mul]
  rw [Finset.sum_mul_sum, ← Finset.sum_product', Finset.univ_product_univ]
  exact Fintype.sum_equiv finProdFinEquiv.symm _ _ fun k => by ring

lemma finiteSumValue_mul (ψ0 : U.O →+* P) (x : U.AA →+* P) {s t : ℕ} (c : Fin s → U.O) (m : Fin s → U.AA)
    (c' : Fin t → U.O) (m' : Fin t → U.AA) :
    finiteSumValue U ψ0 x (fun k => c (finProdFinEquiv.symm k).1 * c' (finProdFinEquiv.symm k).2)
      (fun k => m (finProdFinEquiv.symm k).1 * m' (finProdFinEquiv.symm k).2) =
      finiteSumValue U ψ0 x c m * finiteSumValue U ψ0 x c' m' := by
  simp only [finiteSumValue, map_mul]
  rw [Finset.sum_mul_sum, ← Finset.sum_product', Finset.univ_product_univ]
  exact Fintype.sum_equiv finProdFinEquiv.symm _ _ fun k => by ring
end

end Desingularization.SemistableReduction.AnalyticFrames.ContractiveEvaluation
