import Desingularization.LogResolution.OrthonormalFrames.ReductionSubalgebraIndependence
import Desingularization.LogResolution.IsometricExtensions.TateAlgebra
import Desingularization.CompleteValuedFields.TranslateSubst
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.LogResolution.DeckTransformations.AdjoinRangeClosure
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NilpotentDerivations.Reduction Desingularization.LogResolution.DeckTransformations.TateFractionField

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n n' j m : ℕ}
variable {T : SettingWithHull p η n n' j m}
variable (hR : RestrictTaylorProperties T)
include hR

lemma memTateAlgebra_eval_of_coeff_norm_le_one [CompleteSpace P] (C' : MvPolynomial (Fin m) P) (hC : ∀ I, C'.coeff I ∈ T.K' ∧ ‖C'.coeff I‖ ≤ 1)
    (w : Fin m → P) : MemTateAlgebra T.K' w 1 (MvPolynomial.eval w C') := by
  refine ⟨C', Desingularization.LogResolution.FiberSystems.TranslationComposition.isRestricted_coe C', fun I => ?_, ?_⟩
  · rw [MvPolynomial.coeff_coe]; exact hC I
  · rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_coe]; rfl

lemma exists_memTateAlgebra_norm_sub_sum_lt_one [CompleteSpace P] (wb : Fin m → MvPolynomial (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P)) (wK : Fin m → T.KK)
    (hw1 : ∀ i, ‖(wK i : P)‖ ≤ 1) (hwA : ∀ i, (wK i : P) ∈ T.toUltrametricSetting.adjoinRangeClosure)
    (hwr : ∀ i, (wb i : MvPowerSeries (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P)) = Desingularization.NilpotentDerivations.Reduction.reduction (T.restrictTaylor (wK i)))
    {s : ℕ} (bb : Fin s → MvPolynomial (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P)) (yb : Fin s → T.KK)
    (hbA : ∀ i, (yb i : P) ∈ T.toUltrametricSetting.adjoinRangeClosure) (hb1 : ∀ i, ‖(yb i : P)‖ ≤ 1)
    (hbr : ∀ i, (bb i : MvPowerSeries (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P)) = Desingularization.NilpotentDerivations.Reduction.reduction (T.restrictTaylor (yb i)))
    (hspan : ∀ f ∈ reductionSubalgebra hR, f ∈ Submodule.span (Algebra.adjoin (residueSubfield T.K') (Set.range wb)) (Set.range bb)) :
    ∀ y ∈ T.toUltrametricSetting.adjoinRangeClosure, ‖y‖ ≤ 1 → ∃ c : Fin s → P, (∀ i, MemTateAlgebra T.K' (fun i => (wK i : P)) 1 (c i)) ∧
      ‖y - ∑ i, c i * (yb i : P)‖ < 1 := by
  classical
  intro y hy hy1
  set yK : T.KK := ⟨y, hR.sub y hy⟩
  obtain ⟨G, hG⟩ := exists_mvPolynomial_eq_reduction_restrictTaylor hR hy hy1 (x := yK)
  have hGMemReduction : G ∈ reductionSubalgebra hR := ⟨yK, hy, hy1, hG⟩
  obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (hspan G hGMemReduction)
  have hQ : ∀ i, ∃ Q : MvPolynomial (Fin m) (residueSubfield T.K'), MvPolynomial.aeval wb Q = r i := by
    intro i
    have h3 : ((r i : MvPolynomial (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P))) ∈ (MvPolynomial.aeval (R := residueSubfield T.K') wb).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]; exact (r i).2
    exact h3
  choose Q hQ using hQ
  choose Q' hQ'K hQ'r using fun i => exists_unitBall_lift_of_residueSubfield T.K' (Q i)
  set C' : Fin s → MvPolynomial (Fin m) P := fun i => MvPolynomial.map (Desingularization.NilpotentDerivations.Reduction.unitBall P).subtype (Q' i) with hC'def
  have hC' : ∀ i I, (C' i).coeff I ∈ T.K' ∧ ‖(C' i).coeff I‖ ≤ 1 := fun i I => by
    rw [hC'def, MvPolynomial.coeff_map]; exact ⟨hQ'K i I, Desingularization.NilpotentDerivations.Reduction.norm_coe_unitBall_le_one _⟩
  set cK : Fin s → T.KK := fun i => evalAmbient (C' i) (fun I => (hC' i I).1) wK with hcK
  have hcK1 : ∀ i, ‖(cK i : P)‖ ≤ 1 := fun i => by
    rw [hcK, coe_evalAmbient]; exact norm_eval_le_of_norm_coeff_le hw1 _ zero_le_one fun I => (hC' i I).2
  refine ⟨fun i => (cK i : P), fun i => ?_, ?_⟩
  · have := memTateAlgebra_eval_of_coeff_norm_le_one hR (C' i) (hC' i) (fun i => (wK i : P))
    rw [← coe_evalAmbient (C' i) (fun I => (hC' i I).1) wK] at this
    exact this
  set d : T.KK := yK - ∑ i, cK i * yb i with hd
  have hdc : (d : P) = y - ∑ i, (cK i : P) * (yb i : P) := by rw [hd]; push_cast; rfl
  rw [← hdc]
  have hdA : (d : P) ∈ T.toUltrametricSetting.adjoinRangeClosure := by
    rw [hdc]
    exact (adjoinRangeClosureSubring T.toUltrametricSetting).sub_mem hy (Subring.sum_mem _ fun i _ => (adjoinRangeClosureSubring T.toUltrametricSetting).mul_mem
      (evalAmbient_mem_adjoinRangeClosure _ _ _ hwA) (hbA i))
  have hterm1 : ∀ i, ‖(cK i : P) * (yb i : P)‖ ≤ 1 := fun i => by
    rw [norm_mul]; exact mul_le_one₀ (hcK1 i) (norm_nonneg _) (hb1 i)
  have hd1 : ‖(d : P)‖ ≤ 1 := by
    rw [hdc, sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hy1 ?_)
    rw [norm_neg]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => hterm1 i
  refine norm_lt_one_of_reduction_restrictTaylor_eq_zero hR hdA hd1 ?_
  have hint : ∀ i, Desingularization.NilpotentDerivations.Reduction.HasIntegralCoeffs (T.restrictTaylor (cK i * yb i)) := fun i => hasIntegralCoeffs_restrictTaylor hR (hterm1 i)
  have hsumI := reduction_sum_and_hasIntegralCoeffs_sum Finset.univ (fun i => T.restrictTaylor (cK i * yb i)) hint
  have hres : T.restrictTaylor d = T.restrictTaylor yK - ∑ i, T.restrictTaylor (cK i * yb i) := by
    rw [hd, ← restrictTaylorHom_apply hR, map_sub, map_sum]; rfl
  have hred : ∀ i, Desingularization.NilpotentDerivations.Reduction.reduction (T.restrictTaylor (cK i * yb i)) =
      ((MvPolynomial.aeval wb (Q i) * bb i : MvPolynomial (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P)) : MvPowerSeries (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P)) := by
    intro i
    rw [(hR.add _ _).2, Desingularization.NilpotentDerivations.Reduction.reduction_mul (hasIntegralCoeffs_restrictTaylor hR (hcK1 i)) (hasIntegralCoeffs_restrictTaylor hR (hb1 i)), MvPolynomial.coe_mul, hbr,
      reduction_restrictTaylor_evalAmbient hR wK hw1 wb (fun a => hwr a) (C' i) (hC' i) (Q' i) (Q i) rfl (hQ'r i)]
  rw [hres, Desingularization.NilpotentDerivations.Reduction.reduction_sub (hasIntegralCoeffs_restrictTaylor hR hy1) hsumI.2, hsumI.1, ← hG]
  simp_rw [hred]
  rw [sub_eq_zero]
  have : G = ∑ i, MvPolynomial.aeval wb (Q i) * bb i := by
    rw [← hr]; refine Finset.sum_congr rfl fun i _ => ?_; rw [hQ]; rfl
  rw [this]
  exact map_sum (MvPolynomial.coeToMvPowerSeries.ringHom (σ := Fin m) (R := Desingularization.NilpotentDerivations.Reduction.residueField P)) _ _

end

end Desingularization.LogResolution.DeckTransformations.AdjoinRangeClosure
