import Desingularization.SemistableReduction.InitialFrames.ReductionSubalgebraTrdeg
import Desingularization.SemistableReduction.TaylorPolydiscs.TateAlgebra
import Desingularization.CompleteValuedFields.TranslateSubst
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.CompletedCompositum
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NilpotentDerivations.Reduction Desingularization.SemistableReduction.AffinoidFrames.TateClosure

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n n' j m : ℕ}
variable {T : HullSetting p η n n' j m} {M : ℕ} {h : Fin M → K} {A : Matrix (Fin M) (Fin M) P}
variable (hR : RestrictionProperties T) (hOrthonormalFlag : IsOrthonormalFlag T.toTangentSetting h A)
include hR hOrthonormalFlag

theorem exists_noetherNormalization_reductionSubalgebra [Fact p.Prime] [CharP k p] [Algebra.EssFiniteType k K] (hIF : ExistsFiniteNoetherNormalization.{u} p)
    (hReductionFinite : T.ReductionFinite h A) :
    ∃ (wb : Fin m → MvPolynomial (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P)) (s : ℕ) (bb : Fin s → MvPolynomial (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P)),
      (∀ i, wb i ∈ Algebra.adjoin (residueSubfield T.K') (Set.range (flagBasisReduction hR hOrthonormalFlag))) ∧
      AlgebraicIndependent (Desingularization.NilpotentDerivations.Reduction.residueField P) wb ∧
      Module.Finite (Algebra.adjoin (Desingularization.NilpotentDerivations.Reduction.residueField P) (Set.range wb)) (MvPolynomial (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P)) ∧
      (∀ i, bb i ∈ reductionSubalgebra hR) ∧
      ∀ f ∈ reductionSubalgebra hR, f ∈ Submodule.span (Algebra.adjoin (residueSubfield T.K') (Set.range wb)) (Set.range bb) := by
  haveI : CharP P p := charP_of_charP_base (k := k)
  haveI : CharP (Desingularization.NilpotentDerivations.Reduction.residueField P) p := charP_residueField
  haveI : CharP (residueSubfield T.K') p := (CharP.charP_iff_prime_eq_zero (Fact.out)).2
    (Subtype.ext (by push_cast; exact CharP.cast_eq_zero (Desingularization.NilpotentDerivations.Reduction.residueField P) p))
  haveI : IsAlgClosed P := T.big.ac
  haveI : IsAlgClosed (Desingularization.NilpotentDerivations.Reduction.residueField P) := Desingularization.SemistableReduction.UniversalPolydiscs.ProjectiveTensorNorm.isAlgClosed_residueField (F := P)
  exact hIF (residueSubfield T.K') (Desingularization.NilpotentDerivations.Reduction.residueField P) m M (reductionSubalgebra hR) (flagBasisReduction hR hOrthonormalFlag) isFFinite_residueSubfield (flagBasisReduction_mem_reductionSubalgebra hR hOrthonormalFlag)
    (finite_adjoin_flagBasisReduction hR hOrthonormalFlag hReductionFinite) (fun wb hwb hind => exists_bound_not_linearIndependent_reductionSubalgebra hR hOrthonormalFlag wb hwb hind) (not_algebraicIndependent_succ_reductionSubalgebra hR)

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n n' j m : ℕ}
variable {T : HullSetting p η n n' j m}
variable (hR : RestrictionProperties T)
include hR

lemma memTateAlgebra_eval_of_coeff_mem [CompleteSpace P] (C' : MvPolynomial (Fin m) P) (hC : ∀ I, C'.coeff I ∈ T.K' ∧ ‖C'.coeff I‖ ≤ 1)
    (w : Fin m → P) : MemTateAlgebra T.K' w 1 (MvPolynomial.eval w C') := by
  refine ⟨C', Desingularization.SemistableReduction.UniversalPolydiscs.TateAlgebraEvaluation.isRestricted_coe C', fun I => ?_, ?_⟩
  · rw [MvPolynomial.coeff_coe]; exact hC I
  · rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_coe]; rfl

lemma exists_memTateAlgebra_combination_norm_sub_lt_one [CompleteSpace P] (wb : Fin m → MvPolynomial (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P)) (wK : Fin m → T.KK)
    (hw1 : ∀ i, ‖(wK i : P)‖ ≤ 1) (hwA : ∀ i, (wK i : P) ∈ T.toTangentSetting.adjoinClosure)
    (hwr : ∀ i, (wb i : MvPowerSeries (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P)) = Desingularization.NilpotentDerivations.Reduction.reduction (T.restriction (wK i)))
    {s : ℕ} (bb : Fin s → MvPolynomial (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P)) (yb : Fin s → T.KK)
    (hbA : ∀ i, (yb i : P) ∈ T.toTangentSetting.adjoinClosure) (hb1 : ∀ i, ‖(yb i : P)‖ ≤ 1)
    (hbr : ∀ i, (bb i : MvPowerSeries (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P)) = Desingularization.NilpotentDerivations.Reduction.reduction (T.restriction (yb i)))
    (hspan : ∀ f ∈ reductionSubalgebra hR, f ∈ Submodule.span (Algebra.adjoin (residueSubfield T.K') (Set.range wb)) (Set.range bb)) :
    ∀ y ∈ T.toTangentSetting.adjoinClosure, ‖y‖ ≤ 1 → ∃ c : Fin s → P, (∀ i, MemTateAlgebra T.K' (fun i => (wK i : P)) 1 (c i)) ∧
      ‖y - ∑ i, c i * (yb i : P)‖ < 1 := by
  classical
  intro y hy hy1
  set yK : T.KK := ⟨y, hR.sub y hy⟩
  obtain ⟨G, hG⟩ := exists_mvPolynomial_eq_reduction_restriction hR hy hy1 (x := yK)
  have hGMemReduction : G ∈ reductionSubalgebra hR := ⟨yK, hy, hy1, hG⟩
  obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (hspan G hGMemReduction)
  have hQ : ∀ i, ∃ Q : MvPolynomial (Fin m) (residueSubfield T.K'), MvPolynomial.aeval wb Q = r i := by
    intro i
    have h3 : ((r i : MvPolynomial (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P))) ∈ (MvPolynomial.aeval (R := residueSubfield T.K') wb).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]; exact (r i).2
    exact h3
  choose Q hQ using hQ
  choose Q' hQ'K hQ'r using fun i => exists_mvPolynomial_lift_residueSubfield T.K' (Q i)
  set C' : Fin s → MvPolynomial (Fin m) P := fun i => MvPolynomial.map (Desingularization.NilpotentDerivations.Reduction.unitBall P).subtype (Q' i) with hC'def
  have hC' : ∀ i I, (C' i).coeff I ∈ T.K' ∧ ‖(C' i).coeff I‖ ≤ 1 := fun i I => by
    rw [hC'def, MvPolynomial.coeff_map]; exact ⟨hQ'K i I, Desingularization.NilpotentDerivations.Reduction.norm_coe_unitBall_le_one _⟩
  set cK : Fin s → T.KK := fun i => evalAmbient (C' i) (fun I => (hC' i I).1) wK with hcK
  have hcK1 : ∀ i, ‖(cK i : P)‖ ≤ 1 := fun i => by
    rw [hcK, coe_evalAmbient]; exact norm_eval_le_of_norm_coeff_le hw1 _ zero_le_one fun I => (hC' i I).2
  refine ⟨fun i => (cK i : P), fun i => ?_, ?_⟩
  · have := memTateAlgebra_eval_of_coeff_mem hR (C' i) (hC' i) (fun i => (wK i : P))
    rw [← coe_evalAmbient (C' i) (fun I => (hC' i I).1) wK] at this
    exact this
  set d : T.KK := yK - ∑ i, cK i * yb i with hd
  have hdc : (d : P) = y - ∑ i, (cK i : P) * (yb i : P) := by rw [hd]; push_cast; rfl
  rw [← hdc]
  have hdA : (d : P) ∈ T.toTangentSetting.adjoinClosure := by
    rw [hdc]
    exact (adjoinClosureSubring T.toTangentSetting).sub_mem hy (Subring.sum_mem _ fun i _ => (adjoinClosureSubring T.toTangentSetting).mul_mem
      (evalAmbient_mem_adjoinClosure _ _ _ hwA) (hbA i))
  have hterm1 : ∀ i, ‖(cK i : P) * (yb i : P)‖ ≤ 1 := fun i => by
    rw [norm_mul]; exact mul_le_one₀ (hcK1 i) (norm_nonneg _) (hb1 i)
  have hd1 : ‖(d : P)‖ ≤ 1 := by
    rw [hdc, sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hy1 ?_)
    rw [norm_neg]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => hterm1 i
  refine norm_lt_one_of_reduction_restriction_eq_zero hR hdA hd1 ?_
  have hint : ∀ i, Desingularization.NilpotentDerivations.Reduction.HasIntegralCoeffs (T.restriction (cK i * yb i)) := fun i => isIntegralSeries_restriction hR (hterm1 i)
  have hsumI := reduction_sum_of_integral Finset.univ (fun i => T.restriction (cK i * yb i)) hint
  have hres : T.restriction d = T.restriction yK - ∑ i, T.restriction (cK i * yb i) := by
    rw [hd, ← restrictionRingHom_apply hR, map_sub, map_sum]; rfl
  have hred : ∀ i, Desingularization.NilpotentDerivations.Reduction.reduction (T.restriction (cK i * yb i)) =
      ((MvPolynomial.aeval wb (Q i) * bb i : MvPolynomial (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P)) : MvPowerSeries (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P)) := by
    intro i
    rw [(hR.add _ _).2, Desingularization.NilpotentDerivations.Reduction.reduction_mul (isIntegralSeries_restriction hR (hcK1 i)) (isIntegralSeries_restriction hR (hb1 i)), MvPolynomial.coe_mul, hbr,
      reduction_restriction_evalAmbient hR wK hw1 wb (fun a => hwr a) (C' i) (hC' i) (Q' i) (Q i) rfl (hQ'r i)]
  rw [hres, Desingularization.NilpotentDerivations.Reduction.reduction_sub (isIntegralSeries_restriction hR hy1) hsumI.2, hsumI.1, ← hG]
  simp_rw [hred]
  rw [sub_eq_zero]
  have : G = ∑ i, MvPolynomial.aeval wb (Q i) * bb i := by
    rw [← hr]; refine Finset.sum_congr rfl fun i _ => ?_; rw [hQ]; rfl
  rw [this]
  exact map_sum (MvPolynomial.coeToMvPowerSeries.ringHom (σ := Fin m) (R := Desingularization.NilpotentDerivations.Reduction.residueField P)) _ _

end

end Desingularization.SemistableReduction.AffinoidFrames.CompletedCompositum
