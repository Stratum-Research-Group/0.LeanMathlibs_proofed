import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.ReductionLift
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.RestrictedSeries
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.RecenteredEvaluation
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.AffinoidHull
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.UniversalSplitting.IntegralLift Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.MinimalTateAlgebra

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n n' j m : ℕ}
variable {T : LiftedReductionData p η n n' j m} {M : ℕ} {h : Fin M → K} {A : Matrix (Fin M) (Fin M) P}
variable (hR : RestrictedSeriesData T) (hWeightFrame : IsWeightFrame T.toReductionSetting h A)
include hR hWeightFrame

theorem isIntegral_apply [Fact p.Prime] [CharP k p] [Algebra.EssFiniteType k K] (hIF : IntegralClosureFinite.{u} p)
    (hReductionFinite : T.finiteness h A) :
    ∃ (wb : Fin m → MvPolynomial (Fin m) (extensionField P)) (s : ℕ) (bb : Fin s → MvPolynomial (Fin m) (extensionField P)),
      (∀ i, wb i ∈ Algebra.adjoin (baseField T.K') (Set.range (coordinateReduction hR hWeightFrame))) ∧
      AlgebraicIndependent (extensionField P) wb ∧
      Module.Finite (Algebra.adjoin (extensionField P) (Set.range wb)) (MvPolynomial (Fin m) (extensionField P)) ∧
      (∀ i, bb i ∈ restrictedSubring hR) ∧
      ∀ f ∈ restrictedSubring hR, f ∈ Submodule.span (Algebra.adjoin (baseField T.K') (Set.range wb)) (Set.range bb) := by
  haveI : CharP P p := charP_quotient (k := k)
  haveI : CharP (extensionField P) p := charP_residueField
  haveI : CharP (baseField T.K') p := (CharP.charP_iff_prime_eq_zero (Fact.out)).2
    (Subtype.ext (by push_cast; exact CharP.cast_eq_zero (extensionField P) p))
  haveI : IsAlgClosed P := T.big.ac
  haveI : IsAlgClosed (extensionField P) := Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation.isAlgClosed_residueField (F := P)
  exact hIF (baseField T.K') (extensionField P) m M (restrictedSubring hR) (coordinateReduction hR hWeightFrame) finiteDimensional_residueField (reducedVariable_mem hR hWeightFrame)
    (finite_residue_image hR hWeightFrame hReductionFinite) (fun wb hwb hind => degree_le_of_reduction hR hWeightFrame wb hwb hind) (isIntegral_of_reduction hR)

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n n' j m : ℕ}
variable {T : LiftedReductionData p η n n' j m}
variable (hR : RestrictedSeriesData T)
include hR

lemma polynomial_mem_tateAlgebra [CompleteSpace P] (C' : MvPolynomial (Fin m) P) (hC : ∀ I, C'.coeff I ∈ T.K' ∧ ‖C'.coeff I‖ ≤ 1)
    (w : Fin m → P) : MemTateAlgebra T.K' w 1 (MvPolynomial.eval w C') := by
  refine ⟨C', Desingularization.SemistableReduction.RegularModels.HullDynamics.HullPoints.isRestricted_coe C', fun I => ?_, ?_⟩
  · rw [MvPolynomial.coeff_coe]; exact hC I
  · rw [SeriesComposition.evalAt_coe]; rfl

lemma exists_polynomial_approximation [CompleteSpace P] (wb : Fin m → MvPolynomial (Fin m) (extensionField P)) (wK : Fin m → T.KK)
    (hw1 : ∀ i, ‖(wK i : P)‖ ≤ 1) (hwA : ∀ i, (wK i : P) ∈ T.toReductionSetting.ambientAlgebra)
    (hwr : ∀ i, (wb i : MvPowerSeries (Fin m) (extensionField P)) = Desingularization.SemistableReduction.RegularModels.UniversalSplitting.IntegralLift.reduction (T.restriction (wK i)))
    {s : ℕ} (bb : Fin s → MvPolynomial (Fin m) (extensionField P)) (yb : Fin s → T.KK)
    (hbA : ∀ i, (yb i : P) ∈ T.toReductionSetting.ambientAlgebra) (hb1 : ∀ i, ‖(yb i : P)‖ ≤ 1)
    (hbr : ∀ i, (bb i : MvPowerSeries (Fin m) (extensionField P)) = Desingularization.SemistableReduction.RegularModels.UniversalSplitting.IntegralLift.reduction (T.restriction (yb i)))
    (hspan : ∀ f ∈ restrictedSubring hR, f ∈ Submodule.span (Algebra.adjoin (baseField T.K') (Set.range wb)) (Set.range bb)) :
    ∀ y ∈ T.toReductionSetting.ambientAlgebra, ‖y‖ ≤ 1 → ∃ c : Fin s → P, (∀ i, MemTateAlgebra T.K' (fun i => (wK i : P)) 1 (c i)) ∧
      ‖y - ∑ i, c i * (yb i : P)‖ < 1 := by
  classical
  intro y hy hy1
  set yK : T.KK := ⟨y, hR.sub y hy⟩
  obtain ⟨G, hG⟩ := reduction_polynomial_restrict hR hy hy1 (x := yK)
  have hGMemRestricted : G ∈ restrictedSubring hR := ⟨yK, hy, hy1, hG⟩
  obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (hspan G hGMemRestricted)
  have hQ : ∀ i, ∃ Q : MvPolynomial (Fin m) (baseField T.K'), MvPolynomial.aeval wb Q = r i := by
    intro i
    have h3 : ((r i : MvPolynomial (Fin m) (extensionField P))) ∈ (MvPolynomial.aeval (R := baseField T.K') wb).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]; exact (r i).2
    exact h3
  choose Q hQ using hQ
  choose Q' hQ'K hQ'r using fun i => exists_lift_of_mem_residueSubfield T.K' (Q i)
  set C' : Fin s → MvPolynomial (Fin m) P := fun i => MvPolynomial.map (valuationSubring P).subtype (Q' i) with hC'def
  have hC' : ∀ i I, (C' i).coeff I ∈ T.K' ∧ ‖(C' i).coeff I‖ ≤ 1 := fun i I => by
    rw [hC'def, MvPolynomial.coeff_map]; exact ⟨hQ'K i I, norm_le_of_mem_integers _⟩
  set cK : Fin s → T.KK := fun i => evalExtension (C' i) (fun I => (hC' i I).1) wK with hcK
  have hcK1 : ∀ i, ‖(cK i : P)‖ ≤ 1 := fun i => by
    rw [hcK, coe_evalAt]; exact Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.MinimalTateAlgebra.norm_eval_le hw1 _ zero_le_one fun I => (hC' i I).2
  refine ⟨fun i => (cK i : P), fun i => ?_, ?_⟩
  · have := polynomial_mem_tateAlgebra hR (C' i) (hC' i) (fun i => (wK i : P))
    rw [← coe_evalAt (C' i) (fun I => (hC' i I).1) wK] at this
    exact this
  set d : T.KK := yK - ∑ i, cK i * yb i with hd
  have hdc : (d : P) = y - ∑ i, (cK i : P) * (yb i : P) := by rw [hd]; push_cast; rfl
  rw [← hdc]
  have hdA : (d : P) ∈ T.toReductionSetting.ambientAlgebra := by
    rw [hdc]
    exact (ambientSubalgebra T.toReductionSetting).sub_mem hy (Subring.sum_mem _ fun i _ => (ambientSubalgebra T.toReductionSetting).mul_mem
      (evalAt_mem_affinoidSubalgebra _ _ _ hwA) (hbA i))
  have hterm1 : ∀ i, ‖(cK i : P) * (yb i : P)‖ ≤ 1 := fun i => by
    rw [norm_mul]; exact mul_le_one₀ (hcK1 i) (norm_nonneg _) (hb1 i)
  have hd1 : ‖(d : P)‖ ≤ 1 := by
    rw [hdc, sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hy1 ?_)
    rw [norm_neg]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => hterm1 i
  refine norm_lt_of_reduction_eq_zero hR hdA hd1 ?_
  have hint : ∀ i, IntegralSubring (T.restriction (cK i * yb i)) := fun i => isPowerBounded_restrict hR (hterm1 i)
  have hsumI := reduction_sum Finset.univ (fun i => T.restriction (cK i * yb i)) hint
  have hres : T.restriction d = T.restriction yK - ∑ i, T.restriction (cK i * yb i) := by
    rw [hd, ← restrictHom_apply hR, map_sub, map_sum]; rfl
  have hred : ∀ i, Desingularization.SemistableReduction.RegularModels.UniversalSplitting.IntegralLift.reduction (T.restriction (cK i * yb i)) =
      ((MvPolynomial.aeval wb (Q i) * bb i : MvPolynomial (Fin m) (extensionField P)) : MvPowerSeries (Fin m) (extensionField P)) := by
    intro i
    rw [(hR.add _ _).2, reduction_mul (isPowerBounded_restrict hR (hcK1 i)) (isPowerBounded_restrict hR (hb1 i)), MvPolynomial.coe_mul, hbr,
      reduction_restrict_evalAt hR wK hw1 wb (fun a => hwr a) (C' i) (hC' i) (Q' i) (Q i) rfl (hQ'r i)]
  rw [hres, reduction_sub (isPowerBounded_restrict hR hy1) hsumI.2, hsumI.1, ← hG]
  simp_rw [hred]
  rw [sub_eq_zero]
  have : G = ∑ i, MvPolynomial.aeval wb (Q i) * bb i := by
    rw [← hr]; refine Finset.sum_congr rfl fun i _ => ?_; rw [hQ]; rfl
  rw [this]
  exact map_sum (MvPolynomial.coeToMvPowerSeries.ringHom (σ := Fin m) (R := extensionField P)) _ _

end

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.AffinoidHull
