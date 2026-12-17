import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.StabilizerLinearMaps
universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.StabilizerSubstitution
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : UnitData k p η j) (B : EquivariantData U)

noncomputable def variableMonomial (β : Fin U.M →₀ ℕ) : U.AA := β.prod fun a e => algebraVariable U a ^ e

lemma norm_variableMonomial_le_one (β : Fin U.M →₀ ℕ) : ‖((variableMonomial U β : U.AA) : P)‖ ≤ 1 := by
  have h : ((variableMonomial U β : U.AA) : P) = β.prod fun a e => U.x a ^ e := by
    simp [variableMonomial, Finsupp.prod, algebraVariable]
  rw [h]
  exact norm_prod_le_one _ (fun a => (U.aff.1 a).2) _

lemma eval_eq_sum {S : Type*} [CommRing S] (φ : U.AA →+* S) (g : integralStalk U →+* S)
    (F : MvPolynomial (Fin U.M) (integralStalk U)) :
    MvPolynomial.eval₂ g (fun a => φ (algebraVariable U a)) F = ∑ β ∈ F.support, g (F.coeff β) * φ (variableMonomial U β) := by
  rw [MvPolynomial.eval₂_eq]
  refine Finset.sum_congr rfl fun β _ => ?_
  simp [variableMonomial, Finsupp.prod, map_prod, map_pow]

lemma coeff_lowerOrderPart (c : U.O) (x : U.AA) (n : ℕ) :
    PowerSeries.coeff n (stalkLinearMap U B c * algebraLinearMap U B x) =
      ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal n, U.jO (PowerSeries.coeff ab.1 (substitutionStalkHom U B c)) *
        U.jA (PowerSeries.coeff ab.2 (substitutionAlgebraHom U B x)) := by
  rw [PowerSeries.coeff_mul]
  simp [stalkLinearMap, algebraLinearMap, PowerSeries.coeff_map]

lemma coeff_sub_lt (c : U.O) (hc : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (c : series j P)) (x : U.AA) (hx : ‖(x : P)‖ ≤ 1) (n : ℕ) :
    ‖PowerSeries.coeff n (stalkLinearMap U B c * algebraLinearMap U B x) -
      U.jO c * U.jA (PowerSeries.coeff n (substitutionAlgebraHom U B x))‖ < 1 := by
  classical
  have hmem : ((0 : ℕ), n) ∈ Finset.HasAntidiagonal.antidiagonal n :=
    Finset.HasAntidiagonal.mem_antidiagonal.2 (by simp)
  rw [coeff_lowerOrderPart, ← Finset.add_sum_erase _ _ hmem,
    constantCoeff_substMapIntegers, add_sub_cancel_left]
  refine norm_sum_lt_one _ _ fun ab hab => ?_
  obtain ⟨hne, hab⟩ := Finset.mem_erase.1 hab
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
  have h1 : 0 < ab.1 := by
    rcases Nat.eq_zero_or_pos ab.1 with h | h
    · exact absurd (Prod.ext h (by simp at hab ⊢; omega)) hne
    · exact h
  refine norm_mul_lt_one ?_ ?_
  · rw [norm_integersEmbedding]
    exact supNorm_coeff_substMapIntegers_lt U B c hc _ h1
  · rw [norm_ringEmbedding, coe_coeff_substMapRing]
    exact (B.mem x _).2.trans hx

end

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.StabilizerSubstitution
