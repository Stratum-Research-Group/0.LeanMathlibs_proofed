import Desingularization.LogResolution.IsometricExtensions.TaylorDeck
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents

universe u
namespace Desingularization.LogResolution.FiberSystems.DeckSetTranslation
open Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
lemma norm_sub_le_max {H : Type u} [NormedField H] [IsUltrametricDist H] (a b : H) :
    ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  rw [sub_eq_add_neg, ← norm_neg b]; exact IsUltrametricDist.norm_add_le_max _ _

lemma monomialEval_zero_of_ne_zero {E : Type u} [NormedField E] {j : ℕ} (I : Fin j →₀ ℕ) (hI : I ≠ 0) :
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (0 : Fin j → E) I = 0 := by
  obtain ⟨m, hm⟩ := Finsupp.ne_iff.1 hI
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval, Finsupp.prod]
  exact Finset.prod_eq_zero (Finsupp.mem_support_iff.2 (by simpa using hm))
    (by simp [zero_pow (show I m ≠ 0 by simpa using hm)])

lemma evalTsum_zero_eq_constantCoeff {E : Type u} [NormedField E] {j : ℕ} (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E) :
    Desingularization.NonarchimedeanAnalysis.evalTsum (0 : Fin j → E) f = constantCoeff f := by
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, tsum_eq_single 0 (fun I hI => by rw [monomialEval_zero_of_ne_zero I hI, mul_zero]),
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval_zero, mul_one, coeff_zero_eq_constantCoeff_apply]
end

section
variable {p : ℕ} [Fact p.Prime] {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]
  [CompleteSpace P] [CharP P p] [PerfectRing P p] (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P)
  {δ : Fin j → G.O} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (δ m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))
  (hd : ∀ m, Desingularization.NonarchimedeanAnalysis.supNorm ((δ m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) - X m) ≤ ρ)
include hρ0 hρ1 hδ hd

noncomputable def taylorThenSubstDeck : G.O →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j G.E := substTaylorRingHom G (taylorDeck G δ) (isAdmissibleSubst_taylorDeck G δ hρ1.le hδ hd) hρ0 hρ1

noncomputable def substThenTaylor : G.O →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j G.E :=
  G.taylor.comp (G.ψ.comp (substBoundedRingHom G δ (isAdmissibleSubst_of_supNorm_sub_X_le hδ hd) hρ0 hρ1))

lemma taylorThenSubstDeck_apply (f : G.O) : taylorThenSubstDeck G hρ0 hρ1 hδ hd f = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (taylorDeck G δ) (G.taylor (G.ψ f)) := rfl

lemma substThenTaylor_apply (f : G.O) :
    substThenTaylor G hρ0 hρ1 hδ hd f = G.taylor (G.ψ (substBoundedRingHom G δ (isAdmissibleSubst_of_supNorm_sub_X_le hδ hd) hρ0 hρ1 f)) := rfl

lemma taylorThenSubstDeck_coordinate_eq (m : Fin j) : taylorThenSubstDeck G hρ0 hρ1 hδ hd (G.u m) = substThenTaylor G hρ0 hρ1 hδ hd (G.u m) := by
  have hT := isAdmissibleSubst_taylorDeck G δ hρ1.le hδ hd
  rw [taylorThenSubstDeck_apply, substThenTaylor_apply, substBoundedRingHom_coordinate, G.taylor_coordinate, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_add hT hρ0 hρ1 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_C,
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X, taylorDeck]
  ring

lemma taylorThenSubstDeck_prod_coordinate_pow_eq (K : Fin j → Fin p) :
    taylorThenSubstDeck G hρ0 hρ1 hδ hd (∏ m, G.u m ^ (K m : ℕ)) = substThenTaylor G hρ0 hρ1 hδ hd (∏ m, G.u m ^ (K m : ℕ)) := by
  simp only [map_prod, map_pow, taylorThenSubstDeck_coordinate_eq G hρ0 hρ1 hδ hd]

lemma isCoeffBoundedPow_substThenTaylor_prod_coordinate_pow (K : Fin j → Fin p) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsCoeffBoundedPow ρ 1 0 (substThenTaylor G hρ0 hρ1 hδ hd (∏ m, G.u m ^ (K m : ℕ))) := by
  rw [map_prod]
  refine Finset.prod_induction _ (fun h => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsCoeffBoundedPow ρ 1 0 h)
    (fun a b ha hb => by simpa using ha.mul hb hρ0 hρ1.le zero_le_one zero_le_one) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isCoeffBoundedPow_one ρ)
    (fun m _ => ?_)
  rw [map_pow]
  have hu : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsCoeffBoundedPow ρ 1 0 (substThenTaylor G hρ0 hρ1 hδ hd (G.u m)) := by
    rw [substThenTaylor_apply, substBoundedRingHom_coordinate]
    exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isCoeffBoundedPow_exponent_zero_iff.2 fun J => (G.norm_coeff_taylor_le _ J).trans (by rw [G.iso]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one (hδ m))
  simpa using hu.pow hρ0 hρ1.le zero_le_one (K m : ℕ)

lemma isCoeffBoundedPow_taylorThenSubstDeck_sub_substThenTaylor (f : G.O) :
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsCoeffBoundedPow ρ (Desingularization.NonarchimedeanAnalysis.supNorm (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) 1 (taylorThenSubstDeck G hρ0 hρ1 hδ hd f - substThenTaylor G hρ0 hρ1 hδ hd f) := by
  have hT := isAdmissibleSubst_taylorDeck G δ hρ1.le hδ hd
  have hfb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := (G.O_eq _).1 f.2
  have hxn : ‖G.ψ f‖ = Desingularization.NonarchimedeanAnalysis.supNorm (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := G.iso f
  have hwn : ‖G.ψ (substBoundedRingHom G δ (isAdmissibleSubst_of_supNorm_sub_X_le hδ hd) hρ0 hρ1 f)‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
    rw [G.iso]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_comp_le (isAdmissibleSubst_of_supNorm_sub_X_le hδ hd) hρ0 hρ1.le hfb
  have hwx : ‖G.ψ (substBoundedRingHom G δ (isAdmissibleSubst_of_supNorm_sub_X_le hδ hd) hρ0 hρ1 f) - G.ψ f‖ ≤ ρ * Desingularization.NonarchimedeanAnalysis.supNorm (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
    rw [← map_sub, G.iso]; exact supNorm_comp_sub_self_le hρ0 hρ1 hδ hd hfb
  intro J
  by_cases hJ : J = 0
  · subst hJ
    simp only [map_zero, Nat.sub_zero, pow_one]
    simp only [map_sub, coeff_zero_eq_constantCoeff_apply]
    rw [taylorThenSubstDeck_apply, substThenTaylor_apply, G.constantCoeff_taylor]
    have hz : ∀ m, ‖constantCoeff (taylorDeck G δ m)‖ ≤ ρ := fun m => (hT m).2
    have hza : ∀ m, ‖constantCoeff (taylorDeck G δ m)‖ < 1 := fun m => (hz m).trans_lt hρ1
    have hev := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_comp hT hρ0 hρ1 (a := (0 : Fin j → G.E)) (fun m => by simpa using hρ0)
      (taylor_hasBoundedCoeffs G (G.ψ f))
    simp only [evalTsum_zero_eq_constantCoeff] at hev
    rw [hev]
    have ht := Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.norm_taylorPointHom_sub_le (htle := G.norm_coeff_taylor_le) (S := RingHom.id G.E) (hS := fun _ => rfl) hza G.constantCoeff_taylor
      hρ0 hρ1.le hz (G.ψ f)
    simp only [Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.taylorPointHom_apply, MvPowerSeries.map_id, RingHom.id_apply] at ht
    calc ‖Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => constantCoeff (taylorDeck G δ m)) (G.taylor (G.ψ f)) - G.ψ (substBoundedRingHom G δ (isAdmissibleSubst_of_supNorm_sub_X_le hδ hd) hρ0 hρ1 f)‖
        = ‖(Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => constantCoeff (taylorDeck G δ m)) (G.taylor (G.ψ f)) - G.ψ f) -
            (G.ψ (substBoundedRingHom G δ (isAdmissibleSubst_of_supNorm_sub_X_le hδ hd) hρ0 hρ1 f) - G.ψ f)‖ := by congr 1; ring
      _ ≤ max _ _ := norm_sub_le_max _ _
      _ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) * ρ :=
          max_le (by rw [← hxn, mul_comm]; exact ht) (by rw [mul_comm]; exact hwx)
  · have hdeg : 1 - J.degree = 0 := by
      have : J.degree ≠ 0 := fun h => hJ ((Finsupp.degree_eq_zero_iff J).1 h)
      omega
    rw [hdeg, pow_zero, mul_one, map_sub]
    refine (norm_sub_le_max _ _).trans (max_le ?_ ?_)
    · rw [taylorThenSubstDeck_apply]
      exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hT hρ0 hρ1.le (taylor_hasBoundedCoeffs G _)) J).trans
        ((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_comp_le hT hρ0 hρ1.le (taylor_hasBoundedCoeffs G _)).trans ((supNorm_taylor_le G _).trans hxn.le))
    · rw [substThenTaylor_apply]; exact (G.norm_coeff_taylor_le _ J).trans hwn

end

end Desingularization.LogResolution.FiberSystems.DeckSetTranslation
