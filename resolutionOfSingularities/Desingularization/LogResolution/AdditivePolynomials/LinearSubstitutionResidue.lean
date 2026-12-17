import Desingularization.LogResolution.AdditivePolynomials.ReducedConstants
universe u
namespace Desingularization.LogResolution.AnalyticFrames.ReducedConstants

open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition MvPolynomial

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  {U : FramedSeriesSetting k p η j} (B : FormalFlowData U)

lemma norm_sub_le_max_norm (x y : P) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  rw [sub_eq_add_neg, ← norm_neg y]
  exact IsUltrametricDist.norm_add_le_max _ _

lemma norm_sub_lt_one_trans {x y z : P} (h1 : ‖x - y‖ < 1) (h2 : ‖y - z‖ < 1) : ‖x - z‖ < 1 := by
  have e : x - z = (x - y) + (y - z) := by ring
  rw [e]
  exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt h1 h2)

lemma exists_map_residue_eq (Gb : MvPolynomial (Fin U.M) (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K')) :
    ∃ G₀ : MvPolynomial (Fin U.M) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers U.K'), map (IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers U.K')) G₀ = Gb :=
  map_surjective _ (IsLocalRing.residue_surjective (R := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers U.K')) Gb

variable (N : ℕ) (hι : ∀ o : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers U.K', ∃ y ∈ constantsSubring B N, ‖integersToField U.K' o - y‖ < 1)

lemma coeffwiseCoeff_linearSubst_mem_reducedConstants (Gb : MvPolynomial (Fin U.M) (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K')) (hGb : Gb ∈ reducedConstants B N hι) (n : ℕ) :
    coeffwiseCoeff n (WoundFrames.linearSubst (reducedDerivativeMatrix B) (map PowerSeries.C Gb)) ∈ reducedConstants B N hι ∧
      (¬ p ^ N ∣ n → coeffwiseCoeff n (WoundFrames.linearSubst (reducedDerivativeMatrix B) (map PowerSeries.C Gb)) ∈ U.I) := by
  have hGb' : Gb ∈ reducedConstantsSet B N := hGb
  obtain ⟨G₀, rfl, y, hy, h⟩ := hGb'
  rw [← map_residue_coeffwiseCoeff_linearSubst]
  set H := coeffwiseCoeff n (WoundFrames.linearSubst (derivativeMatrixSeries B) (map PowerSeries.C G₀))
  set yA : U.AA := ⟨y, constantsSubring_le_adjoinRangeClosure B N hy⟩
  have hyA : IsConstantUpTo B N yA := (coe_mem_constantsSubring_iff B).1 hy
  have h1 := norm_coeff_flow_evalFrame_sub_lt_one B G₀ n
  have h2 : ‖PowerSeries.coeff n (B.ψ (evalFrame U G₀)) - PowerSeries.coeff n (B.ψ yA)‖ < 1 :=
    lt_of_le_of_lt (norm_coeff_flow_sub_le B n _ _) h
  have h3 : ‖(evalFrame U H : P) - PowerSeries.coeff n (B.ψ yA)‖ < 1 := by
    rw [← norm_neg, neg_sub] at h1
    exact norm_sub_lt_one_trans h1 h2
  refine ⟨(map_residue_mem_reducedConstants_iff B N hι H).2 ⟨_, (coe_mem_constantsSubring_iff B).2 (isConstantUpTo_hasseDerivative B hyA n), h3⟩, fun hn => ?_⟩
  rw [coeff_flow_eq_zero_of_not_dvd B hyA hn, sub_zero] at h3
  exact (map_residue_mem_residueIdeal_iff H).2 h3

lemma coeffwiseCoeff_linearSubst_mem_residueIdeal (Gb : MvPolynomial (Fin U.M) (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K')) (hGb : Gb ∈ U.I) (n : ℕ) :
    coeffwiseCoeff n (WoundFrames.linearSubst (reducedDerivativeMatrix B) (map PowerSeries.C Gb)) ∈ U.I := by
  obtain ⟨G₀, rfl⟩ := exists_map_residue_eq Gb
  rw [map_residue_mem_residueIdeal_iff] at hGb
  rw [← map_residue_coeffwiseCoeff_linearSubst, map_residue_mem_residueIdeal_iff]
  have h1 := norm_coeff_flow_evalFrame_sub_lt_one B G₀ n
  have h2 : ‖PowerSeries.coeff n (B.ψ (evalFrame U G₀))‖ < 1 := lt_of_le_of_lt (norm_coeff_flow_le B n _) hGb
  calc _ = ‖PowerSeries.coeff n (B.ψ (evalFrame U G₀)) -
        (PowerSeries.coeff n (B.ψ (evalFrame U G₀)) -
          (evalFrame U (coeffwiseCoeff n (WoundFrames.linearSubst (derivativeMatrixSeries B) (map PowerSeries.C G₀))) : P))‖ := by
        rw [sub_sub_cancel]
    _ ≤ max _ _ := norm_sub_le_max_norm _ _
    _ < 1 := max_lt h2 h1

omit hι in
lemma linearSubst_mem_map_residueIdeal (Gb : MvPolynomial (Fin U.M) (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K')) (hGb : Gb ∈ U.I) :
    WoundFrames.linearSubst (reducedDerivativeMatrix B) (map PowerSeries.C Gb) ∈ U.I.map (map (PowerSeries.C (R := Desingularization.NonarchimedeanAnalysis.NormResidueField U.K'))) := by
  have := mem_span_of_coeffwiseCoeff_mem (U.I.restrictScalars (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K')) _ (fun n => coeffwiseCoeff_linearSubst_mem_residueIdeal B Gb hGb n)
  exact Submodule.span_le_restrictScalars (PowerSeries (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K'))
    (MvPolynomial (Fin U.M) (PowerSeries (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K'))) _ this

lemma linearSubst_mem_span_reducedConstants (Gb : MvPolynomial (Fin U.M) (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K')) (hGb : Gb ∈ reducedConstants B N hι) :
    WoundFrames.linearSubst (reducedDerivativeMatrix B) (map PowerSeries.C Gb) ∈ Submodule.span (PowerSeries (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K'))
      (map PowerSeries.C '' ((reducedConstants B N hι : Subalgebra _ _) : Set (MvPolynomial (Fin U.M) (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K')))) :=
  mem_span_of_coeffwiseCoeff_mem (Subalgebra.toSubmodule (reducedConstants B N hι)) _ fun n => (coeffwiseCoeff_linearSubst_mem_reducedConstants B N hι Gb hGb n).1

end

section
variable {κ : Type u} [Field κ] {M : ℕ}

lemma linearSubst_one (G : MvPolynomial (Fin M) κ) : WoundFrames.linearSubst (1 : Matrix (Fin M) (Fin M) κ) G = G := by
  have e : (fun a : Fin M => ∑ l, C ((1 : Matrix (Fin M) (Fin M) κ) a l) * X l) = X := by
    funext a
    simp [Matrix.one_apply]
  rw [WoundFrames.linearSubst, e, aeval_X_left_apply]

lemma coeffwiseCoeff_zero_eq_map_constantCoeff (Q : MvPolynomial (Fin M) (PowerSeries κ)) :
    coeffwiseCoeff 0 Q = map PowerSeries.constantCoeff Q := by
  ext β
  rw [coeff_coeffwiseCoeff, coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply]

lemma coeffwiseCoeff_zero_linearSubst_eq_self (g : Matrix (Fin M) (Fin M) (PowerSeries κ)) (hg : g.map (PowerSeries.coeff 0) = 1)
    (G : MvPolynomial (Fin M) κ) : coeffwiseCoeff 0 (WoundFrames.linearSubst g (map PowerSeries.C G)) = G := by
  rw [coeffwiseCoeff_zero_eq_map_constantCoeff, map_linearSubst, map_map]
  have h1 : g.map PowerSeries.constantCoeff = 1 := by
    rw [← hg]
    ext a l
    simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  have h2 : (PowerSeries.constantCoeff).comp (PowerSeries.C (R := κ)) = RingHom.id κ :=
    RingHom.ext fun c => by simp
  rw [h1, h2, map_id, linearSubst_one]

end

end Desingularization.LogResolution.AnalyticFrames.ReducedConstants
