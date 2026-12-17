import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.CoefficientBounds
universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.CorrectionMatrix

open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition MvPolynomial

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  {U : UnitData k p η j} (B : EquivariantData U)

lemma norm_sub_ne_of_reduction (x y : P) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  rw [sub_eq_add_neg, ← norm_neg y]
  exact IsUltrametricDist.norm_add_le_max _ _

lemma lt_of_norm_sub_lt {x y z : P} (h1 : ‖x - y‖ < 1) (h2 : ‖y - z‖ < 1) : ‖x - z‖ < 1 := by
  have e : x - z = (x - y) + (y - z) := by ring
  rw [e]
  exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt h1 h2)

lemma exists_lift (Gb : MvPolynomial (Fin U.M) (residue U.K')) :
    ∃ G₀ : MvPolynomial (Fin U.M) (stalk U.K'), map (IsLocalRing.residue (stalk U.K')) G₀ = Gb :=
  map_surjective _ (IsLocalRing.residue_surjective (R := stalk U.K')) Gb

variable (N : ℕ) (hι : ∀ o : stalk U.K', ∃ y ∈ coefficientSeries B N, ‖stalkInclusion U.K' o - y‖ < 1)

lemma coefficientNorm_substitution_mem_coefficientBounds (Gb : MvPolynomial (Fin U.M) (residue U.K')) (hGb : Gb ∈ coefficientBounds B N hι) (n : ℕ) :
    coefficientNorm n (DimensionThree.substitution (residueSubstitution B) (map PowerSeries.C Gb)) ∈ coefficientBounds B N hι ∧
      (¬ p ^ N ∣ n → coefficientNorm n (DimensionThree.substitution (residueSubstitution B) (map PowerSeries.C Gb)) ∈ U.I) := by
  have hGb' : Gb ∈ coefficientBoundSet B N := hGb
  obtain ⟨G₀, rfl, y, hy, h⟩ := hGb'
  rw [← reduction_coeffSeq]
  set H := coefficientNorm n (DimensionThree.substitution (matrixOfSeries B) (map PowerSeries.C G₀))
  set yA : U.AA := ⟨y, coeffClosure_le B N hy⟩
  have hyA : IsInCoefficientSeries B N yA := (mem_coeffClosure B).1 hy
  have h1 := evaluation_approx_dist B G₀ n
  have h2 : ‖PowerSeries.coeff n (B.ψ (algebraEvaluation U G₀)) - PowerSeries.coeff n (B.ψ yA)‖ < 1 :=
    lt_of_le_of_lt (norm_derivation_sub_le B n _ _) h
  have h3 : ‖(algebraEvaluation U H : P) - PowerSeries.coeff n (B.ψ yA)‖ < 1 := by
    rw [← norm_neg, neg_sub] at h1
    exact lt_of_norm_sub_lt h1 h2
  refine ⟨(mem_closure_iff B N hι H).2 ⟨_, (mem_coeffClosure B).2 (liftedDerivation_mem_coeffSubring B hyA n), h3⟩, fun hn => ?_⟩
  rw [derivation_eq_zero_of_not_dvd B hyA hn, sub_zero] at h3
  exact (mem_ideal_iff H).2 h3

lemma coefficientNorm_substitution_mem_ideal (Gb : MvPolynomial (Fin U.M) (residue U.K')) (hGb : Gb ∈ U.I) (n : ℕ) :
    coefficientNorm n (DimensionThree.substitution (residueSubstitution B) (map PowerSeries.C Gb)) ∈ U.I := by
  obtain ⟨G₀, rfl⟩ := exists_lift Gb
  rw [mem_ideal_iff] at hGb
  rw [← reduction_coeffSeq, mem_ideal_iff]
  have h1 := evaluation_approx_dist B G₀ n
  have h2 : ‖PowerSeries.coeff n (B.ψ (algebraEvaluation U G₀))‖ < 1 := lt_of_le_of_lt (norm_derivation_le B n _) hGb
  calc _ = ‖PowerSeries.coeff n (B.ψ (algebraEvaluation U G₀)) -
        (PowerSeries.coeff n (B.ψ (algebraEvaluation U G₀)) - (algebraEvaluation U (coefficientNorm n (DimensionThree.substitution (matrixOfSeries B) (map PowerSeries.C G₀))) : P))‖ := by
        rw [sub_sub_cancel]
    _ ≤ max _ _ := norm_sub_ne_of_reduction _ _
    _ < 1 := max_lt h2 h1

omit hι in
lemma substitution_mem_map_ideal (Gb : MvPolynomial (Fin U.M) (residue U.K')) (hGb : Gb ∈ U.I) :
    DimensionThree.substitution (residueSubstitution B) (map PowerSeries.C Gb) ∈ U.I.map (map (PowerSeries.C (R := residue U.K'))) := by
  have h := mem_span_of_coeffNormalization (U.I.restrictScalars (residue U.K')) _ (fun n => coefficientNorm_substitution_mem_ideal B Gb hGb n)
  exact Submodule.span_le_restrictScalars (PowerSeries (residue U.K'))
    (MvPolynomial (Fin U.M) (PowerSeries (residue U.K'))) _ h

lemma substitution_mem_span (Gb : MvPolynomial (Fin U.M) (residue U.K')) (hGb : Gb ∈ coefficientBounds B N hι) :
    DimensionThree.substitution (residueSubstitution B) (map PowerSeries.C Gb) ∈ Submodule.span (PowerSeries (residue U.K'))
      (map PowerSeries.C '' ((coefficientBounds B N hι : Subalgebra _ _) : Set (MvPolynomial (Fin U.M) (residue U.K')))) :=
  mem_span_of_coeffNormalization (Subalgebra.toSubmodule (coefficientBounds B N hι)) _ fun n => (coefficientNorm_substitution_mem_coefficientBounds B N hι Gb hGb n).1

end

section
variable {κ : Type u} [Field κ] {M : ℕ}

lemma substitution_one (G : MvPolynomial (Fin M) κ) : DimensionThree.substitution (1 : Matrix (Fin M) (Fin M) κ) G = G := by
  have e : (fun a : Fin M => ∑ l, C ((1 : Matrix (Fin M) (Fin M) κ) a l) * X l) = X := by
    funext a
    simp [Matrix.one_apply]
  rw [DimensionThree.substitution, e, aeval_X_left_apply]

lemma coeffSeq_zero_eq (Q : MvPolynomial (Fin M) (PowerSeries κ)) :
    coefficientNorm 0 Q = map PowerSeries.constantCoeff Q := by
  ext β
  rw [coeffNormalization_coeff, coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply]

lemma coefficientNorm_zero_substitution (g : Matrix (Fin M) (Fin M) (PowerSeries κ)) (hg : g.map (PowerSeries.coeff 0) = 1)
    (G : MvPolynomial (Fin M) κ) : coefficientNorm 0 (DimensionThree.substitution g (map PowerSeries.C G)) = G := by
  rw [coeffSeq_zero_eq, map_substitution, map_map]
  have h1 : g.map PowerSeries.constantCoeff = 1 := by
    rw [← hg]
    ext a l
    simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  have h2 : (PowerSeries.constantCoeff).comp (PowerSeries.C (R := κ)) = RingHom.id κ :=
    RingHom.ext fun c => by simp
  rw [h1, h2, map_id, substitution_one]

end

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.CorrectionMatrix
