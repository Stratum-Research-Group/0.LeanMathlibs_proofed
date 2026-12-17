import Desingularization.SemistableReduction.InitialFrames.IntegralArtinSchreierSubstitution
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.ArtinSchreierTaylor

section
variable {j : ℕ} {P Q : Type u} [NormedField P] [IsUltrametricDist P] [NormedField Q]
  (O : Subalgebra P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (ξ : O →+* Q)

theorem isAutFixingOrigin_taylorAtSubSubst (hO : ∀ f, f ∈ O ↔ Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (hξ : ∀ f : O, ‖ξ f‖ = Desingularization.NonarchimedeanAnalysis.supNorm (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))
    {B : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hB0 : ∀ a, constantCoeff (B a) = 0) (hBi : ∀ a, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (B a))
    {v : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hv : UniversalPolydiscs.IsAutFixingOrigin v) :
    (∀ m, CoeffsMemSubring O (taylorAtSubSubst hB0 (v m))) ∧ UniversalPolydiscs.IsAutFixingOrigin (fun m => mapEvaluation O ξ (taylorAtSubSubst hB0 (v m))) := by
  have hvi : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (v m) := fun m => (hv.1.1 m).1
  have hVi : ∀ m I, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (coeff I (taylorAtSubSubst hB0 (v m))) := fun m I => by
    rw [coeff_taylorAtSubSubst]
    refine (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.integralSeries j P).sub_mem (isIntegral_subst hB0 hBi (isIntegral_hasseDeriv I (hvi m))) ?_
    split_ifs
    · exact isIntegral_subst hB0 hBi (hvi m)
    · exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.integralSeries j P).zero_mem
  have hmem : ∀ m, CoeffsMemSubring O (taylorAtSubSubst hB0 (v m)) := fun m => coeffsMemSubring_of_isIntegral_coeff O hO (hVi m)
  have hc : ∀ m I, coeff I (mapEvaluation O ξ (taylorAtSubSubst hB0 (v m))) = ξ ⟨_, hmem m I⟩ := fun m I =>
    coeff_mapEvaluation O ξ (hmem m I)
  have h0 : ∀ m, constantCoeff (mapEvaluation O ξ (taylorAtSubSubst hB0 (v m))) = 0 := fun m => by
    rw [← coeff_zero_eq_constantCoeff_apply, hc]
    have : (⟨coeff 0 (taylorAtSubSubst hB0 (v m)), hmem m 0⟩ : O) = 0 :=
      Subtype.ext (by
        show coeff 0 (taylorAtSubSubst hB0 (v m)) = 0
        rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_taylorAtSubSubst])
    rw [this, map_zero]
  have hint : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (mapEvaluation O ξ (taylorAtSubSubst hB0 (v m))) := fun m I => by
    rw [hc, hξ]; exact supNorm_le_one_of_isIntegral (hVi m I)
  have hM : ∀ a b, subst B (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (v a)) ∈ O := fun a b =>
    (hO _).2 (isBounded_of_isIntegral (isIntegral_subst hB0 hBi (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasIntegralCoeffs_formalPartialDeriv (hvi a) b)))
  have hjac : constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian fun m => mapEvaluation O ξ (taylorAtSubSubst hB0 (v m))) =
      ξ (Matrix.det (Matrix.of fun a b => (⟨subst B (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (v a)), hM a b⟩ : O))) := by
    rw [Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian, RingHom.map_det, RingHom.map_det]
    congr 1
    ext a b
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
    rw [← coeff_zero_eq_constantCoeff_apply, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_formalPartialDeriv, zero_add, hc]
    simp only [Finsupp.coe_zero, Pi.zero_apply, zero_add, Nat.cast_one, one_mul]
    congr 1
    apply Subtype.ext
    show coeff _ (taylorAtSubSubst hB0 (v a)) = _
    rw [coeff_taylorAtSubSubst, if_neg (by simp), sub_zero, hasseDeriv_single_one]
  have hdet : ((Matrix.det (Matrix.of fun a b => (⟨subst B (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (v a)), hM a b⟩ : O)) : O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) =
      subst B (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian v) := by
    rw [← subringValHom_apply, RingHom.map_det, Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian, ← substHom_apply hB0, RingHom.map_det]
    congr 1
    ext a b
    simp [subringValHom_apply, substHom_apply, RingHom.mapMatrix_apply]
  have hsup : Desingularization.NonarchimedeanAnalysis.supNorm (subst B (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian v)) = 1 := by
    have hi := isIntegral_subst hB0 hBi (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasIntegralCoeffs_jacobian hvi)
    refine le_antisymm (supNorm_le_one_of_isIntegral hi) ?_
    have := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (isBounded_of_isIntegral hi) 0
    rwa [coeff_zero_eq_constantCoeff_apply, UniversalPolydiscs.PartialDerivatives.constantCoeff_subst_of_constantCoeff_zero hB0, hv.1.2] at this
  refine ⟨hmem, ⟨fun m => ⟨hint m, by rw [h0, norm_zero]; exact zero_lt_one⟩, ?_⟩, h0⟩
  rw [hjac, hξ, hdet, hsup]

end

section
variable {j : ℕ} {P Q : Type u} [NormedField P] [IsUltrametricDist P] [NormedField Q]
  (O : Subalgebra P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (ξ : O →+* Q) {p : ℕ} [hp : Fact p.Prime] [CharP P p]

lemma norm_evaluation_algebraMap (hξ : ∀ f : O, ‖ξ f‖ = Desingularization.NonarchimedeanAnalysis.supNorm (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (π : P) : ‖ξ (algebraMap P O π)‖ = ‖π‖ := by
  rw [hξ, Subalgebra.coe_algebraMap, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.algebraMap_mvPowerSeries_eq_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_C]

theorem isArtinSchreierTower_map_taylorSubConst (hO : ∀ f, f ∈ O ↔ Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (hξ : ∀ f : O, ‖ξ f‖ = Desingularization.NonarchimedeanAnalysis.supNorm (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))
    (r : ℕ) (w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (hw : UniversalPolydiscs.IsArtinSchreierTower p r w) :
    (∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (w m) ∧ constantCoeff (w m) = 0) ∧ (∀ m, CoeffsMemSubring O (taylorSubConst w m)) ∧
      UniversalPolydiscs.IsArtinSchreierTower p r (fun m => mapEvaluation O ξ (taylorSubConst w m)) := by
  induction hw with
  | base v hv =>
    have hX := isAutFixingOrigin_taylorAtSubSubst O ξ hO hξ (B := fun a => (X a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (fun a => by simp) isIntegral_X hv
    refine ⟨fun m => ⟨(hv.1.1 m).1, hv.2 m⟩, fun m => ?_, ?_⟩
    · rw [taylorSubConst_eq_taylorAtSubSubst_X]; exact hX.1 m
    · have e : (fun m => mapEvaluation O ξ (taylorSubConst v m)) = fun m => mapEvaluation O ξ (taylorAtSubSubst (B := fun a => (X a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))
          (fun a => by simp) (v m)) := funext fun m => by rw [taylorSubConst_eq_taylorAtSubSubst_X]
      rw [e]; exact UniversalPolydiscs.IsArtinSchreierTower.base _ hX.2
  | step r w a π v hw hπ0 hπ1 hv ih =>
    obtain ⟨hwi, hwm, ht⟩ := ih
    have hw0 : ∀ m, constantCoeff (w m) = 0 := fun m => (hwi m).2
    have hwI : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (w m) := fun m => (hwi m).1
    have hAi : ∀ b, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (artinSchreierComp p w a π b) := fun b => isIntegral_subst hw0 hwI (isIntegral_artinSchreierSubst a hπ1 b)
    have hV := isAutFixingOrigin_taylorAtSubSubst O ξ hO hξ (constantCoeff_artinSchreierComp hw0 a π) hAi hv
    have key : ∀ m, CoeffsMemSubring O (taylorSubConst (fun m => subst w (subst (UniversalPolydiscs.artinSchreierSubst p a π : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (v m))) m) ∧
        mapEvaluation O ξ (taylorSubConst (fun m => subst w (subst (UniversalPolydiscs.artinSchreierSubst p a π : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (v m))) m) =
          subst (fun b => mapEvaluation O ξ (taylorSubConst w b))
            (subst (UniversalPolydiscs.artinSchreierSubst p a (ξ (algebraMap P O π)) : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q)
              (mapEvaluation O ξ (taylorAtSubSubst (constantCoeff_artinSchreierComp hw0 a π) (v m)))) := by
      intro m
      rw [taylorSubConst_subst_artinSchreierSubst hw0 a π v m]
      obtain ⟨h1, e1⟩ := coeffsMemSubring_subst_and_mapEvaluation_subst O ξ (constantCoeff_artinSchreierSubstSeries (p := p) a π) (coeffsMemSubring_artinSchreierSubstSeries O a π) (hV.1 m)
      obtain ⟨h2, e2⟩ := coeffsMemSubring_subst_and_mapEvaluation_subst O ξ (constantCoeff_taylorSubConst w) hwm h1
      refine ⟨h2, ?_⟩
      rw [e2, e1]
      congr 2
      funext b
      exact mapEvaluation_artinSchreierSubstSeries O ξ a π b
    refine ⟨fun m => ⟨isIntegral_subst hw0 hwI (isIntegral_subst (constantCoeff_artinSchreierSubst a π) (isIntegral_artinSchreierSubst a hπ1) (hv.1.1 m).1), ?_⟩,
      fun m => (key m).1, ?_⟩
    · rw [UniversalPolydiscs.PartialDerivatives.constantCoeff_subst_of_constantCoeff_zero hw0, UniversalPolydiscs.PartialDerivatives.constantCoeff_subst_of_constantCoeff_zero (constantCoeff_artinSchreierSubst a π)]
      exact hv.2 m
    · have e : (fun m => mapEvaluation O ξ (taylorSubConst (fun m => subst w (subst (UniversalPolydiscs.artinSchreierSubst p a π : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (v m))) m)) =
          fun m => subst (fun b => mapEvaluation O ξ (taylorSubConst w b))
            (subst (UniversalPolydiscs.artinSchreierSubst p a (ξ (algebraMap P O π)) : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q)
              (mapEvaluation O ξ (taylorAtSubSubst (constantCoeff_artinSchreierComp hw0 a π) (v m)))) := funext fun m => (key m).2
      rw [e]
      have hn := norm_evaluation_algebraMap O ξ hξ π
      exact UniversalPolydiscs.IsArtinSchreierTower.step r _ a _ _ ht (fun h => hπ0 (norm_eq_zero.1 (by rw [← hn, h, norm_zero])))
        (by rw [hn]; exact hπ1) hV.2

end

end Desingularization.SemistableReduction.AffinoidFrames.ArtinSchreierTaylor
