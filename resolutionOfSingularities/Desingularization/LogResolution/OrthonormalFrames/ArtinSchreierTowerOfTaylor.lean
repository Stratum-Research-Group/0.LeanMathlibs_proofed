import Desingularization.LogResolution.OrthonormalFrames.TaylorRemainder
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.DeckTransformations.ArtinSchreierIteration

section
variable {j : ℕ} {P Q : Type u} [NormedField P] [IsUltrametricDist P] [NormedField Q]
  (O : Subalgebra P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (ξ : O →+* Q)

theorem isAutFixingOrigin_pushCoeffs_taylorRemainderAt (hO : ∀ f, f ∈ O ↔ Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (hξ : ∀ f : O, ‖ξ f‖ = Desingularization.NonarchimedeanAnalysis.supNorm (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))
    {B : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hB0 : ∀ a, constantCoeff (B a) = 0) (hBi : ∀ a, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (B a))
    {v : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hv : FiberSystems.IsAutFixingOrigin v) :
    (∀ m, CoeffsMem O (taylorRemainderAt hB0 (v m))) ∧ FiberSystems.IsAutFixingOrigin (fun m => pushCoeffs O ξ (taylorRemainderAt hB0 (v m))) := by
  have hvi : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (v m) := fun m => (hv.1.1 m).1
  have hVi : ∀ m I, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (coeff I (taylorRemainderAt hB0 (v m))) := fun m I => by
    rw [coeff_taylorRemainderAt]
    refine (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.integralSeries j P).sub_mem (hasIntegralCoeffs_subst hB0 hBi (hasIntegralCoeffs_hasseDeriv I (hvi m))) ?_
    split_ifs
    · exact hasIntegralCoeffs_subst hB0 hBi (hvi m)
    · exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.integralSeries j P).zero_mem
  have hmem : ∀ m, CoeffsMem O (taylorRemainderAt hB0 (v m)) := fun m => coeffsMem_of_hasIntegralCoeffs O hO (hVi m)
  have hc : ∀ m I, coeff I (pushCoeffs O ξ (taylorRemainderAt hB0 (v m))) = ξ ⟨_, hmem m I⟩ := fun m I =>
    coeff_pushCoeffs O ξ (hmem m I)
  have h0 : ∀ m, constantCoeff (pushCoeffs O ξ (taylorRemainderAt hB0 (v m))) = 0 := fun m => by
    rw [← coeff_zero_eq_constantCoeff_apply, hc]
    have : (⟨coeff 0 (taylorRemainderAt hB0 (v m)), hmem m 0⟩ : O) = 0 :=
      Subtype.ext (by
        show coeff 0 (taylorRemainderAt hB0 (v m)) = 0
        rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_taylorRemainderAt])
    rw [this, map_zero]
  have hint : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (pushCoeffs O ξ (taylorRemainderAt hB0 (v m))) := fun m I => by
    rw [hc, hξ]; exact supNorm_le_one_of_hasIntegralCoeffs (hVi m I)
  have hM : ∀ a b, subst B (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (v a)) ∈ O := fun a b =>
    (hO _).2 (hasBoundedCoeffs_of_hasIntegralCoeffs (hasIntegralCoeffs_subst hB0 hBi (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasIntegralCoeffs_formalPartialDeriv (hvi a) b)))
  have hjac : constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian fun m => pushCoeffs O ξ (taylorRemainderAt hB0 (v m))) =
      ξ (Matrix.det (Matrix.of fun a b => (⟨subst B (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (v a)), hM a b⟩ : O))) := by
    rw [Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian, RingHom.map_det, RingHom.map_det]
    congr 1
    ext a b
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
    rw [← coeff_zero_eq_constantCoeff_apply, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_formalPartialDeriv, zero_add, hc]
    simp only [Finsupp.coe_zero, Pi.zero_apply, zero_add, Nat.cast_one, one_mul]
    congr 1
    apply Subtype.ext
    show coeff _ (taylorRemainderAt hB0 (v a)) = _
    rw [coeff_taylorRemainderAt, if_neg (by simp), sub_zero, hasseDeriv_single_one]
  have hdet : ((Matrix.det (Matrix.of fun a b => (⟨subst B (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (v a)), hM a b⟩ : O)) : O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) =
      subst B (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian v) := by
    rw [← inclusionHom_apply, RingHom.map_det, Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian, ← substHom_apply hB0, RingHom.map_det]
    congr 1
    ext a b
    simp [inclusionHom_apply, substHom_apply, RingHom.mapMatrix_apply]
  have hsup : Desingularization.NonarchimedeanAnalysis.supNorm (subst B (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian v)) = 1 := by
    have hi := hasIntegralCoeffs_subst hB0 hBi (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasIntegralCoeffs_jacobian hvi)
    refine le_antisymm (supNorm_le_one_of_hasIntegralCoeffs hi) ?_
    have := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hasBoundedCoeffs_of_hasIntegralCoeffs hi) 0
    rwa [coeff_zero_eq_constantCoeff_apply, FiberSystems.PartialDerivativeLeibniz.constantCoeff_subst_of_constantCoeff_eq_zero hB0, hv.1.2] at this
  refine ⟨hmem, ⟨fun m => ⟨hint m, by rw [h0, norm_zero]; exact zero_lt_one⟩, ?_⟩, h0⟩
  rw [hjac, hξ, hdet, hsup]

end

section
variable {j : ℕ} {P Q : Type u} [NormedField P] [IsUltrametricDist P] [NormedField Q]
  (O : Subalgebra P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (ξ : O →+* Q) {p : ℕ} [hp : Fact p.Prime] [CharP P p]

lemma norm_apply_algebraMap (hξ : ∀ f : O, ‖ξ f‖ = Desingularization.NonarchimedeanAnalysis.supNorm (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (π : P) : ‖ξ (algebraMap P O π)‖ = ‖π‖ := by
  rw [hξ, Subalgebra.coe_algebraMap, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.algebraMap_mvPowerSeries_eq_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_C]

theorem isArtinSchreierTower_pushCoeffs_taylorSubConst (hO : ∀ f, f ∈ O ↔ Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (hξ : ∀ f : O, ‖ξ f‖ = Desingularization.NonarchimedeanAnalysis.supNorm (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))
    (r : ℕ) (w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (hw : FiberSystems.IsArtinSchreierTower p r w) :
    (∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (w m) ∧ constantCoeff (w m) = 0) ∧ (∀ m, CoeffsMem O (taylorSubConst w m)) ∧
      FiberSystems.IsArtinSchreierTower p r (fun m => pushCoeffs O ξ (taylorSubConst w m)) := by
  induction hw with
  | base v hv =>
    have hX := isAutFixingOrigin_pushCoeffs_taylorRemainderAt O ξ hO hξ (B := fun a => (X a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (fun a => by simp) hasIntegralCoeffs_X hv
    refine ⟨fun m => ⟨(hv.1.1 m).1, hv.2 m⟩, fun m => ?_, ?_⟩
    · rw [taylorSubConst_eq_taylorRemainderAt]; exact hX.1 m
    · have e : (fun m => pushCoeffs O ξ (taylorSubConst v m)) = fun m => pushCoeffs O ξ (taylorRemainderAt (B := fun a => (X a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))
          (fun a => by simp) (v m)) := funext fun m => by rw [taylorSubConst_eq_taylorRemainderAt]
      rw [e]; exact FiberSystems.IsArtinSchreierTower.base _ hX.2
  | step r w a π v hw hπ0 hπ1 hv ih =>
    obtain ⟨hwi, hwm, ht⟩ := ih
    have hw0 : ∀ m, constantCoeff (w m) = 0 := fun m => (hwi m).2
    have hwI : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (w m) := fun m => (hwi m).1
    have hAi : ∀ b, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (artinSchreierComp p w a π b) := fun b => hasIntegralCoeffs_subst hw0 hwI (hasIntegralCoeffs_artinSchreierSubst a hπ1 b)
    have hV := isAutFixingOrigin_pushCoeffs_taylorRemainderAt O ξ hO hξ (constantCoeff_artinSchreierComp hw0 a π) hAi hv
    have key : ∀ m, CoeffsMem O (taylorSubConst (fun m => subst w (subst (FiberSystems.artinSchreierSubst p a π : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (v m))) m) ∧
        pushCoeffs O ξ (taylorSubConst (fun m => subst w (subst (FiberSystems.artinSchreierSubst p a π : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (v m))) m) =
          subst (fun b => pushCoeffs O ξ (taylorSubConst w b))
            (subst (FiberSystems.artinSchreierSubst p a (ξ (algebraMap P O π)) : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q)
              (pushCoeffs O ξ (taylorRemainderAt (constantCoeff_artinSchreierComp hw0 a π) (v m)))) := by
      intro m
      rw [taylorSubConst_subst_subst_artinSchreierSubst hw0 a π v m]
      obtain ⟨h1, e1⟩ := coeffsMem_subst_and_pushCoeffs_subst O ξ (constantCoeff_artinSchreierIterated (p := p) a π) (coeffsMem_artinSchreierIterated O a π) (hV.1 m)
      obtain ⟨h2, e2⟩ := coeffsMem_subst_and_pushCoeffs_subst O ξ (constantCoeff_taylorSubConst w) hwm h1
      refine ⟨h2, ?_⟩
      rw [e2, e1]
      congr 2
      funext b
      exact pushCoeffs_artinSchreierIterated O ξ a π b
    refine ⟨fun m => ⟨hasIntegralCoeffs_subst hw0 hwI (hasIntegralCoeffs_subst (constantCoeff_artinSchreierSubst a π) (hasIntegralCoeffs_artinSchreierSubst a hπ1) (hv.1.1 m).1), ?_⟩,
      fun m => (key m).1, ?_⟩
    · rw [FiberSystems.PartialDerivativeLeibniz.constantCoeff_subst_of_constantCoeff_eq_zero hw0, FiberSystems.PartialDerivativeLeibniz.constantCoeff_subst_of_constantCoeff_eq_zero (constantCoeff_artinSchreierSubst a π)]
      exact hv.2 m
    · have e : (fun m => pushCoeffs O ξ (taylorSubConst (fun m => subst w (subst (FiberSystems.artinSchreierSubst p a π : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (v m))) m)) =
          fun m => subst (fun b => pushCoeffs O ξ (taylorSubConst w b))
            (subst (FiberSystems.artinSchreierSubst p a (ξ (algebraMap P O π)) : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q)
              (pushCoeffs O ξ (taylorRemainderAt (constantCoeff_artinSchreierComp hw0 a π) (v m)))) := funext fun m => (key m).2
      rw [e]
      have hn := norm_apply_algebraMap O ξ hξ π
      exact FiberSystems.IsArtinSchreierTower.step r _ a _ _ ht (fun h => hπ0 (norm_eq_zero.1 (by rw [← hn, h, norm_zero])))
        (by rw [hn]; exact hπ1) hV.2

end

end Desingularization.LogResolution.DeckTransformations.ArtinSchreierIteration
