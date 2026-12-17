import Desingularization.LogResolution.IsometricExtensions.TaylorAutomorphismDeterminant
import Desingularization.LogResolution.IsometricExtensions.ArtinSchreierSubstTower
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.FiberSystems.PartialDerivativeLeibniz

variable {p : ℕ} [hp : Fact p.Prime] {j : ℕ} {P : Type u} [NormedField P]
  [IsUltrametricDist P] [CharP P p] {G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P}

lemma exists_isIsometricSubstMap_of_isArtinSchreierTower (hT : TowerProperties.{u} p) (hM : IsMaximalValuedField P) {r : ℕ} {W : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
    (hW : IsArtinSchreierTower p r W) : ∃ σ : G.E →+* G.E, IsIsometricSubstMap G W σ :=
  exists_ringHom_norm_eq_of_subst (fun m => ((hT j P hM r W hW).1.1 m).2) (hT j P hM r W hW).2.1

lemma finrank_fieldRange_eq_one_of_eq_top {E : Type u} [Field E] {σ : E →+* E} (h : σ.fieldRange = ⊤) :
    Module.finrank σ.fieldRange E = 1 := by
  rw [h]; exact finrank_top_subfield

theorem exists_isIsometricSubstMap_finrank_eq_pow [CompleteSpace P] [PerfectRing P p] (hT : TowerProperties.{u} p) (hM : IsMaximalValuedField P)
    {r : ℕ} {W : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hW : IsArtinSchreierTower p r W) :
    ∃ σ : G.E →+* G.E, IsIsometricSubstMap G W σ ∧ Module.finrank σ.fieldRange G.E = p ^ r ∧
      IsArtinSchreierTower p r (fun m => G.taylor (σ (G.ψ (G.u m))) - C (σ (G.ψ (G.u m)))) := by
  induction hW with
  | base v hv =>
    obtain ⟨σ, hσ⟩ := exists_isIsometricSubstMap_of_isArtinSchreierTower (G := G) hT hM (IsArtinSchreierTower.base v hv)
    have hTv := hT j P hM 0 v (IsArtinSchreierTower.base v hv)
    refine ⟨σ, hσ, ?_, IsArtinSchreierTower.base _ ?_⟩
    · rw [pow_zero]
      exact finrank_fieldRange_eq_one_of_eq_top (fieldRange_eq_top_of_isAutFixingOrigin hv hσ (fun g hg => (hTv.2.1 g hg).1) hM.onto hTv.1.2.2.2)
    · have := isAutFixingOrigin_map_taylor_sub_C (RingHom.id G.E) (fun _ => rfl) (fun m => σ (G.ψ (G.u m)))
        (fun m => by rw [hσ.1]; exact norm_embedding_coordinate_le_one G m) (norm_det_linear_taylor_eq_one_of_isAutFixingOrigin hv hσ)
      simpa [map_id] using this
  | step r w a π v hw hπ0 hπ1 hv ih =>
    obtain ⟨σw, hσw, hfw, htw⟩ := ih
    have hTA := hT j P hM 1 _ (isArtinSchreierTower_artinSchreierSubst p a hπ0 hπ1)
    have hTv := hT j P hM 0 v (IsArtinSchreierTower.base v hv)
    have hTw := hT j P hM r w hw
    obtain ⟨σA, hσA⟩ := exists_isIsometricSubstMap_of_isArtinSchreierTower (G := G) hT hM (isArtinSchreierTower_artinSchreierSubst p a hπ0 hπ1)
    obtain ⟨σv, hσv⟩ := exists_isIsometricSubstMap_of_isArtinSchreierTower (G := G) hT hM (IsArtinSchreierTower.base v hv)
    have h0A : ∀ m, constantCoeff (artinSchreierSubst p a π m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = 0 := constantCoeff_artinSchreierSubst a π
    have h0v : ∀ m, constantCoeff (v m) = 0 := hv.2
    have h0w : ∀ m, constantCoeff (w m) = 0 := fun m => (hTw.1.1 m).2
    have h0Av : ∀ m, constantCoeff (subst (artinSchreierSubst p a π) (v m)) = 0 := fun m => by
      rw [constantCoeff_subst_of_constantCoeff_eq_zero h0A, h0v]
    refine ⟨σw.comp (σA.comp σv), ⟨fun x => by simp [hσw.1, hσA.1, hσv.1], fun f f' hf => ?_⟩, ?_, ?_⟩
    · let f1 : G.O := ⟨subst v (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P), (G.O_eq _).2 ((hTv.2.1 _ (hasBoundedCoeffs_coe G f)).1)⟩
      let f2 : G.O := ⟨subst (artinSchreierSubst p a π) (f1 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P), (G.O_eq _).2 ((hTA.2.1 _ (hasBoundedCoeffs_coe G f1)).1)⟩
      have e1 : σv (G.ψ f) = G.ψ f1 := hσv.2 _ _ rfl
      have e2 : σA (G.ψ f1) = G.ψ f2 := hσA.2 _ _ rfl
      have e3 : σw (G.ψ f2) = G.ψ f' := hσw.2 _ _ (by
        rw [hf]
        show _ = subst w (subst (artinSchreierSubst p a π) (subst v (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)))
        rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero h0v)
            (hasSubst_of_constantCoeff_zero h0A),
          subst_comp_subst_apply (hasSubst_of_constantCoeff_zero h0Av)
            (hasSubst_of_constantCoeff_zero h0w)])
      simp only [RingHom.comp_apply, e1, e2, e3]
    · rw [finrank_fieldRange_comp, finrank_fieldRange_comp, hfw,
        finrank_fieldRange_eq_one_of_eq_top (fieldRange_eq_top_of_isAutFixingOrigin hv hσv (fun g hg => (hTv.2.1 g hg).1) hM.onto hTv.1.2.2.2),
        finrank_fieldRange_of_artinSchreierSubst hπ1 hσA (fun g hg => (hTA.2.1 g hg).1) hM.onto hTA.1.2.2.2, pow_succ]
      ring
    · set σ0 := σw.comp σA
      set V : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j G.E := fun m => map σ0 (G.taylor (σv (G.ψ (G.u m)))) - C (σ0 (σv (G.ψ (G.u m))))
      have hV : IsAutFixingOrigin V := isAutFixingOrigin_map_taylor_sub_C σ0 (fun x => by simp [σ0, hσw.1, hσA.1]) (fun m => σv (G.ψ (G.u m)))
        (fun m => by rw [hσv.1]; exact norm_embedding_coordinate_le_one G m) (norm_det_linear_taylor_eq_one_of_isAutFixingOrigin hv hσv)
      have hcst0 : constantToField G π ≠ 0 := fun h => by
        have := norm_constantToField (G := G) π; rw [h, norm_zero] at this; exact hπ0 (norm_eq_zero.1 this.symm)
      have hcst1 : ‖constantToField G π‖ < 1 := by rw [norm_constantToField]; exact hπ1
      have hstep := IsArtinSchreierTower.step r _ a (constantToField G π) V htw hcst0 hcst1 hV
      convert hstep using 1
      funext m
      set z := σv (G.ψ (G.u m))
      have hAt : (fun b => G.taylor (σA (G.ψ (G.u b))) - C (σA (G.ψ (G.u b)))) = artinSchreierSubst p a (constantToField G π) :=
        funext (taylor_map_coordinate_sub_C_of_artinSchreierSubst hσA)
      have h0A' : ∀ b, constantCoeff (artinSchreierSubst p a (constantToField G π) b : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j G.E) = 0 := constantCoeff_artinSchreierSubst a _
      have hmapA : (fun b => map σw (artinSchreierSubst p a (constantToField G π) b : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j G.E)) = artinSchreierSubst p a (constantToField G π) := by
        funext b; rw [map_artinSchreierSubst, apply_constantToField hσw.2]
      have hWt0 : ∀ b, constantCoeff (G.taylor (σw (G.ψ (G.u b))) - C (σw (G.ψ (G.u b)))) = 0 := fun b => by
        rw [map_sub, constantCoeff_taylor, constantCoeff_C, sub_self]
      have hsplit : map σ0 (G.taylor z) = V m + C (σ0 z) := by simp [V, z]
      have hmm : map σw (map σA (G.taylor z)) = map σ0 (G.taylor z) := by
        rw [MvPowerSeries.map_comp]; rfl
      show G.taylor (σw (σA z)) - C (σw (σA z)) = _
      rw [taylor_map_eq_subst σw, taylor_map_eq_subst σA, hAt, map_subst (hasSubst_of_constantCoeff_zero h0A'), hmapA,
        hmm, hsplit,
        ← coe_substAlgHom (hasSubst_of_constantCoeff_zero h0A'), map_add, coe_substAlgHom, MvPowerSeries.subst_C,
        ← coe_substAlgHom (hasSubst_of_constantCoeff_zero hWt0), map_add, coe_substAlgHom, MvPowerSeries.subst_C]
      simp [σ0]

end Desingularization.LogResolution.FiberSystems.PartialDerivativeLeibniz
