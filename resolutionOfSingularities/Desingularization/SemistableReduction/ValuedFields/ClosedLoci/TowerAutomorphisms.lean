import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.AutomorphismValuation
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.RootTowers
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.DifferenceSignature

variable {p : ℕ} [hp : Fact p.Prime] {j : ℕ} {P : Type u} [NormedField P]
  [IsUltrametricDist P] [CharP P p] {G : GlobalFrame p j P}

lemma automorphism_of_tower (hT : towerOfExtensions.{u} p) (hM : IsMaximallyComplete P) {r : ℕ} {W : Fin j → series j P}
    (hW : IsTower p r W) : ∃ σ : G.E →+* G.E, Signature G W σ :=
  exists_automorphism (fun m => ((hT j P hM r W hW).1.1 m).2) (hT j P hM r W hW).2.1

lemma finrank_of_eq_top {E : Type u} [Field E] {σ : E →+* E} (h : σ.fieldRange = ⊤) :
    Module.finrank σ.fieldRange E = 1 := by
  rw [h]; exact finrank_top_subfield

theorem exists_automorphism_of_finrank_le [CompleteSpace P] [PerfectRing P p] (hT : towerOfExtensions.{u} p) (hM : IsMaximallyComplete P)
    {r : ℕ} {W : Fin j → series j P} (hW : IsTower p r W) :
    ∃ σ : G.E →+* G.E, Signature G W σ ∧ Module.finrank σ.fieldRange G.E = p ^ r ∧
      IsTower p r (fun m => G.taylor (σ (G.ψ (G.u m))) - C (σ (G.ψ (G.u m)))) := by
  induction hW with
  | base v hv =>
    obtain ⟨σ, hσ⟩ := automorphism_of_tower (G := G) hT hM (IsTower.base v hv)
    have hTv := hT j P hM 0 v (IsTower.base v hv)
    refine ⟨σ, hσ, ?_, IsTower.base _ ?_⟩
    · rw [pow_zero]
      exact finrank_of_eq_top (range_automorphism hv hσ (fun g hg => (hTv.2.1 g hg).1) hM.onto hTv.1.2.2.2)
    · have := automorphism_valuation (RingHom.id G.E) (fun _ => rfl) (fun m => σ (G.ψ (G.u m)))
        (fun m => by rw [hσ.1]; exact norm_unit_le G m) (linearPart_automorphism hv hσ)
      simpa [map_id] using this
  | step r w a π v hw hπ0 hπ1 hv ih =>
    obtain ⟨σw, hσw, hfw, htw⟩ := ih
    have hTA := hT j P hM 1 _ (isTower_root p a hπ0 hπ1)
    have hTv := hT j P hM 0 v (IsTower.base v hv)
    have hTw := hT j P hM r w hw
    obtain ⟨σA, hσA⟩ := automorphism_of_tower (G := G) hT hM (isTower_root p a hπ0 hπ1)
    obtain ⟨σv, hσv⟩ := automorphism_of_tower (G := G) hT hM (IsTower.base v hv)
    have h0A : ∀ m, constantCoeff (artinSchreier p a π m : series j P) = 0 := root_constantCoeff_eq_zero a π
    have h0v : ∀ m, constantCoeff (v m) = 0 := hv.2
    have h0w : ∀ m, constantCoeff (w m) = 0 := fun m => (hTw.1.1 m).2
    have h0Av : ∀ m, constantCoeff (subst (artinSchreier p a π) (v m)) = 0 := fun m => by
      rw [constantCoeff_subst h0A, h0v]
    refine ⟨σw.comp (σA.comp σv), ⟨fun x => by simp [hσw.1, hσA.1, hσv.1], fun f f' hf => ?_⟩, ?_, ?_⟩
    · let f1 : G.O := ⟨subst v (f : series j P), (G.O_eq _).2 ((hTv.2.1 _ (hasBoundedCoeffs_of_mem_integers G f)).1)⟩
      let f2 : G.O := ⟨subst (artinSchreier p a π) (f1 : series j P), (G.O_eq _).2 ((hTA.2.1 _ (hasBoundedCoeffs_of_mem_integers G f1)).1)⟩
      have e1 : σv (G.ψ f) = G.ψ f1 := hσv.2 _ _ rfl
      have e2 : σA (G.ψ f1) = G.ψ f2 := hσA.2 _ _ rfl
      have e3 : σw (G.ψ f2) = G.ψ f' := hσw.2 _ _ (by
        rw [hf]
        show _ = subst w (subst (artinSchreier p a π) (subst v (f : series j P)))
        rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero h0v)
            (hasSubst_of_constantCoeff_zero h0A),
          subst_comp_subst_apply (hasSubst_of_constantCoeff_zero h0Av)
            (hasSubst_of_constantCoeff_zero h0w)])
      simp only [RingHom.comp_apply, e1, e2, e3]
    · rw [finrank_comp, finrank_comp, hfw,
        finrank_of_eq_top (range_automorphism hv hσv (fun g hg => (hTv.2.1 g hg).1) hM.onto hTv.1.2.2.2),
        finrank_root hπ1 hσA (fun g hg => (hTA.2.1 g hg).1) hM.onto hTA.1.2.2.2, pow_succ]
      ring
    · set σ0 := σw.comp σA
      set V : Fin j → series j G.E := fun m => map σ0 (G.taylor (σv (G.ψ (G.u m)))) - C (σ0 (σv (G.ψ (G.u m))))
      have hV : autIdentityComponent V := automorphism_valuation σ0 (fun x => by simp [σ0, hσw.1, hσA.1]) (fun m => σv (G.ψ (G.u m)))
        (fun m => by rw [hσv.1]; exact norm_unit_le G m) (linearPart_automorphism hv hσv)
      have hcst0 : const G π ≠ 0 := fun h => by
        have := norm_constant (G := G) π; rw [h, norm_zero] at this; exact hπ0 (norm_eq_zero.1 this.symm)
      have hcst1 : ‖const G π‖ < 1 := by rw [norm_constant]; exact hπ1
      have hstep := IsTower.step r _ a (const G π) V htw hcst0 hcst1 hV
      convert hstep using 1
      funext m
      set z := σv (G.ψ (G.u m))
      have hAt : (fun b => G.taylor (σA (G.ψ (G.u b))) - C (σA (G.ψ (G.u b)))) = artinSchreier p a (const G π) :=
        funext (taylor_root hσA)
      have h0A' : ∀ b, constantCoeff (artinSchreier p a (const G π) b : series j G.E) = 0 := root_constantCoeff_eq_zero a _
      have hmapA : (fun b => map σw (artinSchreier p a (const G π) b : series j G.E)) = artinSchreier p a (const G π) := by
        funext b; rw [map_comp_eq, automorphism_constant hσw.2]
      have hWt0 : ∀ b, constantCoeff (G.taylor (σw (G.ψ (G.u b))) - C (σw (G.ψ (G.u b)))) = 0 := fun b => by
        rw [map_sub, constantCoeff_taylor, constantCoeff_C, sub_self]
      have hsplit : map σ0 (G.taylor z) = V m + C (σ0 z) := by simp [V, z]
      have hmm : map σw (map σA (G.taylor z)) = map σ0 (G.taylor z) := by
        rw [MvPowerSeries.map_comp]; rfl
      show G.taylor (σw (σA z)) - C (σw (σA z)) = _
      rw [taylor_automorphism σw, taylor_automorphism σA, hAt, map_subst (hasSubst_of_constantCoeff_zero h0A'), hmapA,
        hmm, hsplit,
        ← coe_substAlgHom (hasSubst_of_constantCoeff_zero h0A'), map_add, coe_substAlgHom, MvPowerSeries.subst_C,
        ← coe_substAlgHom (hasSubst_of_constantCoeff_zero hWt0), map_add, coe_substAlgHom, MvPowerSeries.subst_C]
      simp [σ0]

end Desingularization.SemistableReduction.RegularModels.HullDynamics.DifferenceSignature
