import Desingularization.LogResolution.OrthonormalFrames.GluePoint
open MvPowerSeries

universe u

namespace Desingularization.LogResolution.DeckTransformations.NormDetectingFibers
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {k : Type u} [Field k] {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [Algebra k Q]
  {σ : Type} [LinearOrder σ] [Fintype σ]

theorem exists_lt_norm_evalTsum_of_lt_supNorm (hQ : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k Q) {F : MvPowerSeries σ Q} (hF : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F) {c : ℝ}
    (hc : c < Desingularization.NonarchimedeanAnalysis.supNorm F) : ∃ b : σ → Q, (∀ m, ‖b m‖ < 1) ∧ c < ‖Desingularization.NonarchimedeanAnalysis.evalTsum b F‖ := by
  haveI := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete hQ.sph
  set e : Fin (Fintype.card σ) ≃ σ := (Fintype.equivFin σ).symm
  let F' : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (Fintype.card σ) Q := fun I => coeff (Finsupp.equivMapDomain e I) F
  have hcoeff : ∀ I, coeff I F' = coeff (Finsupp.equivMapDomain e I) F := fun I => rfl
  have hsup : Desingularization.NonarchimedeanAnalysis.supNorm F' = Desingularization.NonarchimedeanAnalysis.supNorm F := by
    unfold Desingularization.NonarchimedeanAnalysis.supNorm
    simp only [hcoeff]
    exact (Finsupp.domCongr e).toEquiv.iSup_comp (g := fun K => ‖coeff K F‖)
  have hF' : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F' := by
    obtain ⟨C, hC⟩ := hF
    exact ⟨C, fun I => by rw [hcoeff]; exact hC _⟩
  obtain ⟨a, ha, hlt⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_norm_evalTsum_of_isLargeValuedField hQ hF' (by rwa [hsup])
  refine ⟨fun m => a (e.symm m), fun m => ha _, ?_⟩
  have heval : Desingularization.NonarchimedeanAnalysis.evalTsum a F' = Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => a (e.symm m)) F := by
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, ← (Finsupp.domCongr e).toEquiv.tsum_eq]
    congr 1; funext I
    rw [hcoeff]
    simp only [AddEquiv.toEquiv_eq_coe, EquivLike.coe_coe, Finsupp.domCongr_apply]
    congr 1
    simp only [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval, Finsupp.prod_equivMapDomain, Equiv.symm_apply_apply]
  rwa [← heval]

theorem supNorm_le_of_forall_exists_norm_evalTsum_le (hQ : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k Q) {F1 F2 : MvPowerSeries σ Q} (h1 : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F1) (h2 : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F2)
    (h : ∀ b : σ → Q, (∀ m, ‖b m‖ < 1) →
      ∃ b' : σ → Q, (∀ m, ‖b' m‖ < 1) ∧ ‖Desingularization.NonarchimedeanAnalysis.evalTsum b F1‖ ≤ ‖Desingularization.NonarchimedeanAnalysis.evalTsum b' F2‖) :
    Desingularization.NonarchimedeanAnalysis.supNorm F1 ≤ Desingularization.NonarchimedeanAnalysis.supNorm F2 := by
  haveI := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete hQ.sph
  by_contra hlt
  push Not at hlt
  obtain ⟨b, hb, hgt⟩ := exists_lt_norm_evalTsum_of_lt_supNorm hQ h1 hlt
  obtain ⟨b', hb', hle⟩ := h b hb
  have := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_le_supNorm (fun m => (hb' m).le) F2 h2
  linarith

end

section
variable {k : Type u} [Field k] {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [Algebra k Q]
  {n j : ℕ}

lemma hasBoundedCoeffs_subst_map {τ : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q} (hτ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ) (hτ0 : ∀ m, constantCoeff (τ m) = 0)
    (g : Q ≃ₐ[k] Q) (hg : IsIsometric g) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (subst τ (map (g : Q →+* Q) f)) := by
  obtain ⟨C, hC⟩ := hf
  exact ⟨C, Desingularization.FiniteGeneration.SubstitutionOrder.norm_coeff_subst_le τ (fun m => (hτ.1 m).1) hτ0 (fun I => by
    rw [coeff_map]; exact (hg (coeff I f)).trans_le (hC I))⟩

lemma hasBoundedCoeffs_map_of_isIsometric (g : Q ≃ₐ[k] Q) (hg : IsIsometric g) {σ : Type} {f : MvPowerSeries σ Q} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (map (g : Q →+* Q) f) := by
  obtain ⟨C, hC⟩ := hf
  exact ⟨C, fun I => by rw [coeff_map]; exact (hg (coeff I f)).trans_le (hC I)⟩

variable [CompleteSpace Q]

theorem evalTsum_sum_smul_fiberAt_subst_map (hj : j ≤ n) {τ : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q} (hτ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ) (hτ0 : ∀ m, constantCoeff (τ m) = 0)
    {σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q} (hσ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism σ) (hτσ : ∀ m, τ (Fin.castLE hj m) = DeckTransformations.baseToAll hj (σ m))
    (g : Q ≃ₐ[k] Q) (hg : IsIsometric g) {r : ℕ} (F F' : Fin r → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q) (hF : ∀ s, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (F s))
    (hFF : ∀ s, F' s = subst τ (map (g : Q →+* Q) (F s))) (c : Fin r → Q) {a : Fin j → Q} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a)
    {b : Desingularization.NonarchimedeanAnalysis.FrameIndex n j → Q} (hb : ∀ l, ‖b l‖ < 1) :
    Desingularization.NonarchimedeanAnalysis.evalTsum b (∑ s, c s • DeckTransformations.restrictToFiberAt hj a (F' s)) =
      g (Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => g.symm (Desingularization.NonarchimedeanAnalysis.evalTsum (gluePoint a b) (τ l.1)))
        (∑ s, g.symm (c s) • DeckTransformations.restrictToFiberAt hj (fun m => g.symm (Desingularization.NonarchimedeanAnalysis.evalTsum a (σ m))) (F s))) := by
  have hgs := isIsometric_symm g hg
  have hsa : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc fun m => Desingularization.NonarchimedeanAnalysis.evalTsum a (σ m) := inOpenUnitPolydisc_evalTsum hσ ha
  have has : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc fun m => g.symm (Desingularization.NonarchimedeanAnalysis.evalTsum a (σ m)) := fun m => by rw [hgs]; exact hsa m
  have hpab : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (gluePoint a b) := norm_gluePoint_lt_one ha hb
  have hb'' : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc fun m => Desingularization.NonarchimedeanAnalysis.evalTsum (gluePoint a b) (τ m) := inOpenUnitPolydisc_evalTsum hτ hpab
  have hbs : ∀ l : Desingularization.NonarchimedeanAnalysis.FrameIndex n j, ‖g.symm (Desingularization.NonarchimedeanAnalysis.evalTsum (gluePoint a b) (τ l.1))‖ < 1 := fun l => by
    rw [hgs]; exact hb'' _
  have htp : (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum (gluePoint a b) (τ m)) =
      gluePoint (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum a (σ m)) (fun l : Desingularization.NonarchimedeanAnalysis.FrameIndex n j => Desingularization.NonarchimedeanAnalysis.evalTsum (gluePoint a b) (τ l.1)) := by
    conv_lhs => rw [eq_gluePoint_castLE hj (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum (gluePoint a b) (τ m))]
    congr 1; funext m
    rw [hτσ, evalTsum_gluePoint_baseToAll hj ha hb (hσ.1 m).1.hasBoundedCoeffs]
  have hpt2 : gluePoint (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum a (σ m)) (fun l : Desingularization.NonarchimedeanAnalysis.FrameIndex n j => Desingularization.NonarchimedeanAnalysis.evalTsum (gluePoint a b) (τ l.1)) =
      fun m => (g : Q →+* Q) (gluePoint (fun m => g.symm (Desingularization.NonarchimedeanAnalysis.evalTsum a (σ m)))
        (fun l : Desingularization.NonarchimedeanAnalysis.FrameIndex n j => g.symm (Desingularization.NonarchimedeanAnalysis.evalTsum (gluePoint a b) (τ l.1))) m) := by
    funext m; simp only [gluePoint]; split_ifs <;> simp
  have hF' : ∀ s, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (F' s) := fun s => by
    rw [hFF s]; exact hasBoundedCoeffs_subst_map hτ hτ0 g hg (hF s)
  rw [evalTsum_sum_smul hb c _ fun s => hasBoundedCoeffs_fiberAt hj ha (hF' s),
    evalTsum_sum_smul hbs _ _ fun s => hasBoundedCoeffs_fiberAt hj has (hF s), map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_mul, AlgEquiv.apply_symm_apply, evalTsum_fiberAt hj ha hb (hF' s), hFF,
    ← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst hτ0, evalTsum_comp hτ hpab (hasBoundedCoeffs_map_of_isIsometric g hg (hF s)), htp, hpt2,
    evalTsum_map (g : Q →+* Q) hg (norm_gluePoint_lt_one has hbs) (hF s), evalTsum_fiberAt hj has hbs (hF s)]
  rfl

end
end Desingularization.LogResolution.DeckTransformations.NormDetectingFibers
