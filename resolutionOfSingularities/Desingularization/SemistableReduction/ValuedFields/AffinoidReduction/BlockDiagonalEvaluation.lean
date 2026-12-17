import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.PointEvaluation
open MvPowerSeries

universe u

namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ConjugacyPartitions
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.HullDynamics Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable {k : Type u} [Field k] {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [Algebra k Q]
  {σ : Type} [LinearOrder σ] [Fintype σ]

theorem exists_point_norm_gt (hQ : LargeAction k Q) {F : MvPowerSeries σ Q} (hF : IsBounded F) {c : ℝ}
    (hc : c < Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm F) : ∃ b : σ → Q, (∀ m, ‖b m‖ < 1) ∧ c < ‖evalAt b F‖ := by
  haveI := completeSpace_of_sphericallyComplete hQ.sph
  set e : Fin (Fintype.card σ) ≃ σ := (Fintype.equivFin σ).symm
  let F' : series (Fintype.card σ) Q := fun I => coeff (Finsupp.equivMapDomain e I) F
  have hcoeff : ∀ I, coeff I F' = coeff (Finsupp.equivMapDomain e I) F := fun I => rfl
  have hsup : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm F' = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm F := by
    unfold Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm
    simp only [hcoeff]
    exact (Finsupp.domCongr e).toEquiv.iSup_comp (g := fun K => ‖coeff K F‖)
  have hF' : IsBounded F' := by
    obtain ⟨C, hC⟩ := hF
    exact ⟨C, fun I => by rw [hcoeff]; exact hC _⟩
  obtain ⟨a, ha, hlt⟩ := exists_point_gt_of_large hQ hF' (by rwa [hsup])
  refine ⟨fun m => a (e.symm m), fun m => ha _, ?_⟩
  have heval : evalAt a F' = evalAt (fun m => a (e.symm m)) F := by
    rw [eval_eq_tsum, eval_eq_tsum, ← (Finsupp.domCongr e).toEquiv.tsum_eq]
    congr 1
    funext I
    rw [hcoeff]
    simp only [AddEquiv.toEquiv_eq_coe, EquivLike.coe_coe, Finsupp.domCongr_apply]
    congr 1
    simp only [Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial, Finsupp.prod_equivMapDomain, Equiv.symm_apply_apply]
  rwa [← heval]

theorem supNorm_le_of_forall_point (hQ : LargeAction k Q) {F1 F2 : MvPowerSeries σ Q} (h1 : IsBounded F1) (h2 : IsBounded F2)
    (h : ∀ b : σ → Q, (∀ m, ‖b m‖ < 1) →
      ∃ b' : σ → Q, (∀ m, ‖b' m‖ < 1) ∧ ‖evalAt b F1‖ ≤ ‖evalAt b' F2‖) :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm F1 ≤ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm F2 := by
  haveI := completeSpace_of_sphericallyComplete hQ.sph
  by_contra hlt
  push Not at hlt
  obtain ⟨b, hb, hgt⟩ := exists_point_norm_gt hQ h1 hlt
  obtain ⟨b', hb', hle⟩ := h b hb
  have := norm_eval_le (fun m => (hb' m).le) F2 h2
  linarith

end

section
variable {k : Type u} [Field k] {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [Algebra k Q]
  {n j : ℕ}

lemma bdd_subst_map {τ : Fin n → series n Q} (hτ : IsAutomorphism τ) (hτ0 : ∀ m, constantCoeff (τ m) = 0)
    (g : Q ≃ₐ[k] Q) (hg : iso g) {f : series n Q} (hf : IsBounded f) :
    IsBounded (subst τ (map (g : Q →+* Q) f)) := by
  obtain ⟨C, hC⟩ := hf
  exact ⟨C, coeff_subst_le τ (fun m => (hτ.1 m).1) hτ0 (fun I => by
    rw [coeff_map]; exact (hg (coeff I f)).trans_le (hC I))⟩

lemma bdd_map (g : Q ≃ₐ[k] Q) (hg : iso g) {σ : Type} {f : MvPowerSeries σ Q} (hf : IsBounded f) :
    IsBounded (map (g : Q →+* Q) f) := by
  obtain ⟨C, hC⟩ := hf
  exact ⟨C, fun I => by rw [coeff_map]; exact (hg (coeff I f)).trans_le (hC I)⟩

variable [CompleteSpace Q]

theorem eval_blockDiagonal (hj : j ≤ n) {τ : Fin n → series n Q} (hτ : IsAutomorphism τ) (hτ0 : ∀ m, constantCoeff (τ m) = 0)
    {σ : Fin j → series j Q} (hσ : IsAutomorphism σ) (hτσ : ∀ m, τ (Fin.castLE hj m) = AffineSemistableModels.chartLift hj (σ m))
    (g : Q ≃ₐ[k] Q) (hg : iso g) {r : ℕ} (F F' : Fin r → series n Q) (hF : ∀ s, IsBounded (F s))
    (hFF : ∀ s, F' s = subst τ (map (g : Q →+* Q) (F s))) (c : Fin r → Q) {a : Fin j → Q} (ha : IsInDomain a)
    {b : valuationVector n j → Q} (hb : ∀ l, ‖b l‖ < 1) :
    evalAt b (∑ s, c s • AffineSemistableModels.fiberAt hj a (F' s)) =
      g (evalAt (fun l => g.symm (evalAt (point a b) (τ l.1)))
        (∑ s, g.symm (c s) • AffineSemistableModels.fiberAt hj (fun m => g.symm (evalAt a (σ m))) (F s))) := by
  have hgs := equiv_symm g hg
  have hsa : IsInDomain fun m => evalAt a (σ m) := mem_domain_twist hσ ha
  have has : IsInDomain fun m => g.symm (evalAt a (σ m)) := fun m => by rw [hgs]; exact hsa m
  have hpab : IsInDomain (point a b) := point_mem_domain ha hb
  have hb'' : IsInDomain fun m => evalAt (point a b) (τ m) := mem_domain_twist hτ hpab
  have hbs : ∀ l : valuationVector n j, ‖g.symm (evalAt (point a b) (τ l.1))‖ < 1 := fun l => by
    rw [hgs]; exact hb'' _
  have htp : (fun m => evalAt (point a b) (τ m)) =
      point (fun m => evalAt a (σ m)) (fun l : valuationVector n j => evalAt (point a b) (τ l.1)) := by
    conv_lhs => rw [point_sumElim hj (fun m => evalAt (point a b) (τ m))]
    congr 1
    funext m
    rw [hτσ, eval_lift_point hj ha hb (hσ.1 m).1.isBounded]
  have hpt2 : point (fun m => evalAt a (σ m)) (fun l : valuationVector n j => evalAt (point a b) (τ l.1)) =
      fun m => (g : Q →+* Q) (point (fun m => g.symm (evalAt a (σ m)))
        (fun l : valuationVector n j => g.symm (evalAt (point a b) (τ l.1))) m) := by
    funext m
    simp only [point]
    split_ifs <;> simp
  have hF' : ∀ s, IsBounded (F' s) := fun s => by
    rw [hFF s]; exact bdd_subst_map hτ hτ0 g hg (hF s)
  rw [eval_sum_smul hb c _ fun s => bdd_fiber hj ha (hF' s),
    eval_sum_smul hbs _ _ fun s => bdd_fiber hj has (hF s), map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_mul, AlgEquiv.apply_symm_apply, eval_fiber hj ha hb (hF' s), hFF,
    ← SeriesComposition.comp_eq_subst hτ0, eval_comp hτ hpab (bdd_map g hg (hF s)), htp, hpt2,
    eval_map (g : Q →+* Q) hg (point_mem_domain has hbs) (hF s), eval_fiber hj has hbs (hF s)]
  rfl

end
end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ConjugacyPartitions
