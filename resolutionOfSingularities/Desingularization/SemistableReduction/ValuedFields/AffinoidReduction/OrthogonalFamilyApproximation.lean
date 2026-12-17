import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.ValuationSubringSubspace
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.RamificationExpansion
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

section
variable {p j : ℕ} {P : Type u} [NormedField P] (G : GlobalFrame p j P) (w : Fin j → G.O) (σ : G.E →+* G.E)
  (hσ : HullDynamics.IsSigmaStable G w σ)
  (hsub : ∀ g : series j P, IsBounded g → IsBounded (subst (fun m => (w m : series j P)) g : series j P))
  {d : ℕ} (bas : Fin d → G.O)

noncomputable def substValuationSubring (g : G.O) : G.O :=
  ⟨subst (fun m => (w m : series j P)) (g : series j P), (G.O_eq _).2 (hsub _ ((G.O_eq _).1 g.2))⟩

include hσ in
lemma sigma_apply_psi (g : G.O) : σ (G.ψ g) = G.ψ (substValuationSubring G w hsub g) := hσ.2.1 g _ rfl

lemma coe_sum_integers (f : Fin d → G.O) : ((∑ i, f i : G.O) : series j P) = ∑ i, (f i : series j P) := by
  push_cast; rfl

include hσ in
lemma sum_sigma (cO : Fin d → G.O) :
    ∑ i, σ (G.ψ (cO i)) * G.ψ (bas i) = G.ψ (∑ i, substValuationSubring G w hsub (cO i) * bas i) := by
  rw [map_sum]; refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, sigma_apply_psi G w σ hσ hsub]

include hσ hsub in
lemma psi_mem_subspace
    (hspan : ∀ f : series j P, IsBounded f → ∃ c : Fin d → series j P, (∀ i, IsBounded (c i)) ∧
      f = ∑ i, subst (fun m => (w m : series j P)) (c i) * (bas i : series j P))
    (f : G.O) : IsInValuationSubring σ (fun i => G.ψ (bas i)) (G.ψ f) := by
  obtain ⟨c, hcb, hc⟩ := hspan f ((G.O_eq _).1 f.2)
  let cO : Fin d → G.O := fun i => ⟨c i, (G.O_eq _).2 (hcb i)⟩
  refine ⟨fun i => G.ψ (cO i), ?_⟩
  rw [sum_sigma G w σ hσ hsub bas cO]
  congr 1
  apply Subtype.ext
  rw [hc, coe_sum_integers]
  rfl

include hσ hsub in
lemma isOrthogonal_psi
    (horth : ∀ c : Fin d → series j P, (∀ i, IsBounded (c i)) → ∀ i,
      Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (c i) ≤ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (∑ i', subst (fun m => (w m : series j P)) (c i') * (bas i' : series j P)))
    (cO : Fin d → G.O) (i : Fin d) :
    ‖G.ψ (cO i)‖ ≤ ‖∑ l, σ (G.ψ (cO l)) * G.ψ (bas l)‖ := by
  rw [sum_sigma G w σ hσ hsub bas cO, G.iso, G.iso, coe_sum_integers]
  exact horth (fun l => (cO l : series j P)) (fun l => (G.O_eq _).1 (cO l).2) i

lemma exists_approximation (x : G.E) (ε : ℝ) (hε : 0 < ε) : ∃ a b : G.O, G.ψ b ≠ 0 ∧ ‖x - G.ψ a / G.ψ b‖ < ε := by
  obtain ⟨a, b, h⟩ := G.dense x ε hε
  by_cases hb : G.ψ b = 0
  · refine ⟨0, 1, by simp, ?_⟩
    rw [hb, div_zero] at h; simpa using h
  · exact ⟨a, b, hb, h⟩

include hσ hsub in
lemma isOrthogonal_family
    (horth : ∀ c : Fin d → series j P, (∀ i, IsBounded (c i)) → ∀ i,
      Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (c i) ≤ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (∑ i', subst (fun m => (w m : series j P)) (c i') * (bas i' : series j P)))
    (hb1 : ∀ l, ‖G.ψ (bas l)‖ ≤ 1) (c : Fin d → G.E) (i : Fin d) :
    ‖c i‖ ≤ ‖∑ l, σ (c l) * G.ψ (bas l)‖ := by
  classical
  set S := ∑ l, σ (c l) * G.ψ (bas l) with hS
  by_contra hlt
  rw [not_le] at hlt
  set ε := (‖S‖ + ‖c i‖) / 2 with hε
  have hε0 : 0 < ε := by have := norm_nonneg S; rw [hε]; linarith
  choose an bd hbd happ using fun l => exists_approximation G (c l) ε hε0
  set c' : Fin d → G.E := fun l => G.ψ (an l) / G.ψ (bd l) with hc'
  have hfrac : ‖c' i‖ ≤ ‖∑ l, σ (c' l) * G.ψ (bas l)‖ := by
    set t := ∏ l, G.ψ (bd l) with ht
    have ht0 : t ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => hbd l
    let cO : Fin d → G.O := fun l => an l * ∏ m ∈ Finset.univ.erase l, bd m
    have hcO : ∀ l, G.ψ (cO l) = t * c' l := by
      intro l
      simp only [cO, c', t, map_mul, map_prod]
      rw [← Finset.mul_prod_erase Finset.univ (fun m => G.ψ (bd m)) (Finset.mem_univ l)]
      field_simp [hbd l]
    have h2 : ∑ l, σ (t * c' l) * G.ψ (bas l) = σ t * ∑ l, σ (c' l) * G.ψ (bas l) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => ?_; rw [map_mul, mul_assoc]
    have h := isOrthogonal_psi G w σ hσ hsub bas horth cO i
    simp only [hcO] at h
    rw [h2, norm_mul, norm_mul, hσ.1 t] at h
    exact le_of_mul_le_mul_left h (norm_pos_iff.2 ht0)
  have hdiff : ‖∑ l, σ (c' l) * G.ψ (bas l) - S‖ ≤ ε := by
    rw [hS, ← Finset.sum_sub_distrib]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hε0.le fun l _ => ?_
    rw [← sub_mul, ← map_sub, norm_mul, hσ.1]
    have h1 : ‖c' l - c l‖ ≤ ε := by rw [norm_sub_rev]; exact (happ l).le
    calc ‖c' l - c l‖ * ‖G.ψ (bas l)‖ ≤ ε * 1 := mul_le_mul h1 (hb1 l) (norm_nonneg _) hε0.le
      _ = ε := mul_one ε
  have h3 : ‖∑ l, σ (c' l) * G.ψ (bas l)‖ ≤ max ‖S‖ ε := by
    have e : S + (∑ l, σ (c' l) * G.ψ (bas l) - S) = ∑ l, σ (c' l) * G.ψ (bas l) := by abel
    have := IsUltrametricDist.norm_add_le_max S (∑ l, σ (c' l) * G.ψ (bas l) - S)
    rw [e] at this; exact this.trans (max_le_max le_rfl hdiff)
  have h4 : ‖c i‖ ≤ max ‖c' i‖ ε := by
    have e : c' i + (c i - c' i) = c i := by abel
    have := IsUltrametricDist.norm_add_le_max (c' i) (c i - c' i)
    rw [e] at this; exact this.trans (max_le_max le_rfl (happ i).le)
  have h5 : ‖c i‖ ≤ max ‖S‖ ε := h4.trans (max_le (hfrac.trans h3) (le_max_right _ _))
  have h6 : max ‖S‖ ε < ‖c i‖ := max_lt hlt (by rw [hε]; linarith)
  linarith

include hσ hsub in
lemma span_eq_top
    (hspan : ∀ f : series j P, IsBounded f → ∃ c : Fin d → series j P, (∀ i, IsBounded (c i)) ∧
      f = ∑ i, subst (fun m => (w m : series j P)) (c i) * (bas i : series j P))
    (horth : ∀ c : Fin d → series j P, (∀ i, IsBounded (c i)) → ∀ i,
      Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (c i) ≤ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (∑ i', subst (fun m => (w m : series j P)) (c i') * (bas i' : series j P)))
    (hb1 : ∀ l, ‖G.ψ (bas l)‖ ≤ 1) (x : G.E) : IsInValuationSubring σ (fun i => G.ψ (bas i)) x := by
  refine isClosed_subspace σ _ hσ.1 (fun c i => isOrthogonal_family G w σ hσ hsub bas horth hb1 c i) x fun ε hε => ?_
  obtain ⟨a, b, hb, h⟩ := exists_approximation G x ε hε
  refine ⟨_, ?_, h⟩
  have hbb : ∀ i l, IsInValuationSubring σ (fun i => G.ψ (bas i)) (G.ψ (bas i) * G.ψ (bas l)) := fun i l => by
    rw [← map_mul]; exact psi_mem_subspace G w σ hσ hsub bas hspan _
  have h1 : IsInValuationSubring σ (fun i => G.ψ (bas i)) 1 := by
    rw [← map_one G.ψ]; exact psi_mem_subspace G w σ hσ hsub bas hspan 1
  rw [div_eq_mul_inv]
  exact mul_mem_subspace σ _ hbb (psi_mem_subspace G w σ hσ hsub bas hspan a)
    (inv_mem_subspace σ _ h1 hbb (psi_mem_subspace G w σ hσ hsub bas hspan b))

end

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.RamificationExpansion
