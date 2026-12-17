import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.TermSeriesEstimates
open scoped NNReal Topology
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Filter

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.TowerData

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]

lemma isAdmissible_automorphism {v : Fin j → series j P} (hv : autIdentityComponent v) : IsAdmissible 0 v :=
  isAdmissible_zero_iff.2 fun m => ⟨(hv.1.1 m).1, hv.2 m⟩

lemma automorphism_inv {v : Fin j → series j P} (hv : autIdentityComponent v) : ∃ u : Fin j → series j P, IsAdmissible 0 u ∧
    (∀ m, comparison v (u m) = X m) ∧ ∀ m, comparison u (v m) = X m := by
  obtain ⟨σ', hσ, h1, h2⟩ := isAutomorphism_inv hv.1
  have h0 : ∀ m, constantCoeff (σ' m) = 0 := fun m => by
    have := const_comp (isAdmissible_automorphism hv) (f := σ' m) (HasIntegralCoeffs.hasBoundedCoeffs (hσ.1 m).1)
    rw [h1, constantCoeff_X] at this
    exact this.symm
  exact ⟨σ', isAdmissible_zero_iff.2 fun m => ⟨(hσ.1 m).1, h0 m⟩, h1, h2⟩

lemma isIntegral_compose {τ : Fin j → series j P} (hτ : IsAdmissible 0 τ) {f : series j P} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral f) :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (comparison τ f) := fun I => by
  simpa using mem_filtration_comp hτ le_rfl zero_le_one zero_le_one (mem_filtration_of_hasBoundedCoeffs (ρ := 0) hf) I

lemma compose_sum {τ : Fin j → series j P} (hτ : IsAdmissible 0 τ) {ι : Type*} (s : Finset ι) (F : ι → series j P)
    (hF : ∀ i, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded (F i)) : comparison τ (∑ i ∈ s, F i) = ∑ i ∈ s, comparison τ (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [comp_zero]
  | insert b s hb ih =>
    rw [Finset.sum_insert hb, Finset.sum_insert hb,
      comp_add hτ le_rfl zero_lt_one (hF b) (hasBoundedCoeffs_sum _ _ fun i _ => hF i), ih]

lemma compose_pow {τ : Fin j → series j P} (hτ : IsAdmissible 0 τ) {f : series j P} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded f) (n : ℕ) :
    comparison τ (f ^ n) = comparison τ f ^ n := by
  induction n with
  | zero => simp [comp_one]
  | succ n ih => rw [pow_succ, comp_mul hτ le_rfl zero_lt_one (hasBoundedCoeffs_pow hf n) hf, ih, pow_succ]

lemma compose_sub {τ : Fin j → series j P} (hτ : IsAdmissible 0 τ) {f g : series j P} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded f) (hg : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded g) :
    comparison τ (f - g) = comparison τ f - comparison τ g := by
  have := comp_add hτ le_rfl zero_lt_one (hasBoundedCoeffs_sub hf hg) hg
  rw [sub_add_cancel] at this
  rw [this]
  ring

lemma compose_comp {w u : Fin j → series j P} (hw : IsAdmissible 0 w) (hu : IsAdmissible 0 u) {f : series j P} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded f) :
    comparison (fun m => comparison w (u m)) f = comparison w (comparison u f) :=
  (comp_comp hw hu le_rfl zero_lt_one hf).symm

lemma isAdmissible_comp {w u : Fin j → series j P} (hw : IsAdmissible 0 w) (hu : IsAdmissible 0 u) :
    IsAdmissible 0 fun m => comparison w (u m) := Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.isAdmissible_comp hw hu le_rfl zero_le_one

def equiv (w : Fin j → series j P) : Prop := ∀ g : series j P, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded g → supNorm (comparison w g) = supNorm g

lemma isIso_comp {w u : Fin j → series j P} (hw : IsAdmissible 0 w) (hu : IsAdmissible 0 u) (h1 : equiv w) (h2 : equiv u) :
    equiv fun m => comparison w (u m) := fun g hg => by
  rw [compose_comp hw hu hg, h1 _ (hasBoundedCoeffs_comp hu le_rfl zero_le_one hg), h2 g hg]

lemma isIso_automorphism {v : Fin j → series j P} (hv : autIdentityComponent v) : equiv v := fun g hg => by
  obtain ⟨u, hu, _, h2⟩ := automorphism_inv hv
  refine le_antisymm (supNorm_comp_le (isAdmissible_automorphism hv) le_rfl zero_le_one hg) ?_
  have e : comparison u (comparison v g) = g := by
    rw [← compose_comp hu (isAdmissible_automorphism hv) hg, funext h2, comp_X_eq_self]
  conv_lhs => rw [← e]
  exact supNorm_comp_le hu le_rfl zero_le_one (hasBoundedCoeffs_comp (isAdmissible_automorphism hv) le_rfl zero_le_one hg)

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]

def base (w : Fin j → series j P) {ι : Type} [Fintype ι] (bas : ι → series j P) : Prop :=
  (∀ i, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (bas i)) ∧
  (∀ f : series j P, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded f → ∃ c : ι → series j P, (∀ i, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded (c i)) ∧ f = ∑ i, comparison w (c i) * bas i) ∧
  ∀ c : ι → series j P, (∀ i, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded (c i)) → ∀ i, supNorm (c i) ≤ supNorm (∑ i', comparison w (c i') * bas i')

lemma basis_reindex {w : Fin j → series j P} {ι ι' : Type} [Fintype ι] [Fintype ι'] (e : ι ≃ ι')
    {bas : ι → series j P} (h : base w bas) : base w (bas ∘ e.symm) := by
  refine ⟨fun i => h.1 _, fun f hf => ?_, fun c hc i => ?_⟩
  · obtain ⟨c, hc, rfl⟩ := h.2.1 f hf
    refine ⟨c ∘ e.symm, fun i => hc _, ?_⟩
    exact (Equiv.sum_comp e.symm (fun i => comparison w (c i) * bas i)).symm
  · have := h.2.2 (c ∘ e) (fun i => hc _) (e.symm i)
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at this
    refine this.trans (le_of_eq ?_)
    rw [← Equiv.sum_comp e (fun i' => comparison w (c i') * (bas ∘ e.symm) i')]
    simp

lemma basis_comp {w u : Fin j → series j P} (hw : IsAdmissible 0 w) (hu : IsAdmissible 0 u) {ι ι' : Type} [Fintype ι]
    [Fintype ι'] {b : ι → series j P} {b' : ι' → series j P} (h1 : base w b) (h2 : base u b') :
    base (fun m => comparison w (u m)) (fun k : ι × ι' => comparison w (b' k.2) * b k.1) := by
  classical
  have hb' : ∀ i', Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded (b' i') := fun i' => HasIntegralCoeffs.hasBoundedCoeffs (h2.1 i')
  have expand : ∀ c : ι × ι' → series j P, (∀ k, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded (c k)) →
      ∑ k : ι × ι', comparison (fun m => comparison w (u m)) (c k) * (comparison w (b' k.2) * b k.1) =
        ∑ i, comparison w (∑ i', comparison u (c (i, i')) * b' i') * b i := by
    intro c hc
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hbd : ∀ i', Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded (comparison u (c (i, i')) * b' i') := fun i' =>
      hasBoundedCoeffs_mul (hasBoundedCoeffs_comp hu le_rfl zero_le_one (hc _)) (hb' i')
    rw [compose_sum hw _ _ hbd, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i' _ => ?_
    rw [comp_mul hw le_rfl zero_lt_one (hasBoundedCoeffs_comp hu le_rfl zero_le_one (hc _)) (hb' i'),
      compose_comp hw hu (hc _)]
    ring
  refine ⟨fun k => isIntegral_mul (isIntegral_compose hw (h2.1 _)) (h1.1 _), fun f hf => ?_, fun c hc k => ?_⟩
  · obtain ⟨c, hc, rfl⟩ := h1.2.1 f hf
    choose c' hc' hce using fun i => h2.2.1 (c i) (hc i)
    refine ⟨fun k => c' k.1 k.2, fun k => hc' _ _, ?_⟩
    rw [expand _ (fun k => hc' _ _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hce i]
  · rw [expand c hc]
    have hC : ∀ i, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded (∑ i', comparison u (c (i, i')) * b' i') := fun i =>
      hasBoundedCoeffs_sum _ _ fun i' _ => hasBoundedCoeffs_mul (hasBoundedCoeffs_comp hu le_rfl zero_le_one (hc _)) (hb' i')
    exact (h2.2.2 (fun i' => c (k.1, i')) (fun i' => hc _) k.2).trans
      (h1.2.2 (fun i => ∑ i', comparison u (c (i, i')) * b' i') hC k.1)

lemma basis_automorphism {v : Fin j → series j P} (hv : autIdentityComponent v) : base v (fun _ : Unit => (1 : series j P)) := by
  obtain ⟨u, hu, h1, h2⟩ := automorphism_inv hv
  refine ⟨fun _ => isIntegral_one, fun f hf => ⟨fun _ => comparison u f, fun _ => hasBoundedCoeffs_comp hu le_rfl zero_le_one hf, ?_⟩,
    fun c hc i => ?_⟩
  · simp only [Finset.univ_unique, Finset.sum_singleton, mul_one]
    rw [← compose_comp (isAdmissible_automorphism hv) hu hf, funext h1, comp_X_eq_self]
  · simp only [Finset.univ_unique, Finset.sum_singleton, mul_one]
    exact (isIso_automorphism hv (c i) (hc i)).ge.trans (le_of_eq (by rfl))

end

end Desingularization.SemistableReduction.RegularModels.HullDynamics.TowerData
