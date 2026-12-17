import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.DeckExtension
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.Fibrations
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.SupNormOfEvaluation
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.FrobeniusDecomposition
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

section
variable {P : Type u} [NormedField P] {n j : ℕ}

def MemValuationRing (j : ℕ) (I : Fin n →₀ ℕ) : Prop := ∀ m ∈ I.support, (m : ℕ) < j

instance instDecidableInR (I : Fin n →₀ ℕ) : Decidable (MemValuationRing j I) := by unfold MemValuationRing; infer_instance

lemma castLE_injective (hj : j ≤ n) : Function.Injective (Fin.castLE hj) := Fin.castLE_injective hj

noncomputable def restriction (hj : j ≤ n) (I : Fin n →₀ ℕ) : Fin j →₀ ℕ :=
  Finsupp.comapDomain (Fin.castLE hj) I (castLE_injective hj).injOn

lemma restrict_apply (hj : j ≤ n) (I : Fin n →₀ ℕ) (m : Fin j) : restriction hj I m = I (Fin.castLE hj m) := rfl

lemma map_restrict (hj : j ≤ n) {I : Fin n →₀ ℕ} (hI : MemValuationRing j I) :
    Finsupp.mapDomain (Fin.castLE hj) (restriction hj I) = I := by
  apply Finsupp.mapDomain_comapDomain _ (castLE_injective hj)
  intro m hm
  exact ⟨⟨m, hI m hm⟩, rfl⟩

lemma restrict_map (hj : j ≤ n) (d : Fin j →₀ ℕ) : restriction hj (Finsupp.mapDomain (Fin.castLE hj) d) = d := by
  ext m
  rw [restrict_apply, Finsupp.mapDomain_apply_of_injective (castLE_injective hj)]

lemma mem_subring_map (hj : j ≤ n) (d : Fin j →₀ ℕ) : MemValuationRing j (Finsupp.mapDomain (Fin.castLE hj) d) := by
  classical
  intro m hm
  have h := Finsupp.mapDomain_support hm
  simp only [Finset.mem_image] at h
  obtain ⟨a, _, rfl⟩ := h
  exact a.2

lemma prod_X_castLE (hj : j ≤ n) (d : Fin j →₀ ℕ) :
    (d.prod fun s e => (X (Fin.castLE hj s) : series n P) ^ e) =
      MvPowerSeries.monomial (Finsupp.mapDomain (Fin.castLE hj) d) 1 := by
  classical
  induction d using Finsupp.induction with
  | zero => simp
  | single_add a b f ha hb ih =>
    rw [Finsupp.prod_add_index' (by simp) (by intros; rw [pow_add]), ih,
      Finsupp.prod_single_index (by simp), Finsupp.mapDomain_add, Finsupp.mapDomain_single,
      X_pow_eq, monomial_mul_monomial, mul_one]

lemma hasSubst_lift (hj : j ≤ n) : HasSubst (fun m : Fin j => (X (Fin.castLE hj m) : series n P)) :=
  hasSubst_of_constantCoeff_zero (fun m => constantCoeff_X _)

lemma coeff_lift (hj : j ≤ n) (f : series j P) (I : Fin n →₀ ℕ) :
    coeff I (chartLift hj f) = if MemValuationRing j I then coeff (restriction hj I) f else 0 := by
  classical
  unfold chartLift
  rw [coeff_subst (hasSubst_lift hj)]
  have hterm : ∀ d : Fin j →₀ ℕ,
      coeff d f • coeff I (d.prod fun s e => (X (Fin.castLE hj s) : series n P) ^ e)
        = if Finsupp.mapDomain (Fin.castLE hj) d = I then coeff d f else 0 := by
    intro d
    rw [prod_X_castLE, coeff_monomial]
    split_ifs <;> simp_all [eq_comm]
  simp_rw [hterm]
  split_ifs with hI
  · rw [finsum_eq_single _ (restriction hj I)]
    · rw [if_pos (map_restrict hj hI)]
    · intro d hd
      rw [if_neg]
      intro h
      apply hd
      rw [← h, restrict_map]
  · rw [finsum_eq_zero_of_forall_eq_zero]
    intro d
    rw [if_neg]
    rintro rfl
    exact hI (mem_subring_map hj d)

lemma coeff_lift_map (hj : j ≤ n) (f : series j P) (d : Fin j →₀ ℕ) :
    coeff (Finsupp.mapDomain (Fin.castLE hj) d) (chartLift hj f) = coeff d f := by
  rw [coeff_lift, if_pos (mem_subring_map hj d), restrict_map]

noncomputable def liftHom (hj : j ≤ n) : series j P →ₐ[P] series n P := substAlgHom (hasSubst_lift (P := P) hj)

lemma liftHom_apply (hj : j ≤ n) (f : series j P) : liftHom hj f = chartLift hj f := by
  rw [liftHom, coe_substAlgHom]; rfl

lemma lift_mul (hj : j ≤ n) (f g : series j P) : chartLift hj (f * g) = chartLift hj f * chartLift hj g := by
  rw [← liftHom_apply, map_mul, liftHom_apply, liftHom_apply]

lemma lift_add (hj : j ≤ n) (f g : series j P) : chartLift hj (f + g) = chartLift hj f + chartLift hj g := by
  rw [← liftHom_apply, map_add, liftHom_apply, liftHom_apply]

lemma lift_sub (hj : j ≤ n) (f g : series j P) : chartLift hj (f - g) = chartLift hj f - chartLift hj g := by
  rw [← liftHom_apply, map_sub, liftHom_apply, liftHom_apply]

lemma lift_one (hj : j ≤ n) : chartLift hj (1 : series j P) = 1 := by
  rw [← liftHom_apply, map_one]

lemma lift_zero (hj : j ≤ n) : chartLift hj (0 : series j P) = 0 := by
  rw [← liftHom_apply, map_zero]

lemma lift_X (hj : j ≤ n) (m : Fin j) : chartLift hj (X m : series j P) = X (Fin.castLE hj m) := by
  unfold chartLift
  rw [subst_X (hasSubst_lift hj)]

lemma norm_coeff_lift_le (hj : j ≤ n) (f : series j P) (I : Fin n →₀ ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hf : ∀ d, ‖coeff d f‖ ≤ C) : ‖coeff I (chartLift hj f)‖ ≤ C := by
  rw [coeff_lift]
  split_ifs
  · exact hf _
  · simpa using hC

lemma hasBoundedCoeffs_lift (hj : j ≤ n) {f : series j P} (hf : IsBounded f) : IsBounded (chartLift hj f) := by
  obtain ⟨C, hC⟩ := hf
  exact ⟨max C 0, fun I => norm_coeff_lift_le hj f I _ (le_max_right _ _)
    fun d => (hC d).trans (le_max_left _ _)⟩

lemma hasBoundedCoeffs_of_lift (hj : j ≤ n) {f : series j P} (hf : IsBounded (chartLift hj f)) : IsBounded f := by
  obtain ⟨C, hC⟩ := hf
  exact ⟨C, fun d => by rw [← coeff_lift_map hj f d]; exact hC _⟩

lemma supNorm_lift (hj : j ≤ n) {f : series j P} (hf : IsBounded f) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (chartLift hj f) = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm f := by
  apply le_antisymm
  · exact SeriesComposition.supNorm_le (SeriesComposition.supNorm_nonneg f) fun I =>
      norm_coeff_lift_le hj f I _ (SeriesComposition.supNorm_nonneg f) fun d => SeriesComposition.norm_coeff_le_supNorm hf d
  · exact SeriesComposition.supNorm_le (SeriesComposition.supNorm_nonneg _) fun d => by
      rw [← coeff_lift_map hj f d]
      exact SeriesComposition.norm_coeff_le_supNorm (hasBoundedCoeffs_lift hj hf) _

lemma hasBoundedCoeffs_coeffVector (hj : j ≤ n) {F : series n P} (hF : IsBounded F) (I : valuationVector n j →₀ ℕ) :
    IsBounded (coordinateValuation hj F I) := by
  obtain ⟨C, hC⟩ := hF
  exact ⟨C, fun J => hC _⟩

lemma supNorm_coeffVector_le (hj : j ≤ n) {F : series n P} (hF : IsBounded F) (I : valuationVector n j →₀ ℕ) :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (coordinateValuation hj F I) ≤ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm F :=
  SeriesComposition.supNorm_le (SeriesComposition.supNorm_nonneg F) fun J => SeriesComposition.norm_coeff_le_supNorm hF _

end

section
lemma norm_finset_sum_le {E : Type*} [SeminormedAddCommGroup E] [IsUltrametricDist E] {ι : Type*}
    (s : Finset ι) (f : ι → E) {c : ℝ} (hc : 0 ≤ c) (h : ∀ i ∈ s, ‖f i‖ ≤ c) :
    ‖∑ i ∈ s, f i‖ ≤ c := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hc
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact le_trans (IsUltrametricDist.norm_add_le_max _ _)
      (max_le (h a (Finset.mem_insert_self _ _))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))
end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

def Closure (c : ℝ) (A A' : series j P) : Prop :=
  IsBounded A ∧ IsBounded A' ∧ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm A ≤ 1 ∧ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm A' ≤ 1 ∧ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (A - A') ≤ c

lemma Closure.mul {c : ℝ} (hc : 0 ≤ c) {A A' B B' : series j P} (h1 : Closure c A A') (h2 : Closure c B B') :
    Closure c (A * B) (A' * B') := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := h1
  obtain ⟨b1, b2, b3, b4, b5⟩ := h2
  refine ⟨SeriesComposition.hasBoundedCoeffs_mul a1 b1, SeriesComposition.hasBoundedCoeffs_mul a2 b2, ?_, ?_, ?_⟩
  · exact (SeriesComposition.supNorm_mul_le a1 b1).trans
      (by nlinarith [SeriesComposition.supNorm_nonneg A, SeriesComposition.supNorm_nonneg B])
  · exact (SeriesComposition.supNorm_mul_le a2 b2).trans
      (by nlinarith [SeriesComposition.supNorm_nonneg A', SeriesComposition.supNorm_nonneg B'])
  · have e : A * B - A' * B' = (A - A') * B + A' * (B - B') := by ring
    rw [e]
    refine (SeriesComposition.supNorm_add_le (SeriesComposition.hasBoundedCoeffs_mul (SeriesComposition.hasBoundedCoeffs_sub a1 a2) b1)
      (SeriesComposition.hasBoundedCoeffs_mul a2 (SeriesComposition.hasBoundedCoeffs_sub b1 b2))).trans (max_le ?_ ?_)
    · exact (SeriesComposition.supNorm_mul_le (SeriesComposition.hasBoundedCoeffs_sub a1 a2) b1).trans
        (by nlinarith [SeriesComposition.supNorm_nonneg (A - A'), SeriesComposition.supNorm_nonneg B])
    · exact (SeriesComposition.supNorm_mul_le a2 (SeriesComposition.hasBoundedCoeffs_sub b1 b2)).trans
        (by nlinarith [SeriesComposition.supNorm_nonneg A', SeriesComposition.supNorm_nonneg (B - B')])

lemma closure_one {c : ℝ} (hc : 0 ≤ c) : Closure c (1 : series j P) 1 :=
  ⟨SeriesComposition.hasBoundedCoeffs_one, SeriesComposition.hasBoundedCoeffs_one, SeriesComposition.supNorm_one.le, SeriesComposition.supNorm_one.le, by
    rw [sub_self, SeriesComposition.supNorm_zero]; exact hc⟩

lemma Closure.pow {c : ℝ} (hc : 0 ≤ c) {A A' : series j P} (h : Closure c A A') (e : ℕ) :
    Closure c (A ^ e) (A' ^ e) := by
  induction e with
  | zero => simpa using closure_one hc
  | succ e ih =>
    rw [pow_succ, pow_succ]
    exact ih.mul hc h

lemma closure_prod {c : ℝ} (hc : 0 ≤ c) {ι : Type*} (s : Finset ι) (A A' : ι → series j P)
    (h : ∀ i, Closure c (A i) (A' i)) : Closure c (∏ i ∈ s, A i) (∏ i ∈ s, A' i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using closure_one hc
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (h a).mul hc ih

lemma closure_mono {c : ℝ} (hc : 0 ≤ c) {τ : Fin j → series j P} (h : ∀ m, Closure c (τ m) (X m))
    (I : Fin j →₀ ℕ) :
    Closure c (SeriesComposition.monomialSet τ I) (SeriesComposition.monomialSet (fun m => X m) I) := by
  unfold SeriesComposition.monomialSet Finsupp.prod
  exact closure_prod hc _ _ _ fun m => (h m).pow hc _

lemma closure_automorphism {c : ℝ} {τ : Fin j → series j P} (hτ : ∀ m, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (τ m))
    (hd : ∀ m, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (τ m - X m) ≤ c) (m : Fin j) : Closure c (τ m) (X m) :=
  ⟨⟨1, hτ m⟩, SeriesComposition.hasBoundedCoeffs_X m, SeriesComposition.supNorm_le zero_le_one (hτ m), (SeriesComposition.supNorm_X m).le, hd m⟩

variable [CompleteSpace P]

theorem supNorm_comp_sub_le {ρ c : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hc : 0 ≤ c) {τ : Fin j → series j P}
    (hτ : SeriesComposition.IsAdmissible ρ τ) (hd : ∀ m, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (τ m - X m) ≤ c) {f : series j P} (hf : IsBounded f) :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (comparison τ f - f) ≤ c * Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm f := by
  have hX : SeriesComposition.IsAdmissible ρ (fun m => (X m : series j P)) := fun m =>
    ⟨fun I => by rw [coeff_X]; split_ifs <;> simp, by simp [hρ0]⟩
  have hcl := closure_mono hc (closure_automorphism (fun m => (hτ m).1) hd)
  refine SeriesComposition.supNorm_le (mul_nonneg hc (SeriesComposition.supNorm_nonneg f)) fun J => ?_
  have e : coeff J f = coeff J (comparison (fun m => X m) f) := by rw [SeriesComposition.comp_X_eq_self]
  rw [map_sub, e, SeriesComposition.coeff_comp, SeriesComposition.coeff_comp,
    ← (SeriesComposition.summable_comp hτ hρ0 hρ1 hf J).tsum_sub (SeriesComposition.summable_comp hX hρ0 hρ1 hf J)]
  refine SeriesComposition.norm_tsum_le_of_le (mul_nonneg hc (SeriesComposition.supNorm_nonneg f)) fun I => ?_
  rw [← mul_sub, ← map_sub, norm_mul, mul_comm c]
  refine mul_le_mul (SeriesComposition.norm_coeff_le_supNorm hf I) ?_ (norm_nonneg _) (SeriesComposition.supNorm_nonneg f)
  exact (SeriesComposition.norm_coeff_le_supNorm (SeriesComposition.hasBoundedCoeffs_sub (hcl I).1 (hcl I).2.1) J).trans (hcl I).2.2.2.2

end
end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.FrobeniusDecomposition
