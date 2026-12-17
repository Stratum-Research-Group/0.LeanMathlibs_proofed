import Desingularization.SemistableReduction.LevelSubgroups.IsometricDeckExtensions
import Desingularization.SemistableReduction.TaylorPolydiscs.UniversalPolydiscFiber
import Desingularization.CompleteValuedFields.SupNormEvalTsum
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.ClosePairExtension
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.AffinoidFrames

section
variable {P : Type u} [NormedField P] {n j : ℕ}

def IsBaseExponent (j : ℕ) (I : Fin n →₀ ℕ) : Prop := ∀ m ∈ I.support, (m : ℕ) < j

instance instDecidableIsBaseExponent (I : Fin n →₀ ℕ) : Decidable (IsBaseExponent j I) := by unfold IsBaseExponent; infer_instance

lemma castLE_injective (hj : j ≤ n) : Function.Injective (Fin.castLE hj) := Fin.castLE_injective hj

noncomputable def restrictBase (hj : j ≤ n) (I : Fin n →₀ ℕ) : Fin j →₀ ℕ :=
  Finsupp.comapDomain (Fin.castLE hj) I (castLE_injective hj).injOn

lemma restrictBase_apply (hj : j ≤ n) (I : Fin n →₀ ℕ) (m : Fin j) : restrictBase hj I m = I (Fin.castLE hj m) := rfl

lemma mapDomain_castLE_restrictBase (hj : j ≤ n) {I : Fin n →₀ ℕ} (hI : IsBaseExponent j I) :
    Finsupp.mapDomain (Fin.castLE hj) (restrictBase hj I) = I := by
  refine Finsupp.mapDomain_comapDomain _ (castLE_injective hj) _ ?_
  intro m hm
  exact ⟨⟨m, hI m hm⟩, rfl⟩

lemma restrictBase_mapDomain_castLE (hj : j ≤ n) (d : Fin j →₀ ℕ) : restrictBase hj (Finsupp.mapDomain (Fin.castLE hj) d) = d := by
  ext m
  rw [restrictBase_apply, Finsupp.mapDomain_apply_of_injective (castLE_injective hj)]

lemma isBaseExponent_mapDomain_castLE (hj : j ≤ n) (d : Fin j →₀ ℕ) : IsBaseExponent j (Finsupp.mapDomain (Fin.castLE hj) d) := by
  classical
  intro m hm
  have h := Finsupp.mapDomain_support hm
  simp only [Finset.mem_image] at h
  obtain ⟨a, _, rfl⟩ := h
  exact a.2

lemma prod_X_castLE_pow_eq_monomial (hj : j ≤ n) (d : Fin j →₀ ℕ) :
    (d.prod fun s e => (X (Fin.castLE hj s) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) ^ e) =
      monomial (Finsupp.mapDomain (Fin.castLE hj) d) 1 := by
  classical
  induction d using Finsupp.induction with
  | zero => simp
  | single_add a b f ha hb ih =>
    rw [Finsupp.prod_add_index' (by simp) (by intros; rw [pow_add]), ih,
      Finsupp.prod_single_index (by simp), Finsupp.mapDomain_add, Finsupp.mapDomain_single,
      X_pow_eq, monomial_mul_monomial, mul_one]

lemma hasSubst_X_castLE (hj : j ≤ n) : HasSubst (fun m : Fin j => (X (Fin.castLE hj m) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P)) :=
  hasSubst_of_constantCoeff_zero (fun m => constantCoeff_X _)

lemma coeff_extendVars (hj : j ≤ n) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (I : Fin n →₀ ℕ) :
    coeff I (extendVars hj f) = if IsBaseExponent j I then coeff (restrictBase hj I) f else 0 := by
  classical
  unfold extendVars
  rw [coeff_subst (hasSubst_X_castLE hj)]
  have hterm : ∀ d : Fin j →₀ ℕ,
      coeff d f • coeff I (d.prod fun s e => (X (Fin.castLE hj s) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) ^ e)
        = if Finsupp.mapDomain (Fin.castLE hj) d = I then coeff d f else 0 := by
    intro d
    rw [prod_X_castLE_pow_eq_monomial, coeff_monomial]
    split_ifs <;> simp_all [eq_comm]
  simp_rw [hterm]
  split_ifs with hI
  · rw [finsum_eq_single _ (restrictBase hj I)]
    · rw [if_pos (mapDomain_castLE_restrictBase hj hI)]
    · intro d hd
      rw [if_neg]
      intro h
      apply hd
      rw [← h, restrictBase_mapDomain_castLE]
  · rw [finsum_eq_zero_of_forall_eq_zero]
    intro d
    rw [if_neg]
    rintro rfl
    exact hI (isBaseExponent_mapDomain_castLE hj d)

lemma coeff_mapDomain_castLE_extendVars (hj : j ≤ n) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (d : Fin j →₀ ℕ) :
    coeff (Finsupp.mapDomain (Fin.castLE hj) d) (extendVars hj f) = coeff d f := by
  rw [coeff_extendVars, if_pos (isBaseExponent_mapDomain_castLE hj d), restrictBase_mapDomain_castLE]

noncomputable def embedVariablesAlgHom (hj : j ≤ n) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →ₐ[P] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P := substAlgHom (hasSubst_X_castLE (P := P) hj)

lemma embedVariablesAlgHom_apply (hj : j ≤ n) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : embedVariablesAlgHom hj f = extendVars hj f := by
  rw [embedVariablesAlgHom, coe_substAlgHom]; rfl

lemma extendVars_mul (hj : j ≤ n) (f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : extendVars hj (f * g) = extendVars hj f * extendVars hj g := by
  rw [← embedVariablesAlgHom_apply, map_mul, embedVariablesAlgHom_apply, embedVariablesAlgHom_apply]

lemma extendVars_add (hj : j ≤ n) (f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : extendVars hj (f + g) = extendVars hj f + extendVars hj g := by
  rw [← embedVariablesAlgHom_apply, map_add, embedVariablesAlgHom_apply, embedVariablesAlgHom_apply]

lemma extendVars_sub (hj : j ≤ n) (f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : extendVars hj (f - g) = extendVars hj f - extendVars hj g := by
  rw [← embedVariablesAlgHom_apply, map_sub, embedVariablesAlgHom_apply, embedVariablesAlgHom_apply]

lemma extendVars_one (hj : j ≤ n) : extendVars hj (1 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = 1 := by
  rw [← embedVariablesAlgHom_apply, map_one]

lemma extendVars_zero (hj : j ≤ n) : extendVars hj (0 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = 0 := by
  rw [← embedVariablesAlgHom_apply, map_zero]

lemma extendVars_X (hj : j ≤ n) (m : Fin j) : extendVars hj (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = X (Fin.castLE hj m) := by
  unfold extendVars
  rw [subst_X (hasSubst_X_castLE hj)]

lemma norm_coeff_extendVars_le (hj : j ≤ n) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (I : Fin n →₀ ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hf : ∀ d, ‖coeff d f‖ ≤ C) : ‖coeff I (extendVars hj f)‖ ≤ C := by
  rw [coeff_extendVars]
  split_ifs
  · exact hf _
  · simpa using hC

lemma isBounded_extendVars (hj : j ≤ n) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (extendVars hj f) := by
  obtain ⟨C, hC⟩ := hf
  exact ⟨max C 0, fun I => norm_coeff_extendVars_le hj f I _ (le_max_right _ _)
    fun d => (hC d).trans (le_max_left _ _)⟩

lemma isBounded_of_isBounded_extendVars (hj : j ≤ n) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (extendVars hj f)) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f := by
  obtain ⟨C, hC⟩ := hf
  exact ⟨C, fun d => by rw [← coeff_mapDomain_castLE_extendVars hj f d]; exact hC _⟩

lemma supNorm_extendVars (hj : j ≤ n) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : Desingularization.NonarchimedeanAnalysis.supNorm (extendVars hj f) = Desingularization.NonarchimedeanAnalysis.supNorm f := by
  apply le_antisymm
  · exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg f) fun I =>
      norm_coeff_extendVars_le hj f I _ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg f) fun d => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hf d
  · exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) fun d => by
      rw [← coeff_mapDomain_castLE_extendVars hj f d]
      exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (isBounded_extendVars hj hf) _

lemma hasBoundedCoeffs_fiberCoeff_of_hasBoundedCoeffs (hj : j ≤ n) {F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P} (hF : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (frameCoeff hj F I) := by
  obtain ⟨C, hC⟩ := hF
  exact ⟨C, fun J => hC _⟩

lemma supNorm_fiberCoeff_le_supNorm (hj : j ≤ n) {F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P} (hF : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) :
    Desingularization.NonarchimedeanAnalysis.supNorm (frameCoeff hj F I) ≤ Desingularization.NonarchimedeanAnalysis.supNorm F :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg F) fun J => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hF _

end

section
lemma norm_sum_le_of_forall_le {E : Type*} [SeminormedAddCommGroup E] [IsUltrametricDist E] {ι : Type*}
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

def IsClosePair (c : ℝ) (A A' : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Prop :=
  Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs A ∧ Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs A' ∧ Desingularization.NonarchimedeanAnalysis.supNorm A ≤ 1 ∧ Desingularization.NonarchimedeanAnalysis.supNorm A' ≤ 1 ∧ Desingularization.NonarchimedeanAnalysis.supNorm (A - A') ≤ c

lemma IsClosePair.mul {c : ℝ} (hc : 0 ≤ c) {A A' B B' : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (h1 : IsClosePair c A A') (h2 : IsClosePair c B B') :
    IsClosePair c (A * B) (A' * B') := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := h1
  obtain ⟨b1, b2, b3, b4, b5⟩ := h2
  refine ⟨Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul a1 b1, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul a2 b2, ?_, ?_, ?_⟩
  · exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_mul_le a1 b1).trans
      (by nlinarith [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg A, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg B])
  · exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_mul_le a2 b2).trans
      (by nlinarith [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg A', Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg B'])
  · have e : A * B - A' * B' = (A - A') * B + A' * (B - B') := by ring
    rw [e]
    refine (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_add_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub a1 a2) b1)
      (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul a2 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub b1 b2))).trans (max_le ?_ ?_)
    · exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_mul_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub a1 a2) b1).trans
        (by nlinarith [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg (A - A'), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg B])
    · exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_mul_le a2 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub b1 b2)).trans
        (by nlinarith [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg A', Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg (B - B')])

lemma isClosePair_one {c : ℝ} (hc : 0 ≤ c) : IsClosePair c (1 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) 1 :=
  ⟨Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_one, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_one, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_one.le, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_one.le, by
    rw [sub_self, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_zero]; exact hc⟩

lemma IsClosePair.pow {c : ℝ} (hc : 0 ≤ c) {A A' : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (h : IsClosePair c A A') (e : ℕ) :
    IsClosePair c (A ^ e) (A' ^ e) := by
  induction e with
  | zero => simpa using isClosePair_one hc
  | succ e ih =>
    rw [pow_succ, pow_succ]
    exact ih.mul hc h

lemma isClosePair_prod {c : ℝ} (hc : 0 ≤ c) {ι : Type*} (s : Finset ι) (A A' : ι → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
    (h : ∀ i, IsClosePair c (A i) (A' i)) : IsClosePair c (∏ i ∈ s, A i) (∏ i ∈ s, A' i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isClosePair_one hc
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (h a).mul hc ih

lemma isClosePair_monomialSubst {c : ℝ} (hc : 0 ≤ c) {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (h : ∀ m, IsClosePair c (τ m) (X m))
    (I : Fin j →₀ ℕ) :
    IsClosePair c (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst τ I) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst (fun m => X m) I) := by
  unfold Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst Finsupp.prod
  exact isClosePair_prod hc _ _ _ fun m => (h m).pow hc _

lemma isClosePair_X_of_supNorm_sub_X_le {c : ℝ} {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (τ m)) (hd : ∀ m, Desingularization.NonarchimedeanAnalysis.supNorm (τ m - X m) ≤ c)
    (m : Fin j) : IsClosePair c (τ m) (X m) :=
  ⟨⟨1, hτ m⟩, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one (hτ m), (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_X m).le, hd m⟩

variable [CompleteSpace P]

theorem supNorm_comp_sub_le {ρ c : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hc : 0 ≤ c) {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
    (hτ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ τ) (hd : ∀ m, Desingularization.NonarchimedeanAnalysis.supNorm (τ m - X m) ≤ c) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    Desingularization.NonarchimedeanAnalysis.supNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ f - f) ≤ c * Desingularization.NonarchimedeanAnalysis.supNorm f := by
  have hX : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ (fun m => (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) := fun m =>
    ⟨fun I => by rw [coeff_X]; split_ifs <;> simp, by simp [hρ0]⟩
  have hcl := isClosePair_monomialSubst hc (isClosePair_X_of_supNorm_sub_X_le (fun m => (hτ m).1) hd)
  refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (mul_nonneg hc (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg f)) fun J => ?_
  have e : coeff J f = coeff J (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun m => X m) f) := by rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X_self]
  rw [map_sub, e, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_comp, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_comp,
    ← (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_coeff_mul_coeff_monomialSubst hτ hρ0 hρ1 hf J).tsum_sub (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_coeff_mul_coeff_monomialSubst hX hρ0 hρ1 hf J)]
  refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le (mul_nonneg hc (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg f)) fun I => ?_
  rw [← mul_sub, ← map_sub, norm_mul, mul_comm c]
  refine mul_le_mul (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hf I) ?_ (norm_nonneg _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg f)
  exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (hcl I).1 (hcl I).2.1) J).trans (hcl I).2.2.2.2

end
end Desingularization.SemistableReduction.AnalyticFrames.ClosePairExtension
