import Desingularization.SemistableReduction.ValuedFields.UniversalSplitting.NegativeExponentSeries
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.EliminationStandardForm
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q] {n J : ℕ}

noncomputable def reduction (F : MvPowerSeries (Fin n ⊕ Fin 0) Q) : MvPowerSeries (Fin n) Q :=
  subst (Sum.elim (fun a => (X a : MvPowerSeries (Fin n) Q)) Fin.elim0) F

lemma elimination_eq : (Sum.elim (fun a => (X a : MvPowerSeries (Fin n) Q)) Fin.elim0) =
    (X ∘ (Sum.elim id Fin.elim0 : Fin n ⊕ Fin 0 → Fin n)) := by
  funext v
  rcases v with a | a
  · rfl
  · exact a.elim0

lemma eliminationEquiv_injective : Function.Injective (Sum.elim id Fin.elim0 : Fin n ⊕ Fin 0 → Fin n) := by
  rintro (a | a) (b | b) h
  · simpa using h
  · exact b.elim0
  · exact a.elim0
  · exact a.elim0

lemma coeff_reduction (F : MvPowerSeries (Fin n ⊕ Fin 0) Q) (K : Fin n ⊕ Fin 0 →₀ ℕ) :
    coeff (Finsupp.embDomain ⟨_, eliminationEquiv_injective⟩ K) (reduction F) = coeff K F := by
  haveI : Filter.TendstoCofinite (Sum.elim id Fin.elim0 : Fin n ⊕ Fin 0 → Fin n) :=
    ⟨eliminationEquiv_injective.tendsto_cofinite⟩
  rw [reduction, elimination_eq, ← rename_eq_subst]
  exact coeff_embDomain_rename ⟨_, eliminationEquiv_injective⟩ F K

lemma embDomain_surjective (L : Fin n →₀ ℕ) : ∃ K : Fin n ⊕ Fin 0 →₀ ℕ,
    Finsupp.embDomain ⟨_, eliminationEquiv_injective⟩ K = L := by
  refine ⟨Finsupp.comapDomain _ L eliminationEquiv_injective.injOn, ?_⟩
  ext a
  have : a = (Sum.elim id Fin.elim0 : Fin n ⊕ Fin 0 → Fin n) (Sum.inl a) := rfl
  rw [this]
  exact (Finsupp.embDomain_apply_self (f := ⟨_, eliminationEquiv_injective⟩) _ (Sum.inl a)).trans
    (Finsupp.comapDomain_apply (M := ℕ) _ L _ (Sum.inl a))

end

section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q] {n J : ℕ}

lemma hasSubst_elimination : HasSubst (Sum.elim (fun a => (X a : MvPowerSeries (Fin n) Q)) Fin.elim0) :=
  hasSubst_of_constantCoeff_zero fun (v : Fin n ⊕ Fin 0) => by
    rcases v with a | a
    · simp
    · exact a.elim0

lemma isIntegral_reduction {F : MvPowerSeries (Fin n ⊕ Fin 0) Q} (hF : IntegralityCondition F) : IntegralityCondition (reduction F) := fun L => by
  obtain ⟨K, rfl⟩ := embDomain_surjective L
  rw [coeff_reduction]
  exact hF K

lemma constantCoeff_reduction {F : MvPowerSeries (Fin n ⊕ Fin 0) Q} (hF : constantCoeff F = 0) :
    constantCoeff (reduction F) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  have : (0 : Fin n →₀ ℕ) = Finsupp.embDomain ⟨_, eliminationEquiv_injective⟩ 0 := by simp
  rw [this, coeff_reduction, coeff_zero_eq_constantCoeff_apply, hF]

lemma le_supNorm_reduction {F : MvPowerSeries (Fin n ⊕ Fin 0) Q} (hF : IsBounded F) : supNorm F ≤ supNorm (reduction F) := by
  have hb : IsBounded (reduction F) := ⟨supNorm F, fun L => by
    obtain ⟨K, rfl⟩ := embDomain_surjective L
    rw [coeff_reduction]
    exact norm_coeff_le_supNorm hF K⟩
  exact supNorm_le (supNorm_nonneg _) fun K => by
    rw [← coeff_reduction]
    exact norm_coeff_le_supNorm hb _

noncomputable def psi (Sy : Fin J → MvPowerSeries (Fin n ⊕ Fin 0) Q) :
    Option (Fin J) → MvPowerSeries (Fin n ⊕ Fin 1) Q :=
  fun o => o.elim (-(X (Sum.inr 0) : MvPowerSeries (Fin n ⊕ Fin 1) Q))
    fun l => subst (Sum.elim (fun a => (X (Sum.inl a) : MvPowerSeries (Fin n ⊕ Fin 1) Q)) Fin.elim0) (Sy l)

lemma substHom_eq (Sy : Fin J → MvPowerSeries (Fin n ⊕ Fin 0) Q) (hS0 : ∀ l, constantCoeff (Sy l) = 0)
    (o : Option (Fin J)) : psi Sy o = subst (liftRing fun l => reduction (Sy l)) (negativeExponent (Q := Q) o) := by
  have hs : HasSubst (liftRing fun l => reduction (Sy l)) :=
    hasSubst_of_constantCoeff_zero (constantCoeff_lift fun l => constantCoeff_reduction (hS0 l))
  cases o with
  | none =>
    simp only [psi, negativeExponent, Option.elim]
    rw [← coe_substAlgHom hs, map_neg, coe_substAlgHom hs, subst_X hs]
    rfl
  | some l =>
    simp only [psi, negativeExponent, Option.elim]
    rw [subst_X hs]
    simp only [liftRing, Option.elim, reduction]
    rw [rename_eq_subst, subst_comp_subst_apply hasSubst_elimination (HasSubst.X_comp _)]
    congr 1
    funext v
    rcases v with a | a
    · simp only [Sum.elim_inl]
      rw [subst_X (HasSubst.X_comp _)]
      rfl
    · exact a.elim0

lemma constantCoeff_substHom {Sy : Fin J → MvPowerSeries (Fin n ⊕ Fin 0) Q} (hS0 : ∀ l, constantCoeff (Sy l) = 0)
    (o : Option (Fin J)) : constantCoeff (psi Sy o) = 0 := by
  cases o with
  | none => simp [psi]
  | some l =>
    simp only [psi, Option.elim]
    have h0 : ∀ v : Fin n ⊕ Fin 0, constantCoeff
        ((Sum.elim (fun a => (X (Sum.inl a) : MvPowerSeries (Fin n ⊕ Fin 1) Q)) Fin.elim0) v) = 0 := by
      intro v
      rcases v with a | a
      · simp
      · exact a.elim0
    exact constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero h0) h0 (hS0 l)

end

section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q] {n J : ℕ}

theorem supNorm_standardForm (Sy : Fin J → MvPowerSeries (Fin n ⊕ Fin 0) Q) (hS0 : ∀ l, constantCoeff (Sy l) = 0)
    (hSi : ∀ l, IntegralityCondition (Sy l)) (hiso : ∀ c : GlobalFrames.series J Q, IsBounded c → supNorm c ≤ supNorm (subst Sy c))
    (φ : Fin J → MvPowerSeries (Option (Fin J)) Q) (hφ : ∀ m, IntegralityCondition (φ m) ∧ constantCoeff (φ m) = 0)
    (hφX : ∀ m I, coeff (Finsupp.mapDomain some I) (φ m) = coeff I (X m : MvPowerSeries (Fin J) Q))
    (χ : Fin J → GlobalFrames.series J Q) (hχ : Desingularization.SemistableReduction.RegularModels.HullDynamics.autIdentityComponent χ) {g : GlobalFrames.series J Q} (hg : IsBounded g) :
    supNorm (subst (fun m => subst (fun l => subst (psi Sy) (φ l)) (χ m)) g) = supNorm g := by
  set R : Fin J → MvPowerSeries (Fin n) Q := fun l => reduction (Sy l) with hR
  have hR0 : ∀ l, constantCoeff (R l) = 0 := fun l => constantCoeff_reduction (hS0 l)
  have hRi : ∀ l, IntegralityCondition (R l) := fun l => isIntegral_reduction (hSi l)
  have hRiso : ∀ c : GlobalFrames.series J Q, IsBounded c → supNorm c ≤ supNorm (subst R c) := by
    intro c hc
    have hb : IsBounded (subst Sy c) := hasBoundedCoeffs_subst_of_isIntegral hS0 hSi hc
    have : subst R c = reduction (subst Sy c) := by
      simp only [hR, reduction]
      rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hS0) hasSubst_elimination]
    rw [this]
    exact (hiso c hc).trans (le_supNorm_reduction hb)
  have hsχ : HasSubst χ := hasSubst_of_constantCoeff_zero hχ.2
  have hsφ : HasSubst φ := hasSubst_of_constantCoeff_zero fun m => (hφ m).2
  have hsPsi : HasSubst (psi Sy) := hasSubst_of_constantCoeff_zero (constantCoeff_substHom hS0)
  have hsN : HasSubst (negativeExponent (α := Fin J) (Q := Q)) := hasSubst_of_constantCoeff_zero fun o => by
    cases o <;> simp [negativeExponent]
  have hsL : HasSubst (liftRing R) := hasSubst_of_constantCoeff_zero (constantCoeff_lift hR0)
  have e1 : subst (fun m => subst (fun l => subst (psi Sy) (φ l)) (χ m)) g =
      subst (liftRing R) (subst (negativeExponent (Q := Q)) (subst φ (subst χ g))) := by
    rw [subst_comp_subst_apply hsN hsL, ← funext (substHom_eq Sy hS0), subst_comp_subst_apply hsφ hsPsi,
      subst_comp_subst_apply hsχ (hasSubst_of_constantCoeff_zero fun l =>
        constantCoeff_subst_eq_zero hsPsi (constantCoeff_substHom hS0) (hφ l).2)]
  rw [e1]
  have hh : IsBounded (subst χ g) := hasBoundedCoeffs_subst_of_isIntegral hχ.2 (fun m => (hχ.1.1 m).1) hg
  have hH : IsBounded (subst φ (subst χ g)) :=
    hasBoundedCoeffs_subst_of_isIntegral (fun m => (hφ m).2) (fun m => (hφ m).1) hh
  have hH' := hasBoundedCoeffs_negSeries hH
  have hLi : ∀ o, IntegralityCondition (liftRing R o) := isIntegral_lift hRi
  refine le_antisymm ?_ ?_
  · calc _ ≤ supNorm (subst (negativeExponent (Q := Q)) (subst φ (subst χ g))) :=
          supNorm_subst_le_of_isIntegral (constantCoeff_lift hR0) hLi hH'
      _ = supNorm (subst φ (subst χ g)) := supNorm_negSeries hH
      _ ≤ supNorm (subst χ g) := supNorm_subst_le_of_isIntegral (fun m => (hφ m).2) (fun m => (hφ m).1) hh
      _ = supNorm g := supNorm_subst_automorphism hχ hg
  · calc supNorm g = supNorm (subst χ g) := (supNorm_subst_automorphism hχ hg).symm
      _ ≤ supNorm (subst φ (subst χ g)) :=
          le_supNorm_flow (fun m => (hφ m).2) (fun m => (hφ m).1) hφX hh
      _ = supNorm (subst (negativeExponent (Q := Q)) (subst φ (subst χ g))) := (supNorm_negSeries hH).symm
      _ ≤ _ := le_supNorm_lift hR0 hRi hRiso hH'

end
end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.EliminationStandardForm
