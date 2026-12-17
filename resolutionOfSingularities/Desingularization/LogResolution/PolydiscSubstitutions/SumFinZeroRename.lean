import Desingularization.LogResolution.PolydiscSubstitutions.NegatedVariableSubst
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.PPowSumApproximation
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q] {n J : ℕ}

noncomputable def sumFinZeroToFin (F : MvPowerSeries (Fin n ⊕ Fin 0) Q) : MvPowerSeries (Fin n) Q :=
  subst (Sum.elim (fun a => (X a : MvPowerSeries (Fin n) Q)) Fin.elim0) F

lemma sumElim_X_finZeroElim_eq_X_comp : (Sum.elim (fun a => (X a : MvPowerSeries (Fin n) Q)) Fin.elim0) =
    (X ∘ (Sum.elim id Fin.elim0 : Fin n ⊕ Fin 0 → Fin n)) := by
  funext v; rcases v with a | a
  · rfl
  · exact a.elim0

lemma sumElim_id_finZeroElim_injective : Function.Injective (Sum.elim id Fin.elim0 : Fin n ⊕ Fin 0 → Fin n) := by
  rintro (a | a) (b | b) h
  · simpa using h
  · exact b.elim0
  · exact a.elim0
  · exact a.elim0

lemma coeff_embDomain_sumFinZeroToFin (F : MvPowerSeries (Fin n ⊕ Fin 0) Q) (K : Fin n ⊕ Fin 0 →₀ ℕ) :
    coeff (Finsupp.embDomain ⟨_, sumElim_id_finZeroElim_injective⟩ K) (sumFinZeroToFin F) = coeff K F := by
  haveI : Filter.TendstoCofinite (Sum.elim id Fin.elim0 : Fin n ⊕ Fin 0 → Fin n) :=
    ⟨sumElim_id_finZeroElim_injective.tendsto_cofinite⟩
  rw [sumFinZeroToFin, sumElim_X_finZeroElim_eq_X_comp, ← rename_eq_subst]
  exact coeff_embDomain_rename ⟨_, sumElim_id_finZeroElim_injective⟩ F K

lemma exists_embDomain_sumElim_eq (L : Fin n →₀ ℕ) : ∃ K : Fin n ⊕ Fin 0 →₀ ℕ,
    Finsupp.embDomain ⟨_, sumElim_id_finZeroElim_injective⟩ K = L := by
  refine ⟨Finsupp.comapDomain _ L sumElim_id_finZeroElim_injective.injOn, ?_⟩
  ext a
  have : a = (Sum.elim id Fin.elim0 : Fin n ⊕ Fin 0 → Fin n) (Sum.inl a) := rfl
  rw [this]
  exact (Finsupp.embDomain_apply_self (f := ⟨_, sumElim_id_finZeroElim_injective⟩) _ (Sum.inl a)).trans
    (Finsupp.comapDomain_apply (M := ℕ) _ L _ (Sum.inl a))

end

section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q] {n J : ℕ}

lemma hasSubst_sumElim_X_finZeroElim : HasSubst (Sum.elim (fun a => (X a : MvPowerSeries (Fin n) Q)) Fin.elim0) :=
  hasSubst_of_constantCoeff_zero fun (v : Fin n ⊕ Fin 0) => by
    rcases v with a | a
    · simp
    · exact a.elim0

lemma coeffNormLeOne_sumFinZeroToFin {F : MvPowerSeries (Fin n ⊕ Fin 0) Q} (hF : CoeffNormLeOne F) : CoeffNormLeOne (sumFinZeroToFin F) := fun L => by
  obtain ⟨K, rfl⟩ := exists_embDomain_sumElim_eq L
  rw [coeff_embDomain_sumFinZeroToFin]; exact hF K

lemma constantCoeff_sumFinZeroToFin {F : MvPowerSeries (Fin n ⊕ Fin 0) Q} (hF : constantCoeff F = 0) :
    constantCoeff (sumFinZeroToFin F) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  have : (0 : Fin n →₀ ℕ) = Finsupp.embDomain ⟨_, sumElim_id_finZeroElim_injective⟩ 0 := by simp
  rw [this, coeff_embDomain_sumFinZeroToFin, coeff_zero_eq_constantCoeff_apply, hF]

lemma supNorm_le_supNorm_sumFinZeroToFin {F : MvPowerSeries (Fin n ⊕ Fin 0) Q} (hF : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F) : Desingularization.NonarchimedeanAnalysis.supNorm F ≤ Desingularization.NonarchimedeanAnalysis.supNorm (sumFinZeroToFin F) := by
  have hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (sumFinZeroToFin F) := ⟨Desingularization.NonarchimedeanAnalysis.supNorm F, fun L => by
    obtain ⟨K, rfl⟩ := exists_embDomain_sumElim_eq L
    rw [coeff_embDomain_sumFinZeroToFin]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hF K⟩
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) fun K => by rw [← coeff_embDomain_sumFinZeroToFin]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hb _

noncomputable def baseSeriesNegVarSubst (Sy : Fin J → MvPowerSeries (Fin n ⊕ Fin 0) Q) :
    Option (Fin J) → MvPowerSeries (Fin n ⊕ Fin 1) Q :=
  fun o => o.elim (-(X (Sum.inr 0) : MvPowerSeries (Fin n ⊕ Fin 1) Q))
    fun l => subst (Sum.elim (fun a => (X (Sum.inl a) : MvPowerSeries (Fin n ⊕ Fin 1) Q)) Fin.elim0) (Sy l)

lemma baseSeriesNegVarSubst_eq_subst_liftSubst (Sy : Fin J → MvPowerSeries (Fin n ⊕ Fin 0) Q) (hS0 : ∀ l, constantCoeff (Sy l) = 0)
    (o : Option (Fin J)) : baseSeriesNegVarSubst Sy o = subst (liftSubst fun l => sumFinZeroToFin (Sy l)) (negNoneSubst (Q := Q) o) := by
  have hs : HasSubst (liftSubst fun l => sumFinZeroToFin (Sy l)) :=
    hasSubst_of_constantCoeff_zero (constantCoeff_liftSubst fun l => constantCoeff_sumFinZeroToFin (hS0 l))
  cases o with
  | none =>
    simp only [baseSeriesNegVarSubst, negNoneSubst, Option.elim]
    rw [← coe_substAlgHom hs, map_neg, coe_substAlgHom hs, subst_X hs]; rfl
  | some l =>
    simp only [baseSeriesNegVarSubst, negNoneSubst, Option.elim]
    rw [subst_X hs]
    simp only [liftSubst, Option.elim, sumFinZeroToFin]
    rw [rename_eq_subst, subst_comp_subst_apply hasSubst_sumElim_X_finZeroElim (HasSubst.X_comp _)]
    congr 1
    funext v
    rcases v with a | a
    · simp only [Sum.elim_inl]; rw [subst_X (HasSubst.X_comp _)]; rfl
    · exact a.elim0

lemma constantCoeff_baseSeriesNegVarSubst {Sy : Fin J → MvPowerSeries (Fin n ⊕ Fin 0) Q} (hS0 : ∀ l, constantCoeff (Sy l) = 0)
    (o : Option (Fin J)) : constantCoeff (baseSeriesNegVarSubst Sy o) = 0 := by
  cases o with
  | none => simp [baseSeriesNegVarSubst]
  | some l =>
    simp only [baseSeriesNegVarSubst, Option.elim]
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

theorem supNorm_subst_baseSeriesNegVarSubst_comp_eq (Sy : Fin J → MvPowerSeries (Fin n ⊕ Fin 0) Q) (hS0 : ∀ l, constantCoeff (Sy l) = 0)
    (hSi : ∀ l, CoeffNormLeOne (Sy l)) (hiso : ∀ c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries J Q, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs c → Desingularization.NonarchimedeanAnalysis.supNorm c ≤ Desingularization.NonarchimedeanAnalysis.supNorm (subst Sy c))
    (φ : Fin J → MvPowerSeries (Option (Fin J)) Q) (hφ : ∀ m, CoeffNormLeOne (φ m) ∧ constantCoeff (φ m) = 0)
    (hφX : ∀ m I, coeff (Finsupp.mapDomain some I) (φ m) = coeff I (X m : MvPowerSeries (Fin J) Q))
    (χ : Fin J → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries J Q) (hχ : Desingularization.LogResolution.FiberSystems.IsAutFixingOrigin χ) {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries J Q} (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) :
    Desingularization.NonarchimedeanAnalysis.supNorm (subst (fun m => subst (fun l => subst (baseSeriesNegVarSubst Sy) (φ l)) (χ m)) g) = Desingularization.NonarchimedeanAnalysis.supNorm g := by
  set R : Fin J → MvPowerSeries (Fin n) Q := fun l => sumFinZeroToFin (Sy l) with hR
  have hR0 : ∀ l, constantCoeff (R l) = 0 := fun l => constantCoeff_sumFinZeroToFin (hS0 l)
  have hRi : ∀ l, CoeffNormLeOne (R l) := fun l => coeffNormLeOne_sumFinZeroToFin (hSi l)
  have hRiso : ∀ c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries J Q, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs c → Desingularization.NonarchimedeanAnalysis.supNorm c ≤ Desingularization.NonarchimedeanAnalysis.supNorm (subst R c) := by
    intro c hc
    have hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (subst Sy c) := hasBoundedCoeffs_subst_of_coeffNormLeOne hS0 hSi hc
    have : subst R c = sumFinZeroToFin (subst Sy c) := by
      simp only [hR, sumFinZeroToFin]
      rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hS0) hasSubst_sumElim_X_finZeroElim]
    rw [this]; exact (hiso c hc).trans (supNorm_le_supNorm_sumFinZeroToFin hb)
  have hsχ : HasSubst χ := hasSubst_of_constantCoeff_zero hχ.2
  have hsφ : HasSubst φ := hasSubst_of_constantCoeff_zero fun m => (hφ m).2
  have hsPsi : HasSubst (baseSeriesNegVarSubst Sy) := hasSubst_of_constantCoeff_zero (constantCoeff_baseSeriesNegVarSubst hS0)
  have hsN : HasSubst (negNoneSubst (α := Fin J) (Q := Q)) := hasSubst_of_constantCoeff_zero fun o => by
    cases o <;> simp [negNoneSubst]
  have hsL : HasSubst (liftSubst R) := hasSubst_of_constantCoeff_zero (constantCoeff_liftSubst hR0)
  have e1 : subst (fun m => subst (fun l => subst (baseSeriesNegVarSubst Sy) (φ l)) (χ m)) g =
      subst (liftSubst R) (subst (negNoneSubst (Q := Q)) (subst φ (subst χ g))) := by
    rw [subst_comp_subst_apply hsN hsL, ← funext (baseSeriesNegVarSubst_eq_subst_liftSubst Sy hS0), subst_comp_subst_apply hsφ hsPsi,
      subst_comp_subst_apply hsχ (hasSubst_of_constantCoeff_zero fun l =>
        constantCoeff_subst_eq_zero hsPsi (constantCoeff_baseSeriesNegVarSubst hS0) (hφ l).2)]
  rw [e1]
  have hh : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (subst χ g) := hasBoundedCoeffs_subst_of_coeffNormLeOne hχ.2 (fun m => (hχ.1.1 m).1) hg
  have hH : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (subst φ (subst χ g)) :=
    hasBoundedCoeffs_subst_of_coeffNormLeOne (fun m => (hφ m).2) (fun m => (hφ m).1) hh
  have hH' := hasBoundedCoeffs_subst_negNoneSubst hH
  have hLi : ∀ o, CoeffNormLeOne (liftSubst R o) := coeffNormLeOne_liftSubst hRi
  refine le_antisymm ?_ ?_
  · calc _ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (subst (negNoneSubst (Q := Q)) (subst φ (subst χ g))) :=
          supNorm_subst_le_of_coeffNormLeOne (constantCoeff_liftSubst hR0) hLi hH'
      _ = Desingularization.NonarchimedeanAnalysis.supNorm (subst φ (subst χ g)) := supNorm_subst_negNoneSubst hH
      _ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (subst χ g) := supNorm_subst_le_of_coeffNormLeOne (fun m => (hφ m).2) (fun m => (hφ m).1) hh
      _ = Desingularization.NonarchimedeanAnalysis.supNorm g := supNorm_subst_of_isAutFixingOrigin hχ hg
  · calc Desingularization.NonarchimedeanAnalysis.supNorm g = Desingularization.NonarchimedeanAnalysis.supNorm (subst χ g) := (supNorm_subst_of_isAutFixingOrigin hχ hg).symm
      _ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (subst φ (subst χ g)) :=
          supNorm_le_supNorm_subst_of_coeff_some_eq_X (fun m => (hφ m).2) (fun m => (hφ m).1) hφX hh
      _ = Desingularization.NonarchimedeanAnalysis.supNorm (subst (negNoneSubst (Q := Q)) (subst φ (subst χ g))) := (supNorm_subst_negNoneSubst hH).symm
      _ ≤ _ := supNorm_le_supNorm_subst_liftSubst hR0 hRi hRiso hH'

end
end Desingularization.LogResolution.ArtinSchreierFlows.PPowSumApproximation
