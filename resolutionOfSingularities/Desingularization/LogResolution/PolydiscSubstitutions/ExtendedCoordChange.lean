import Desingularization.LogResolution.PolydiscSubstitutions.SumFinZeroFinOneRename
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.PPowSumApproximation
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {Q Q' : Type u} [NormedField Q] [IsUltrametricDist Q] [NormedField Q'] [IsUltrametricDist Q']
  {n J : ℕ}

noncomputable def baseSeriesOfFlow (Sy : Fin J → MvPowerSeries (Fin n ⊕ Fin 0) Q) (φ : Fin J → MvPowerSeries (Option (Fin J)) Q)
    (χ : Fin J → MvPowerSeries (Fin J) Q) (l : Fin J) : MvPowerSeries (Fin n ⊕ Fin 1) Q :=
  subst (fun l' => subst (baseSeriesNegVarSubst Sy) (φ l')) (χ l)

lemma baseSeriesNegVarSubst_some (Sy : Fin J → MvPowerSeries (Fin n ⊕ Fin 0) Q) (l : Fin J) : baseSeriesNegVarSubst Sy (some l) = renameSumFinZeroFinOne (Sy l) := rfl

lemma map_baseSeriesNegVarSubst (h : Q →+* Q') (Sy : Fin J → MvPowerSeries (Fin n ⊕ Fin 0) Q) (o : Option (Fin J)) :
    map h (baseSeriesNegVarSubst Sy o) = baseSeriesNegVarSubst (fun l => map h (Sy l)) o := by
  cases o with
  | none => simp [baseSeriesNegVarSubst]
  | some l => rw [baseSeriesNegVarSubst_some, baseSeriesNegVarSubst_some, map_renameSumFinZeroFinOne]

lemma map_baseSeriesOfFlow (h : Q →+* Q') {Sy : Fin J → MvPowerSeries (Fin n ⊕ Fin 0) Q} (hS0 : ∀ l, constantCoeff (Sy l) = 0)
    {φ : Fin J → MvPowerSeries (Option (Fin J)) Q} (hφ0 : ∀ l, constantCoeff (φ l) = 0)
    (χ : Fin J → MvPowerSeries (Fin J) Q) (l : Fin J) :
    map h (baseSeriesOfFlow Sy φ χ l) = baseSeriesOfFlow (fun l => map h (Sy l)) (fun l => map h (φ l)) (fun l => map h (χ l)) l := by
  have hsP : HasSubst (baseSeriesNegVarSubst Sy) := hasSubst_of_constantCoeff_zero (constantCoeff_baseSeriesNegVarSubst hS0)
  have hsG : HasSubst fun l' => subst (baseSeriesNegVarSubst Sy) (φ l') := hasSubst_of_constantCoeff_zero fun l' =>
    constantCoeff_subst_eq_zero hsP (constantCoeff_baseSeriesNegVarSubst hS0) (hφ0 l')
  rw [baseSeriesOfFlow, map_subst hsG, baseSeriesOfFlow]
  congr 1; funext l'
  rw [map_subst hsP]
  congr 1; funext o
  exact map_baseSeriesNegVarSubst h Sy o

end

section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q] {n J : ℕ}

theorem subst_baseSeriesOfFlow (τ : Fin n ⊕ Fin 1 → MvPowerSeries (Fin n ⊕ Fin 1) Q)
    (τ₀ : Fin n ⊕ Fin 0 → MvPowerSeries (Fin n ⊕ Fin 0) Q) (c : Q)
    (hτ₀0 : ∀ m, constantCoeff (τ₀ m) = 0) (hτc : ∀ v, constantCoeff (τ v) = 0)
    (hτl : ∀ m, τ (Sum.inl m) = renameSumFinZeroFinOne (τ₀ (Sum.inl m))) (hτr : τ (Sum.inr 0) = C c * X (Sum.inr 0))
    {Sy₁ Sy₂ : Fin J → MvPowerSeries (Fin n ⊕ Fin 0) Q} (hS1 : ∀ l, constantCoeff (Sy₁ l) = 0)
    (hS2 : ∀ l, constantCoeff (Sy₂ l) = 0) {σ₀ : Fin J → MvPowerSeries (Fin J) Q}
    (hσ0 : ∀ l, constantCoeff (σ₀ l) = 0) (hst0 : ∀ l, subst τ₀ (Sy₁ l) = subst Sy₂ (σ₀ l))
    {φ₁ φ₂ : Fin J → MvPowerSeries (Option (Fin J)) Q} (hφ1 : ∀ l, constantCoeff (φ₁ l) = 0)
    (hφ2 : ∀ l, constantCoeff (φ₂ l) = 0) (hflow : ∀ l, subst (rescaledLineSubst c σ₀) (φ₁ l) = subst φ₂ (σ₀ l))
    (χ₁ : Fin J → MvPowerSeries (Fin J) Q) (hχ1 : ∀ l, constantCoeff (χ₁ l) = 0) (l : Fin J) :
    subst τ (baseSeriesOfFlow Sy₁ φ₁ χ₁ l) =
      subst (fun l' => subst (fun m => subst (baseSeriesNegVarSubst Sy₂) (φ₂ m)) (σ₀ l')) (χ₁ l) := by
  have hsτ : HasSubst τ := hasSubst_of_constantCoeff_zero hτc
  have hsP1 : HasSubst (baseSeriesNegVarSubst Sy₁) := hasSubst_of_constantCoeff_zero (constantCoeff_baseSeriesNegVarSubst hS1)
  have hsP2 : HasSubst (baseSeriesNegVarSubst Sy₂) := hasSubst_of_constantCoeff_zero (constantCoeff_baseSeriesNegVarSubst hS2)
  have hsω : HasSubst (rescaledLineSubst c σ₀) := hasSubst_of_constantCoeff_zero (constantCoeff_rescaledLineSubst c hσ0)
  have hsS2 : HasSubst Sy₂ := hasSubst_of_constantCoeff_zero hS2
  have hsφ2 : HasSubst φ₂ := hasSubst_of_constantCoeff_zero hφ2
  have hsG1 : HasSubst fun l' => subst (baseSeriesNegVarSubst Sy₁) (φ₁ l') := hasSubst_of_constantCoeff_zero fun l' =>
    constantCoeff_subst_eq_zero hsP1 (constantCoeff_baseSeriesNegVarSubst hS1) (hφ1 l')
  have hpsi : ∀ o, subst τ (baseSeriesNegVarSubst Sy₁ o) = subst (baseSeriesNegVarSubst Sy₂) (rescaledLineSubst c σ₀ o) := by
    intro o
    cases o with
    | none =>
      simp only [baseSeriesNegVarSubst, rescaledLineSubst, Option.elim]
      rw [← coe_substAlgHom (R := Q) hsτ, map_neg, coe_substAlgHom (R := Q) hsτ, subst_X hsτ, hτr,
        subst_mul hsP2, subst_C, subst_X hsP2]
      simp [baseSeriesNegVarSubst]
    | some l =>
      rw [baseSeriesNegVarSubst_some, subst_renameSumFinZeroFinOne hsτ hτ₀0 hτl, hst0]
      simp only [rescaledLineSubst, Option.elim]
      rw [subst_comp_subst_apply hasSubst_X_some hsP2, renameSumFinZeroFinOne, subst_comp_subst_apply hsS2 hasSubst_sumElim_X_inl_finZeroElim]
      congr 1; funext m
      rw [subst_X hsP2]; rfl
  have hb : ∀ F : MvPowerSeries (Option (Fin J)) Q,
      subst τ (subst (baseSeriesNegVarSubst Sy₁) F) = subst (baseSeriesNegVarSubst Sy₂) (subst (rescaledLineSubst c σ₀) F) := by
    intro F
    rw [subst_comp_subst_apply hsP1 hsτ, subst_comp_subst_apply hsω hsP2]
    congr 1; funext o; exact hpsi o
  rw [baseSeriesOfFlow, subst_comp_subst_apply hsG1 hsτ]
  congr 1; funext l'
  rw [hb, hflow, subst_comp_subst_apply hsφ2 hsP2]

end

section
variable {Q : Type u} [NormedField Q] {n : ℕ}

noncomputable def extendedCoordChange (τ₀ : Fin n ⊕ Fin 0 → MvPowerSeries (Fin n ⊕ Fin 0) Q) (c : Q) :
    Fin n ⊕ Fin 1 → MvPowerSeries (Fin n ⊕ Fin 1) Q :=
  Sum.elim (fun m => renameSumFinZeroFinOne (τ₀ (Sum.inl m))) fun _ => C c * X (Sum.inr 0)

variable {τ₀ : Fin n ⊕ Fin 0 → MvPowerSeries (Fin n ⊕ Fin 0) Q} {c : Q}

lemma constantCoeff_extendedCoordChange (h0 : ∀ m, constantCoeff (τ₀ m) = 0) (v : Fin n ⊕ Fin 1) :
    constantCoeff (extendedCoordChange τ₀ c v) = 0 := by
  rcases v with m | a
  · exact constantCoeff_renameSumFinZeroFinOne (h0 _)
  · simp [extendedCoordChange]

lemma coeffNormLeOne_extendedCoordChange (hi : ∀ m, CoeffNormLeOne (τ₀ m)) (hc : ‖c‖ ≤ 1) (v : Fin n ⊕ Fin 1) : CoeffNormLeOne (extendedCoordChange τ₀ c v) := by
  classical
  rcases v with m | a
  · exact coeffNormLeOne_renameSumFinZeroFinOne (hi _)
  · intro I
    simp only [extendedCoordChange, Sum.elim_inr, coeff_C_mul, coeff_X]
    split_ifs
    · rw [mul_one]; exact hc
    · rw [mul_zero, norm_zero]; exact zero_le_one

lemma single_inl_eq_embDomain (b : Fin n) : (Finsupp.single (Sum.inl b) 1 : Fin n ⊕ Fin 1 →₀ ℕ) =
    Finsupp.embDomain ⟨sumFinZeroToFinOne, sumFinZeroToFinOne_injective⟩ (Finsupp.single (Sum.inl b) 1) := by
  rw [Finsupp.embDomain_single]; rfl

lemma single_inr_not_mem_range_mapDomain : (Finsupp.single (Sum.inr 0) 1 : Fin n ⊕ Fin 1 →₀ ℕ) ∉
    Set.range (Finsupp.mapDomain (sumFinZeroToFinOne (n := n))) := by
  rintro ⟨K, hK⟩
  have := congrArg (fun L => L (Sum.inr 0)) hK
  simp only [Finsupp.single_eq_same] at this
  rw [Finsupp.mapDomain_notin_range] at this
  · exact zero_ne_one this
  · rintro ⟨v, hv⟩
    rcases v with a | a
    · simp [sumFinZeroToFinOne] at hv
    · exact a.elim0

theorem norm_det_extendedCoordChange :
    ‖(Matrix.of fun l m => coeff (Finsupp.single m 1) (extendedCoordChange τ₀ c l)).det‖ =
      ‖(Matrix.of fun l m => coeff (Finsupp.single m 1) (τ₀ l)).det‖ * ‖c‖ := by
  classical
  let A : Matrix (Fin n) (Fin n) Q :=
    Matrix.of fun a b => coeff (Finsupp.single (Sum.inl b) 1) (τ₀ (Sum.inl a))
  let D : Matrix (Fin 1) (Fin 1) Q := Matrix.of fun _ _ => c
  have hM : (Matrix.of fun l m => coeff (Finsupp.single m 1) (extendedCoordChange τ₀ c l)) =
      Matrix.fromBlocks A 0 0 D := by
    ext l m
    rcases l with a | a <;> rcases m with b | b
    · rw [Matrix.fromBlocks_apply₁₁]
      simp only [Matrix.of_apply, extendedCoordChange, Sum.elim_inl, A]
      rw [single_inl_eq_embDomain, coeff_embDomain_renameSumFinZeroFinOne]
    · rw [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
      simp only [Matrix.of_apply, extendedCoordChange, Sum.elim_inl]
      rw [Subsingleton.elim b 0]
      exact coeff_renameSumFinZeroFinOne_of_not_mem_range _ single_inr_not_mem_range_mapDomain
    · rw [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      simp only [Matrix.of_apply, extendedCoordChange, Sum.elim_inr, coeff_C_mul, coeff_X]
      rw [if_neg, mul_zero]
      intro h
      have := congrArg (fun L => L (Sum.inl b)) h
      simp at this
    · rw [Matrix.fromBlocks_apply₂₂]
      simp only [Matrix.of_apply, extendedCoordChange, Sum.elim_inr, coeff_C_mul, coeff_X, D]
      rw [Subsingleton.elim b 0, if_pos rfl, mul_one]
  have hA : (Matrix.of fun l m => coeff (Finsupp.single m 1) (τ₀ l)).det = A.det := by
    rw [← Matrix.det_reindex_self (Equiv.sumEmpty (Fin n) (Fin 0))]
    congr 1
  rw [hM, Matrix.det_fromBlocks_zero₂₁, hA, norm_mul, Matrix.det_unique D]
  rfl

end
end Desingularization.LogResolution.ArtinSchreierFlows.PPowSumApproximation
