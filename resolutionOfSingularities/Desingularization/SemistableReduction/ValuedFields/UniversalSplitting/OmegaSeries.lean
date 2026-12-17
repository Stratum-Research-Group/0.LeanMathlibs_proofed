import Desingularization.SemistableReduction.ValuedFields.UniversalSplitting.ExtensionUniqueness
import Desingularization.SemistableReduction.ValuedFields.UniversalSplitting.BaseIndex
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.EliminationStandardForm
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.HullDynamics Desingularization.SemistableReduction.RegularModels.AffineSemistableModels Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable {σ : Type} {P Q : Type u} [NormedField P] [NormedField Q]

lemma hasBoundedCoeffs_map (i : P →+* Q) (hi : ∀ x, ‖i x‖ = ‖x‖) {f : MvPowerSeries σ P} (hf : IsBounded f) :
    IsBounded (map i f) := by
  obtain ⟨C, hC⟩ := hf
  exact ⟨C, fun I => by rw [coeff_map, hi]; exact hC I⟩

lemma isIntegral_map (i : P →+* Q) (hi : ∀ x, ‖i x‖ = ‖x‖) {f : MvPowerSeries σ P} (hf : IntegralityCondition f) :
    IntegralityCondition (map i f) := fun I => by rw [coeff_map, hi]; exact hf I

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j + 1 ≤ n}
  {Y : ChartDatum p η t (j + 1) hj .flat}

lemma constantCoeff_standardFormY (i : Fin (j + 1)) : constantCoeff (Y.T.st i) = 0 := by
  rw [Y.T.st_eq, map_sub, Y.T.taylorExpansion_coeff, constantCoeff_C, sub_self]

lemma isIntegral_standardFormY [Fact p.Prime] (i : Fin (j + 1)) : IntegralityCondition (Y.T.st i) := by
  intro I
  rw [Y.T.st_eq, map_sub, coeff_C]
  split_ifs with h
  · subst h
    rw [coeff_zero_eq_constantCoeff_apply, Y.T.taylorExpansion_coeff, sub_self, norm_zero]; exact zero_le_one
  · rw [sub_zero]
    exact (Y.T.taylorExpansion_le _ I).trans ((Y.T.opb.2 (fun _ => 0) (fun _ => ⟨0, (Fact.out : p.Prime).pos⟩)).2 i)

theorem betaMap_eq_self [Fact p.Prime] (E : FieldExtensionData k P) (g : E.Q ≃ₐ[k] E.Q) (τ₀ : Fin n ⊕ Fin 0 → MvPowerSeries (Fin n ⊕ Fin 0) E.Q)
    (σ₀ : Fin (j + 1) → series (j + 1) E.Q) (hτ₀ : ∀ m, IntegralityCondition (τ₀ m) ∧ constantCoeff (τ₀ m) = 0)
    (hσ₀ : IsAutomorphism σ₀) (hσ₀0 : ∀ i, constantCoeff (σ₀ i) = 0)
    (htay : ∀ h, subst τ₀ (map ((g : E.Q →+* E.Q).comp (E.i : P →+* E.Q)) (Y.T.taylorExpansion ⟨η h, Y.T.L_le h⟩)) =
        map (E.i : P →+* E.Q) (Y.T.taylorExpansion ⟨η h, Y.T.L_le h⟩))
    (hst : ∀ i, subst τ₀ (map ((g : E.Q →+* E.Q).comp (E.i : P →+* E.Q)) (Y.T.st i)) =
        subst (fun i' => map (E.i : P →+* E.Q) (Y.T.st i')) (σ₀ i))
    (horth : ∀ c : series (j + 1) E.Q, IsBounded c →
        Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm c ≤ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (subst (fun i => map (E.i : P →+* E.Q) (Y.T.st i)) c : MvPowerSeries (Fin n ⊕ Fin 0) E.Q))
    (hgi : ∀ x, ‖g x‖ = ‖x‖)
    (tt : Fin (j + 1) → Y.T.K') (htt : ∀ m, (tt m : P) = η (t (Fin.castLE hj m)))
    (htay' : ∀ m, Y.tay' (tt m) = Y.β' m) (m : Fin (j + 1)) :
    subst σ₀ (map ((g : E.Q →+* E.Q).comp (E.i : P →+* E.Q)) (Y.β' m)) = map (E.i : P →+* E.Q) (Y.β' m) := by
  set g' : P →+* E.Q := (g : E.Q →+* E.Q).comp (E.i : P →+* E.Q) with hg'
  set e₁ : P →+* E.Q := (E.i : P →+* E.Q) with he₁
  have hg'i : ∀ x, ‖g' x‖ = ‖x‖ := fun x => by
    show ‖g (E.i x)‖ = _; rw [hgi, E.iso]
  have he₁i : ∀ x, ‖e₁ x‖ = ‖x‖ := fun x => E.iso x
  have hsst : HasSubst Y.T.st := hasSubst_of_constantCoeff_zero constantCoeff_standardFormY
  have hsg : HasSubst fun i => map g' (Y.T.st i) :=
    hasSubst_of_constantCoeff_zero fun i => by rw [constantCoeff_map, constantCoeff_standardFormY, map_zero]
  have hse : HasSubst fun i => map e₁ (Y.T.st i) :=
    hasSubst_of_constantCoeff_zero fun i => by rw [constantCoeff_map, constantCoeff_standardFormY, map_zero]
  have hsτ : HasSubst τ₀ := hasSubst_of_constantCoeff_zero fun m => (hτ₀ m).2
  have hsσ : HasSubst σ₀ := hasSubst_of_constantCoeff_zero hσ₀0
  have A : Y.T.taylorExpansion ⟨η (t (Fin.castLE hj m)), Y.T.L_le _⟩ = subst Y.T.st (Y.β' m) := by
    rw [← htay', ← Y.tay'_eq]
    congr 1; exact Subtype.ext (htt m).symm
  have h1 := htay (t (Fin.castLE hj m))
  rw [A, map_subst hsst, map_subst hsst, subst_comp_subst_apply hsg hsτ] at h1
  simp_rw [hst] at h1
  rw [← subst_comp_subst_apply hsσ hse] at h1
  have hb1 : IsBounded (subst σ₀ (map g' (Y.β' m))) :=
    hasBoundedCoeffs_subst_of_isIntegral hσ₀0 (fun i => (hσ₀.1 i).1) (hasBoundedCoeffs_map g' hg'i (Y.st.fac m).1)
  have hb2 : IsBounded (map e₁ (Y.β' m)) := hasBoundedCoeffs_map e₁ he₁i (Y.st.fac m).1
  have hd := horth _ (hasBoundedCoeffs_sub hb1 hb2)
  rw [← coe_substAlgHom hse, map_sub, coe_substAlgHom, h1, sub_self, supNorm_zero] at hd
  exact sub_eq_zero.1 (eq_zero_of_supNorm_eq_zero (hasBoundedCoeffs_sub hb1 hb2) (le_antisymm hd (supNorm_nonneg _)))

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j + 1 ≤ n}
  {Y : ChartDatum p η t (j + 1) hj .flat}

noncomputable def omega {Q : Type u} [CommRing Q] {J : ℕ} (c : Q) (σ₀ : Fin J → MvPowerSeries (Fin J) Q) :
    Option (Fin J) → MvPowerSeries (Option (Fin J)) Q :=
  fun o => o.elim (C c * X none) fun l => subst (fun m => (X (some m) : MvPowerSeries (Option (Fin J)) Q)) (σ₀ l)

lemma hasSubst_X_some {Q : Type u} [CommRing Q] {J : ℕ} :
    HasSubst (fun m : Fin J => (X (some m) : MvPowerSeries (Option (Fin J)) Q)) :=
  hasSubst_of_constantCoeff_zero fun m => by simp

lemma constantCoeff_omega {Q : Type u} [CommRing Q] {J : ℕ} (c : Q) {σ₀ : Fin J → MvPowerSeries (Fin J) Q}
    (h0 : ∀ l, constantCoeff (σ₀ l) = 0) (o : Option (Fin J)) : constantCoeff (omega c σ₀ o) = 0 := by
  cases o with
  | none => simp [omega]
  | some l =>
    simp only [omega, Option.elim]
    exact constantCoeff_subst_eq_zero hasSubst_X_some (fun m => by simp) (h0 l)

theorem flow_eq_self [Fact p.Prime] (W : FlowDatum Y) {Q : Type u} [Field Q] [Algebra k Q] [CharP Q p]
    (g' e₁ : P →+* Q) (σ₀ : Fin (j + 1) → series (j + 1) Q) (hσ₀0 : ∀ i, constantCoeff (σ₀ i) = 0)
    (hbeta : ∀ m, subst σ₀ (map g' (Y.β' m)) = map e₁ (Y.β' m))
    (hlam : g' (W.lam : P) ≠ 0)
    (tt : Fin (j + 1) → Y.T.K') (htay' : ∀ m, Y.tay' (tt m) = Y.β' m)
    (hspan : ∀ x : Y.T.K', ∃ c : (Fin (j + 1) → Fin p) → Y.T.K', x = ∑ I, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.monomial tt I * c I ^ p) :
    (fun l => subst (omega (e₁ (W.lam : P) / g' (W.lam : P)) σ₀) (map g' (W.φ l))) =
      fun l => subst (fun m => map e₁ (W.φ m)) (σ₀ l) := by
  set c := e₁ (W.lam : P) / g' (W.lam : P) with hc
  have hsω : HasSubst (omega c σ₀) := hasSubst_of_constantCoeff_zero (constantCoeff_omega c hσ₀0)
  have hφ0 : ∀ m, constantCoeff (W.φ m) = 0 := fun m => (W.flow.1 m).2
  have hsφ : HasSubst W.φ := hasSubst_of_constantCoeff_zero hφ0
  have hsg : HasSubst fun m => map g' (W.φ m) :=
    hasSubst_of_constantCoeff_zero fun m => by rw [constantCoeff_map, hφ0, map_zero]
  have hse : HasSubst fun m => map e₁ (W.φ m) :=
    hasSubst_of_constantCoeff_zero fun m => by rw [constantCoeff_map, hφ0, map_zero]
  have hsσ : HasSubst σ₀ := hasSubst_of_constantCoeff_zero hσ₀0
  have hmapXs : ∀ (h : P →+* Q) (F : series (j + 1) P),
      map h (subst (fun m => (X (some m) : MvPowerSeries (Option (Fin (j + 1))) P)) F) =
        subst (fun m => (X (some m) : MvPowerSeries (Option (Fin (j + 1))) Q)) (map h F) := by
    intro h F
    rw [map_subst hasSubst_X_some]; congr 1; funext m; simp
  have hflow : ∀ (h : P →+* Q) m, subst (fun m => map h (W.φ m)) (map h (Y.β' m)) =
      subst (fun m => (X (some m) : MvPowerSeries (Option (Fin (j + 1))) Q)) (map h (Y.β' m)) +
        if m = Fin.last j then C (h (W.lam : P)) * X none else 0 := by
    intro h m
    rw [← map_subst hsφ, W.flow.2.2 m, map_add, hmapXs]
    split_ifs <;> simp
  refine flow_unique ((MvPowerSeries.map g').comp Y.tay') Y.T.u (fun l => g' (Y.T.u l))
    (fun l => by simp [Y.tay'_u]) tt hspan _ _
    (fun l => constantCoeff_subst_eq_zero hsω (constantCoeff_omega c hσ₀0) (by rw [constantCoeff_map, hφ0, map_zero]))
    (fun l => constantCoeff_subst_eq_zero hse (fun m => by rw [constantCoeff_map, hφ0, map_zero]) (hσ₀0 l))
    (fun m => ?_)
  simp only [RingHom.comp_apply, htay']
  rw [← subst_comp_subst_apply hsg hsω, ← subst_comp_subst_apply hsσ hse, hbeta m, hflow g' m, hflow e₁ m,
    subst_add hsω, subst_comp_subst_apply hasSubst_X_some hsω]
  have hωs : (fun m => subst (omega c σ₀) (X (some m) : MvPowerSeries (Option (Fin (j + 1))) Q)) =
      fun l => subst (fun m => (X (some m) : MvPowerSeries (Option (Fin (j + 1))) Q)) (σ₀ l) := by
    funext l; rw [subst_X hsω]; rfl
  rw [hωs, ← subst_comp_subst_apply hsσ hasSubst_X_some, hbeta m]
  congr 1
  split_ifs
  · rw [subst_mul hsω, subst_C, subst_X hsω]
    simp only [omega, Option.elim]
    rw [← mul_assoc, ← map_mul, hc, mul_div_cancel₀ _ hlam]
  · rw [← coe_substAlgHom hsω, map_zero]

end
end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.EliminationStandardForm
