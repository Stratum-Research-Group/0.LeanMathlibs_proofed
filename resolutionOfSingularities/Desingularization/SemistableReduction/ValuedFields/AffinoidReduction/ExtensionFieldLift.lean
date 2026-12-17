import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.TranslationSubstitution
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.HullSubstitution
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} {S₀ : ChartPredatum p ι t j} {hj : j ≤ n}
  {w₀ : Fin j → series j P} {E : FieldExtensionData k P} {L : FieldTower S₀ hj w₀ E}

lemma homeomorph_symm_eq (h : K) :
    (IntermediateField.topEquiv (F := k) (E := K)).symm h = ⟨h, trivial⟩ := by
  apply Subtype.ext
  simp

noncomputable def extensionField {m : ℕ} {B₀ : IntermediateField k K} (H : NormalHull L.η ⊤ B₀ m) : K →ₐ[k] series m E.Q :=
  H.ex.comp (IntermediateField.topEquiv (F := k) (E := K)).symm.toAlgHom

lemma extension_apply {m : ℕ} {B₀ : IntermediateField k K} (H : NormalHull L.η ⊤ B₀ m) (h : K) :
    extensionField H h = H.ex ⟨h, trivial⟩ := by
  show H.ex ((IntermediateField.topEquiv (F := k) (E := K)).symm h) = _
  rw [homeomorph_symm_eq]

lemma extension_isContinuous {m : ℕ} {B₀ : IntermediateField k K} (H : NormalHull L.η ⊤ B₀ m) :
    HullDynamics.IsContraction ⊥ ((AlgHom.id k E.Q).comp L.η) (extensionField H) := by
  refine ⟨fun h => ?_, fun h I => ?_, fun b hb => ?_⟩
  · rw [extension_apply, H.const]; rfl
  · rw [extension_apply]
    by_cases hI : I = 0
    · subst hI; rw [coeff_zero_eq_constantCoeff_apply, H.const]; exact le_rfl
    by_cases hh : h = 0
    · subst hh
      have : (⟨0, trivial⟩ : (⊤ : IntermediateField k K)) = 0 := rfl
      rw [this, map_zero, map_zero, norm_zero]; exact norm_nonneg _
    · exact (H.cls ⟨h, trivial⟩ (fun e => hh (congrArg Subtype.val e)) I hI).le
  · obtain ⟨c, rfl⟩ := IntermediateField.mem_bot.1 hb
    rw [AlgHom.commutes, AlgHom.commutes, MvPowerSeries.algebraMap_apply]

lemma hasSubst_of_mem_integers {σ τ : Type} [Finite σ] {R : Type u} [NormedField R] {a : σ → MvPowerSeries τ R}
    (h : ∀ s, IntegralityCondition (a s) ∧ constantCoeff (a s) = 0) : HasSubst a :=
  hasSubst_of_constantCoeff_zero fun s => (h s).2

theorem exists_lift [Fact p.Prime] [CharP P p] [CharP E.Q p] (hroot : ∀ x : P, ∃ y, y ^ p = x)
    (hVC : HullDynamics.valuationCompatibleFiber k p) (hsep : IsSeparatingBasis k t) (Y : TowerLayer L) (H : NormalHull L.η ⊤ (chartBasis k t j) (n - j)) :
    ∃ lift : Fin n ⊕ Fin 0 → series (n - j) E.Q, (∀ a, IntegralityCondition (lift a) ∧ constantCoeff (lift a) = 0) ∧
      (∀ h : K, subst lift (Y.expansion ⟨L.η h, Y.L_le h⟩) = H.ex ⟨h, trivial⟩) ∧
      ∀ i, subst lift (Y.st' i) = 0 := by
  classical
  have hfib := (hVC K E.Q n L.η Y.Φ Y.vc).1 t hsep
  obtain ⟨τ, hτ, hτeq⟩ := hfib.univ E.Q (AlgHom.id k E.Q) (fun x => rfl) (Fin (n - j)) (extensionField H)
    (extension_isContinuous H)
  have hmap : ∀ f : series n E.Q, map ((AlgHom.id k E.Q) : E.Q →+* E.Q) f = f := fun f => by
    ext I; simp
  let lift : Fin n ⊕ Fin 0 → series (n - j) E.Q := fun s => Sum.elim τ (fun z => Fin.elim0 z) s
  have hlift : ∀ a, IntegralityCondition (lift a) ∧ constantCoeff (lift a) = 0 := by
    intro a; rcases a with m | z
    · exact hτ m
    · exact Fin.elim0 z
  have hsl : HasSubst lift := hasSubst_of_mem_integers hlift
  have hL : ∀ h : K, subst lift (Y.expansion ⟨L.η h, Y.L_le h⟩) = H.ex ⟨h, trivial⟩ := by
    intro h
    rw [Y.expansion_mem_field, subst_comp_subst_apply hasSubst_inl hsl]
    have : (fun m : Fin n => subst lift (X (Sum.inl m) : MvPowerSeries (Fin n ⊕ Fin 0) E.Q)) = τ := by
      funext m; rw [subst_X hsl]; rfl
    rw [this, ← extension_apply, hτeq h, hmap]
  refine ⟨lift, hlift, hL, fun i => ?_⟩
  let δ : Fin n → series (n - j) E.Q := fun s => subst lift (Y.c s)
  have hδ0 : ∀ s, constantCoeff (δ s) = 0 := fun s => by
    simp only [δ]; rw [Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.TaylorPoints.constantCoeff_subst_zero (fun a => (hlift a).2), (Y.c_int s).2]
  have hsδ : HasSubst δ := hasSubst_of_constantCoeff_zero hδ0
  let γ : Fin j → series (n - j) E.Q := fun l => δ (Fin.castLE hj l)
  have hγ0 : ∀ l, constantCoeff (γ l) = 0 := fun l => hδ0 _
  have hcomp : ∀ G : series j E.Q, subst lift (subst Y.c (chartLift hj G)) = subst γ G := by
    intro G
    rw [subst_comp_subst_apply (hasSubst_const Y) hsl]
    show subst δ (subst (fun m : Fin j => (X (Fin.castLE hj m) : series n E.Q)) G) = _
    rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero fun m => constantCoeff_X _) hsδ]
    congr 1; funext l; rw [subst_X hsδ]
  have hF : ∀ a, subst γ (beta Y.S hj a) = C (constantCoeff (beta Y.S hj a)) := by
    intro a
    rw [← hcomp, ← substitution_eq Y a, ← taylor_apply_eta hroot Y (translationBound Y a),
      ← Y.coeff_eq_expansion ⟨L.η (translationBound Y a), eta_mem_subfield Y (translationBound Y a)⟩ (Y.L_le _)]
    have e1 : subst lift (Y.expansion ⟨L.η ((translationBound Y a : Y.S.M) : K), Y.L_le _⟩) = H.ex ⟨t (Fin.castLE hj a), trivial⟩ :=
      hL _
    rw [e1, H.base _ (IntermediateField.subset_adjoin _ _ ⟨Fin.castLE hj a, a.2, rfl⟩)]
    congr 1
    show L.η (t (Fin.castLE hj a)) = coeff (Finsupp.mapDomain (Fin.castLE hj) 0 + Finsupp.mapDomain Subtype.val 0) _
    rw [Finsupp.mapDomain_zero, Finsupp.mapDomain_zero, add_zero, coeff_zero_eq_constantCoeff_apply]
    exact (Y.S.vc.const (translationBound Y a)).symm
  have hγ : γ = 0 := implicitFunction_apply_zero _ γ hγ0 hF (det_beta hroot hVC hsep Y)
  have hw0 : constantCoeff (Y.w i) = 0 := by
    have h1 : constantCoeff (Y.st' i) = 0 := by rw [Y.st_eq, map_sub, Y.expansion_coeff, constantCoeff_C, sub_self]
    rw [Y.w_eq, Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.TaylorPoints.constantCoeff_subst_zero (fun s => (Y.c_int s).2)] at h1
    unfold chartLift at h1
    rwa [Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.TaylorPoints.constantCoeff_subst_zero (fun m => constantCoeff_X _)] at h1
  rw [Y.w_eq, hcomp, hγ]
  exact subst_zero_of_constantCoeff_zero hw0

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.HullSubstitution
