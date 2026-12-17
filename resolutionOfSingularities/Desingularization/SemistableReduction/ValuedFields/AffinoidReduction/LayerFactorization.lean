import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.ReducedSubstitution
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.InvariantSubfields
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.UniversalSplitting.JacobianInverse Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.RenameSurjectivity

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} {S₀ : ChartPredatum p ι t j} {hj : j ≤ n}
  {w₀ : Fin j → series j P} {E : FieldExtensionData k P}

lemma base_eq (hj : j ≤ n) (S : ChartPredatum p ι t j) (m : Fin j) :
    S.Φ ⟨t (Fin.castLE hj m), S.base_mem ⟨Fin.castLE hj m, m.2⟩⟩ = chartLift hj (beta S hj m) := by
  rw [lift_eq, beta, valuationCoeff_zero, rename_restrictToVars hj (S.base ⟨Fin.castLE hj m, m.2⟩)]

theorem exists_factorization (L : FieldTower S₀ hj w₀ E) {β : Fin j → series j P}
    (hfac₀ : ∀ m, IsBounded (β m) ∧ beta S₀ hj m = subst w₀ (β m))
    (S : ChartPredatum p L.η t j) (hSM : S.M = S₀.M)
    (tayj : L.KKj →+* series n E.Q)
    (hSΦ : ∀ (h : S.M) (hh : L.η h ∈ L.KKj), S.Φ h = tayj ⟨L.η h, hh⟩)
    (tay : L.KK →+* MvPowerSeries (Fin n ⊕ Fin 0) E.Q)
    (c : Fin n → MvPowerSeries (Fin n ⊕ Fin 0) E.Q) (hc0 : ∀ m, constantCoeff (c m) = 0)
    (hct : ∀ (x : L.KKj) (hx : (x : E.Q) ∈ L.KK), tay ⟨x, hx⟩ = subst c (tayj x))
    (tay' : L.K' →+* series j E.Q) (ht'le : ∀ x I, ‖MvPowerSeries.coeff I (tay' x)‖ ≤ ‖x‖)
    (ht'eq : ∀ x : L.K', tay ⟨x, L.le₂ x.2⟩ =
        subst (fun i => tay ⟨L.u i, L.le₂ (L.u i).2⟩ - C ((L.u i : L.K') : E.Q)) (tay' x))
    (w : Fin j → series j E.Q)
    (hweq : ∀ i, tay ⟨L.u i, L.le₂ (L.u i).2⟩ - C ((L.u i : L.K') : E.Q) = subst c (chartLift hj (w i)))
    (hw0 : ∀ i, constantCoeff (w i) = 0) (hwint : ∀ i, IntegralityCondition (w i))
    (c' : Fin n → series n E.Q) (hrad : UniversalSplitting.IsRadical p c')
    (hcc' : ∀ m, c m = subst (fun a => (X (Sum.inl a) : MvPowerSeries (Fin n ⊕ Fin 0) E.Q)) (c' m)) :
    ∃ β' : Fin j → series j E.Q, ∀ m, IsBounded (β' m) ∧ beta S hj m = subst w (β' m) := by
  have hcs : HasSubst c := hasSubst_of_constantCoeff_zero hc0
  have hc'0 : ∀ m, constantCoeff (c' m) = 0 := fun m => (hrad.1.1 m).2
  have hc's : HasSubst c' := hasSubst_of_constantCoeff_zero hc'0
  have hws : HasSubst w := hasSubst_of_constantCoeff_zero hw0
  have hinj : ∀ f g : series n E.Q, IsBounded f → IsBounded g → subst c f = subst c g → f = g := by
    intro f g hf hg hfg
    have e1 : ∀ f : series n E.Q, subst c f = (TowerLayerRing E.Q n).symm (subst c' f) := by
      intro f
      rw [rescale_symm]
      show subst c f = subst ((X : Fin n ⊕ Fin 0 → MvPowerSeries (Fin n ⊕ Fin 0) E.Q) ∘ Sum.inl)
        (subst c' f)
      rw [subst_comp_subst_apply hc's (HasSubst.X_comp _)]
      congr 1
      funext m
      rw [hcc' m]
      rfl
    rw [e1, e1] at hfg
    have h2 : subst c' (f - g) = 0 := by
      rw [subst_sub hc's, (TowerLayerRing E.Q n).symm.injective hfg, sub_self]
    rw [← sub_eq_zero]
    ext I
    obtain ⟨I', hI'⟩ := hrad.1.2 (f - g) (SeriesComposition.hasBoundedCoeffs_sub hf hg) I
    rw [h2, map_zero, norm_zero] at hI'
    rw [map_zero]
    exact norm_le_zero_iff.1 hI'
  have hmemK' : ∀ m : Fin j, L.η (t (Fin.castLE hj m)) ∈ L.K' := by
    intro m
    have hb : IsBounded (S₀.Φ ⟨t (Fin.castLE hj m), S₀.base_mem ⟨Fin.castLE hj m, m.2⟩⟩) :=
      ⟨_, S₀.vc.contr _⟩
    have := L.K'_O ⟨_, (L.O_eq _).2 hb⟩ (β m) (hfac₀ m).1
      (by show S₀.Φ _ = _; rw [base_eq hj S₀ m, (hfac₀ m).2])
    rwa [L.ξ_L _ _ rfl] at this
  refine ⟨fun m => tay' ⟨_, hmemK' m⟩, fun m => ⟨⟨_, ht'le _⟩, ?_⟩⟩
  set b := tay' ⟨_, hmemK' m⟩ with hb
  have hbB : IsBounded b := ⟨_, ht'le _⟩
  have hS : t (Fin.castLE hj m) ∈ S.M := S.base_mem ⟨Fin.castLE hj m, m.2⟩
  have hKKj : L.η (t (Fin.castLE hj m)) ∈ L.KKj :=
    mem_invariantSubfield_of_level L ⟨_, S₀.base_mem ⟨Fin.castLE hj m, m.2⟩⟩
  have hupw : HasSubst (fun i => chartLift hj (w i)) := hasSubst_of_constantCoeff_zero (fun i => by
    rw [lift_eq, constantCoeff_rename, hw0])
  have key : S.Φ ⟨_, hS⟩ = chartLift hj (subst w b) := by
    apply hinj
    · exact ⟨_, S.vc.contr _⟩
    · exact hasBoundedCoeffs_liftVars hj (hasBoundedCoeffs_subst hwint hw0 hbB).1
    · rw [hSΦ ⟨_, hS⟩ hKKj, ← hct _ (invariantSubfield_le L hKKj)]
      have e2 := ht'eq ⟨_, hmemK' m⟩
      rw [show (⟨L.η (t (Fin.castLE hj m)), invariantSubfield_le L hKKj⟩ : L.KK) =
        ⟨((⟨_, hmemK' m⟩ : L.K') : E.Q), L.le₂ (hmemK' m)⟩ from rfl, e2]
      have hXc : HasSubst (fun m : Fin j => (X (Fin.castLE hj m) : series n E.Q)) :=
        hasSubst_of_constantCoeff_zero (fun m => constantCoeff_X _)
      rw [show chartLift hj (subst w b) = subst (fun i => chartLift hj (w i)) b from
        subst_comp_subst_apply hws hXc b, subst_comp_subst_apply hupw hcs]
      congr 1
      funext i
      rw [hweq i]
  show coordinateValuation hj (S.Φ ⟨_, hS⟩) 0 = subst w b
  rw [key, valuationCoeff_zero, lift_eq, killCompl_rename_app]
end

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.InvariantSubfields
