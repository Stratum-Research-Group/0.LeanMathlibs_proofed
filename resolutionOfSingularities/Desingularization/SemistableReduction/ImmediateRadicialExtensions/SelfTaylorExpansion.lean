import Desingularization.SemistableReduction.ImmediateRadicialExtensions.IsometryExtension
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.SelfTaylorExpansion

section
variable {σ τ : Type} {R : Type u} [CommRing R]

noncomputable def swapVariables (F : MvPowerSeries σ (MvPowerSeries τ R)) :
    MvPowerSeries τ (MvPowerSeries σ R) :=
  fun d => fun e => coeff d (coeff e F)

theorem coeff_coeff_swapVariables (F : MvPowerSeries σ (MvPowerSeries τ R)) (d : τ →₀ ℕ) (e : σ →₀ ℕ) :
    coeff e (coeff d (swapVariables F)) = coeff d (coeff e F) := rfl

theorem swapVariables_mul (F G : MvPowerSeries σ (MvPowerSeries τ R)) :
    swapVariables (F * G) = swapVariables F * swapVariables G := by
  classical
  ext d e
  simp only [coeff_coeff_swapVariables, coeff_mul, map_sum]
  exact Finset.sum_comm

noncomputable def swapVariablesRingHom : MvPowerSeries σ (MvPowerSeries τ R) →+* MvPowerSeries τ (MvPowerSeries σ R) where
  toFun := swapVariables
  map_one' := by
    classical
    ext d e
    rw [coeff_coeff_swapVariables]
    by_cases hd : d = 0 <;> by_cases he : e = 0 <;> simp [hd, he, coeff_one]
  map_mul' := swapVariables_mul
  map_zero' := by ext d e; rw [coeff_coeff_swapVariables]; simp
  map_add' F G := by ext d e; simp only [coeff_coeff_swapVariables, map_add]

theorem swapVariablesRingHom_apply (F : MvPowerSeries σ (MvPowerSeries τ R)) : swapVariablesRingHom F = swapVariables F := rfl

theorem swapVariablesRingHom_C_C (x : R) : (swapVariablesRingHom (C (C x)) : MvPowerSeries τ (MvPowerSeries σ R)) = C (C x) := by
  classical
  ext d e
  rw [swapVariablesRingHom_apply, coeff_coeff_swapVariables]
  by_cases hd : d = 0 <;> by_cases he : e = 0 <;> simp [hd, he, coeff_C]

theorem swapVariablesRingHom_X (i : σ) : (swapVariablesRingHom (X i) : MvPowerSeries τ (MvPowerSeries σ R)) = C (X i) := by
  classical
  ext d e
  rw [swapVariablesRingHom_apply, coeff_coeff_swapVariables]
  by_cases hd : d = 0 <;> by_cases he : e = Finsupp.single i 1 <;>
    simp [hd, he, coeff_C, coeff_X, coeff_one]

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [Field P] [Algebra k P] {n : ℕ}

noncomputable def selfTaylorExpansion (φ : K →ₐ[k] PowerSeries P) (T : K →ₐ[k] MvPowerSeries (Fin n) K) :
    K →+* MvPowerSeries (Option (Fin n)) P :=
  (optionEquivLeft (Fin n) P).symm.toRingHom.comp
    (swapVariablesRingHom.comp ((MvPowerSeries.map φ.toRingHom).comp T.toRingHom))

theorem optionElim_some_apply_none (d : Option (Fin n) →₀ ℕ) : d.some.optionElim (d none) = d := by
  ext a; cases a <;> simp

theorem coeff_selfTaylorExpansion (φ : K →ₐ[k] PowerSeries P) (T : K →ₐ[k] MvPowerSeries (Fin n) K) (g : K)
    (d : Option (Fin n) →₀ ℕ) :
    coeff d (selfTaylorExpansion φ T g) = PowerSeries.coeff (d none) (φ (coeff d.some (T g))) := by
  have h1 := coeff_coeff_optionEquivLeft ((optionEquivLeft (Fin n) P).symm
    (swapVariablesRingHom (MvPowerSeries.map φ.toRingHom (T g)))) (d none) d.some
  rw [AlgEquiv.apply_symm_apply, optionElim_some_apply_none] at h1
  rw [selfTaylorExpansion, RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply]
  erw [← h1]

end

section
variable {P : Type u} [Field P] {n : ℕ}

noncomputable def substVariableAndShift (δ : Fin n → PowerSeries P) : Option (Fin n) → MvPowerSeries Unit P :=
  fun s => Option.elim s PowerSeries.X δ

theorem hasSubst_substVariableAndShift (δ : Fin n → PowerSeries P) (hδ : ∀ i, constantCoeff (δ i) = 0) :
    HasSubst (substVariableAndShift δ) :=
  hasSubst_of_constantCoeff_zero fun s => by
    cases s with
    | none => simp [substVariableAndShift, PowerSeries.X]
    | some i => simpa [substVariableAndShift] using hδ i

theorem constantCoeff_subst_of_constantCoeff_eq_zero {σ : Type} [Finite σ] {a : σ → MvPowerSeries Unit P}
    (ha : HasSubst a) (ha0 : ∀ s, constantCoeff (a s) = 0) (f : MvPowerSeries σ P) :
    constantCoeff (subst a f) = constantCoeff f := by
  classical
  rw [constantCoeff_subst ha, finsum_eq_single _ 0]
  · simp
  · intro d hd
    obtain ⟨s, hs⟩ : ∃ s, d s ≠ 0 := by
      by_contra hc; push Not at hc; exact hd (Finsupp.ext hc)
    have : constantCoeff (d.prod fun s e => a s ^ e) = 0 := by
      rw [Finsupp.prod, map_prod]
      exact Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hs) (by simp [ha0 s, hs])
    simp [this]

noncomputable def embedSeries (q : PowerSeries P) : MvPowerSeries (Option (Fin n)) P :=
  (optionEquivLeft (Fin n) P).symm (swapVariablesRingHom (C q))

theorem coeff_embedSeries (q : PowerSeries P) (d : Option (Fin n) →₀ ℕ) :
    coeff d (embedSeries q) = if d.some = 0 then PowerSeries.coeff (d none) q else 0 := by
  have h1 := coeff_coeff_optionEquivLeft ((optionEquivLeft (Fin n) P).symm
    (swapVariablesRingHom (C q : MvPowerSeries (Fin n) (PowerSeries P)))) (d none) d.some
  rw [AlgEquiv.apply_symm_apply, optionElim_some_apply_none] at h1
  rw [embedSeries]
  erw [← h1]
  rw [swapVariablesRingHom_apply]
  erw [coeff_coeff_swapVariables]
  rw [coeff_C]
  split_ifs <;> rfl

theorem subst_embedSeries (δ : Fin n → PowerSeries P) (hδ : ∀ i, constantCoeff (δ i) = 0)
    (q : PowerSeries P) : subst (substVariableAndShift δ) (embedSeries q) = q := by
  classical
  refine MvPowerSeries.ext fun e => ?_
  rw [coeff_subst (hasSubst_substVariableAndShift δ hδ), finsum_eq_single _ (Finsupp.single none (e ()))]
  · rw [coeff_embedSeries]
    have hs : (Finsupp.single none (e ()) : Option (Fin n) →₀ ℕ).some = 0 := by
      ext i; simp
    rw [if_pos hs, Finsupp.prod_single_index (by simp)]
    simp only [Finsupp.single_eq_same, substVariableAndShift, Option.elim]
    rw [← PowerSeries.coeff_def (s := e) rfl, PowerSeries.coeff_X_pow, if_pos rfl, smul_eq_mul,
      mul_one]
  · intro d hd
    rw [coeff_embedSeries]
    split_ifs with h0
    · have hd' : d = Finsupp.single none (d none) := by
        ext s; cases s with
        | none => simp
        | some i => simpa [Finsupp.some_apply] using congrArg (· i) h0
      rw [hd', Finsupp.prod_single_index (by simp)]
      simp only [Finsupp.single_eq_same, substVariableAndShift, Option.elim]
      rw [← PowerSeries.coeff_def (s := e) rfl, PowerSeries.coeff_X_pow, if_neg, smul_zero]
      intro hc
      exact hd (hd'.trans (by rw [hc]))
    · simp
end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [Field P] [Algebra k P] {n : ℕ}

theorem selfTaylorExpansion_apply_basis (φ : K →ₐ[k] PowerSeries P) (T : K →ₐ[k] MvPowerSeries (Fin n) K) (τ : Fin n → K)
    (hT : ∀ i, T (τ i) = C (τ i) + X i) (i : Fin n) :
    selfTaylorExpansion φ T (τ i) = embedSeries (φ (τ i)) + X (some i) := by
  have hX : (optionEquivLeft (Fin n) P).symm (C (X i)) = X (some i) := by
    rw [AlgEquiv.symm_apply_eq, optionEquivLeft_X_some]; rfl
  simp only [selfTaylorExpansion, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, hT, map_add,
    map_C, map_X, swapVariablesRingHom_X, embedSeries]
  rw [← hX]; rfl

theorem selfTaylorExpansion_algebraMap (φ : K →ₐ[k] PowerSeries P) (T : K →ₐ[k] MvPowerSeries (Fin n) K) (c : k) :
    selfTaylorExpansion φ T (algebraMap k K c) = C (algebraMap k P c) := by
  have e1 : T (algebraMap k K c) = C (algebraMap k K c) := by
    rw [AlgHom.commutes, MvPowerSeries.algebraMap_apply]
  have e2 : φ (algebraMap k K c) = C (algebraMap k P c) := by
    rw [AlgHom.commutes, MvPowerSeries.algebraMap_apply]
  have hC : (optionEquivLeft (Fin n) P).symm (C (C (algebraMap k P c))) = C (algebraMap k P c) := by
    rw [AlgEquiv.symm_apply_eq, optionEquivLeft_C]; rfl
  simp only [selfTaylorExpansion, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, e1, map_C, e2,
    swapVariablesRingHom_C_C]
  exact hC

noncomputable def mapArc (h : P ≃ₐ[k] P) (φ : K →ₐ[k] PowerSeries P) : K →ₐ[k] PowerSeries P where
  toRingHom := (PowerSeries.map (h : P →+* P)).comp φ.toRingHom
  commutes' c := by
    show PowerSeries.map (h : P →+* P) (φ (algebraMap k K c)) = _
    rw [AlgHom.commutes, MvPowerSeries.algebraMap_apply]
    show MvPowerSeries.map (h : P →+* P) (C _) = _
    rw [MvPowerSeries.map_C]
    simp

theorem mapArc_apply (h : P ≃ₐ[k] P) (φ : K →ₐ[k] PowerSeries P) (g : K) :
    mapArc h φ g = PowerSeries.map (h : P →+* P) (φ g) := rfl

noncomputable def selfTaylorSubstAlgHom (φ : K →ₐ[k] PowerSeries P) (T : K →ₐ[k] MvPowerSeries (Fin n) K)
    (δ : Fin n → PowerSeries P) (hδ : ∀ i, constantCoeff (δ i) = 0) : K →ₐ[k] PowerSeries P where
  toRingHom := (substAlgHom (R := P) (hasSubst_substVariableAndShift δ hδ)).toRingHom.comp (selfTaylorExpansion φ T)
  commutes' c := by
    show substAlgHom (R := P) (hasSubst_substVariableAndShift δ hδ) (selfTaylorExpansion φ T (algebraMap k K c)) = _
    rw [selfTaylorExpansion_algebraMap, coe_substAlgHom, subst_C, MvPowerSeries.algebraMap_apply]

theorem selfTaylorSubstAlgHom_apply (φ : K →ₐ[k] PowerSeries P) (T : K →ₐ[k] MvPowerSeries (Fin n) K)
    (δ : Fin n → PowerSeries P) (hδ : ∀ i, constantCoeff (δ i) = 0) (g : K) :
    selfTaylorSubstAlgHom φ T δ hδ g = subst (substVariableAndShift δ) (selfTaylorExpansion φ T g) := by
  simp [selfTaylorSubstAlgHom, coe_substAlgHom]

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [Field P] [Algebra k P] {n : ℕ}

theorem constantCoeff_eq_coeff_zero (f : PowerSeries P) : constantCoeff f = PowerSeries.coeff 0 f := by
  rw [← coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_def (s := 0) (by simp)]

theorem constantCoeff_substVariableAndShift (δ : Fin n → PowerSeries P) (hδ : ∀ i, constantCoeff (δ i) = 0)
    (s : Option (Fin n)) :
    constantCoeff (substVariableAndShift δ s) = 0 := by
  cases s with
  | none => simp [substVariableAndShift, PowerSeries.X]
  | some i => simpa [substVariableAndShift] using hδ i

theorem constantCoeff_mapArc_sub_self_eq_zero (η : K →ₐ[k] P) (φ : K →ₐ[k] PowerSeries P)
    (hφ0 : ∀ g, PowerSeries.coeff 0 (φ g) = η g) (h : P ≃ₐ[k] P) (hfix : ∀ g, h (η g) = η g)
    (τ : Fin n → K) (i : Fin n) : constantCoeff (mapArc h φ (τ i) - φ (τ i)) = 0 := by
  rw [map_sub, constantCoeff_eq_coeff_zero, constantCoeff_eq_coeff_zero, mapArc_apply, PowerSeries.coeff_map, hφ0]
  simp [hfix]

theorem mapArc_eq_selfTaylorSubstAlgHom (η : K →ₐ[k] P) (φ : K →ₐ[k] PowerSeries P)
    (T : K →ₐ[k] MvPowerSeries (Fin n) K)
    (τ : Fin n → K) (hsep : ∀ g : K, IsSeparable (IntermediateField.adjoin k (Set.range τ)) g)
    (hTc : ∀ g, constantCoeff (T g) = g) (hT : ∀ i, T (τ i) = C (τ i) + X i)
    (hφ0 : ∀ g, PowerSeries.coeff 0 (φ g) = η g) (h : P ≃ₐ[k] P) (hfix : ∀ g, h (η g) = η g) :
    mapArc h φ = selfTaylorSubstAlgHom φ T (fun i => mapArc h φ (τ i) - φ (τ i)) (constantCoeff_mapArc_sub_self_eq_zero η φ hφ0 h hfix τ) := by
  have hδ := constantCoeff_mapArc_sub_self_eq_zero η φ hφ0 h hfix τ
  have ha := hasSubst_substVariableAndShift _ hδ
  apply algHom_ext_of_isSeparable_adjoin τ hsep
  · intro g
    rw [selfTaylorSubstAlgHom_apply, constantCoeff_subst_of_constantCoeff_eq_zero ha (constantCoeff_substVariableAndShift _ hδ), constantCoeff_eq_coeff_zero, mapArc_apply,
      PowerSeries.coeff_map, hφ0]
    erw [hfix]
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_selfTaylorExpansion]
    simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.some_zero]
    rw [hφ0, coeff_zero_eq_constantCoeff_apply, hTc]
  · intro i
    rw [selfTaylorSubstAlgHom_apply, selfTaylorExpansion_apply_basis φ T τ hT i, ← coe_substAlgHom ha, map_add, coe_substAlgHom,
      subst_embedSeries _ hδ, subst_X ha]
    simp [substVariableAndShift]

end
end Desingularization.SemistableReduction.AlgClosedValuedFields.SelfTaylorExpansion
