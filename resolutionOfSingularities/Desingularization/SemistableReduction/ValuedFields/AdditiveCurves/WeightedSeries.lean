import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.UniversalExtension
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.WeightedSeries

section
variable {σ τ : Type} {R : Type u} [CommRing R]

noncomputable def swap (F : MvPowerSeries σ (MvPowerSeries τ R)) :
    MvPowerSeries τ (MvPowerSeries σ R) :=
  fun d => fun e => coeff d (coeff e F)

theorem coeff_swapVariables (F : MvPowerSeries σ (MvPowerSeries τ R)) (d : τ →₀ ℕ) (e : σ →₀ ℕ) :
    coeff e (coeff d (swap F)) = coeff d (coeff e F) := rfl

theorem swapVariables_mul (F G : MvPowerSeries σ (MvPowerSeries τ R)) :
    swap (F * G) = swap F * swap G := by
  classical
  ext d e
  simp only [coeff_swapVariables, coeff_mul, map_sum]
  exact Finset.sum_comm

noncomputable def swapAlgHom : MvPowerSeries σ (MvPowerSeries τ R) →+* MvPowerSeries τ (MvPowerSeries σ R) where
  toFun := swap
  map_one' := by
    classical
    ext d e
    rw [coeff_swapVariables]
    by_cases hd : d = 0 <;> by_cases he : e = 0 <;> simp [hd, he, coeff_one]
  map_mul' := swapVariables_mul
  map_zero' := by ext d e; rw [coeff_swapVariables]; simp
  map_add' F G := by ext d e; simp only [coeff_swapVariables, map_add]

theorem swapVariablesHom_apply (F : MvPowerSeries σ (MvPowerSeries τ R)) : swapAlgHom F = swap F := rfl

theorem swapVariablesHom_C_C (x : R) : (swapAlgHom (C (C x)) : MvPowerSeries τ (MvPowerSeries σ R)) = C (C x) := by
  classical
  ext d e
  rw [swapVariablesHom_apply, coeff_swapVariables]
  by_cases hd : d = 0 <;> by_cases he : e = 0 <;> simp [hd, he, coeff_C]

theorem swapVariablesHom_X (i : σ) : (swapAlgHom (X i) : MvPowerSeries τ (MvPowerSeries σ R)) = C (X i) := by
  classical
  ext d e
  rw [swapVariablesHom_apply, coeff_swapVariables]
  by_cases hd : d = 0 <;> by_cases he : e = Finsupp.single i 1 <;> simp [hd, he, coeff_C, coeff_X, coeff_one]

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [Field P] [Algebra k P] {n : ℕ}

noncomputable def wronskian (φ : K →ₐ[k] PowerSeries P) (T : K →ₐ[k] MvPowerSeries (Fin n) K) :
    K →+* MvPowerSeries (Option (Fin n)) P :=
  (optionEquivLeft (Fin n) P).symm.toRingHom.comp
    (swapAlgHom.comp ((MvPowerSeries.map φ.toRingHom).comp T.toRingHom))

theorem optionElim_some_none (d : Option (Fin n) →₀ ℕ) : d.some.optionElim (d none) = d := by
  ext a; cases a <;> simp

theorem coeff_weightedSeries (φ : K →ₐ[k] PowerSeries P) (T : K →ₐ[k] MvPowerSeries (Fin n) K) (g : K)
    (d : Option (Fin n) →₀ ℕ) :
    coeff d (wronskian φ T g) = PowerSeries.coeff (d none) (φ (coeff d.some (T g))) := by
  have h1 := coeff_coeff_optionEquivLeft ((optionEquivLeft (Fin n) P).symm
    (swapAlgHom (MvPowerSeries.map φ.toRingHom (T g)))) (d none) d.some
  rw [AlgEquiv.apply_symm_apply, optionElim_some_none] at h1
  rw [wronskian, RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply]
  erw [← h1]

end

section
variable {P : Type u} [Field P] {n : ℕ}

noncomputable def generatedSubalgebra (δ : Fin n → PowerSeries P) : Option (Fin n) → MvPowerSeries Unit P :=
  fun s => Option.elim s PowerSeries.X δ

theorem hasSubst (δ : Fin n → PowerSeries P) (hδ : ∀ i, constantCoeff (δ i) = 0) :
    HasSubst (generatedSubalgebra δ) :=
  hasSubst_of_constantCoeff_zero fun s => by
    cases s with
    | none => simp [generatedSubalgebra, PowerSeries.X]
    | some i => simpa [generatedSubalgebra] using hδ i

theorem constantCoeff_subst_zero {σ : Type} [Finite σ] {a : σ → MvPowerSeries Unit P}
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

noncomputable def inclusion (q : PowerSeries P) : MvPowerSeries (Option (Fin n)) P :=
  (optionEquivLeft (Fin n) P).symm (swapAlgHom (C q))

theorem coeff_inclusion (q : PowerSeries P) (d : Option (Fin n) →₀ ℕ) :
    coeff d (inclusion q) = if d.some = 0 then PowerSeries.coeff (d none) q else 0 := by
  have h1 := coeff_coeff_optionEquivLeft ((optionEquivLeft (Fin n) P).symm
    (swapAlgHom (C q : MvPowerSeries (Fin n) (PowerSeries P)))) (d none) d.some
  rw [AlgEquiv.apply_symm_apply, optionElim_some_none] at h1
  rw [inclusion]
  erw [← h1]
  rw [swapVariablesHom_apply]
  erw [coeff_swapVariables]
  rw [coeff_C]
  split_ifs <;> rfl

theorem subst_inclusion (δ : Fin n → PowerSeries P) (hδ : ∀ i, constantCoeff (δ i) = 0)
    (q : PowerSeries P) : subst (generatedSubalgebra δ) (inclusion q) = q := by
  classical
  refine MvPowerSeries.ext fun e => ?_
  rw [coeff_subst (hasSubst δ hδ), finsum_eq_single _ (Finsupp.single none (e ()))]
  · rw [coeff_inclusion]
    have hs : (Finsupp.single none (e ()) : Option (Fin n) →₀ ℕ).some = 0 := by
      ext i; simp
    rw [if_pos hs, Finsupp.prod_single_index (by simp)]
    simp only [Finsupp.single_eq_same, generatedSubalgebra, Option.elim]
    rw [← PowerSeries.coeff_def (s := e) rfl, PowerSeries.coeff_X_pow, if_pos rfl, smul_eq_mul, mul_one]
  · intro d hd
    rw [coeff_inclusion]
    split_ifs with h0
    · have hd' : d = Finsupp.single none (d none) := by
        ext s; cases s with
        | none => simp
        | some i => simpa [Finsupp.some_apply] using congrArg (· i) h0
      rw [hd', Finsupp.prod_single_index (by simp)]
      simp only [Finsupp.single_eq_same, generatedSubalgebra, Option.elim]
      rw [← PowerSeries.coeff_def (s := e) rfl, PowerSeries.coeff_X_pow, if_neg, smul_zero]
      intro hc
      exact hd (hd'.trans (by rw [hc]))
    · simp
end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [Field P] [Algebra k P] {n : ℕ}

theorem weightedSeries_generated (φ : K →ₐ[k] PowerSeries P) (T : K →ₐ[k] MvPowerSeries (Fin n) K) (τ : Fin n → K)
    (hT : ∀ i, T (τ i) = C (τ i) + X i) (i : Fin n) :
    wronskian φ T (τ i) = inclusion (φ (τ i)) + X (some i) := by
  have hX : (optionEquivLeft (Fin n) P).symm (C (X i)) = X (some i) := by
    rw [AlgEquiv.symm_apply_eq, optionEquivLeft_X_some]; rfl
  simp only [wronskian, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, hT, map_add,
    map_C, map_X, swapVariablesHom_X, inclusion]
  rw [← hX]; rfl

theorem weightedSeries_algebraic (φ : K →ₐ[k] PowerSeries P) (T : K →ₐ[k] MvPowerSeries (Fin n) K) (c : k) :
    wronskian φ T (algebraMap k K c) = C (algebraMap k P c) := by
  have e1 : T (algebraMap k K c) = C (algebraMap k K c) := by
    rw [AlgHom.commutes, MvPowerSeries.algebraMap_apply]
  have e2 : φ (algebraMap k K c) = C (algebraMap k P c) := by
    rw [AlgHom.commutes, MvPowerSeries.algebraMap_apply]
  have hC : (optionEquivLeft (Fin n) P).symm (C (C (algebraMap k P c))) = C (algebraMap k P c) := by
    rw [AlgEquiv.symm_apply_eq, optionEquivLeft_C]; rfl
  simp only [wronskian, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, e1, map_C, e2,
    swapVariablesHom_C_C]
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

noncomputable def seriesAlgebra (φ : K →ₐ[k] PowerSeries P) (T : K →ₐ[k] MvPowerSeries (Fin n) K)
    (δ : Fin n → PowerSeries P) (hδ : ∀ i, constantCoeff (δ i) = 0) : K →ₐ[k] PowerSeries P where
  toRingHom := (substAlgHom (R := P) (hasSubst δ hδ)).toRingHom.comp (wronskian φ T)
  commutes' c := by
    show substAlgHom (R := P) (hasSubst δ hδ) (wronskian φ T (algebraMap k K c)) = _
    rw [weightedSeries_algebraic, coe_substAlgHom, subst_C, MvPowerSeries.algebraMap_apply]

theorem substAlgHom_apply (φ : K →ₐ[k] PowerSeries P) (T : K →ₐ[k] MvPowerSeries (Fin n) K)
    (δ : Fin n → PowerSeries P) (hδ : ∀ i, constantCoeff (δ i) = 0) (g : K) :
    seriesAlgebra φ T δ hδ g = subst (generatedSubalgebra δ) (wronskian φ T g) := by
  simp [seriesAlgebra, coe_substAlgHom]

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [Field P] [Algebra k P] {n : ℕ}

theorem constantCoeff_eq (f : PowerSeries P) : constantCoeff f = PowerSeries.coeff 0 f := by
  rw [← coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_def (s := 0) (by simp)]

theorem subst_C (δ : Fin n → PowerSeries P) (hδ : ∀ i, constantCoeff (δ i) = 0) (s : Option (Fin n)) :
    constantCoeff (generatedSubalgebra δ s) = 0 := by
  cases s with
  | none => simp [generatedSubalgebra, PowerSeries.X]
  | some i => simpa [generatedSubalgebra] using hδ i

theorem derivative_arc_const (η : K →ₐ[k] P) (φ : K →ₐ[k] PowerSeries P)
    (hφ0 : ∀ g, PowerSeries.coeff 0 (φ g) = η g) (h : P ≃ₐ[k] P) (hfix : ∀ g, h (η g) = η g)
    (τ : Fin n → K) (i : Fin n) : constantCoeff (mapArc h φ (τ i) - φ (τ i)) = 0 := by
  rw [map_sub, constantCoeff_eq, constantCoeff_eq, mapArc_apply, PowerSeries.coeff_map, hφ0]
  simp [hfix]

theorem taylor_expansion (η : K →ₐ[k] P) (φ : K →ₐ[k] PowerSeries P) (T : K →ₐ[k] MvPowerSeries (Fin n) K)
    (τ : Fin n → K) (hsep : ∀ g : K, IsSeparable (IntermediateField.adjoin k (Set.range τ)) g)
    (hTc : ∀ g, constantCoeff (T g) = g) (hT : ∀ i, T (τ i) = C (τ i) + X i)
    (hφ0 : ∀ g, PowerSeries.coeff 0 (φ g) = η g) (h : P ≃ₐ[k] P) (hfix : ∀ g, h (η g) = η g) :
    mapArc h φ = seriesAlgebra φ T (fun i => mapArc h φ (τ i) - φ (τ i)) (derivative_arc_const η φ hφ0 h hfix τ) := by
  have hδ := derivative_arc_const η φ hφ0 h hfix τ
  have ha := hasSubst _ hδ
  apply hom_ext τ hsep
  · intro g
    rw [substAlgHom_apply, constantCoeff_subst_zero ha (subst_C _ hδ), constantCoeff_eq, mapArc_apply,
      PowerSeries.coeff_map, hφ0]
    erw [hfix]
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_weightedSeries]
    simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.some_zero]
    rw [hφ0, coeff_zero_eq_constantCoeff_apply, hTc]
  · intro i
    rw [substAlgHom_apply, weightedSeries_generated φ T τ hT i, ← coe_substAlgHom ha, map_add, coe_substAlgHom, subst_inclusion _ hδ, subst_X ha]
    simp [generatedSubalgebra]

end
end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.WeightedSeries
