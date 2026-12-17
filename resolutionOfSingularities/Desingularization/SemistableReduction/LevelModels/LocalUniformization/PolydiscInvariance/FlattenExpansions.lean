import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.SeparableClosureSimpleRoot
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.SeparableAlgebraicityOfWords
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u

section
variable {A : Type*} [CommRing A] {σ σ' : Type}

noncomputable abbrev sumExponentEquiv (σ σ' : Type) : ((σ ⊕ σ') →₀ ℕ) ≃+ (σ →₀ ℕ) × (σ' →₀ ℕ) :=
  Finsupp.sumFinsuppAddEquivProdFinsupp

theorem sumFinsuppEquivProdFinsupp_eq_sumExponentEquiv (d : (σ ⊕ σ') →₀ ℕ) : Finsupp.sumFinsuppEquivProdFinsupp d = sumExponentEquiv σ σ' d := rfl

theorem eq_zero_iff_sumExponentEquiv (d : (σ ⊕ σ') →₀ ℕ) : d = 0 ↔ (sumExponentEquiv σ σ' d).1 = 0 ∧ (sumExponentEquiv σ σ' d).2 = 0 := by
  constructor
  · rintro rfl
    simp
  · rintro ⟨h1, h2⟩
    apply (sumExponentEquiv σ σ').injective
    rw [map_zero]
    exact Prod.ext h1 h2

noncomputable def flatten (F : MvPowerSeries σ' (MvPowerSeries σ A)) : MvPowerSeries (σ ⊕ σ') A :=
  fun d => coeff (sumExponentEquiv σ σ' d).1 (coeff (sumExponentEquiv σ σ' d).2 F)

theorem coeff_flatten (F : MvPowerSeries σ' (MvPowerSeries σ A)) (d : (σ ⊕ σ') →₀ ℕ) :
    coeff d (flatten F) = coeff (sumExponentEquiv σ σ' d).1 (coeff (sumExponentEquiv σ σ' d).2 F) := rfl

theorem flatten_add (F G : MvPowerSeries σ' (MvPowerSeries σ A)) : flatten (F + G) = flatten F + flatten G := by
  ext d
  simp only [coeff_flatten, map_add]

theorem flatten_zero : flatten (0 : MvPowerSeries σ' (MvPowerSeries σ A)) = 0 := by
  ext d
  simp only [coeff_flatten, map_zero]

theorem flatten_C_C (a : A) : flatten (C (C a) : MvPowerSeries σ' (MvPowerSeries σ A)) = C a := by
  classical
  ext d
  rw [coeff_flatten, coeff_C, coeff_C]
  have := eq_zero_iff_sumExponentEquiv d
  by_cases h2 : (sumExponentEquiv σ σ' d).2 = 0 <;> by_cases h1 : (sumExponentEquiv σ σ' d).1 = 0 <;> simp_all [coeff_C]

theorem flatten_one : flatten (1 : MvPowerSeries σ' (MvPowerSeries σ A)) = 1 := by
  have := flatten_C_C (σ := σ) (σ' := σ') (1 : A)
  simpa using this

theorem flatten_mul (F G : MvPowerSeries σ' (MvPowerSeries σ A)) : flatten (F * G) = flatten F * flatten G := by
  classical
  ext d
  rw [coeff_flatten]
  conv_rhs => rw [coeff_mul]
  conv_lhs => rw [coeff_mul, map_sum]
  simp_rw [coeff_mul]
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun x => ((sumExponentEquiv σ σ').symm (x.2.1, x.1.1), (sumExponentEquiv σ σ').symm (x.2.2, x.1.2)))
    (fun r => (((sumExponentEquiv σ σ' r.1).2, (sumExponentEquiv σ σ' r.2).2), ((sumExponentEquiv σ σ' r.1).1, (sumExponentEquiv σ σ' r.2).1)))
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨p1, p2⟩, ⟨q1, q2⟩⟩ hx
    simp only [Finset.mem_product, Finset.HasAntidiagonal.mem_antidiagonal] at hx ⊢
    rw [← map_add, Prod.mk_add_mk, hx.1, hx.2, Prod.mk.eta, AddEquiv.symm_apply_apply]
  · rintro ⟨r1, r2⟩ hr
    simp only [Finset.mem_product, Finset.HasAntidiagonal.mem_antidiagonal] at hr ⊢
    have := congrArg (sumExponentEquiv σ σ') hr
    rw [map_add] at this
    rw [← this]
    exact ⟨rfl, rfl⟩
  · rintro ⟨⟨p1, p2⟩, ⟨q1, q2⟩⟩ _
    simp
  · rintro ⟨r1, r2⟩ _
    simp
  · rintro ⟨⟨p1, p2⟩, ⟨q1, q2⟩⟩ _
    simp [coeff_flatten]

noncomputable def flattenRingHom (σ σ' : Type) (A : Type*) [CommRing A] :
    MvPowerSeries σ' (MvPowerSeries σ A) →+* MvPowerSeries (σ ⊕ σ') A where
  toFun := flatten
  map_one' := flatten_one
  map_mul' := flatten_mul
  map_zero' := flatten_zero
  map_add' := flatten_add

theorem flattenRingHom_apply (F : MvPowerSeries σ' (MvPowerSeries σ A)) : flattenRingHom σ σ' A F = flatten F := rfl

end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ σ' : Type}

noncomputable def mapCoeffsFlattenAlgHom (τ₁ : K →ₐ[k] MvPowerSeries σ K) : MvPowerSeries σ' K →ₐ[k] MvPowerSeries (σ ⊕ σ') K :=
  { (flattenRingHom σ σ' K).comp (MvPowerSeries.map (σ := σ') τ₁.toRingHom) with
    commutes' := fun r => by
      show flatten (map τ₁.toRingHom (algebraMap k (MvPowerSeries σ' K) r)) = algebraMap k _ r
      rw [MvPowerSeries.algebraMap_apply, MvPowerSeries.algebraMap_apply, map_C]
      have : τ₁.toRingHom (algebraMap k K r) = C (algebraMap k K r) := by
        rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes, MvPowerSeries.algebraMap_apply]
      rw [this]
      exact flatten_C_C _ }

theorem mapCoeffsFlattenAlgHom_apply (τ₁ : K →ₐ[k] MvPowerSeries σ K) (F : MvPowerSeries σ' K) :
    mapCoeffsFlattenAlgHom τ₁ F = flatten (map τ₁.toRingHom F) := rfl

theorem coeff_mapCoeffsFlattenAlgHom (τ₁ : K →ₐ[k] MvPowerSeries σ K) (F : MvPowerSeries σ' K) (d : (σ ⊕ σ') →₀ ℕ) :
    coeff d (mapCoeffsFlattenAlgHom τ₁ F) = coeff (sumExponentEquiv σ σ' d).1 (τ₁ (coeff (sumExponentEquiv σ σ' d).2 F)) := by
  rw [mapCoeffsFlattenAlgHom_apply, coeff_flatten, coeff_map]
  rfl

theorem mapCoeffsFlattenAlgHom_C (τ₁ : K →ₐ[k] MvPowerSeries σ K) (a : K) :
    mapCoeffsFlattenAlgHom (σ' := σ') τ₁ (C a) = flatten (C (τ₁ a)) := by
  rw [mapCoeffsFlattenAlgHom_apply, map_C]
  rfl

theorem composeExpansions_apply (τ₁ : K →ₐ[k] MvPowerSeries σ K) (τ₂ : K → MvPowerSeries σ' K) (f : K) :
    composeExpansions τ₁ τ₂ f = mapCoeffsFlattenAlgHom τ₁ (τ₂ f) := by
  ext d
  rw [coeff_mapCoeffsFlattenAlgHom]
  rfl

theorem mapCoeffsFlattenAlgHom_X (τ₁ : K →ₐ[k] MvPowerSeries σ K) (i : σ') :
    mapCoeffsFlattenAlgHom τ₁ (X i : MvPowerSeries σ' K) = X (Sum.inr i) := by
  classical
  ext d
  rw [coeff_mapCoeffsFlattenAlgHom, coeff_X, coeff_X]
  have key : d = Finsupp.single (Sum.inr i) 1 ↔
      (sumExponentEquiv σ σ' d).1 = 0 ∧ (sumExponentEquiv σ σ' d).2 = Finsupp.single i 1 := by
    constructor
    · rintro rfl
      constructor <;> ext x <;> simp [Finsupp.single_apply]
    · rintro ⟨h1, h2⟩
      apply (sumExponentEquiv σ σ').injective
      refine Prod.ext ?_ ?_
      · rw [h1]; ext x; simp [Finsupp.single_apply]
      · rw [h2]; ext x; simp [Finsupp.single_apply]
  by_cases h2 : (sumExponentEquiv σ σ' d).2 = Finsupp.single i 1 <;> by_cases h1 : (sumExponentEquiv σ σ' d).1 = 0 <;>
    simp_all [coeff_one]

end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ σ' : Type}

noncomputable def inlAlgHom (k : Type u) [Field k] [Algebra k K] (σ σ' : Type) : MvPowerSeries σ K →ₐ[k] MvPowerSeries (σ ⊕ σ') K :=
  { (flattenRingHom σ σ' K).comp (C : MvPowerSeries σ K →+* MvPowerSeries σ' (MvPowerSeries σ K)) with
    commutes' := fun r => by
      show flatten (C (algebraMap k (MvPowerSeries σ K) r)) = algebraMap k _ r
      rw [MvPowerSeries.algebraMap_apply, MvPowerSeries.algebraMap_apply]
      exact flatten_C_C _ }

theorem inlAlgHom_apply (F : MvPowerSeries σ K) : inlAlgHom k σ σ' F = flatten (C F) := rfl

theorem coeff_inlAlgHom_symm_zero (F : MvPowerSeries σ K) (e : σ →₀ ℕ) :
    coeff ((sumExponentEquiv σ σ').symm (e, 0)) (inlAlgHom k σ σ' F) = coeff e F := by
  classical
  rw [inlAlgHom_apply, coeff_flatten, AddEquiv.apply_symm_apply, coeff_C, if_pos rfl]

theorem inlAlgHom_injective : Function.Injective (inlAlgHom k σ σ' : MvPowerSeries σ K →ₐ[k] MvPowerSeries (σ ⊕ σ') K) := by
  intro F G h
  ext e
  rw [← coeff_inlAlgHom_symm_zero (k := k) (σ' := σ') F, ← coeff_inlAlgHom_symm_zero (k := k) (σ' := σ') G, h]

theorem inlAlgHom_C (a : K) : inlAlgHom k σ σ' (C a) = C a := by
  rw [inlAlgHom_apply]; exact flatten_C_C a

theorem inlAlgHom_X (i : σ) : inlAlgHom k σ σ' (X i : MvPowerSeries σ K) = X (Sum.inl i) := by
  classical
  ext d
  rw [inlAlgHom_apply, coeff_flatten, coeff_C, coeff_X]
  have key : d = Finsupp.single (Sum.inl i) 1 ↔
      (sumExponentEquiv σ σ' d).1 = Finsupp.single i 1 ∧ (sumExponentEquiv σ σ' d).2 = 0 := by
    constructor
    · rintro rfl
      constructor <;> ext x <;> simp [Finsupp.single_apply]
    · rintro ⟨h1, h2⟩
      apply (sumExponentEquiv σ σ').injective
      refine Prod.ext ?_ ?_
      · rw [h1]; ext x; simp [Finsupp.single_apply]
      · rw [h2]; ext x; simp [Finsupp.single_apply]
  by_cases h2 : (sumExponentEquiv σ σ' d).2 = 0 <;> by_cases h1 : (sumExponentEquiv σ σ' d).1 = Finsupp.single i 1 <;>
    simp_all [coeff_X]

theorem mapCoeffsFlattenAlgHom_injective (τ₁ : K →ₐ[k] MvPowerSeries σ K) (h : ∀ f, constantCoeff (τ₁ f) = f) :
    Function.Injective (mapCoeffsFlattenAlgHom (σ' := σ') τ₁) := by
  intro F G hFG
  ext e
  have := congrArg (coeff ((sumExponentEquiv σ σ').symm (0, e))) hFG
  rw [coeff_mapCoeffsFlattenAlgHom, coeff_mapCoeffsFlattenAlgHom, AddEquiv.apply_symm_apply, coeff_zero_eq_constantCoeff_apply,
    coeff_zero_eq_constantCoeff_apply, h, h] at this
  exact this

end

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.SeparableAlgebraicityOfWords
