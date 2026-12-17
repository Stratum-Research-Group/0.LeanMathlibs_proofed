import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.SeparableClosureSimpleRoot
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.BotSubalgebraHom
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.MoveAlgebraicity
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u

section
variable {A : Type*} [CommRing A] {σ σ' : Type}

noncomputable abbrev sumExponentEquiv (σ σ' : Type) : ((σ ⊕ σ') →₀ ℕ) ≃+ (σ →₀ ℕ) × (σ' →₀ ℕ) :=
  Finsupp.sumFinsuppAddEquivProdFinsupp

theorem sumFinsuppEquivProdFinsupp_eq_sumExponentEquiv (d : (σ ⊕ σ') →₀ ℕ) : Finsupp.sumFinsuppEquivProdFinsupp d = sumExponentEquiv σ σ' d := rfl

theorem eq_zero_iff_sumExponentEquiv_eq_zero (d : (σ ⊕ σ') →₀ ℕ) : d = 0 ↔ (sumExponentEquiv σ σ' d).1 = 0 ∧ (sumExponentEquiv σ σ' d).2 = 0 := by
  constructor
  · rintro rfl
    simp
  · rintro ⟨h1, h2⟩
    apply (sumExponentEquiv σ σ').injective
    rw [map_zero]
    exact Prod.ext h1 h2

noncomputable def flattenSum (F : MvPowerSeries σ' (MvPowerSeries σ A)) : MvPowerSeries (σ ⊕ σ') A :=
  fun d => coeff (sumExponentEquiv σ σ' d).1 (coeff (sumExponentEquiv σ σ' d).2 F)

theorem coeff_flattenSum (F : MvPowerSeries σ' (MvPowerSeries σ A)) (d : (σ ⊕ σ') →₀ ℕ) :
    coeff d (flattenSum F) = coeff (sumExponentEquiv σ σ' d).1 (coeff (sumExponentEquiv σ σ' d).2 F) := rfl

theorem flattenSum_add (F G : MvPowerSeries σ' (MvPowerSeries σ A)) : flattenSum (F + G) = flattenSum F + flattenSum G := by
  ext d
  simp only [coeff_flattenSum, map_add]

theorem flattenSum_zero : flattenSum (0 : MvPowerSeries σ' (MvPowerSeries σ A)) = 0 := by
  ext d
  simp only [coeff_flattenSum, map_zero]

theorem flattenSum_C_C (a : A) : flattenSum (C (C a) : MvPowerSeries σ' (MvPowerSeries σ A)) = C a := by
  classical
  ext d
  rw [coeff_flattenSum, coeff_C, coeff_C]
  have := eq_zero_iff_sumExponentEquiv_eq_zero d
  by_cases h2 : (sumExponentEquiv σ σ' d).2 = 0 <;> by_cases h1 : (sumExponentEquiv σ σ' d).1 = 0 <;> simp_all [coeff_C]

theorem flattenSum_one : flattenSum (1 : MvPowerSeries σ' (MvPowerSeries σ A)) = 1 := by
  have := flattenSum_C_C (σ := σ) (σ' := σ') (1 : A)
  simpa using this

theorem flattenSum_mul (F G : MvPowerSeries σ' (MvPowerSeries σ A)) : flattenSum (F * G) = flattenSum F * flattenSum G := by
  classical
  ext d
  rw [coeff_flattenSum]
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
    simp [coeff_flattenSum]

noncomputable def flattenSumRingHom (σ σ' : Type) (A : Type*) [CommRing A] :
    MvPowerSeries σ' (MvPowerSeries σ A) →+* MvPowerSeries (σ ⊕ σ') A where
  toFun := flattenSum
  map_one' := flattenSum_one
  map_mul' := flattenSum_mul
  map_zero' := flattenSum_zero
  map_add' := flattenSum_add

theorem flattenSumRingHom_apply (F : MvPowerSeries σ' (MvPowerSeries σ A)) : flattenSumRingHom σ σ' A F = flattenSum F := rfl

end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ σ' : Type}

noncomputable def mapCoeffsFlattenAlgHom (τ₁ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K) : MvPowerSeries σ' K →ₐ[(⊥ : Subfield k)] MvPowerSeries (σ ⊕ σ') K :=
  { (flattenSumRingHom σ σ' K).comp (MvPowerSeries.map (σ := σ') τ₁.toRingHom) with
    commutes' := Desingularization.LogResolution.FFiniteRings.PDegree.map_algebraMap_bot ((flattenSumRingHom σ σ' K).comp (MvPowerSeries.map (σ := σ') τ₁.toRingHom)) }

theorem mapCoeffsFlattenAlgHom_apply (τ₁ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K) (F : MvPowerSeries σ' K) :
    mapCoeffsFlattenAlgHom τ₁ F = flattenSum (map τ₁.toRingHom F) := rfl

theorem coeff_mapCoeffsFlattenAlgHom (τ₁ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K) (F : MvPowerSeries σ' K) (d : (σ ⊕ σ') →₀ ℕ) :
    coeff d (mapCoeffsFlattenAlgHom τ₁ F) = coeff (sumExponentEquiv σ σ' d).1 (τ₁ (coeff (sumExponentEquiv σ σ' d).2 F)) := by
  rw [mapCoeffsFlattenAlgHom_apply, coeff_flattenSum, coeff_map]
  rfl

theorem mapCoeffsFlattenAlgHom_C (τ₁ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K) (a : K) :
    mapCoeffsFlattenAlgHom (σ' := σ') τ₁ (C a) = flattenSum (C (τ₁ a)) := by
  rw [mapCoeffsFlattenAlgHom_apply, map_C]
  rfl

theorem compExpansion_eq_mapCoeffsFlattenAlgHom (τ₁ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K) (τ₂ : K → MvPowerSeries σ' K) (f : K) :
    compExpansion τ₁ τ₂ f = mapCoeffsFlattenAlgHom τ₁ (τ₂ f) := by
  ext d
  rw [coeff_mapCoeffsFlattenAlgHom]
  rfl

theorem mapCoeffsFlattenAlgHom_X (τ₁ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K) (i : σ') :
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

noncomputable def inlAlgHom (k : Type u) [Field k] [Algebra k K] (σ σ' : Type) : MvPowerSeries σ K →ₐ[(⊥ : Subfield k)] MvPowerSeries (σ ⊕ σ') K :=
  { (flattenSumRingHom σ σ' K).comp (C : MvPowerSeries σ K →+* MvPowerSeries σ' (MvPowerSeries σ K)) with
    commutes' := Desingularization.LogResolution.FFiniteRings.PDegree.map_algebraMap_bot ((flattenSumRingHom σ σ' K).comp (C : MvPowerSeries σ K →+* MvPowerSeries σ' (MvPowerSeries σ K))) }

theorem inlAlgHom_apply (F : MvPowerSeries σ K) : inlAlgHom k σ σ' F = flattenSum (C F) := rfl

end

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.MoveAlgebraicity
