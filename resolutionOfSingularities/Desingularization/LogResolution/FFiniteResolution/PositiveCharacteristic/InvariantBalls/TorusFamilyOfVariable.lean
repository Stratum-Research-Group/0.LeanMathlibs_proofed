import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.UniversalAmbientField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.RenameFinOne
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.GaussExtensionProperties
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.GaussBoundRules
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.PowerSeriesMapProperties
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.PowerSeriesHomExtensionLaws
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.TorusGroupLaw
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.MoveAlgebraicity Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.OneVariableFamilies
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {s : ℕ}

theorem ringHom_apply_eq_of_adjoin_eq_top {ι : Type} {A : Type*} [CommRing A] {i : K →ₐ[k] K'} {v : ι → K'}
    (hV : IntermediateField.adjoin k (Set.range i ∪ Set.range v) = ⊤) (φ ψ : K' →+* A)
    (h1 : ∀ f, φ (i f) = ψ (i f)) (h2 : ∀ b, φ (v b) = ψ (v b)) (x : K') : φ x = ψ x := by
  let Q : Subalgebra k K' :=
    { carrier := {y | φ y = ψ y}
      mul_mem' := fun {a b} (ha : φ a = ψ a) (hb : φ b = ψ b) => show φ (a * b) = ψ (a * b) by
        rw [map_mul, map_mul, ha, hb]
      add_mem' := fun {a b} (ha : φ a = ψ a) (hb : φ b = ψ b) => show φ (a + b) = ψ (a + b) by
        rw [map_add, map_add, ha, hb]
      algebraMap_mem' := fun c => show φ (algebraMap k K' c) = ψ (algebraMap k K' c) by
        rw [← i.commutes c]; exact h1 _ }
  refine mem_of_adjoin_eq_top hV Q (fun y hy => ?_) h1 h2 x
  change φ y⁻¹ = ψ y⁻¹
  change φ y = ψ y at hy
  by_cases h0 : y = 0
  · rw [h0, inv_zero, map_zero, map_zero]
  · have e1 : φ y * φ y⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ h0, map_one]
    have e2 : ψ y * ψ y⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ h0, map_one]
    calc φ y⁻¹ = φ y⁻¹ * (ψ y * ψ y⁻¹) := by rw [e2, mul_one]
      _ = (φ y * φ y⁻¹) * ψ y⁻¹ := by rw [hy]; ring
      _ = ψ y⁻¹ := by rw [e1, one_mul]

theorem flat_C_X {A : Type*} [CommRing A] {σ σ' : Type} (j : σ) :
    flattenSum (C (X j) : MvPowerSeries σ' (MvPowerSeries σ A)) = X (Sum.inl j) := by
  classical
  ext d
  rw [coeff_flattenSum, coeff_C, coeff_X]
  have key : d = Finsupp.single (Sum.inl j) 1 ↔
      (sumExponentEquiv σ σ' d).1 = Finsupp.single j 1 ∧ (sumExponentEquiv σ σ' d).2 = 0 := by
    constructor
    · rintro rfl
      constructor <;> ext x <;> simp [Finsupp.single_apply]
    · rintro ⟨h1, h2⟩
      apply (sumExponentEquiv σ σ').injective
      refine Prod.ext ?_ ?_
      · rw [h1]; ext x; simp [Finsupp.single_apply]
      · rw [h2]; ext x; simp [Finsupp.single_apply]
  by_cases h2 : (sumExponentEquiv σ σ' d).2 = 0
  · rw [if_pos h2, coeff_X]
    by_cases h1 : (sumExponentEquiv σ σ' d).1 = Finsupp.single j 1
    · rw [if_pos h1, if_pos (key.2 ⟨h1, h2⟩)]
    · rw [if_neg h1, if_neg (fun h => h1 (key.1 h).1)]
  · rw [if_neg h2, map_zero, if_neg (fun h => h2 (key.1 h).2)]

noncomputable def torusLaw : Fin 1 → MvPowerSeries (Fin 1 ⊕ Fin 1) K' :=
  fun j => X (Sum.inl j) + X (Sum.inr j) + (if (fun _ => true : Fin 1 → Bool) j then C 1 * X (Sum.inl j) * X (Sum.inr j) else 0)

theorem hasSubst_groupLaw : HasSubst (torusLaw (K' := K')) :=
  hasSubst_of_constantCoeff_zero (fun j => by unfold torusLaw; simp)

theorem C_mem_coeffSubalgebra {σ : Type} {S : Subalgebra k K'} {x : K'} (hx : x ∈ S) : (C x : MvPowerSeries σ K') ∈ polynomialSubalgebra S σ :=
  Algebra.subset_adjoin (Or.inl ⟨x, hx, rfl⟩)

theorem X_mem_coeffSubalgebra {σ : Type} (S : Subalgebra k K') (j : σ) : (X j : MvPowerSeries σ K') ∈ polynomialSubalgebra S σ :=
  Algebra.subset_adjoin (Or.inr ⟨j, rfl⟩)

theorem exists_mvPolynomial_of_mem_polynomialSubalgebra {σ : Type} (S : Subalgebra k K') (F : MvPowerSeries σ K') (hF : F ∈ polynomialSubalgebra S σ) :
    ∃ P : MvPolynomial σ K', (∀ d, P.coeff d ∈ S) ∧ (P : MvPowerSeries σ K') = F := by
  classical
  let T : Subalgebra k (MvPowerSeries σ K') :=
    { carrier := {F | ∃ P : MvPolynomial σ K', (∀ d, P.coeff d ∈ S) ∧ (P : MvPowerSeries σ K') = F}
      mul_mem' := by
        rintro F G ⟨P, hP, rfl⟩ ⟨Q, hQ, rfl⟩
        refine ⟨P * Q, fun d => ?_, MvPolynomial.coe_mul _ _⟩
        rw [MvPolynomial.coeff_mul]
        exact Subalgebra.sum_mem _ fun x _ => Subalgebra.mul_mem _ (hP _) (hQ _)
      add_mem' := by
        rintro F G ⟨P, hP, rfl⟩ ⟨Q, hQ, rfl⟩
        exact ⟨P + Q, fun d => by rw [MvPolynomial.coeff_add_apply]; exact Subalgebra.add_mem _ (hP d) (hQ d),
          MvPolynomial.coe_add _ _⟩
      algebraMap_mem' := fun c => by
        refine ⟨MvPolynomial.C (algebraMap k K' c), fun d => ?_, ?_⟩
        · rw [MvPolynomial.coeff_C]; split_ifs
          · exact S.algebraMap_mem c
          · exact S.zero_mem
        · rw [MvPolynomial.coe_C, MvPowerSeries.algebraMap_apply] }
  have hle : polynomialSubalgebra S σ ≤ T := by
    unfold polynomialSubalgebra
    rw [Algebra.adjoin_le_iff]
    rintro _ (⟨x, hx, rfl⟩ | ⟨j, rfl⟩)
    · refine ⟨MvPolynomial.C x, fun d => ?_, MvPolynomial.coe_C _⟩
      rw [MvPolynomial.coeff_C]; split_ifs
      · exact hx
      · exact S.zero_mem
    · refine ⟨MvPolynomial.X j, fun d => ?_, MvPolynomial.coe_X _⟩
      rw [MvPolynomial.coeff_X']; split_ifs
      · exact S.one_mem
      · exact S.zero_mem
  exact hle hF

variable {i : K →ₐ[k] K'} {v : Fin s → K'} {b : Fin s} {τ' : PowerSeriesHom k K' Unit}

section
variable (hi : ∀ f, τ' (i f) = C (i f))
  (hv : ∀ b', τ' (v b') = if b' = b then C (v b') * (1 + X ()) else C (v b'))
include hi hv

theorem compRenameFinOne_algHom_apply (f : K) : compRenameFinOne τ' (i f) = C (i f) := compRenameFinOne_eq_C_of_eq_C τ' (hi f)

theorem compRenameFinOne_apply_variable (b' : Fin s) : compRenameFinOne τ' (v b') = if b' = b then C (v b') * (1 + X 0) else C (v b') := by
  split_ifs with h
  · exact compRenameFinOne_eq_C_mul_one_add_X τ' (by rw [hv, if_pos h])
  · exact compRenameFinOne_eq_C_of_eq_C τ' (by rw [hv, if_neg h])

theorem constantCoeff_compRenameFinOne (hV : IsPureTranscendentalBy i v) (f : K') : constantCoeff (compRenameFinOne τ' f) = f := by
  refine ringHom_apply_eq_of_adjoin_eq_top hV.2 ((MvPowerSeries.constantCoeff (σ := Fin 1) (R := K')).comp (compRenameFinOne τ').toRingHom)
    (RingHom.id K') (fun f => ?_) (fun b' => ?_) f
  · change constantCoeff (compRenameFinOne τ' (i f)) = i f
    rw [compRenameFinOne_algHom_apply hi hv, constantCoeff_C]
  · change constantCoeff (compRenameFinOne τ' (v b')) = v b'
    rw [compRenameFinOne_apply_variable hi hv]
    split_ifs <;> simp

theorem isUnitMultiple_bot_compRenameFinOne (a : Fin s) : IsUnitMultiple (⊥ : Subalgebra (Desingularization.LogResolution.primeSubfield k) K') (compRenameFinOne τ') (v a) := by
  classical
  have ht := compRenameFinOne_apply_variable hi hv a
  split_ifs at ht
  · refine ⟨1 + X 0, fun d => ?_, by simp, ht⟩
    rw [map_add, coeff_one, coeff_X]
    by_cases h0 : d = 0
    · have hne : d ≠ Finsupp.single 0 1 := by rw [h0]; exact (Finsupp.single_ne_zero.2 one_ne_zero).symm
      rw [if_pos h0, if_neg hne, add_zero]; exact Subalgebra.one_mem _
    · rw [if_neg h0, zero_add]
      split_ifs
      · exact Subalgebra.one_mem _
      · exact Subalgebra.zero_mem _
  · refine ⟨1, fun d => ?_, by simp, by rw [ht, mul_one]⟩
    rw [coeff_one]
    split_ifs <;> simp

theorem compExpansion_compRenameFinOne_eq_subst_torusLaw (hV : IsPureTranscendentalBy i v) (f : K') : compExpansion (compRenameFinOne τ') (compRenameFinOne τ') f = subst torusLaw (compRenameFinOne τ' f) := by
  classical
  let φ : K' →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin 1 ⊕ Fin 1) K' := (mapCoeffsFlattenAlgHom (compRenameFinOne τ')).comp (compRenameFinOne τ')
  let ψ : K' →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin 1 ⊕ Fin 1) K' :=
    ((substAlgHom hasSubst_groupLaw).restrictScalars (⊥ : Subfield k)).comp (compRenameFinOne τ')
  have hφ : ∀ f, φ f = compExpansion (compRenameFinOne τ') (compRenameFinOne τ') f := fun f => by
    show mapCoeffsFlattenAlgHom (compRenameFinOne τ') (compRenameFinOne τ' f) = _
    exact (compExpansion_eq_mapCoeffsFlattenAlgHom (compRenameFinOne τ') (compRenameFinOne τ') f).symm
  have hψ : ∀ f, ψ f = subst torusLaw (compRenameFinOne τ' f) := fun f => by simp [ψ]
  have hψC : ∀ x : K', (substAlgHom (hasSubst_groupLaw (K' := K'))) (C x) = C x := fun x => by
    have e : (C x : MvPowerSeries (Fin 1) K') = algebraMap K' _ x := by
      rw [MvPowerSeries.algebraMap_apply]; simp
    rw [e, AlgHom.commutes, MvPowerSeries.algebraMap_apply]; simp
  have hφC : ∀ x : K', mapCoeffsFlattenAlgHom (compRenameFinOne τ') (C x : MvPowerSeries (Fin 1) K') = flattenSum (C (compRenameFinOne τ' x)) := fun x =>
    mapCoeffsFlattenAlgHom_C _ x
  rw [← hφ, ← hψ]
  refine ringHom_apply_eq_of_adjoin_eq_top hV.2 φ.toRingHom ψ.toRingHom (fun f => ?_) (fun b' => ?_) f
  · change mapCoeffsFlattenAlgHom (compRenameFinOne τ') (compRenameFinOne τ' (i f)) = (substAlgHom hasSubst_groupLaw) (compRenameFinOne τ' (i f))
    rw [compRenameFinOne_algHom_apply hi hv, hφC, compRenameFinOne_algHom_apply hi hv, flattenSum_C_C, hψC]
  · change mapCoeffsFlattenAlgHom (compRenameFinOne τ') (compRenameFinOne τ' (v b')) = (substAlgHom hasSubst_groupLaw) (compRenameFinOne τ' (v b'))
    rw [compRenameFinOne_apply_variable hi hv]
    split_ifs with h
    · rw [map_mul, map_add, map_one, mapCoeffsFlattenAlgHom_X, hφC, compRenameFinOne_apply_variable hi hv, if_pos h, map_mul, map_add, map_one,
        ← flattenSumRingHom_apply, map_mul, map_add, map_one, flattenSumRingHom_apply, flattenSumRingHom_apply, flattenSum_C_C, flat_C_X,
        map_mul, map_add, map_one, hψC, coe_substAlgHom, subst_X hasSubst_groupLaw]
      unfold torusLaw
      simp only [if_true, map_one, one_mul]
      ring
    · rw [hφC, compRenameFinOne_apply_variable hi hv, if_neg h, flattenSum_C_C, hψC]

theorem compRenameFinOne_mem_polynomialSubalgebra (S₀ : Subalgebra k K) :
    ∀ f ∈ Algebra.adjoin k (i '' (S₀ : Set K) ∪ Set.range v),
      compRenameFinOne τ' f ∈ polynomialSubalgebra (Algebra.adjoin k (i '' (S₀ : Set K) ∪ Set.range v)) (Fin 1) := by
  set S' := Algebra.adjoin k (i '' (S₀ : Set K) ∪ Set.range v)
  let Tq : Subalgebra k K' :=
    { carrier := {f | compRenameFinOne τ' f ∈ polynomialSubalgebra S' (Fin 1)}
      mul_mem' := fun {x y} (hx : compRenameFinOne τ' x ∈ polynomialSubalgebra S' (Fin 1)) (hy : compRenameFinOne τ' y ∈ polynomialSubalgebra S' (Fin 1)) =>
        show compRenameFinOne τ' (x * y) ∈ polynomialSubalgebra S' (Fin 1) by rw [map_mul]; exact Subalgebra.mul_mem _ hx hy
      add_mem' := fun {x y} (hx : compRenameFinOne τ' x ∈ polynomialSubalgebra S' (Fin 1)) (hy : compRenameFinOne τ' y ∈ polynomialSubalgebra S' (Fin 1)) =>
        show compRenameFinOne τ' (x + y) ∈ polynomialSubalgebra S' (Fin 1) by rw [map_add]; exact Subalgebra.add_mem _ hx hy
      algebraMap_mem' := fun c => show compRenameFinOne τ' (algebraMap k K' c) ∈ polynomialSubalgebra S' (Fin 1) by
        rw [← i.commutes c, compRenameFinOne_algHom_apply hi hv]; exact C_mem_coeffSubalgebra (by rw [i.commutes]; exact S'.algebraMap_mem c) }
  have : S' ≤ Tq := by
    rw [Algebra.adjoin_le_iff]
    rintro _ (⟨f, hf, rfl⟩ | ⟨b', rfl⟩)
    · change compRenameFinOne τ' (i f) ∈ polynomialSubalgebra S' (Fin 1)
      rw [compRenameFinOne_algHom_apply hi hv]
      exact C_mem_coeffSubalgebra (Algebra.subset_adjoin (Or.inl ⟨f, hf, rfl⟩))
    · change compRenameFinOne τ' (v b') ∈ polynomialSubalgebra S' (Fin 1)
      have hvS : v b' ∈ S' := Algebra.subset_adjoin (Or.inr ⟨b', rfl⟩)
      rw [compRenameFinOne_apply_variable hi hv]
      split_ifs
      · exact Subalgebra.mul_mem _ (C_mem_coeffSubalgebra hvS)
          (Subalgebra.add_mem _ (Subalgebra.one_mem _) (X_mem_coeffSubalgebra _ _))
      · exact C_mem_coeffSubalgebra hvS
  exact fun f hf => this hf

theorem exists_mul_eq_polynomial_compRenameFinOne (hV : IsPureTranscendentalBy i v) (f : K') : ∃ Nn Q : MvPolynomial (Fin 1) K', MvPolynomial.coeff 0 Q = 1 ∧
      compRenameFinOne τ' f * (Q : MvPowerSeries (Fin 1) K') = (Nn : MvPowerSeries (Fin 1) K') := by
  classical
  have cc : ∀ Q : MvPolynomial (Fin 1) K', MvPolynomial.coeff 0 Q = MvPolynomial.constantCoeff Q :=
    fun Q => (MvPolynomial.constantCoeff_eq Q).symm
  let S : Subalgebra k K' :=
    { carrier := {f | ∃ Nn Q : MvPolynomial (Fin 1) K', MvPolynomial.coeff 0 Q = 1 ∧
        compRenameFinOne τ' f * (Q : MvPowerSeries (Fin 1) K') = (Nn : MvPowerSeries (Fin 1) K')}
      mul_mem' := by
        rintro f h ⟨N₁, Q₁, hQ₁, hτ₁⟩ ⟨N₂, Q₂, hQ₂, hτ₂⟩
        refine ⟨N₁ * N₂, Q₁ * Q₂, ?_, ?_⟩
        · rw [cc] at hQ₁ hQ₂ ⊢; rw [map_mul, hQ₁, hQ₂, one_mul]
        · rw [MvPolynomial.coe_mul, MvPolynomial.coe_mul, map_mul, ← hτ₁, ← hτ₂]; ring
      add_mem' := by
        rintro f h ⟨N₁, Q₁, hQ₁, hτ₁⟩ ⟨N₂, Q₂, hQ₂, hτ₂⟩
        refine ⟨N₁ * Q₂ + N₂ * Q₁, Q₁ * Q₂, ?_, ?_⟩
        · rw [cc] at hQ₁ hQ₂ ⊢; rw [map_mul, hQ₁, hQ₂, one_mul]
        · rw [MvPolynomial.coe_add, MvPolynomial.coe_mul, MvPolynomial.coe_mul, MvPolynomial.coe_mul, map_add,
            ← hτ₁, ← hτ₂]; ring
      algebraMap_mem' := fun c => by
        refine ⟨MvPolynomial.C (algebraMap k K' c), 1, by simp, ?_⟩
        rw [MvPolynomial.coe_one, mul_one, MvPolynomial.coe_C, ← i.commutes c, compRenameFinOne_algHom_apply hi hv] }
  refine mem_of_adjoin_eq_top hV.2 S (fun x hx => ?_) (fun f => ?_) (fun b' => ?_) f
  · by_cases h0 : x = 0
    · rw [h0, inv_zero]; exact S.zero_mem
    obtain ⟨Nn, Q, hQ, hτ⟩ := hx
    have hN0 : MvPolynomial.coeff 0 Nn = x := by
      have := congrArg (fun F => MvPowerSeries.coeff (0 : Fin 1 →₀ ℕ) F) hτ
      simp only [MvPolynomial.coeff_coe] at this
      rw [← this, coeff_zero_eq_constantCoeff_apply, map_mul, constantCoeff_compRenameFinOne hi hv hV,
        ← coeff_zero_eq_constantCoeff_apply, MvPolynomial.coeff_coe, hQ, mul_one]
    refine ⟨Q * MvPolynomial.C x⁻¹, Nn * MvPolynomial.C x⁻¹, ?_, ?_⟩
    · rw [cc, map_mul, MvPolynomial.constantCoeff_C, ← cc, hN0, mul_inv_cancel₀ h0]
    · have h1 : compRenameFinOne τ' x⁻¹ * compRenameFinOne τ' x = 1 := by rw [← map_mul, inv_mul_cancel₀ h0, map_one]
      rw [MvPolynomial.coe_mul, MvPolynomial.coe_mul, MvPolynomial.coe_C, ← hτ]
      linear_combination ((Q : MvPowerSeries (Fin 1) K') * C x⁻¹) * h1
  · exact ⟨MvPolynomial.C (i f), 1, by simp, by rw [MvPolynomial.coe_one, mul_one, MvPolynomial.coe_C, compRenameFinOne_algHom_apply hi hv]⟩
  · by_cases hb : b' = b
    · refine ⟨MvPolynomial.C (v b') * (1 + MvPolynomial.X 0), 1, by simp, ?_⟩
      rw [MvPolynomial.coe_one, mul_one, MvPolynomial.coe_mul, MvPolynomial.coe_add, MvPolynomial.coe_one,
        MvPolynomial.coe_C, MvPolynomial.coe_X, compRenameFinOne_apply_variable hi hv, if_pos hb]
    · exact ⟨MvPolynomial.C (v b'), 1, by simp, by
        rw [MvPolynomial.coe_one, mul_one, MvPolynomial.coe_C, compRenameFinOne_apply_variable hi hv, if_neg hb]⟩

theorem compRenameFinOne_isCarriedBy_adjoin (hV : IsPureTranscendentalBy i v) (hp : 1 < ringExpChar K') (S₀ : Subalgebra k K) (R : Subalgebra k K')
    (hSR : Algebra.adjoin k (i '' (S₀ : Set K) ∪ Set.range v) ≤ R) :
    IsCarriedBy R (Algebra.adjoin k (i '' (S₀ : Set K) ∪ Set.range v)) (compRenameFinOne τ') := by
  classical
  set S' := Algebra.adjoin k (i '' (S₀ : Set K) ∪ Set.range v)
  have hpoly := compRenameFinOne_mem_polynomialSubalgebra hi hv S₀
  have h1S : ∀ d, (1 : MvPolynomial (Fin 1) K').coeff d ∈ S' := fun d => by
    rw [MvPolynomial.coeff_one]; split_ifs
    · exact S'.one_mem
    · exact S'.zero_mem
  refine ⟨hSR, fun f hf => (polynomialSubalgebra_le_mvPowerSeriesCoeffIn S') (hpoly f hf), ⟨0, S'.zero_mem, ⟨R.zero_mem, fun h => h.2.1 rfl⟩,
    fun f hf n => ?_, fun c => ⟨0, fun d => by rw [map_zero]; exact S'.zero_mem, ?_⟩⟩, ?_⟩
  · cases n with
    | zero =>
      refine ⟨1, 0, compRenameFinOne τ' f, h1S, fun d => by rw [MvPolynomial.coeff_zero_apply]; exact S'.zero_mem, by simp,
        (polynomialSubalgebra_le_mvPowerSeriesCoeffIn S') (hpoly f hf), ?_⟩
      rw [pow_zero, MvPolynomial.coe_one, MvPolynomial.coe_zero, map_one, one_mul, sub_zero]
    | succ n =>
      obtain ⟨P, hP, hPe⟩ := exists_mvPolynomial_of_mem_polynomialSubalgebra S' _ (hpoly f hf)
      refine ⟨1, P, 0, h1S, hP, by simp, fun d => by rw [map_zero]; exact S'.zero_mem, ?_⟩
      rw [MvPolynomial.coe_one, one_mul, hPe, sub_self, mul_zero]
  · rw [← i.commutes c, compRenameFinOne_algHom_apply hi hv, sub_self, mul_zero]
  · refine ⟨Set.univ, ⟨hp, fun _ _ => trivial, fun f _ => Subring.subset_closure (Or.inr trivial)⟩,
      fun f _ => ?_⟩
    obtain ⟨Nn, Q, hQ, hτ⟩ := exists_mul_eq_polynomial_compRenameFinOne hi hv hV f
    refine ⟨Q, Nn, 0, fun _ => trivial, fun _ => trivial, hQ, fun _ => trivial, ?_⟩
    rw [mul_comm, hτ, sub_self, mul_zero]

theorem exists_mul_eq_polynomial_compRenameFinOne_of_ringEquiv {Ω : Type u} [NormedField Ω] [Algebra k Ω] {N : ℕ} (hV : IsPureTranscendentalBy i v) (P' : K' →ₐ[k] Ω)
    (a : Fin N → Ω) (l : Fin N) (g : Ω ≃+* Ω) (hgi : ∀ f, g (P' (i f)) = P' (i f))
    (hgv : ∀ b', g (P' (v b')) = if b' = b then P' (v b') * (1 + a l) else P' (v b')) (f : K') :
    ∃ Nn Q : MvPolynomial (Fin 1) K', MvPolynomial.coeff 0 Q = 1 ∧
      compRenameFinOne τ' f * (Q : MvPowerSeries (Fin 1) K') = (Nn : MvPowerSeries (Fin 1) K') ∧
      g (P' f) * MvPolynomial.eval₂ (P' : K' →+* Ω) (fun _ => a l) Q =
        MvPolynomial.eval₂ (P' : K' →+* Ω) (fun _ => a l) Nn := by
  classical
  have cc : ∀ Q : MvPolynomial (Fin 1) K', MvPolynomial.coeff 0 Q = MvPolynomial.constantCoeff Q :=
    fun Q => (MvPolynomial.constantCoeff_eq Q).symm
  let ev := MvPolynomial.eval₂Hom (P' : K' →+* Ω) (fun _ : Fin 1 => a l)
  let S : Subalgebra k K' :=
    { carrier := {f | ∃ Nn Q : MvPolynomial (Fin 1) K', MvPolynomial.coeff 0 Q = 1 ∧
        compRenameFinOne τ' f * (Q : MvPowerSeries (Fin 1) K') = (Nn : MvPowerSeries (Fin 1) K') ∧
        g (P' f) * ev Q = ev Nn}
      mul_mem' := by
        rintro f h ⟨N₁, Q₁, hQ₁, hτ₁, hg₁⟩ ⟨N₂, Q₂, hQ₂, hτ₂, hg₂⟩
        refine ⟨N₁ * N₂, Q₁ * Q₂, ?_, ?_, ?_⟩
        · rw [cc] at hQ₁ hQ₂ ⊢; rw [map_mul, hQ₁, hQ₂, one_mul]
        · rw [MvPolynomial.coe_mul, MvPolynomial.coe_mul, map_mul, ← hτ₁, ← hτ₂]; ring
        · rw [map_mul, map_mul, map_mul, map_mul, ← hg₁, ← hg₂]; ring
      add_mem' := by
        rintro f h ⟨N₁, Q₁, hQ₁, hτ₁, hg₁⟩ ⟨N₂, Q₂, hQ₂, hτ₂, hg₂⟩
        refine ⟨N₁ * Q₂ + N₂ * Q₁, Q₁ * Q₂, ?_, ?_, ?_⟩
        · rw [cc] at hQ₁ hQ₂ ⊢; rw [map_mul, hQ₁, hQ₂, one_mul]
        · rw [MvPolynomial.coe_add, MvPolynomial.coe_mul, MvPolynomial.coe_mul, MvPolynomial.coe_mul, map_add,
            ← hτ₁, ← hτ₂]; ring
        · rw [map_add, map_add, map_add, map_mul, map_mul, map_mul, ← hg₁, ← hg₂]; ring
      algebraMap_mem' := fun c => by
        refine ⟨MvPolynomial.C (algebraMap k K' c), 1, by simp, ?_, ?_⟩
        · rw [MvPolynomial.coe_one, mul_one, MvPolynomial.coe_C, ← i.commutes c, compRenameFinOne_algHom_apply hi hv]
        · change g (P' (algebraMap k K' c)) * ev 1 = ev (MvPolynomial.C (algebraMap k K' c))
          rw [map_one, mul_one, MvPolynomial.eval₂Hom_C, ← i.commutes c, hgi]
          rfl }
  refine mem_of_adjoin_eq_top hV.2 S (fun x hx => ?_) (fun f => ?_) (fun b' => ?_) f
  · by_cases h0 : x = 0
    · rw [h0, inv_zero]; exact S.zero_mem
    obtain ⟨Nn, Q, hQ, hτ, hg⟩ := hx
    have hN0 : MvPolynomial.coeff 0 Nn = x := by
      have := congrArg (fun F => MvPowerSeries.coeff (0 : Fin 1 →₀ ℕ) F) hτ
      simp only [MvPolynomial.coeff_coe] at this
      rw [← this, coeff_zero_eq_constantCoeff_apply, map_mul, constantCoeff_compRenameFinOne hi hv hV,
        ← coeff_zero_eq_constantCoeff_apply, MvPolynomial.coeff_coe, hQ, mul_one]
    have hgx : g (P' x) ≠ 0 := by
      intro h; apply h0
      have h' : P' x = 0 := g.injective (by rw [h, map_zero])
      exact (map_eq_zero_iff P' P'.toRingHom.injective).1 h'
    refine ⟨Q * MvPolynomial.C x⁻¹, Nn * MvPolynomial.C x⁻¹, ?_, ?_, ?_⟩
    · rw [cc, map_mul, MvPolynomial.constantCoeff_C, ← cc, hN0, mul_inv_cancel₀ h0]
    · have h1 : compRenameFinOne τ' x⁻¹ * compRenameFinOne τ' x = 1 := by rw [← map_mul, inv_mul_cancel₀ h0, map_one]
      rw [MvPolynomial.coe_mul, MvPolynomial.coe_mul, MvPolynomial.coe_C, ← hτ]
      linear_combination ((Q : MvPowerSeries (Fin 1) K') * C x⁻¹) * h1
    · rw [map_mul, map_mul, MvPolynomial.eval₂Hom_C, ← hg]
      have e1 : g (P' x⁻¹) * g (P' x) = 1 := by rw [← map_mul, ← map_mul, inv_mul_cancel₀ h0, map_one, map_one]
      linear_combination (ev Q * (P' : K' →+* Ω) x⁻¹) * e1
  · refine ⟨MvPolynomial.C (i f), 1, by simp, ?_, ?_⟩
    · rw [MvPolynomial.coe_one, mul_one, MvPolynomial.coe_C, compRenameFinOne_algHom_apply hi hv]
    · rw [map_one, mul_one, MvPolynomial.eval₂Hom_C, hgi]
      rfl
  · by_cases hb : b' = b
    · refine ⟨MvPolynomial.C (v b') * (1 + MvPolynomial.X 0), 1, by simp, ?_, ?_⟩
      · rw [MvPolynomial.coe_one, mul_one, MvPolynomial.coe_mul, MvPolynomial.coe_add, MvPolynomial.coe_one,
          MvPolynomial.coe_C, MvPolynomial.coe_X, compRenameFinOne_apply_variable hi hv, if_pos hb]
      · rw [map_one, mul_one, map_mul, map_add, map_one, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',
          hgv, if_pos hb]
        rfl
    · refine ⟨MvPolynomial.C (v b'), 1, by simp, ?_, ?_⟩
      · rw [MvPolynomial.coe_one, mul_one, MvPolynomial.coe_C, compRenameFinOne_apply_variable hi hv, if_neg hb]
      · rw [map_one, mul_one, MvPolynomial.eval₂Hom_C, hgv, if_neg hb]
        rfl

end
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.TorusGroupLaw

namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussExtensionTransfer
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.OneVariableFamilies Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.TorusGroupLaw
universe u

theorem torusOfVariableIsFamily (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k] : TorusOfVariableIsFamily k := by
  have hG : GaussExtensionProperties k := gaussExtensionProperties_of_gaussBoundRules k (gaussBoundRules k) (powerSeriesMapProperties k) (powerSeriesHomExtensionLaws_of_powerSeriesMapProperties k (powerSeriesMapProperties k))
  intro K K' _ _ _ _ s η η' i v c R₀ S₀ b τ' hV hg hc hR _ hcen hM hfr hSR hi hv
  have hR' : η'.R = ⊤ := ((hG.top hV hg (fun a => (hc a).1)).1).2 hR
  obtain ⟨R₀', hBle, -, hCen', -, -⟩ := exists_least_isLocalSubalgebra_of_isGaussExtension hg hc hR hR' R₀ hcen hM
  have hid : ∀ f, constantCoeff (compRenameFinOne τ' f) = f := constantCoeff_compRenameFinOne hi hv hV
  have hT : compRenameFinOne τ' 1 = C 1 := by rw [map_one, map_one]
  have hfix : IsInvariantUnderUnitPolydisc η' (compRenameFinOne τ') :=
    hG.tor (compRenameFinOne τ') hV hg (fun a => (hc a).1.le) (compRenameFinOne_algHom_apply hi hv) (isUnitMultiple_bot_compRenameFinOne hi hv)
  have hS'B : Algebra.adjoin k (i '' (S₀ : Set K) ∪ Set.range v) ≤
      Algebra.adjoin k (i '' (R₀ : Set K) ∪ Set.range v) :=
    Algebra.adjoin_mono (Set.union_subset_union_left _ (Set.image_mono hSR))
  refine ⟨compRenameFinOne τ', hid, hT, R₀', hCen', ⟨fun f => compExpansion_compRenameFinOne_eq_subst_torusLaw hi hv hV f,
    by rw [η'.one], hfix, isFractionSubalgebra_of_isPureTranscendentalBy i v hV S₀ hfr _ (fun f hf => Algebra.subset_adjoin (Or.inl ⟨f, hf, rfl⟩))
      (fun a => Algebra.subset_adjoin (Or.inr ⟨a, rfl⟩)),
    compRenameFinOne_isCarriedBy_adjoin hi hv hV ((Desingularization.LogResolution.ringExpChar_eq_of_algebra k K').symm ▸ Desingularization.LogResolution.FFiniteCharPos.pos) S₀ R₀' (hS'B.trans hBle)⟩,
    fun R => ⟨(preserves_compRenameFinOne_iff τ' R).1, fun m => (isUnitMultiple_compRenameFinOne_iff τ' R m).1⟩, ?_⟩
  intro Ω _ _ _ N P' L' a l g _ _ _ hgi hgv f ε hε
  obtain ⟨Nn, Q, hQ, hτ, hgq⟩ := exists_mul_eq_polynomial_compRenameFinOne_of_ringEquiv hi hv hV P' a l g hgi hgv f
  refine ⟨Nn, Q, hQ, fun d => ?_, ?_⟩
  · rw [hτ, sub_self, map_zero, toFun_zero hR']; exact hε.le
  · rw [hgq, sub_self, norm_zero]; exact hε.le

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussExtensionTransfer
