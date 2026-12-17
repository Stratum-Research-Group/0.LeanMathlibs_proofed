import Desingularization.LogResolution.IsometricExtensions.SeparatingBasisOfPowMem
import Desingularization.LogResolution.IsometricExtensions.VanishingOnPBasis
open MvPowerSeries
universe u
namespace Desingularization.LogResolution.FiberSystems.GenericTaylorMap
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

lemma coeff_single_one_mul {σ R : Type*} [CommRing R] (b : σ) (f g : MvPowerSeries σ R) :
    coeff (Finsupp.single b 1) (f * g) =
      constantCoeff f * coeff (Finsupp.single b 1) g + coeff (Finsupp.single b 1) f * constantCoeff g := by
  classical
  rw [coeff_mul, Finsupp.antidiagonal_single, Finset.sum_map]
  rw [show Finset.HasAntidiagonal.antidiagonal (1 : ℕ) = {(0, 1), (1, 0)} from rfl]
  rw [Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [Function.Embedding.coe_prodMap, Prod.map, Function.Embedding.coeFn_mk, Finsupp.single_zero]
  rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply]

section
variable (k : Type u) [Field k] {L : Type u} [Field L] [Algebra k L] {P : Type u} [Field P]

structure IsDerivationAlong (η : L →+* P) (Δ : L → P) : Prop where
  add : ∀ x y, Δ (x + y) = Δ x + Δ y
  mul : ∀ x y, Δ (x * y) = η x * Δ y + η y * Δ x
  alg : ∀ c : k, Δ (algebraMap k L c) = 0

variable {k}

lemma IsDerivationAlong.eq_zero_of_isSeparatingBasis (p : ℕ) [Fact p.Prime] [CharP k p] {η : L →+* P} {Δ : L → P}
    (h : IsDerivationAlong k η Δ) {n : ℕ} (y : Fin n → L)
    (hy : IsSeparatingBasis k y) (h0 : ∀ i, Δ (y i) = 0) (x : L) : Δ x = 0 := by
  have : CharP L p := charP_of_injective_algebraMap (algebraMap k L).injective p
  exact Desingularization.LogResolution.FiberSystems.PBasisVanishing.eq_zero_of_eq_zero_on_isPBasis p η Δ h.add h.mul y hy h0 x

end
section
variable {k : Type u} [Field k] {p : ℕ}

lemma coeff_single_one_C {σ R : Type*} [CommRing R] (b : σ) (c : R) :
    coeff (Finsupp.single b 1) (C c : MvPowerSeries σ R) = 0 := by
  classical
  rw [coeff_C, if_neg]
  intro h
  have := congrArg (fun J => J b) h
  simp at this

theorem det_linear_base_block_ne_zero [Fact p.Prime] [CharP k p] (hT : TaylorMapBound k p) {K P : Type u} [Field K] [Algebra k K] [NormedField P]
    [Algebra k P] {n j : ℕ} (hj : j ≤ n) (t : Fin n → K) (ht : IsSeparatingBasis k t)
    (M : IntermediateField k K) (hb : ∀ m : Fin j, t (Fin.castLE hj m) ∈ M) (η : K →ₐ[k] P)
    (Φ : M →ₐ[k] MvPowerSeries (Fin n) P) (hc : ∀ h, constantCoeff (Φ h) = η h)
    (t' : Fin n → M) (ht' : IsSeparatingBasis k t') (hlin : jacobianAtOrigin (fun a => Φ (t' a)) ≠ 0)
    (hoff : ∀ (m : Fin j) (b : Fin n), j ≤ (b : ℕ) →
      coeff (Finsupp.single b 1) (Φ ⟨t (Fin.castLE hj m), hb m⟩) = 0) :
    (Matrix.of fun m b : Fin j =>
      coeff (Finsupp.single (Fin.castLE hj b) 1) (Φ ⟨t (Fin.castLE hj m), hb m⟩)).det ≠ 0 := by
  classical
  obtain ⟨T, hT0, hT1, -⟩ := hT K n t ht
  set ηM : M →+* P := ((η.comp M.val : M →ₐ[k] P) : M →+* P) with hηM
  set D : Fin n → M → P := fun b h => coeff (Finsupp.single b 1) (Φ h) with hD
  set A : Matrix (Fin n) (Fin n) P := Matrix.of fun a b => D b (t' a) with hA
  have hAd : IsUnit A.det := isUnit_iff_ne_zero.2 hlin
  have hDer : ∀ b, IsDerivationAlong k ηM (D b) := by
    intro b
    refine ⟨fun x y => by simp [hD], fun x y => ?_, fun c => ?_⟩
    · simp only [hD, map_mul, coeff_single_one_mul, hc, hηM]
      simp only [AlgHom.coe_comp, Function.comp_apply, IntermediateField.coe_val, RingHom.coe_coe]
      ring
    · simp only [hD, AlgHom.commutes, MvPowerSeries.algebraMap_apply]
      exact coeff_single_one_C _ _
  have key : ∀ m0 : Fin j, ∃ e : Fin n → P, ∀ m : Fin j,
      ∑ b, e b * D b ⟨t (Fin.castLE hj m), hb m⟩ = if m = m0 then 1 else 0 := by
    intro m0
    set δ : M → P := fun h => η (coeff (Finsupp.single (Fin.castLE hj m0) 1) (T (h : K))) with hδ
    have hδD : IsDerivationAlong k ηM δ := by
      refine ⟨fun x y => by simp [hδ], fun x y => ?_, fun c => ?_⟩
      · simp only [hδ, IntermediateField.coe_mul, map_mul, coeff_single_one_mul, hT0, hηM]
        simp only [AlgHom.coe_comp, Function.comp_apply, IntermediateField.coe_val, RingHom.coe_coe,
          map_add, map_mul]
        ring
      · simp only [hδ, IntermediateField.coe_algebraMap_apply, AlgHom.commutes,
          MvPowerSeries.algebraMap_apply]
        rw [coeff_single_one_C, map_zero]
    set r : Fin n → P := fun a => δ (t' a) with hr
    set e : Fin n → P := A⁻¹.mulVec r with he
    have hAe : A.mulVec e = r := by
      rw [he, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hAd, Matrix.one_mulVec]
    have hΔ : IsDerivationAlong k ηM (fun h => δ h - ∑ b, e b * D b h) := by
      refine ⟨fun x y => ?_, fun x y => ?_, fun c => ?_⟩
      · simp only [hδD.add, (hDer _).add, mul_add, Finset.sum_add_distrib]; ring
      · simp only [hδD.mul, (hDer _).mul, mul_add, Finset.sum_add_distrib, mul_sub, Finset.mul_sum]
        have h1 : ∑ i, e i * (ηM x * D i y) = ∑ i, ηM x * (e i * D i y) :=
          Finset.sum_congr rfl fun i _ => by ring
        have h2 : ∑ i, e i * (ηM y * D i x) = ∑ i, ηM y * (e i * D i x) :=
          Finset.sum_congr rfl fun i _ => by ring
        rw [h1, h2]; ring
      · simp only [hδD.alg, (hDer _).alg, mul_zero, Finset.sum_const_zero, sub_zero]
    refine ⟨e, fun m => ?_⟩
    have hz := hΔ.eq_zero_of_isSeparatingBasis p t' ht' (fun a => by
      have := congrFun hAe a
      simp only [Matrix.mulVec, dotProduct, hA, Matrix.of_apply] at this
      simp only [hr] at this
      rw [← this]
      simp only [mul_comm, sub_self]) ⟨t (Fin.castLE hj m), hb m⟩
    rw [sub_eq_zero] at hz
    rw [← hz]
    have hcoef : coeff (Finsupp.single (Fin.castLE hj m0) 1) (T (t (Fin.castLE hj m))) =
        if m = m0 then 1 else 0 := by
      rw [hT1, map_add, coeff_single_one_C, zero_add, coeff_X]
      by_cases hm : m = m0
      · subst hm; simp
      · rw [if_neg hm, if_neg]
        intro h
        exact hm (Fin.castLE_injective hj (Finsupp.single_left_injective one_ne_zero h)).symm
    simp only [hδ]
    rw [hcoef]
    split_ifs <;> simp
  choose E hE using key
  set N := Matrix.of fun m b : Fin j =>
      coeff (Finsupp.single (Fin.castLE hj b) 1) (Φ ⟨t (Fin.castLE hj m), hb m⟩) with hN
  have hNE : N * Matrix.of (fun b m0 : Fin j => E m0 (Fin.castLE hj b)) = 1 := by
    ext m m0
    rw [Matrix.mul_apply, Matrix.one_apply, ← hE m0 m]
    simp only [hN, Matrix.of_apply]
    refine Fintype.sum_of_injective (Fin.castLE hj) (Fin.castLE_injective hj) _ _ ?_ ?_
    · intro b hbr
      have : j ≤ (b : ℕ) := by
        by_contra h
        exact hbr ⟨⟨b, by omega⟩, rfl⟩
      simp only [hD]
      rw [hoff m b this, mul_zero]
    · intro b; simp only [hD]; ring
  intro h0
  have := congrArg Matrix.det hNE
  rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this
  exact zero_ne_one this

end
end Desingularization.LogResolution.FiberSystems.GenericTaylorMap
