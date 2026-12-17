import Desingularization.LogResolution.OrthonormalPBasis.PBasisMonomials
import Desingularization.LogResolution.OrthonormalPBasis.UnitBallPoints
open Finset MvPolynomial Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.AnisotropicDescent

lemma eq_zero_of_sum_eq_zero_of_isAnisotropicPrincipalPart {p : ℕ} [Fact p.Prime] {κ F : Type u} [Field κ] [Field F] [CharP κ p]
    (ψ : κ →+* F) {j e r : ℕ} {u : Fin j → κ} (hu : Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames.IsPBasis p u) (v : Fin e → F)
    (hF : Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames.IsPBasis p (Sum.elim (fun s => ψ (u s)) v)) (d : Fin r → ℕ) (α : Fin r → ℕ → κ)
    (ha : IsAnisotropicPrincipalPart p d α) (x : Fin r → F) (hx : ∑ l, ψ (α l (d l)) * x l ^ p ^ d l = 0) : x = 0 := by
  classical
  have : CharP F p := charP_of_injective_ringHom ψ.injective p
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let N : F → ℝ := fun x => if x = 0 then 0 else 1
  have hN1 : ∀ x, N x ≤ 1 := fun x => by simp only [N]; split_ifs <;> norm_num
  have hN0 : ∀ x, 0 ≤ N x := fun x => by simp only [N]; split_ifs <;> norm_num
  have hN : IsUltrametricAbsValue N := by
    refine ⟨hN0, by simp [N], by simp [N], fun x y => ?_, fun x y => ?_⟩
    · by_cases hxy : x + y = 0
      · simp only [N, if_pos hxy]; exact le_max_of_le_left (hN0 x)
      · by_cases hx : x = 0
        · subst hx; simp
        · simp only [N, if_neg hxy, if_neg hx]; exact le_max_left _ _
    · by_cases hx : x = 0
      · simp [N, hx]
      by_cases hy : y = 0
      · simp [N, hy]
      simp [N, hx, hy]
  have hon : ∀ (a : (Fin j ⊕ Fin e → Fin p) → F) Q,
      N (a Q) ^ p ≤ N (∑ Q', pBasisMonomial (Sum.elim (fun s => ψ (u s)) v) Q' * a Q' ^ p) := by
    intro a Q
    by_cases hs : ∑ Q', pBasisMonomial (Sum.elim (fun s => ψ (u s)) v) Q' * a Q' ^ p = 0
    · have h0 := eq_zero_of_sum_pBasisMonomial_mul_pow_eq_zero hF a hs
      simp [N, h0, zero_pow (NeZero.ne p)]
    · simp only [N, if_neg hs]
      exact pow_le_one₀ (hN0 _) (hN1 _)
  have hNormPowLe := pow_pow_le_of_isAnisotropicSystem ψ hN (fun c => hN1 _) hu v (fun x => (hF x).exists) hon (fun s => hN1 _)
    (∑ l, d l) (Fin r) Unit d (fun l _ => α l (d l))
    (fun l => single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ l))
    (fun x hx => ha x (hx ())) x 0 le_rfl (fun _ => by rw [hx]; simp [N])
  funext l
  by_contra hl
  have hl' : x l ≠ 0 := hl
  have h1 := hNormPowLe l
  simp only [N, if_neg hl', one_pow] at h1
  norm_num at h1

lemma isLowerUnitriangular_mul {R : Type u} [CommRing R] {m : ℕ} (g h : Matrix (Fin m) (Fin m) R) (hg : IsLowerUnitriangular g)
    (hh : IsLowerUnitriangular h) : IsLowerUnitriangular (g * h) := by
  refine ⟨fun a => ?_, fun a l hal => ?_⟩
  · rw [Matrix.mul_apply, sum_eq_single a]
    · rw [hg.1, hh.1, one_mul]
    · intro k _ hk
      rcases lt_or_gt_of_ne hk with hk | hk
      · rw [hh.2 k a hk, mul_zero]
      · rw [hg.2 a k hk, zero_mul]
    · simp
  · rw [Matrix.mul_apply]
    refine sum_eq_zero fun k _ => ?_
    by_cases hak : a < k
    · rw [hg.2 a k hak, zero_mul]
    · rw [hh.2 k l (lt_of_le_of_lt (not_lt.mp hak) hal), mul_zero]

lemma isLowerUnitriangular_inv {K : Type u} [Field K] {m : ℕ} (g : Matrix (Fin m) (Fin m) K) (hg : IsLowerUnitriangular g) :
    IsLowerUnitriangular g⁻¹ ∧ g * g⁻¹ = 1 ∧ g⁻¹ * g = 1 := by
  have hdet : IsUnit g.det := by rw [det_eq_one_of_isLowerUnitriangular g hg]; exact isUnit_one
  have h1 : g * g⁻¹ = 1 := Matrix.mul_nonsing_inv g hdet
  have h2 : g⁻¹ * g = 1 := Matrix.nonsing_inv_mul g hdet
  let _ := Matrix.invertibleOfIsUnitDet g hdet
  have hbt : Matrix.BlockTriangular g OrderDual.toDual := fun i j hij => hg.2 i j hij
  have hbt' := Matrix.blockTriangular_inv_of_blockTriangular hbt
  have hlow : ∀ a l, a < l → g⁻¹ a l = 0 := fun a l hal => hbt' hal
  refine ⟨⟨fun a => ?_, hlow⟩, h1, h2⟩
  have h3 := congrFun (congrFun h1 a) a
  rw [Matrix.mul_apply, sum_eq_single a, hg.1, one_mul] at h3
  · simpa using h3
  · intro k _ hk
    rcases lt_or_gt_of_ne hk with hk | hk
    · rw [hlow k a hk, mul_zero]
    · rw [hg.2 a k hk, zero_mul]
  · simp

lemma isLowerUnitriangular_map {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) {m : ℕ}
    (g : Matrix (Fin m) (Fin m) R) (hg : IsLowerUnitriangular g) : IsLowerUnitriangular (g.map f) :=
  ⟨fun a => by simp [hg.1 a], fun a l hal => by simp [hg.2 a l hal]⟩

lemma linearSubst_one {R : Type u} [CommRing R] {m : ℕ} : linearSubst (1 : Matrix (Fin m) (Fin m) R) = AlgHom.id R _ := by
  apply MvPolynomial.algHom_ext
  intro a
  simp [linearSubst, Matrix.one_apply]

lemma map_linearSubst {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) {m : ℕ}
    (g : Matrix (Fin m) (Fin m) R) (G : MvPolynomial (Fin m) R) :
    MvPolynomial.map f (linearSubst g G) = linearSubst (g.map f) (MvPolynomial.map f G) := by
  induction G using MvPolynomial.induction_on with
  | C a => simp [linearSubst]
  | add G H hG hH => simp [hG, hH]
  | mul_X G i hG =>
    simp only [map_mul, hG]
    simp [linearSubst, map_sum]

lemma spanMap_image_map {κ κ' R : Type u} [CommRing κ] [CommRing κ'] [CommRing R] (φ : κ →+* κ')
    (ψ : κ' →+* R) {m : ℕ} (J : Set (MvPolynomial (Fin m) κ)) :
    spanMap ψ (MvPolynomial.map φ '' J) = spanMap (ψ.comp φ) J := by
  unfold WoundFrames.spanMap
  congr 1
  rw [Set.image_image]
  simp [MvPolynomial.map_map]

end Desingularization.LogResolution.AdditivePolynomials.AnisotropicDescent
