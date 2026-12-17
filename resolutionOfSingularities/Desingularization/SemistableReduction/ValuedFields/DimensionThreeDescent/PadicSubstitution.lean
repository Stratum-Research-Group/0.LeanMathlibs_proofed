import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.FramedPullbackData
universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.EndomorphismAlgebraicity
open MvPolynomial Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree

variable {m : ℕ}

theorem substitution_X {R : Type u} [CommRing R] (g : Matrix (Fin m) (Fin m) R) (a : Fin m) :
    substitution g (X a) = ∑ l, C (g a l) * X l := by
  simp [substitution]

theorem substitution_C {R : Type u} [CommRing R] (g : Matrix (Fin m) (Fin m) R) (r : R) :
    substitution g (C r) = C r := by
  simp [substitution]

theorem substitution_substitution {R : Type u} [CommRing R] (g h : Matrix (Fin m) (Fin m) R)
    (F : MvPolynomial (Fin m) R) : substitution g (substitution h F) = substitution (h * g) F := by
  have key : (substitution g).comp (substitution h) = substitution (h * g) := by
    apply MvPolynomial.algHom_ext
    intro a
    simp only [AlgHom.comp_apply, substitution_X, map_sum, map_mul, substitution_C, Matrix.mul_apply]
    simp only [Finset.mul_sum, Finset.sum_mul, ← mul_assoc, ← C_mul]
    exact Finset.sum_comm
  exact DFunLike.congr_fun key F

theorem substitution_one_eval {R : Type u} [CommRing R] (F : MvPolynomial (Fin m) R) :
    substitution (1 : Matrix (Fin m) (Fin m) R) F = F := by
  have key : substitution (1 : Matrix (Fin m) (Fin m) R) = AlgHom.id R _ := by
    apply MvPolynomial.algHom_ext
    intro a
    simp [substitution_X, Matrix.one_apply, apply_ite C]
  rw [key]
  rfl

theorem substitution_injective {R : Type u} [Field R] {τ : Matrix (Fin m) (Fin m) R} (hτ : IsUpperTriangular τ) :
    Function.Injective (substitution τ) := by
  have hbt : τ.BlockTriangular OrderDual.toDual := by
    intro i j h
    exact hτ.2 i j (OrderDual.toDual_lt_toDual.mp h)
  have hdet : τ.det = 1 := by
    rw [Matrix.det_of_lowerTriangular τ hbt]
    simp [hτ.1]
  have hinv : τ * τ⁻¹ = 1 := Matrix.mul_nonsing_inv τ (by rw [hdet]; exact isUnit_one)
  intro F F' h
  have h2 := congrArg (substitution τ⁻¹) h
  rwa [substitution_substitution, substitution_substitution, hinv, substitution_one_eval, substitution_one_eval] at h2

theorem map_substitution {R S : Type u} [CommRing R] [CommRing S] (ψ : R →+* S)
    (g : Matrix (Fin m) (Fin m) R) (F : MvPolynomial (Fin m) R) :
    map ψ (substitution g F) = substitution (g.map ψ) (map ψ F) := by
  have key : (map ψ).comp (substitution g).toRingHom = (substitution (g.map ψ)).toRingHom.comp (map ψ) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [substitution_C]
    · intro a
      simp [substitution_X, map_sum]
  exact RingHom.congr_fun key F

theorem tensorMap_smul {R S : Type u} [CommRing R] [CommRing S] (ψ : R →+* S) (a : R)
    (p : MvPolynomial (Fin m) R) : map ψ (a • p) = ψ a • map ψ p := by
  rw [smul_eq_C_mul, smul_eq_C_mul, map_mul, map_C]

noncomputable def padicField {K R : Type u} [Field K] [CommRing R] (c : K →+* R)
    (W : MvPolynomial (Fin m) R) (pr : (Fin m →₀ ℕ) → MvPolynomial (Fin m) K)
    (β : Fin m →₀ ℕ) : R :=
  W.coeff β - ∑ γ ∈ W.support, W.coeff γ * c ((pr γ).coeff β)

theorem eval_padic {K R E : Type u} [Field K] [CommRing R] [CommRing E] (c : K →+* R)
    (W : MvPolynomial (Fin m) R) (pr : (Fin m →₀ ℕ) → MvPolynomial (Fin m) K)
    (β : Fin m →₀ ℕ) (ψ : R →+* E) :
    ψ (padicField c W pr β) = (map ψ W).coeff β -
      ∑ γ ∈ W.support, (map ψ W).coeff γ * (ψ.comp c) ((pr γ).coeff β) := by
  simp [padicField, coeff_map]

theorem exists_lift_of_norm_lt {K R E : Type u} [Field K] [CommRing R] [CommRing E] (c : K →+* R)
    (W : MvPolynomial (Fin m) R) (pr : (Fin m →₀ ℕ) → MvPolynomial (Fin m) K) (ψ : R →+* E)
    (h : ∀ β ∈ W.support ∪ W.support.biUnion (fun γ => (pr γ).support),
      ψ (padicField c W pr β) = 0) :
    map ψ W = ∑ γ ∈ W.support, (map ψ W).coeff γ • map (ψ.comp c) (pr γ) := by
  ext β
  rw [coeff_sum]
  simp only [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
  by_cases hβ : β ∈ W.support ∪ W.support.biUnion (fun γ => (pr γ).support)
  · have hq := h β hβ
    rw [eval_padic, sub_eq_zero] at hq
    rw [hq]
    simp [coeff_map]
  · simp only [Finset.mem_union, Finset.mem_biUnion, not_or, not_exists, not_and] at hβ
    have h1 : W.coeff β = 0 := by simpa using hβ.1
    rw [coeff_map, h1, map_zero]
    symm
    apply Finset.sum_eq_zero
    intro γ hγ
    have h2 : (pr γ).coeff β = 0 := by simpa using hβ.2 γ hγ
    simp [coeff_map, h2]

theorem exists_lift_of_bounded {K R E : Type u} [Field K] [CommRing R] [CommRing E] (c : K →+* R)
    (W : MvPolynomial (Fin m) R) (pr : (Fin m →₀ ℕ) → MvPolynomial (Fin m) K) (ψ : R →+* E)
    (h : map ψ W = ∑ γ ∈ W.support, (map ψ W).coeff γ • map (ψ.comp c) (pr γ))
    (β : Fin m →₀ ℕ) : ψ (padicField c W pr β) = 0 := by
  rw [eval_padic, sub_eq_zero]
  conv_lhs => rw [h]
  rw [coeff_sum]
  simp only [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, coeff_map]

theorem sum_support_map {R E : Type u} [CommRing R] [CommRing E] (W : MvPolynomial (Fin m) R)
    (ψ : R →+* E) :
    map ψ W = ∑ γ ∈ W.support, monomial γ ((map ψ W).coeff γ) := by
  ext β
  rw [coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with hβ
  · rfl
  · have h0 : W.coeff β = 0 := by simpa using hβ
    simp [coeff_map, h0]

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.EndomorphismAlgebraicity
