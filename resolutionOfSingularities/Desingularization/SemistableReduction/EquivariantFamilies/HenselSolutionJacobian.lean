import Desingularization.SemistableReduction.EquivariantFamilies.TaylorRemainderBounds

open MvPolynomial
open scoped NNReal

namespace Desingularization.SemistableReduction.EquivariantActions.LetterComposition
open Desingularization.HenselianFunctions Desingularization.HenselianFunctions.IsHenselianFunction

universe u
variable {A : Type u} [CommRing A] {F : Type u} [NormedField F] [IsUltrametricDist F]

theorem norm_apply_det_jacobian_approxRoot_eq_one {I : Ideal A} (p : Desingularization.HenselianFunctions.SquareSystemWithApproxRoot A I) (π : A →+* F) (hπ : Desingularization.HenselianFunctions.IsAdmissible I π) :
    ‖π (Desingularization.HenselianFunctions.jacobian p.G p.y₀).det‖ = 1 := by
  obtain ⟨u, hu⟩ := p.hJ
  have h1 := hπ.2 _ hu
  have h2 : ‖π u * π (Desingularization.HenselianFunctions.jacobian p.G p.y₀).det‖ = 1 := Desingularization.HenselianFunctions.IsHenselianFunction.norm_eq_one_of_norm_sub_one_lt_one (by simpa using h1)
  rw [norm_mul] at h2
  refine le_antisymm (hπ.1 _) ?_
  calc (1 : ℝ) = ‖π u‖ * ‖π (Desingularization.HenselianFunctions.jacobian p.G p.y₀).det‖ := h2.symm
    _ ≤ 1 * ‖π (Desingularization.HenselianFunctions.jacobian p.G p.y₀).det‖ := mul_le_mul_of_nonneg_right (hπ.1 _) (norm_nonneg _)
    _ = _ := one_mul _

theorem norm_det_jacobian_eq_one_of_isHenselSolution {I : Ideal A} (p : Desingularization.HenselianFunctions.SquareSystemWithApproxRoot A I) (π : A →+* F) (hπ : Desingularization.HenselianFunctions.IsAdmissible I π) (y : Fin p.m → F)
    (hy : p.IsHenselSolution π y) : ‖(Matrix.of fun i j => eval₂ π y (pderiv j (p.G i))).det‖ = 1 := by
  let D : Matrix (Fin p.m) (Fin p.m) (MvPolynomial (Fin p.m) A) := Matrix.of fun i j => pderiv j (p.G i)
  have e1 : (Matrix.of fun i j => eval₂ π y (pderiv j (p.G i))).det = eval₂Hom π y D.det := by
    rw [RingHom.map_det]; rfl
  have e2 : π (Desingularization.HenselianFunctions.jacobian p.G p.y₀).det = eval₂ π (fun i => π (p.y₀ i)) D.det := by
    rw [Desingularization.HenselianFunctions.IsHenselianFunction.eval₂_map_eq_aeval]
    congr 1
    rw [← AlgHom.coe_toRingHom, RingHom.map_det]; rfl
  obtain ⟨-, h3⟩ := Desingularization.HenselianFunctions.IsHenselianFunction.norm_eval₂_le_one_and_sub_lt_one π hπ.1 y (fun i => π (p.y₀ i)) (Desingularization.HenselianFunctions.IsHenselianFunction.norm_le_one_of_isHenselSolution hπ hy) (fun _ => hπ.1 _)
    hy.2 D.det
  rw [← e2] at h3
  rw [e1, coe_eval₂Hom, norm_eq_of_norm_sub_lt (h3.trans_le (norm_apply_det_jacobian_approxRoot_eq_one p π hπ).ge),
    norm_apply_det_jacobian_approxRoot_eq_one p π hπ]

theorem norm_sub_le_of_isHenselSolution {I : Ideal A} (p : Desingularization.HenselianFunctions.SquareSystemWithApproxRoot A I) (π π' : A →+* F) (hπ : Desingularization.HenselianFunctions.IsAdmissible I π) (hπ' : Desingularization.HenselianFunctions.IsAdmissible I π')
    {θ : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ < 1) (hd : ∀ a, ‖π' a - π a‖ ≤ θ) (y y' : Fin p.m → F)
    (hy : p.IsHenselSolution π y) (hy' : p.IsHenselSolution π' y') (i : Fin p.m) : ‖y' i - y i‖ ≤ θ := by
  by_contra hc
  push Not at hc
  obtain ⟨i₁, -, hmax⟩ := Finset.exists_max_image Finset.univ (fun j => ‖y' j - y j‖)
    ⟨i, Finset.mem_univ _⟩
  set r := ‖y' i₁ - y i₁‖ with hr
  have hri : θ < r := hc.trans_le (hmax i (Finset.mem_univ _))
  have hr0 : 0 ≤ r := norm_nonneg _
  have hr1 : r < 1 := by
    have e : y' i₁ - y i₁ = (y' i₁ - π' (p.y₀ i₁)) + (π' (p.y₀ i₁) - π (p.y₀ i₁)) +
        (π (p.y₀ i₁) - y i₁) := by ring
    rw [hr, e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt
      ((IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (hy'.2 i₁) ((hd _).trans_lt hθ1))) ?_)
    rw [norm_sub_rev]; exact hy.2 i₁
  have hδ : ∀ j, ‖(y' - y) j‖ ≤ r := fun j => hmax j (Finset.mem_univ _)
  have hyb := Desingularization.HenselianFunctions.IsHenselianFunction.norm_le_one_of_isHenselSolution hπ hy
  have hy'b := Desingularization.HenselianFunctions.IsHenselianFunction.norm_le_one_of_isHenselSolution hπ' hy'
  have ht0 : 0 ≤ max θ (r * r) := le_max_of_le_left hθ
  have key : ∀ j, ‖(Matrix.of fun i j => eval₂ π y (pderiv j (p.G i))).mulVec (y' - y) j‖ ≤
      max θ (r * r) := by
    intro j
    obtain ⟨n, hn, e⟩ := exists_taylor_remainder_norm_le π hπ.1 y (y' - y) hyb hr0 hr1.le hδ (p.G j)
    rw [add_sub_cancel, hy.1 j, zero_add] at e
    have h3 : ‖eval₂ π y' (p.G j)‖ ≤ θ := by
      have := norm_eval₂_sub_le π' π hπ'.1 y' y' hy'b hy'b (fun a => by rw [norm_sub_rev]; exact hd a)
        (fun _ => by simpa using hθ) (p.G j)
      rwa [hy'.1 j, sub_zero] at this
    have h4 : ‖∑ l, n l * (y' - y) l‖ ≤ r * r := norm_sum_le_of_forall_le _ _ (mul_nonneg hr0 hr0)
      fun l _ => by rw [norm_mul]; exact mul_le_mul (hn l) (hδ l) (norm_nonneg _) hr0
    have e2 : (Matrix.of fun i j => eval₂ π y (pderiv j (p.G i))).mulVec (y' - y) j =
        eval₂ π y' (p.G j) - ∑ l, n l * (y' - y) l := by
      rw [e, Matrix.mulVec, dotProduct]
      simp only [Matrix.of_apply, add_mul, Finset.sum_add_distrib]; ring
    rw [e2, sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max h3 ?_)
    rwa [norm_neg]
  have hM : ∀ i j, ‖(Matrix.of fun i j => eval₂ π y (pderiv j (p.G i))) i j‖ ≤ 1 :=
    fun i j => Desingularization.HenselianFunctions.Overconvergence.norm_eval₂_le_one π hπ.1 y hyb _
  have := norm_le_of_norm_mulVec_le _ hM (norm_det_jacobian_eq_one_of_isHenselSolution p π hπ y hy) (y' - y) ht0 key i₁
  have hlt : max θ (r * r) < r := max_lt hri (mul_lt_of_lt_one_left (hθ.trans_lt hri) hr1)
  exact absurd this (not_le.2 (hr ▸ hlt))

theorem norm_sub_le_of_isHenselianFunctionWithResidue [CompleteSpace F] {I : Ideal A} {f : (A →+* F) → F} {a : A} (hf : Desingularization.HenselianFunctions.IsHenselianFunctionWithResidue I f a)
    (π π' : A →+* F) (hπ : Desingularization.HenselianFunctions.IsAdmissible I π) (hπ' : Desingularization.HenselianFunctions.IsAdmissible I π') {θ : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ < 1)
    (hd : ∀ a, ‖π' a - π a‖ ≤ θ) : ‖f π' - f π‖ ≤ θ := by
  obtain ⟨p, z, -, hz⟩ := hf
  obtain ⟨y, hy, -⟩ := Desingularization.HenselianFunctions.IsHenselianFunction.existsUnique_isHenselSolution p π hπ
  obtain ⟨y', hy', -⟩ := Desingularization.HenselianFunctions.IsHenselianFunction.existsUnique_isHenselSolution p π' hπ'
  rw [hz π hπ y hy, hz π' hπ' y' hy']
  exact norm_eval₂_sub_le π π' hπ.1 y y' (Desingularization.HenselianFunctions.IsHenselianFunction.norm_le_one_of_isHenselSolution hπ hy) (Desingularization.HenselianFunctions.IsHenselianFunction.norm_le_one_of_isHenselSolution hπ' hy') hd
    (norm_sub_le_of_isHenselSolution p π π' hπ hπ' hθ hθ1 hd y y' hy hy') z

theorem isHenselianFunctionWithResidue_apply_comp_isometry [CompleteSpace F] {I : Ideal A} {f : (A →+* F) → F} {a : A} (hf : Desingularization.HenselianFunctions.IsHenselianFunctionWithResidue I f a)
    (σ : F →+* F) (hσ : ∀ z, ‖σ z‖ = ‖z‖) (π : A →+* F) (hπ : Desingularization.HenselianFunctions.IsAdmissible I π) :
    f (σ.comp π) = σ (f π) := by
  obtain ⟨p, z, -, hz⟩ := hf
  obtain ⟨y, hy, -⟩ := Desingularization.HenselianFunctions.IsHenselianFunction.existsUnique_isHenselSolution p π hπ
  have hπ' : Desingularization.HenselianFunctions.IsAdmissible I (σ.comp π) :=
    ⟨fun a => by simpa [hσ] using hπ.1 a, fun a ha => by simpa [hσ] using hπ.2 a ha⟩
  have hy' : p.IsHenselSolution (σ.comp π) (σ ∘ y) := by
    refine ⟨fun i => ?_, fun i => ?_⟩
    · rw [← eval₂_comp_left, hy.1 i, map_zero]
    · rw [Function.comp_apply, RingHom.comp_apply, ← map_sub, hσ]; exact hy.2 i
  rw [hz _ hπ' _ hy', hz π hπ y hy, eval₂_comp_left]

end Desingularization.SemistableReduction.EquivariantActions.LetterComposition
