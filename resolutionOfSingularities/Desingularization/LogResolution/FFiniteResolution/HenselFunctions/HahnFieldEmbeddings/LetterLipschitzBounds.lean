import Desingularization.LogResolution.HahnFieldEmbeddings.PolynomialNormEstimates
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.HenselSolution
open MvPolynomial
open scoped NNReal

namespace Desingularization.LogResolution.AdditiveWords.LetterComposition
open Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.HenselianFunctions.IsHenselianFunction Desingularization.LogResolution.AdditiveWords.EvalNormBounds

universe u

section
variable {A : Type u} [CommRing A] {F : Type u} [NormedField F] [IsUltrametricDist F]

theorem norm_map_det_jacobian_approxRoot_eq_one {I : Ideal A} (p : Desingularization.HenselianFunctions.SquareSystemWithApproxRoot A I) (π : A →+* F) (hπ : Desingularization.HenselianFunctions.IsAdmissible I π) :
    ‖π (Desingularization.HenselianFunctions.jacobian p.G p.y₀).det‖ = 1 := by
  obtain ⟨u, hu⟩ := p.hJ
  have h1 := hπ.2 _ hu
  have h2 : ‖π u * π (Desingularization.HenselianFunctions.jacobian p.G p.y₀).det‖ = 1 := Desingularization.HenselianFunctions.IsHenselianFunction.norm_eq_one_of_norm_sub_one_lt_one (by simpa using h1)
  rw [norm_mul] at h2
  refine le_antisymm (hπ.1 _) ?_
  calc (1 : ℝ) = ‖π u‖ * ‖π (Desingularization.HenselianFunctions.jacobian p.G p.y₀).det‖ := h2.symm
    _ ≤ 1 * ‖π (Desingularization.HenselianFunctions.jacobian p.G p.y₀).det‖ := mul_le_mul_of_nonneg_right (hπ.1 _) (norm_nonneg _)
    _ = _ := one_mul _

theorem norm_det_jacobian_eval_eq_one_of_isHenselSolution {I : Ideal A} (p : Desingularization.HenselianFunctions.SquareSystemWithApproxRoot A I) (π : A →+* F) (hπ : Desingularization.HenselianFunctions.IsAdmissible I π) (y : Fin p.m → F)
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
  rw [e1, coe_eval₂Hom, norm_eq_of_norm_sub_lt (h3.trans_le (norm_map_det_jacobian_approxRoot_eq_one p π hπ).ge),
    norm_map_det_jacobian_approxRoot_eq_one p π hπ]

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
    obtain ⟨n, hn, e⟩ := exists_eval₂_add_eq_taylor π hπ.1 y (y' - y) hyb hr0 hr1.le hδ (p.G j)
    rw [add_sub_cancel, hy.1 j, zero_add] at e
    have h3 : ‖eval₂ π y' (p.G j)‖ ≤ θ := by
      have := norm_eval₂_sub_eval₂_le π' π hπ'.1 y' y' hy'b hy'b (fun a => by rw [norm_sub_rev]; exact hd a)
        (fun _ => by simpa using hθ) (p.G j)
      rwa [hy'.1 j, sub_zero] at this
    have h4 : ‖∑ l, n l * (y' - y) l‖ ≤ r * r := norm_sum_le_of_forall_norm_le _ _ (mul_nonneg hr0 hr0)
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
  have := norm_le_of_norm_mulVec_le _ hM (norm_det_jacobian_eval_eq_one_of_isHenselSolution p π hπ y hy) (y' - y) ht0 key i₁
  have hlt : max θ (r * r) < r := max_lt hri (mul_lt_of_lt_one_left (hθ.trans_lt hri) hr1)
  exact absurd this (not_le.2 (hr ▸ hlt))

theorem norm_sub_le_of_isHenselianFunctionWithResidue [CompleteSpace F] {I : Ideal A} {f : (A →+* F) → F} {a : A} (hf : Desingularization.HenselianFunctions.IsHenselianFunctionWithResidue I f a)
    (π π' : A →+* F) (hπ : Desingularization.HenselianFunctions.IsAdmissible I π) (hπ' : Desingularization.HenselianFunctions.IsAdmissible I π') {θ : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ < 1)
    (hd : ∀ a, ‖π' a - π a‖ ≤ θ) : ‖f π' - f π‖ ≤ θ := by
  obtain ⟨p, z, -, hz⟩ := hf
  obtain ⟨y, hy, -⟩ := Desingularization.HenselianFunctions.IsHenselianFunction.existsUnique_isHenselSolution p π hπ
  obtain ⟨y', hy', -⟩ := Desingularization.HenselianFunctions.IsHenselianFunction.existsUnique_isHenselSolution p π' hπ'
  rw [hz π hπ y hy, hz π' hπ' y' hy']
  exact norm_eval₂_sub_eval₂_le π π' hπ.1 y y' (Desingularization.HenselianFunctions.IsHenselianFunction.norm_le_one_of_isHenselSolution hπ hy) (Desingularization.HenselianFunctions.IsHenselianFunction.norm_le_one_of_isHenselSolution hπ' hy') hd
    (norm_sub_le_of_isHenselSolution p π π' hπ hπ' hθ hθ1 hd y y' hy hy') z

end

section
open Desingularization.LogResolution.FFiniteRings.SharpClosureProperties Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.UniqueSolutionOnBall
variable {κ : Type u} [Field κ] {A : Type u} [CommRing A] [Algebra κ A] {I : Ideal A}
  {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F]

theorem norm_seriesValue_sub_le (P : HenselianFunctions.ImplicitPresentation κ I) (π π' : A →+* F) (hπ : ∀ a, ‖π a‖ ≤ 1) (hπ' : ∀ a, ‖π' a‖ ≤ 1)
    {θ : ℝ} (hθ : 0 ≤ θ) (hd : ∀ a, ‖π' a - π a‖ ≤ θ) (w : Fin P.m → F) {R : ℝ} (hR0 : 0 < R) (hR1 : R < 1)
    (hw : ∀ l i, ‖w (P.arg l i)‖ ≤ R) (l : Fin P.r) : ‖P.seriesValue π' w l - P.seriesValue π w l‖ ≤ θ := by
  have hb : ∀ (ρ : A →+* F), (∀ a, ‖ρ a‖ ≤ 1) → ∀ d : Fin (P.n l) →₀ ℕ,
      ‖ρ (algebraMap κ A (P.φ l d)) * ∏ i, w (P.arg l i) ^ d i‖ ≤ R ^ (∑ b, d b) := fun ρ hρ d => by
    have := Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.UniqueSolutionOnBall.norm_mul_le_of_le (hρ (algebraMap κ A (P.φ l d))) (TaylorHom.norm_monomialValue_le (fun i => w (P.arg l i)) R (hw l) d)
      zero_le_one
    rw [one_mul] at this; exact this
  have hsum : ∀ (ρ : A →+* F), (∀ a, ‖ρ a‖ ≤ 1) →
      Summable fun d : Fin (P.n l) →₀ ℕ => ρ (algebraMap κ A (P.φ l d)) * ∏ i, w (P.arg l i) ^ d i :=
    fun ρ hρ => by
      apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
      have h1 : Filter.Tendsto (fun n : Fin (P.n l) →₀ ℕ => R ^ (∑ b, n b)) Filter.cofinite (nhds 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one hR0.le hR1).comp (TaylorHom.tendsto_sum_degree_cofinite_atTop _)
      exact squeeze_zero_norm (hb ρ hρ) h1
  have e := ((hsum π' hπ').hasSum.sub (hsum π hπ).hasSum).tsum_eq
  unfold HenselianFunctions.ImplicitPresentation.seriesValue
  rw [← e]
  refine TaylorHom.norm_tsum_le_of_forall_le _ θ hθ fun d => ?_
  rw [← sub_mul, norm_mul]
  have hp : ‖∏ i, w (P.arg l i) ^ d i‖ ≤ 1 := by
    rw [norm_prod]
    refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) ((hw l i).trans hR1.le)
  calc _ ≤ θ * 1 := mul_le_mul (hd _) hp (norm_nonneg _) hθ
    _ = θ := mul_one θ

theorem norm_sub_le_of_isSolutionAt (P : HenselianFunctions.ImplicitPresentation κ I) (π π' : A →+* F) (hπ : Desingularization.HenselianFunctions.IsAdmissible I π) (hπ' : Desingularization.HenselianFunctions.IsAdmissible I π')
    {θ : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ < 1) (hd : ∀ a, ‖π' a - π a‖ ≤ θ) (y y' : Fin P.m → F)
    (hy : P.IsSolutionAt π y) (hy' : P.IsSolutionAt π' y') :
    (∀ a, ‖y' a - y a‖ ≤ θ) ∧ ∀ l, ‖P.seriesValue π' y' l - P.seriesValue π y l‖ ≤ θ := by
  classical
  set c : Fin P.m → F := fun a => π (P.y₀ a) with hc
  obtain ⟨R₀, hR₀a, hR₀b, hR₀c⟩ := exists_half_le_lt_one_forall_le
    (fun s : (Σ l : Fin P.r, Fin (P.n l)) ⊕ Fin P.m => Sum.elim
      (fun li : (Σ l : Fin P.r, Fin (P.n l)) => ‖π (P.y₀ (P.arg li.1 li.2))‖)
      (fun k => ‖π (aeval (residuePoint P) (P.G k))‖) s)
    (fun s => by
      rcases s with ⟨l, i⟩ | k
      · exact hπ.2 _ (P.harg l i)
      · exact hπ.2 _ (P.hG k))
  have hyc : ‖y - c‖ < 1 := (pi_norm_lt_iff one_pos).2 fun a => by simpa [hc] using hy.2 a
  have hy'c : ‖y' - c‖ < 1 := (pi_norm_lt_iff one_pos).2 fun a => by
    have e : (y' - c) a = (y' a - π' (P.y₀ a)) + (π' (P.y₀ a) - π (P.y₀ a)) := by simp [hc]
    rw [e]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (hy'.2 a) ((hd _).trans_lt hθ1))
  set R := max R₀ (max ‖y - c‖ ‖y' - c‖) with hRdef
  have hR1 : R < 1 := max_lt hR₀b (max_lt hyc hy'c)
  have hR0 : 0 < R := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have harg : ∀ l i, ‖π (P.y₀ (P.arg l i))‖ ≤ R := fun l i =>
    (hR₀c (Sum.inl ⟨l, i⟩)).trans (le_max_left _ _)
  have hyR : ‖y - c‖ ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hy'R : ‖y' - c‖ ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  have hball : ∀ w : Fin P.m → F, ‖w - c‖ ≤ R → (∀ a, ‖w a‖ ≤ 1) ∧ ∀ l i, ‖w (P.arg l i)‖ ≤ R :=
    fun w hw => ⟨fun a => by
      have : w a = (w - c) a + c a := by simp
      rw [this]; exact Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.UniqueSolutionOnBall.norm_add_le_of_le ((norm_apply_le _ _).trans (hw.trans hR1.le)) (hπ.1 _),
      fun l i => by
      have : w (P.arg l i) = (w - c) (P.arg l i) + c (P.arg l i) := by simp
      rw [this]; exact Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.UniqueSolutionOnBall.norm_add_le_of_le ((norm_apply_le _ _).trans hw) (harg l i)⟩
  have gphi : ∀ (ρ : A →+* F), (∀ a, ‖ρ a‖ ≤ 1) → ∀ l, IsGoodOnBall c R (fun w => P.seriesValue ρ w l)
      (ρ (algebraMap κ A (P.φ l 0)))
      (fun b => ∑ i, if P.arg l i = b then ρ (algebraMap κ A (P.φ l (Finsupp.single i 1))) else 0) :=
    fun ρ hρ l => isGoodOnBall_tsum_monomial hR0 hR1 (P.arg l) (fun d => ρ (algebraMap κ A (P.φ l d))) (fun d => hρ _) (harg l)
  have phib : ∀ (ρ : A →+* F), (∀ a, ‖ρ a‖ ≤ 1) → ∀ w : Fin P.m → F, ‖w - c‖ ≤ R → ∀ l,
      ‖P.seriesValue ρ w l‖ ≤ 1 := fun ρ hρ w hw l => by
    have h1 := (gphi ρ hρ l).2.2.1 w hw
    have : P.seriesValue ρ w l = (P.seriesValue ρ w l - ρ (algebraMap κ A (P.φ l 0))) + ρ (algebraMap κ A (P.φ l 0)) := by ring
    rw [this]; exact Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.UniqueSolutionOnBall.norm_add_le_of_le (h1.trans hR1.le) (hρ _)
  let M : Matrix (Fin P.m) (Fin P.m) A := Matrix.of fun j a => residualDerivative P a (P.G j)
  let J₀ : Matrix (Fin P.m) (Fin P.m) F := π.mapMatrix M
  have hJ₀ : ∀ i j, ‖J₀ i j‖ ≤ 1 := fun i j => hπ.1 _
  have hdet : ‖J₀.det‖ = 1 := by
    obtain ⟨u, hu⟩ := P.hJ
    have hu' : u * M.det - 1 ∈ I := hu
    have h1 : ‖π u * π M.det‖ = 1 := Desingularization.HenselianFunctions.IsHenselianFunction.norm_eq_one_of_norm_sub_one_lt_one (by have := hπ.2 _ hu'; simpa using this)
    rw [norm_mul] at h1
    have e : J₀.det = π M.det := (RingHom.map_det π M).symm
    rw [e]
    refine le_antisymm (hπ.1 _) ?_
    calc (1 : ℝ) = ‖π u‖ * ‖π M.det‖ := h1.symm
      _ ≤ 1 * ‖π M.det‖ := mul_le_mul_of_nonneg_right (hπ.1 _) (norm_nonneg _)
      _ = _ := one_mul _
  have hH : ∀ k, ‖eval₂ π (Sum.elim y' (P.seriesValue π y')) (P.G k)‖ ≤ θ := fun k => by
    have hb' := hball y' hy'R
    have := norm_eval₂_sub_eval₂_le π π' hπ.1 (Sum.elim y' (P.seriesValue π y')) (Sum.elim y' (P.seriesValue π' y'))
      (fun s => by rcases s with a | l; exacts [hb'.1 a, phib π hπ.1 y' hy'R l])
      (fun s => by rcases s with a | l; exacts [hb'.1 a, phib π' hπ'.1 y' hy'R l]) hd
      (fun s => by
        rcases s with a | l
        · simpa using hθ
        · exact norm_seriesValue_sub_le P π π' hπ.1 hπ'.1 hθ hd y' hR0 hR1 hb'.2 l) (P.G k)
    rw [hy'.1 k, zero_sub, norm_neg] at this
    exact this
  set δ := y' - y with hδdef
  have key : ∀ k, ‖J₀.mulVec δ k‖ ≤ max θ (R * ‖δ‖) := fun k => by
    have g := (isGoodOnBall_eval₂_seriesValue P π hπ hR0 hR1 harg (P.G k)).2.2.2 y' y hy'R hyR
    have e : J₀.mulVec δ k = ∑ a, π (residualDerivative P a (P.G k)) * (y' a - y a) := by
      simp [J₀, M, Matrix.mulVec, dotProduct, δ]
    have e2 : J₀.mulVec δ k = eval₂ π (Sum.elim y' (P.seriesValue π y')) (P.G k) -
        (eval₂ π (Sum.elim y' (P.seriesValue π y')) (P.G k) - eval₂ π (Sum.elim y (P.seriesValue π y)) (P.G k) -
          ∑ a, π (residualDerivative P a (P.G k)) * (y' a - y a)) := by
      rw [e, hy.1 k]; ring
    rw [e2]
    exact Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.UniqueSolutionOnBall.norm_sub_le_of_le ((hH k).trans (le_max_left _ _)) (g.trans (le_max_right _ _))
  have hδa : ∀ a, ‖δ a‖ ≤ max θ (R * ‖δ‖) := fun a =>
    norm_le_of_norm_mulVec_le J₀ hJ₀ hdet δ (le_max_of_le_left hθ) key a
  have hδ : ‖δ‖ ≤ θ := by
    have h1 : ‖δ‖ ≤ max θ (R * ‖δ‖) := (pi_norm_le_iff_of_nonneg (le_max_of_le_left hθ)).2 hδa
    rcases le_total θ (R * ‖δ‖) with h | h
    · rw [max_eq_right h] at h1
      have : ‖δ‖ = 0 := by nlinarith [norm_nonneg δ]
      rw [this]; exact hθ
    · rwa [max_eq_left h] at h1
  refine ⟨fun a => (norm_apply_le δ a).trans hδ, fun l => ?_⟩
  have e : P.seriesValue π' y' l - P.seriesValue π y l =
      (P.seriesValue π' y' l - P.seriesValue π y' l) + (P.seriesValue π y' l - P.seriesValue π y l) := by ring
  rw [e]
  refine Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.UniqueSolutionOnBall.norm_add_le_of_le (norm_seriesValue_sub_le P π π' hπ.1 hπ'.1 hθ hd y' hR0 hR1 (hball y' hy'R).2 l) ?_
  have g := (gphi π hπ.1 l).2.2.2 y' y hy'R hyR
  have hlin : ‖∑ b, (∑ i, if P.arg l i = b then π (algebraMap κ A (P.φ l (Finsupp.single i 1))) else 0) *
      (y' b - y b)‖ ≤ ‖y' - y‖ := by
    have := norm_sum_mul_le (fun b => ∑ i, if P.arg l i = b then π (algebraMap κ A (P.φ l (Finsupp.single i 1))) else 0)
      zero_le_one (fun b => (gphi π hπ.1 l).2.1 b) (y' - y)
    simpa using this
  have e3 : P.seriesValue π y' l - P.seriesValue π y l = (P.seriesValue π y' l - P.seriesValue π y l -
      ∑ b, (∑ i, if P.arg l i = b then π (algebraMap κ A (P.φ l (Finsupp.single i 1))) else 0) * (y' b - y b)) +
      ∑ b, (∑ i, if P.arg l i = b then π (algebraMap κ A (P.φ l (Finsupp.single i 1))) else 0) * (y' b - y b) := by
    ring
  rw [e3]
  refine Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.UniqueSolutionOnBall.norm_add_le_of_le (g.trans ?_) (hlin.trans hδ)
  calc R * ‖y' - y‖ ≤ 1 * ‖y' - y‖ := mul_le_mul_of_nonneg_right hR1.le (norm_nonneg _)
    _ = ‖y' - y‖ := one_mul _
    _ ≤ θ := hδ

theorem norm_sub_le_of_implicit_isPresentedFunctionWithResidue {f : (A →+* F) → F} {a : A} (hf : HenselianFunctions.IsPresentedFunctionWithResidue κ I f a) (π π' : A →+* F) (hπ : Desingularization.HenselianFunctions.IsAdmissible I π)
    (hπ' : Desingularization.HenselianFunctions.IsAdmissible I π') {θ : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ < 1) (hd : ∀ a, ‖π' a - π a‖ ≤ θ) :
    ‖f π' - f π‖ ≤ θ := by
  obtain ⟨P, z, -, hz⟩ := hf
  obtain ⟨y, hy, -⟩ := existsUnique_isSolutionAt_of_isAdmissible P π hπ
  obtain ⟨y', hy', -⟩ := existsUnique_isSolutionAt_of_isAdmissible P π' hπ'
  obtain ⟨h1, h2⟩ := norm_sub_le_of_isSolutionAt P π π' hπ hπ' hθ hθ1 hd y y' hy hy'
  rw [hz π hπ y hy, hz π' hπ' y' hy']
  have hbd : ∀ (ρ : A →+* F), Desingularization.HenselianFunctions.IsAdmissible I ρ → ∀ w, P.IsSolutionAt ρ w → ∀ s, ‖Sum.elim w (P.seriesValue ρ w) s‖ ≤ 1 :=
    fun ρ hρ w hw s => by
      obtain ⟨v, hv, -⟩ := existsUnique_isSolutionAt_of_isAdmissible P ρ hρ
      rcases s with b | l
      · have : w b = (w b - ρ (P.y₀ b)) + ρ (P.y₀ b) := by ring
        show ‖w b‖ ≤ 1
        rw [this]; exact Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.UniqueSolutionOnBall.norm_add_le_of_le (hw.2 b).le (hρ.1 _)
      · exact (Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions.RingOperations.norm_seriesValue_le_one_and_sub_lt_one P hρ w hw.2 l).1
  exact norm_eval₂_sub_eval₂_le π π' hπ.1 _ _ (hbd π hπ y hy) (hbd π' hπ' y' hy') hd (fun s => by
    rcases s with b | l
    · exact h1 b
    · exact h2 l) z

end

theorem norm_sub_le_of_isPresentedFunctionWithResidue {A : Type u} [CommRing A] {g : Subring A} {I : Ideal A} {F : Type u} [NormedField F]
    [IsUltrametricDist F] [CompleteSpace F] {f : (A →+* F) → F} {a : A} (hf : IsPresentedFunctionWithResidue g I f a)
    (π π' : A →+* F) (hπ : Desingularization.HenselianFunctions.IsAdmissible I π) (hπ' : Desingularization.HenselianFunctions.IsAdmissible I π') {θ : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ < 1)
    (hd : ∀ a, ‖π' a - π a‖ ≤ θ) : ‖f π' - f π‖ ≤ θ := by
  by_cases h : Desingularization.LogResolution.PushedBall.IsGround g
  · letI : Field g := h.1.toField
    exact norm_sub_le_of_implicit_isPresentedFunctionWithResidue ((IsPresentedFunction.iff_overGroundField_of_isGround h).1 hf) π π' hπ hπ' hθ hθ1 hd
  · exact norm_sub_le_of_isHenselianFunctionWithResidue ((IsPresentedFunction.iff_isHenselianFunctionWithResidue_of_not_isGround h).1 hf) π π' hπ hπ' hθ hθ1 hd

end Desingularization.LogResolution.AdditiveWords.LetterComposition
