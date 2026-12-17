import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.IsometryCentredPoints
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace BallDynamics
namespace GenericPush
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationData X}

theorem norm_prod_sub_prod_le {ι : Type*} (S : Finset ι) (x y : ι → Ω) (δ : ℝ) (hδ : 0 ≤ δ)
    (hx : ∀ i, ‖x i‖ ≤ 1) (hy : ∀ i, ‖y i‖ ≤ 1) (hxy : ∀ i, ‖x i - y i‖ ≤ δ) :
    ‖∏ i ∈ S, x i - ∏ i ∈ S, y i‖ ≤ δ := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using hδ
  | insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj]
    have e : x j * ∏ i ∈ S, x i - y j * ∏ i ∈ S, y i =
        x j * (∏ i ∈ S, x i - ∏ i ∈ S, y i) + (x j - y j) * ∏ i ∈ S, y i := by ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]
      calc ‖x j‖ * _ ≤ 1 * δ := mul_le_mul (hx j) ih (norm_nonneg _) zero_le_one
        _ = δ := one_mul δ
    · rw [norm_mul, norm_prod]
      have : ∏ i ∈ S, ‖y i‖ ≤ 1 := Finset.prod_le_one₀ (fun i _ => norm_nonneg _) (fun i _ => hy i)
      calc ‖x j - y j‖ * _ ≤ δ * 1 :=
            mul_le_mul (hxy j) this (Finset.prod_nonneg fun i _ => norm_nonneg _) hδ
        _ = δ := mul_one δ

theorem norm_pow_sub_pow_le (x y : Ω) (n : ℕ) (δ : ℝ) (hδ : 0 ≤ δ) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (hxy : ‖x - y‖ ≤ δ) : ‖x ^ n - y ^ n‖ ≤ δ := by
  have := norm_prod_sub_prod_le (Finset.range n) (fun _ => x) (fun _ => y) δ hδ (fun _ => hx)
    (fun _ => hy) (fun _ => hxy)
  simpa using this

theorem norm_eval₂_sub_eval₂_le {σ R : Type*} [Fintype σ] [CommRing R] (g : R →+* Ω) (q : MvPolynomial σ R)
    (t t' : σ → Ω) (M δ : ℝ) (hM : 0 ≤ M) (hδ : 0 ≤ δ) (hq : ∀ d, ‖g (q.coeff d)‖ ≤ M)
    (ht : ∀ i, ‖t i‖ ≤ 1) (ht' : ∀ i, ‖t' i‖ ≤ 1) (htt : ∀ i, ‖t i - t' i‖ ≤ δ) :
    ‖eval₂ g t q - eval₂ g t' q‖ ≤ M * δ := by
  rw [eval₂_eq', eval₂_eq', ← Finset.sum_sub_distrib]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hM hδ) fun d _ => ?_
  rw [← mul_sub, norm_mul]
  refine mul_le_mul (hq d) ?_ (norm_nonneg _) hM
  exact norm_prod_sub_prod_le _ _ _ δ hδ
    (fun i => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (ht i))
    (fun i => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (ht' i))
    (fun i => norm_pow_sub_pow_le _ _ _ δ hδ (ht i) (ht' i) (htt i))

theorem nnnorm_distinguishedVar (Y : PushedValuationData X) : ‖Y.u‖₊ = Y.ru := by
  have h := Y.gauss.1 (Fin.castAdd _ 0)
  simpa [normValuation_apply, Fin.append_left] using h

theorem mem_closedBallSubgroup_of_isGenericParameter (Z : LaterGaussExtension Y) (P : ChartPoint Z) (s : Fin X.e → Ω) (h : IsGenericParameter Z P s) :
    s ∈ closedBallSubgroup X.e X.ρ := by
  obtain ⟨h0, h1, -⟩ := h
  intro i
  have hu : ‖P.2 0‖₊ = Y.ru := by rw [← nnnorm_distinguishedVar Y]; exact NNReal.eq h0
  have h2 : ‖s i‖₊ * Y.ru ≤ 1 := by
    have := h1 i; rw [norm_mul] at this; rw [← hu]; exact_mod_cast this
  by_contra hc
  rw [not_le] at hc
  have := mul_le_mul_of_nonneg_right hc.le (show (0:ℝ≥0) ≤ Y.ru by positivity)
  exact lt_irrefl 1 (Y.ru_gt.trans_le (this.trans h2))

theorem isGenericParameter_of_sub_mem (Z : LaterGaussExtension Y) (P : ChartPoint Z) (s s' : Fin X.e → Ω) (h : IsGenericParameter Z P s)
    (hss : s - s' ∈ normMulLtOneSubgroup X.e Y.ru) : IsGenericParameter Z P s' := by
  obtain ⟨h0, h1, h2⟩ := h
  have hu : ‖P.2 0‖₊ = Y.ru := by rw [← nnnorm_distinguishedVar Y]; exact NNReal.eq h0
  have hd : ∀ i, ‖s i * P.2 0 - s' i * P.2 0‖ < 1 := by
    intro i
    rw [← sub_mul, norm_mul]
    have := hss i
    rw [Pi.sub_apply, ← hu] at this
    exact_mod_cast this
  have h1' : ∀ i, ‖s' i * P.2 0‖ ≤ 1 := by
    intro i
    have e : s' i * P.2 0 = s i * P.2 0 + (s' i * P.2 0 - s i * P.2 0) := by ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h1 i) ?_)
    rw [norm_sub_rev]; exact (hd i).le
  refine ⟨h0, h1', fun q d => (h2 q d).trans ?_⟩
  set g := eval₂Hom (P.1 : productChartRing X.C₁ a →+* Ω) P.2
  set V := eval₂ g (fun i => s i * P.2 0) q
  set V' := eval₂ g (fun i => s' i * P.2 0) q
  set δ : ℝ := ((Finset.univ.sup fun i => ‖s i * P.2 0 - s' i * P.2 0‖₊ : ℝ≥0) : ℝ)
  have hδ0 : 0 ≤ δ := NNReal.coe_nonneg _
  have hle : ∀ i, ‖s i * P.2 0 - s' i * P.2 0‖ ≤ δ := fun i => by
    have : ‖s i * P.2 0 - s' i * P.2 0‖₊ ≤
        Finset.univ.sup fun i => ‖s i * P.2 0 - s' i * P.2 0‖₊ :=
      Finset.le_sup (f := fun i => ‖s i * P.2 0 - s' i * P.2 0‖₊) (Finset.mem_univ i)
    exact_mod_cast this
  have hδ1 : δ < 1 := by
    have : (Finset.univ.sup fun i => ‖s i * P.2 0 - s' i * P.2 0‖₊) < 1 :=
      (Finset.sup_lt_iff zero_lt_one).2 fun i _ => by exact_mod_cast hd i
    exact_mod_cast this
  have hp := norm_eval₂_sub_eval₂_le g q _ _ ‖V‖ δ (norm_nonneg _) hδ0 (fun d => h2 q d) h1 h1' hle
  by_contra hc
  rw [not_le] at hc
  have hV : 0 < ‖V‖ := lt_of_le_of_lt (norm_nonneg _) hc
  have e : V = (V - V') + V' := by ring
  have : ‖V‖ ≤ max ‖V - V'‖ ‖V'‖ := by
    conv_lhs => rw [e]
    exact IsUltrametricDist.norm_add_le_max _ _
  rcases le_max_iff.1 this with h | h
  · have := h.trans hp
    nlinarith
  · exact absurd hc (not_lt.2 h)

end
end GenericPush
end BallDynamics
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
