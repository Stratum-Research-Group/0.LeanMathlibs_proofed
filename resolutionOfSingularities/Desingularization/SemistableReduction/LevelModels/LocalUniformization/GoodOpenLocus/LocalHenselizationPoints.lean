import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ParameterFamilies
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.ChartRefinementMonomial
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.FiniteLevel
namespace LocalHenselizationPoints
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases

section
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem normValuation_apply (x : Ω) : normValuation Ω x = ‖x‖₊ := rfl

theorem norm_aeval_div_eq_one_of_isGaussTuple
    {L : IntermediateField k Ω} {m : ℕ} {v : Fin m → Ω} {ρ : Fin m → ℝ≥0}
    (hG : IsGaussTuple (normValuation Ω) L.val v ρ) {i i' : Fin m} (hii : i ≠ i') {r : ℝ≥0} (hr : 0 < r)
    (hρi : ρ i = r) (hρi' : ρ i' = r) (g : Polynomial k) (hg1 : ∀ n, ‖algebraMap k Ω (g.coeff n)‖ ≤ 1)
    (hg : ∃ n, ‖algebraMap k Ω (g.coeff n)‖ = 1) :
    ‖Polynomial.aeval (v i' / v i) g‖ = 1 := by
  classical
  have hn : ∀ j, ‖v j‖₊ = ρ j := fun j => hG.1 j
  have hu : ‖v i‖₊ = r := (hn i).trans hρi
  have hz : ‖v i'‖₊ = r := (hn i').trans hρi'
  have hu0 : v i ≠ 0 := by
    intro h; rw [h, nnnorm_zero] at hu; exact hr.ne' hu.symm
  have hx : ‖v i' / v i‖ = 1 := by
    rw [norm_div, ← coe_nnnorm, ← coe_nnnorm (v i), hz, hu, div_self (by exact_mod_cast hr.ne')]
  set e := g.natDegree
  have hup : ‖Polynomial.aeval (v i' / v i) g‖ ≤ 1 := by
    rw [Polynomial.aeval_eq_sum_range]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun a _ => ?_
    rw [Algebra.smul_def, norm_mul, norm_pow, hx, one_pow, mul_one]
    exact hg1 a
  obtain ⟨n₀, hn₀⟩ := hg
  have hn₀e : n₀ ≤ e := by
    apply Polynomial.le_natDegree_of_ne_zero
    intro h; rw [h, map_zero, norm_zero] at hn₀; exact zero_ne_one hn₀
  let p : MvPolynomial (Fin m) L := ∑ a ∈ Finset.range (e + 1),
    MvPolynomial.monomial (Finsupp.single i' a + Finsupp.single i (e - a)) (algebraMap k L (g.coeff a))
  have hcoeff : p.coeff (Finsupp.single i' n₀ + Finsupp.single i (e - n₀)) = algebraMap k L (g.coeff n₀) := by
    simp only [p, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_single n₀]
    · rw [if_pos rfl]
    · intro a ha hae
      rw [if_neg]
      intro h
      have h' := congrArg (fun d : Fin m →₀ ℕ => d i') h
      simp [hii] at h'
      omega
    · intro h; exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le hn₀e)) h
  have heval : MvPolynomial.eval₂ (L.val : L →+* Ω) v p = v i ^ e * Polynomial.aeval (v i' / v i) g := by
    rw [Polynomial.aeval_eq_sum_range, Finset.mul_sum]
    simp only [p, MvPolynomial.eval₂_sum, MvPolynomial.eval₂_monomial]
    refine Finset.sum_congr rfl fun a ha => ?_
    have hae : a ≤ e := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
    rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_single_index (by simp), Finsupp.prod_single_index (by simp)]
    rw [show (L.val : L →+* Ω) (algebraMap k L (g.coeff a)) = algebraMap k Ω (g.coeff a) from
      L.val.commutes _, Algebra.smul_def, div_pow, pow_sub₀ _ hu0 hae]
    field_simp
  have hlow := hG.2 p (Finsupp.single i' n₀ + Finsupp.single i (e - n₀))
  rw [hcoeff, heval] at hlow
  have h1 : normValuation Ω (L.val (algebraMap k L (g.coeff n₀))) = 1 := by
    rw [normValuation_apply, show L.val (algebraMap k L (g.coeff n₀)) = algebraMap k Ω (g.coeff n₀) from L.val.commutes _]
    exact NNReal.eq (by simpa using hn₀)
  have hprod : ∏ j, ρ j ^ (Finsupp.single i' n₀ + Finsupp.single i (e - n₀)) j = r ^ e := by
    have hs : ∀ j, ρ j ^ (Finsupp.single i' n₀ + Finsupp.single i (e - n₀)) j =
        ρ j ^ (Finsupp.single i' n₀ j) * ρ j ^ (Finsupp.single i (e - n₀) j) := fun j => by
      rw [Finsupp.add_apply, pow_add]
    simp only [hs, Finset.prod_mul_distrib]
    rw [Fintype.prod_eq_single i' (fun j hj => by simp [Ne.symm hj]),
      Fintype.prod_eq_single i (fun j hj => by simp [Ne.symm hj])]
    simp only [Finsupp.single_eq_same, hρi, hρi']
    rw [← pow_add, Nat.add_sub_cancel' hn₀e]
  rw [h1, one_mul, hprod, normValuation_apply, nnnorm_mul, nnnorm_pow, hu] at hlow
  have hre : (0 : ℝ≥0) < r ^ e := pow_pos hr e
  have : (1 : ℝ≥0) ≤ ‖Polynomial.aeval (v i' / v i) g‖₊ := by
    refine le_of_mul_le_mul_left (a := r ^ e) ?_ hre
    rw [mul_one]; exact hlow
  have : (1 : ℝ) ≤ ‖Polynomial.aeval (v i' / v i) g‖ := by exact_mod_cast this
  linarith

theorem norm_aeval_div_eq_one_of_isGaussTuple_cons
    {L : IntermediateField k Ω} {n : ℕ} {u : Ω} {b : Fin n → Ω} {ru : ℝ≥0} {rZ : Fin n → ℝ≥0}
    (hG : IsGaussTuple (normValuation Ω) L.val (Fin.cons u b : Fin (n + 1) → Ω) (Fin.cons ru rZ : Fin (n + 1) → ℝ≥0))
    (hr : 0 < ru) (j : Fin n) (hj : rZ j = ru) (g : Polynomial k) (hg1 : ∀ n, ‖algebraMap k Ω (g.coeff n)‖ ≤ 1)
    (hg : ∃ n, ‖algebraMap k Ω (g.coeff n)‖ = 1) :
    ‖Polynomial.aeval (b j / u) g‖ = 1 := by
  have := norm_aeval_div_eq_one_of_isGaussTuple hG (i := 0) (i' := j.succ) (Fin.succ_ne_zero j).symm hr
    (by simp) (by simp [hj]) g hg1 hg
  simpa using this

end

section
variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem div_mem_ring_and_valuation_eq_one_of_isMonomial {K : IntermediateField k Ω} (C : ValuationChart w K) {f g : Ω} (hf : C.IsMonomial f) (hg : C.IsMonomial g)
    (hfg : w f = w g) : f / g ∈ C.R ∧ w (f / g) = 1 := by
  have h1 : w (f / g) = 1 := by
    rw [map_div₀, hfg]; exact div_self ((Valuation.ne_zero_iff w).2 hg.ne_zero)
  exact ⟨(hf.div hg).mem_ring_of_valuation_eq_one h1, h1⟩

end

section
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem inv_mem_localHenselization_of_norm_eq_one {B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω} {f : Ω} (hf : f ∈ localHenselization (normValuation Ω) B) (h1 : ‖f‖ = 1) :
    f⁻¹ ∈ localHenselization (normValuation Ω) B := by
  obtain ⟨G, θ₀, θ, h1', h2, h3, h4, h5, h6, p, hp, q, hq, hq1, hpq⟩ := hf
  refine ⟨G, θ₀, θ, h1', h2, h3, h4, h5, h6, q, hq, p, hp, ?_, by rw [hpq, inv_div]⟩
  have e : normValuation Ω f = 1 := by rw [normValuation_apply]; ext; simp [h1]
  rw [hpq, map_div₀, hq1, div_one] at e; exact e

theorem div_mem_localHenselization_and_norm_eq_one {L : IntermediateField k Ω} (C' : ValuationChart (normValuation Ω) L) (S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω)
    (hS : (S : Set Ω) = localHenselization (normValuation Ω) C'.R) {f g : Ω}
    (hf : ∃ γ : k, γ ≠ 0 ∧ ∃ e : Fin C'.r → ℤ, f / (algebraMap k Ω γ * ∏ l, C'.x l ^ e l) ∈ localHenselization (normValuation Ω) C'.R ∧
      ‖f / (algebraMap k Ω γ * ∏ l, C'.x l ^ e l)‖ = 1)
    (hg : ∃ γ : k, γ ≠ 0 ∧ ∃ e : Fin C'.r → ℤ, g / (algebraMap k Ω γ * ∏ l, C'.x l ^ e l) ∈ localHenselization (normValuation Ω) C'.R ∧
      ‖g / (algebraMap k Ω γ * ∏ l, C'.x l ^ e l)‖ = 1)
    (hfg : ‖f‖ = ‖g‖) : f / g ∈ localHenselization (normValuation Ω) C'.R ∧ ‖f / g‖ = 1 := by
  obtain ⟨γ, hγ, a, hfa, hf1⟩ := hf
  obtain ⟨δ, hδ, b, hgb, hg1⟩ := hg
  have hx : ∀ l, C'.x l ≠ 0 := C'.valIndep.1
  have hX : ∀ c : Fin C'.r → ℤ, ∏ l, C'.x l ^ c l ≠ 0 :=
    fun c => Finset.prod_ne_zero_iff.2 fun l _ => zpow_ne_zero _ (hx l)
  have hγ0 : algebraMap k Ω γ ≠ 0 := (map_ne_zero _).2 hγ
  have hδ0 : algebraMap k Ω δ ≠ 0 := (map_ne_zero _).2 hδ
  have hfX : ‖f‖ = ‖algebraMap k Ω γ * ∏ l, C'.x l ^ a l‖ := by
    rw [norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.2 (mul_ne_zero hγ0 (hX a)))] at hf1; exact hf1
  have hgX : ‖g‖ = ‖algebraMap k Ω δ * ∏ l, C'.x l ^ b l‖ := by
    rw [norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.2 (mul_ne_zero hδ0 (hX b)))] at hg1; exact hg1
  have h0 : ∀ l, ‖C'.x l‖₊ ≠ 0 := fun l => nnnorm_ne_zero_iff.2 (hx l)
  have hP0 : ∀ c : Fin C'.r → ℤ, ∏ l, ‖C'.x l‖₊ ^ c l ≠ 0 :=
    fun c => Finset.prod_ne_zero_iff.2 fun l _ => zpow_ne_zero _ (h0 l)
  have hE : ‖algebraMap k Ω γ‖₊ * ∏ l, ‖C'.x l‖₊ ^ a l = ‖algebraMap k Ω δ‖₊ * ∏ l, ‖C'.x l‖₊ ^ b l := by
    have := hfX.symm.trans (hfg.trans hgX)
    rw [← coe_nnnorm, ← coe_nnnorm] at this
    have := NNReal.eq this
    simpa only [nnnorm_mul, nnnorm_prod, nnnorm_zpow] using this
  have hab : a = b := by
    have : ∏ l, normValuation Ω (C'.x l) ^ (a - b) l = (normValuation Ω).comap (algebraMap k Ω) (δ / γ) := by
      simp only [normValuation_apply, Pi.sub_apply, zpow_sub₀ (h0 _), Finset.prod_div_distrib]
      show _ = ‖algebraMap k Ω (δ / γ)‖₊
      rw [map_div₀, nnnorm_div, div_eq_div_iff (hP0 b) (nnnorm_ne_zero_iff.2 hγ0), mul_comm]
      exact hE
    exact sub_eq_zero.1 (C'.valIndep.2 _ (δ / γ) (div_ne_zero hδ hγ) this)
  subst hab
  have hγδ : ‖algebraMap k Ω γ‖₊ = ‖algebraMap k Ω δ‖₊ := mul_right_cancel₀ (hP0 a) hE
  have e : f / g = (f / (algebraMap k Ω γ * ∏ l, C'.x l ^ a l)) * (g / (algebraMap k Ω δ * ∏ l, C'.x l ^ a l))⁻¹ *
      algebraMap k Ω (γ / δ) := by
    have := hX a
    have hg0 : g ≠ 0 := by
      intro h; rw [h, zero_div, norm_zero] at hg1; exact zero_ne_one hg1
    rw [map_div₀]
    field_simp
  have hc1 : ‖algebraMap k Ω (γ / δ)‖₊ = 1 := by
    rw [map_div₀, nnnorm_div, hγδ, div_self (nnnorm_ne_zero_iff.2 hδ0)]
  have hc1' : ‖algebraMap k Ω (γ / δ)‖ = 1 := by rw [← coe_nnnorm, hc1, NNReal.coe_one]
  rw [e]
  refine ⟨?_, by rw [norm_mul, norm_mul, norm_inv, hf1, hg1, inv_one, one_mul, one_mul, hc1']⟩
  have hA : f / (algebraMap k Ω γ * ∏ l, C'.x l ^ a l) ∈ S := by rw [← SetLike.mem_coe, hS]; exact hfa
  have hB : (g / (algebraMap k Ω δ * ∏ l, C'.x l ^ a l))⁻¹ ∈ S := by
    rw [← SetLike.mem_coe, hS]; exact inv_mem_localHenselization_of_norm_eq_one hgb hg1
  have hC : algebraMap k Ω (γ / δ) ∈ S := ValuationLeOneSubalgebra.algebraMap_mem_of_valuation_le_one S (w := normValuation Ω) hc1.le
  rw [← hS]; exact S.mul_mem (S.mul_mem hA hB) hC

end

section
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem coeff_mem_groundValuationRing (g : Polynomial k) (hg : ∀ n, ‖algebraMap k Ω (g.coeff n)‖ ≤ 1) (n : ℕ) :
    g.coeff n ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω) := by
  show ‖algebraMap k Ω (g.coeff n)‖₊ ≤ 1
  exact_mod_cast hg n

theorem aeval_mem_of_norm_coeff_le_one (S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) {ω : Ω} (h : ω ∈ S) (g : Polynomial k)
    (hg : ∀ n, ‖algebraMap k Ω (g.coeff n)‖ ≤ 1) : Polynomial.aeval ω g ∈ S := by
  rw [Polynomial.aeval_eq_sum_range]
  refine Subalgebra.sum_mem _ fun n _ => ?_
  rw [Algebra.smul_def]
  exact S.mul_mem (S.algebraMap_mem (⟨g.coeff n, coeff_mem_groundValuationRing g hg n⟩ : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω))) (S.pow_mem h n)

theorem algHom_apply_aeval (S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) (π : S →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) {ω : Ω}
    (h : ω ∈ S) (g : Polynomial k) (hg : ∀ n, ‖algebraMap k Ω (g.coeff n)‖ ≤ 1) :
    π ⟨Polynomial.aeval ω g, aeval_mem_of_norm_coeff_le_one S h g hg⟩ = Polynomial.aeval (π ⟨ω, h⟩) g := by
  have e : (⟨Polynomial.aeval ω g, aeval_mem_of_norm_coeff_le_one S h g hg⟩ : S) = ∑ n ∈ Finset.range (g.natDegree + 1),
      algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) S ⟨g.coeff n, coeff_mem_groundValuationRing g hg n⟩ * (⟨ω, h⟩ : S) ^ n := by
    apply Subtype.ext
    show Polynomial.aeval ω g = S.val _
    rw [Polynomial.aeval_eq_sum_range, map_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [map_mul, map_pow, Algebra.smul_def]; rfl
  rw [e, map_sum, Polynomial.aeval_eq_sum_range]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [map_mul, map_pow, AlgHom.commutes, Algebra.smul_def]; rfl

end

end LocalHenselizationPoints
end Desingularization.SemistableReduction.TerminalPresentations.FiniteLevel
