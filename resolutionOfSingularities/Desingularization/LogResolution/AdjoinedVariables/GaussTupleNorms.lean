import Desingularization.LogResolution.StableChartRefinement.AutomorphismFamily
import Desingularization.LogResolution.ValuationCharts.Monomials
import Desingularization.LogResolution.ThickLocalUniformization.LocalHenselizationCenterSubring
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.AdditiveActions
namespace GaussTupleNorms
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions

section
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem normValuation_eq_nnnorm (x : Ω) : normValuation Ω x = ‖x‖₊ := rfl

theorem norm_aeval_div_eq_one_of_isGaussTuple (hk : ∀ c : k, c ≠ 0 → ‖algebraMap k Ω c‖ = 1)
    {L : IntermediateField k Ω} {m : ℕ} {v : Fin m → Ω} {ρ : Fin m → ℝ≥0}
    (hG : IsGaussTuple (normValuation Ω) L.val v ρ) {i i' : Fin m} (hii : i ≠ i') {r : ℝ≥0} (hr : 0 < r)
    (hρi : ρ i = r) (hρi' : ρ i' = r) (g : Polynomial k) (hg : g ≠ 0) :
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
    by_cases hc : g.coeff a = 0
    · simp [hc]
    · rw [hk _ hc]
  let p : MvPolynomial (Fin m) L := ∑ a ∈ Finset.range (e + 1),
    MvPolynomial.monomial (Finsupp.single i' a + Finsupp.single i (e - a)) (algebraMap k L (g.coeff a))
  have hcoeff : p.coeff (Finsupp.single i' e) = algebraMap k L g.leadingCoeff := by
    simp only [p, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_single e]
    · rw [Nat.sub_self, Finsupp.single_zero, add_zero, if_pos rfl]; rfl
    · intro a ha hae
      rw [if_neg]
      intro h
      have h' := congrArg (fun d : Fin m →₀ ℕ => d i) h
      simp [hii] at h'
      have := Finset.mem_range.1 ha
      omega
    · intro h; exact absurd (Finset.mem_range.2 (Nat.lt_succ_self e)) h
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
  have hlow := hG.2 p (Finsupp.single i' e)
  rw [hcoeff, heval] at hlow
  have hlc : g.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hg
  have h1 : normValuation Ω (L.val (algebraMap k L g.leadingCoeff)) = 1 := by
    rw [normValuation_eq_nnnorm, show L.val (algebraMap k L g.leadingCoeff) = algebraMap k Ω g.leadingCoeff from L.val.commutes _]
    exact NNReal.eq (by simpa using hk _ hlc)
  have hprod : ∏ j, ρ j ^ (Finsupp.single i' e) j = r ^ e := by
    rw [Fintype.prod_eq_single i' (fun j hj => by simp [Ne.symm hj])]
    simp [hρi']
  rw [h1, one_mul, hprod, normValuation_eq_nnnorm, nnnorm_mul, nnnorm_pow, hu] at hlow
  have hre : (0 : ℝ≥0) < r ^ e := pow_pos hr e
  have : (1 : ℝ≥0) ≤ ‖Polynomial.aeval (v i' / v i) g‖₊ := by
    refine le_of_mul_le_mul_left (a := r ^ e) ?_ hre
    rw [mul_one]; exact hlow
  have : (1 : ℝ) ≤ ‖Polynomial.aeval (v i' / v i) g‖ := by exact_mod_cast this
  linarith

theorem norm_aeval_div_eq_one_of_isGaussTuple_cons (hk : ∀ c : k, c ≠ 0 → ‖algebraMap k Ω c‖ = 1)
    {L : IntermediateField k Ω} {n : ℕ} {u : Ω} {b : Fin n → Ω} {ru : ℝ≥0} {rZ : Fin n → ℝ≥0}
    (hG : IsGaussTuple (normValuation Ω) L.val (Fin.cons u b : Fin (n + 1) → Ω) (Fin.cons ru rZ : Fin (n + 1) → ℝ≥0))
    (hr : 0 < ru) (j : Fin n) (hj : rZ j = ru) (g : Polynomial k) (hg : g ≠ 0) :
    ‖Polynomial.aeval (b j / u) g‖ = 1 := by
  have := norm_aeval_div_eq_one_of_isGaussTuple hk hG (i := 0) (i' := j.succ) (Fin.succ_ne_zero j).symm hr
    (by simp) (by simp [hj]) g hg
  simpa using this

end

section
variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem div_mem_centerRing_of_isMonomial {K : IntermediateField k Ω} (C : ValuationChart w K) {f g : Ω} (hf : C.IsMonomial f) (hg : C.IsMonomial g)
    (hfg : w f = w g) : f / g ∈ C.R ∧ w (f / g) = 1 := by
  obtain ⟨e, he, he1, a, rfl⟩ := hf
  obtain ⟨e', he', he1', b, rfl⟩ := hg
  have hx : ∀ i, C.x i ≠ 0 := C.valIndep.1
  have h0 : ∀ i, w (C.x i) ≠ 0 := fun i => (Valuation.ne_zero_iff w).2 (hx i)
  have hab : a = b := by
    simp only [map_mul, he1, he1', one_mul, map_prod, map_zpow₀] at hfg
    have : ∏ i, w (C.x i) ^ (a - b) i = 1 := by
      simp only [Pi.sub_apply, zpow_sub₀ (h0 _), Finset.prod_div_distrib, hfg]
      exact div_self (Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (h0 i))
    exact sub_eq_zero.1 (C.valIndep.2 _ this)
  subst hab
  have hP : ∏ i, C.x i ^ a i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hx i)
  rw [mul_div_mul_right _ _ hP]
  refine ⟨?_, by rw [map_div₀, he1, he1', div_one]⟩
  rw [div_eq_mul_inv]; exact Subalgebra.mul_mem _ he (C.inv_mem he' he1')

end

section
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}

theorem inv_mem_localHenselization_of_norm_eq_one [CompleteSpace Ω] [IsAlgClosed Ω] {L : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) L) {f : Ω}
    (hf : f ∈ localHenselization κg (normValuation Ω) C.R) (h1 : ‖f‖ = 1) : f⁻¹ ∈ localHenselization κg (normValuation Ω) C.R := by
  unfold localHenselization at hf ⊢
  rw [Desingularization.LogResolution.ThickLocalUniformization.henselValues.localHenselizationOver_eq] at hf ⊢
  exact (Desingularization.LogResolution.ThickLocalUniformization.henselValues.isValuationLocal_subring (Desingularization.LogResolution.ThickLocalUniformization.henselValues.isValuationLocal_centerSubring _ (fun _ => rfl) C.R fun x hx => by exact_mod_cast C.valuation_le_one hx) hf.1).inv f hf h1

theorem div_mem_localHenselization_of_norm_eq [CompleteSpace Ω] [IsAlgClosed Ω] {L : IntermediateField k Ω} (C' : ValuationChart (normValuation Ω) L) (S : Subalgebra k Ω)
    (hS : (S : Set Ω) = localHenselization κg (normValuation Ω) C'.R) {f g : Ω}
    (hf : ∃ e : Fin C'.r → ℤ, f / ∏ l, C'.x l ^ e l ∈ localHenselization κg (normValuation Ω) C'.R ∧ ‖f / ∏ l, C'.x l ^ e l‖ = 1)
    (hg : ∃ e : Fin C'.r → ℤ, g / ∏ l, C'.x l ^ e l ∈ localHenselization κg (normValuation Ω) C'.R ∧ ‖g / ∏ l, C'.x l ^ e l‖ = 1)
    (hfg : ‖f‖ = ‖g‖) : f / g ∈ localHenselization κg (normValuation Ω) C'.R ∧ ‖f / g‖ = 1 := by
  obtain ⟨a, hfa, hf1⟩ := hf
  obtain ⟨b, hgb, hg1⟩ := hg
  have hx : ∀ l, C'.x l ≠ 0 := C'.valIndep.1
  have hX : ∀ c : Fin C'.r → ℤ, ∏ l, C'.x l ^ c l ≠ 0 :=
    fun c => Finset.prod_ne_zero_iff.2 fun l _ => zpow_ne_zero _ (hx l)
  have hXn : ∀ c : Fin C'.r → ℤ, ‖∏ l, C'.x l ^ c l‖ ≠ 0 := fun c => norm_ne_zero_iff.2 (hX c)
  have hfX : ‖f‖ = ‖∏ l, C'.x l ^ a l‖ := by
    rw [norm_div, div_eq_one_iff_eq (hXn a)] at hf1; exact hf1
  have hgX : ‖g‖ = ‖∏ l, C'.x l ^ b l‖ := by
    rw [norm_div, div_eq_one_iff_eq (hXn b)] at hg1; exact hg1
  have hab : a = b := by
    have h0 : ∀ l, ‖C'.x l‖₊ ≠ 0 := fun l => nnnorm_ne_zero_iff.2 (hx l)
    have hE : ∏ l, ‖C'.x l‖₊ ^ a l = ∏ l, ‖C'.x l‖₊ ^ b l := by
      have := hfX.symm.trans (hfg.trans hgX)
      rw [← coe_nnnorm, ← coe_nnnorm] at this
      have := NNReal.eq this
      simpa only [nnnorm_prod, nnnorm_zpow] using this
    have : ∏ l, normValuation Ω (C'.x l) ^ (a - b) l = 1 := by
      simp only [normValuation_eq_nnnorm, Pi.sub_apply, zpow_sub₀ (h0 _), Finset.prod_div_distrib, hE]
      exact div_self (Finset.prod_ne_zero_iff.2 fun l _ => zpow_ne_zero _ (h0 l))
    exact sub_eq_zero.1 (C'.valIndep.2 _ this)
  subst hab
  have e : f / g = (f / ∏ l, C'.x l ^ a l) * (g / ∏ l, C'.x l ^ a l)⁻¹ := by
    have := hX a
    have hg0 : g ≠ 0 := by
      intro h; rw [h, zero_div, norm_zero] at hg1; exact zero_ne_one hg1
    field_simp
  rw [e]
  refine ⟨?_, by rw [norm_mul, norm_inv, hf1, hg1, inv_one, one_mul]⟩
  have hA : f / ∏ l, C'.x l ^ a l ∈ S := by rw [← SetLike.mem_coe, hS]; exact hfa
  have hB : (g / ∏ l, C'.x l ^ a l)⁻¹ ∈ S := by rw [← SetLike.mem_coe, hS]; exact inv_mem_localHenselization_of_norm_eq_one C' hgb hg1
  rw [← hS]; exact S.mul_mem hA hB

end

section
variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω]

theorem aeval_mem (S : Subalgebra k Ω) {ω : Ω} (h : ω ∈ S) (g : Polynomial k) :
    Polynomial.aeval ω g ∈ S := by
  have e : S.val (Polynomial.aeval (⟨ω, h⟩ : S) g) = Polynomial.aeval ω g :=
    (Polynomial.aeval_algHom_apply S.val (⟨ω, h⟩ : S) g).symm
  rw [← e]; exact (Polynomial.aeval (⟨ω, h⟩ : S) g).2

theorem coe_aeval_mk (S : Subalgebra k Ω) {ω : Ω} (h : ω ∈ S) (g : Polynomial k) :
    ((Polynomial.aeval (⟨ω, h⟩ : S) g : S) : Ω) = Polynomial.aeval ω g :=
  (Polynomial.aeval_algHom_apply S.val (⟨ω, h⟩ : S) g).symm

theorem mk_aeval (S : Subalgebra k Ω) {ω : Ω} (h : ω ∈ S) (g : Polynomial k) :
    (⟨Polynomial.aeval ω g, aeval_mem S h g⟩ : S) = Polynomial.aeval (⟨ω, h⟩ : S) g :=
  Subtype.ext (coe_aeval_mk S h g).symm

theorem map_aeval_mk {A : Type*} [CommRing A] [Algebra k A] (S : Subalgebra k Ω) (π : S →ₐ[k] A) {ω : Ω}
    (h : ω ∈ S) (g : Polynomial k) :
    π ⟨Polynomial.aeval ω g, aeval_mem S h g⟩ = Polynomial.aeval (π ⟨ω, h⟩) g := by
  rw [mk_aeval, Polynomial.aeval_algHom_apply]

end

end GaussTupleNorms
end Desingularization.LogResolution.AdditiveActions
