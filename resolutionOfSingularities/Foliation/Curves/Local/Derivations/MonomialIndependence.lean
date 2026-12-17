import Desingularization.MathlibCompat.PolynomialCoefficients
import Foliation.Curves.Local.Derivations.RelativeAlgebraicClosure

universe u

namespace Foliation.Curves.Local.Derivations

open MvPolynomial

variable {k Ω : Type u} [Field k] [NormedField Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K}

theorem natCast_mul_mem_divisibleValueGroup {γ : ℝ} (hγ : γ ∈ divisibleValueGroup K) (n : ℕ) : (n : ℝ) * γ ∈ divisibleValueGroup K := by
  rw [← nsmul_eq_mul]; exact (divisibleValueGroup K).toAddSubmonoid.nsmul_mem hγ n

theorem intCast_mul_mem_divisibleValueGroup {γ : ℝ} (hγ : γ ∈ divisibleValueGroup K) (n : ℤ) : (n : ℝ) * γ ∈ divisibleValueGroup K := by
  rw [← zsmul_eq_mul]; exact (divisibleValueGroup K).toAddSubgroup.zsmul_mem hγ n

theorem valuePow_natCast_mul (hF : F.IsMonomialFrame) {γ : ℝ} (hγ : γ ∈ divisibleValueGroup K) (n : ℕ) :
    F.valuePow ((n : ℝ) * γ) = F.valuePow γ ^ n := by
  induction n with
  | zero => simp [xpow_zero hF]
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, hF.valuePow_add _ (natCast_mul_mem_divisibleValueGroup hγ n) _ hγ, ih,
      pow_succ]

theorem xpow_sum (hF : F.IsMonomialFrame) {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, f i ∈ divisibleValueGroup K) : F.valuePow (∑ i ∈ s, f i) = ∏ i ∈ s, F.valuePow (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [xpow_zero hF]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha,
      hF.valuePow_add _ (hf a (Finset.mem_insert_self a s)) _
        ((divisibleValueGroup K).sum_mem fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

theorem xpow_neg_mul (hF : F.IsMonomialFrame) {γ : ℝ} (hγ : γ ∈ divisibleValueGroup K) : F.valuePow (-γ) * F.valuePow γ = 1 := by
  rw [← hF.valuePow_add _ ((divisibleValueGroup K).neg_mem hγ) _ hγ, neg_add_cancel, xpow_zero hF]

theorem xpow_intCast_mul (hF : F.IsMonomialFrame) {γ : ℝ} (hγ : γ ∈ divisibleValueGroup K) (n : ℤ) :
    F.valuePow ((n : ℝ) * γ) = F.valuePow γ ^ n := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · simp only [Int.cast_natCast, zpow_natCast]; exact valuePow_natCast_mul hF hγ m
  · rw [Int.cast_neg, Int.cast_natCast, neg_mul, xpow_neg hF (natCast_mul_mem_divisibleValueGroup hγ m),
      valuePow_natCast_mul hF hγ m, zpow_neg, zpow_natCast]

theorem BaseChart.lat_le_divisibleValueGroup {b : BaseChart F} (hb : b.IsBaseChart) {γ : ℝ} (hγ : γ ∈ b.lattice) : γ ∈ divisibleValueGroup K := by
  have : b.lattice ≤ (divisibleValueGroup K).toAddSubgroup := by
    rw [lattice, AddSubgroup.closure_le]
    rintro _ ⟨i, rfl⟩; exact hb.exponent_mem i
  exact this hγ

theorem BaseChart.prod_xp_pow (hF : F.IsMonomialFrame) {b : BaseChart F} (hb : b.IsBaseChart) (d : Fin F.valueRank → ℕ) :
    ∏ i, b.monomial i ^ d i = F.valuePow (∑ i, (d i : ℝ) * b.exponent i) := by
  rw [xpow_sum hF _ _ fun i _ => natCast_mul_mem_divisibleValueGroup (hb.exponent_mem i) (d i)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [valuePow_natCast_mul hF (hb.exponent_mem i)]; rfl

theorem BaseChart.exponentSum_injective {b : BaseChart F} (hb : b.IsBaseChart) :
    Function.Injective fun d : Fin F.valueRank → ℕ => ∑ i, (d i : ℝ) * b.exponent i := by
  intro d d' h
  simp only at h
  have h1 : ∑ i, ((d i : ℤ) - d' i) • b.exponent i = 0 := by
    simp only [zsmul_eq_mul, Int.cast_sub, Int.cast_natCast, sub_mul, Finset.sum_sub_distrib]
    rw [h, sub_self]
  have h2 := Fintype.linearIndependent_iff.1 hb.exponent_linearIndependent _ h1
  funext i
  have := h2 i
  omega

theorem algebraicIndependent_xp (h : IsStandardFramedSetup K F) (hL1 : MonomialExpansionFacts K F) (b : BaseChart F) (hb : b.IsBaseChart) :
    AlgebraicIndependent b.residueField b.monomial := by
  classical
  have hF := h.2
  rw [algebraicIndependent_iff]
  intro p hp
  by_contra hp0
  set e : (Fin F.valueRank →₀ ℕ) → ℝ := fun d => ∑ i, (d i : ℝ) * b.exponent i with he
  have einj : Function.Injective e := fun d d' hdd => by
    ext i; exact congrFun (BaseChart.exponentSum_injective hb (a₁ := ⇑d) (a₂ := ⇑d') hdd) i

  set s : Finset (Fin F.valueRank →₀ ℕ) := p.support
  set cf : ℝ → Ω := fun γ =>
    if hγ : ∃ d ∈ s, e d = γ then ((coeff hγ.choose p : b.residueField) : Ω) else 0 with hcf
  have hcf_e : ∀ d ∈ s, cf (e d) = ((coeff d p : b.residueField) : Ω) := by
    intro d hd
    have hex : ∃ d' ∈ s, e d' = e d := ⟨d, hd, rfl⟩
    simp only [hcf, dif_pos hex]
    rw [einj hex.choose_spec.2]
  have heval : (aeval b.monomial) p = ∑ γ ∈ s.image (fun d => e d), cf γ * F.valuePow γ := by
    rw [Finset.sum_image (fun d _ d' _ hdd => einj hdd)]
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [hcf_e d hd]
    congr 1
    rw [← BaseChart.prod_xp_pow hF hb]
  have hL := hL1.2.2.1 (s.image fun d => e d) cf (by
    intro γ hγ
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hγ
    refine ⟨(divisibleValueGroup K).sum_mem fun i _ => natCast_mul_mem_divisibleValueGroup (hb.exponent_mem i) _, ?_⟩
    rw [hcf_e d hd]
    exact hb.residueField_le (coeff d p).2)
  rw [← heval, hp] at hL
  have hnu0 : addVal (0 : Ω) = ⊤ := by simp [addVal]
  rw [hnu0] at hL
  obtain ⟨d, hd⟩ : s.Nonempty :=
    Finset.nonempty_iff_ne_empty.2 (mt MvPolynomial.support_eq_empty.1 hp0)
  have hmem : e d ∈ (s.image fun d => e d).filter (fun γ => cf γ ≠ 0) := by
    refine Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ hd, ?_⟩
    rw [hcf_e d hd]
    have := MvPolynomial.mem_support_iff.1 hd
    intro h0; apply this; exact_mod_cast h0
  have hle : (⨅ γ ∈ (s.image fun d => e d).filter (fun γ => cf γ ≠ 0), ((γ : ℝ) : EReal)) ≤
      ((e d : ℝ) : EReal) := biInf_le _ hmem
  rw [← hL] at hle
  exact EReal.coe_ne_top _ (top_le_iff.1 hle)

end Foliation.Curves.Local.Derivations
