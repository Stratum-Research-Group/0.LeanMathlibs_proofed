import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.CubeCharts
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeGradingDetermined

section
variable {L K' : Type*} [Field L] [Field K'] [Algebra L K'] {ι : Type*} [Fintype ι]

theorem eq_zero_of_sum_mul_prod_zpow_eq_zero (v : ι → K') (hv : AlgebraicIndependent L v) (T : Finset (ι → ℤ))
    (c : (ι → ℤ) → L) (h : ∑ e ∈ T, algebraMap L K' (c e) * ∏ a, v a ^ e a = 0) :
    ∀ e ∈ T, c e = 0 := by
  classical
  set m : ι → ℕ := fun a => ∑ e ∈ T, (e a).natAbs with hm
  have hle : ∀ e ∈ T, ∀ a, 0 ≤ e a + m a := by
    intro e he a
    have h1 : (e a).natAbs ≤ m a :=
      Finset.single_le_sum (f := fun e : ι → ℤ => (e a).natAbs) (fun _ _ => Nat.zero_le _) he
    have h2 : ((e a).natAbs : ℤ) ≤ (m a : ℤ) := by exact_mod_cast h1
    have h3 : -e a ≤ ((e a).natAbs : ℤ) := by omega
    omega
  let d : (ι → ℤ) → (ι →₀ ℕ) := fun e => Finsupp.equivFunOnFinite.symm (fun a => (e a + m a).toNat)
  have hdapp : ∀ e a, d e a = (e a + m a).toNat := fun e a => rfl
  have hd : ∀ e ∈ T, ∀ e' ∈ T, d e = d e' → e = e' := by
    intro e he e' he' hde
    funext a
    have h0 := congrArg (fun f => f a) hde
    simp only [hdapp] at h0
    have h1 := hle e he a
    have h2 := hle e' he' a
    omega
  have hv0 : ∀ a, v a ≠ 0 := fun a => hv.ne_zero a
  have hmono : ∀ e ∈ T, (∏ a, v a ^ e a) * ∏ a, v a ^ (m a) = (d e).prod fun a n => v a ^ n := by
    intro e he
    rw [Finsupp.prod_fintype _ _ (fun a => pow_zero _), ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [hdapp, ← zpow_natCast, ← zpow_natCast (v a), ← zpow_add₀ (hv0 a)]
    congr 1
    have := hle e he a
    omega
  let p : MvPolynomial ι L := ∑ e ∈ T, MvPolynomial.monomial (d e) (c e)
  have hp : MvPolynomial.aeval v p = 0 := by
    simp only [p, map_sum, MvPolynomial.aeval_monomial]
    rw [Finset.sum_congr rfl (fun e he => by rw [← hmono e he, ← mul_assoc]), ← Finset.sum_mul, h,
      zero_mul]
  have hinj : Function.Injective (MvPolynomial.aeval v : MvPolynomial ι L →ₐ[L] K') := hv
  have hp0 : p = 0 := hinj (by rw [hp, map_zero])
  intro e he
  have h0 := congrArg (MvPolynomial.coeff (d e)) hp0
  rw [MvPolynomial.coeff_zero_apply] at h0
  simp only [p, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial] at h0
  rw [Finset.sum_eq_single e (fun e' he' hne => if_neg (fun h => hne (hd e' he' e he h)))
    (fun h => absurd he h), if_pos rfl] at h0
  exact h0
end

section
variable {k L : Type*} [Field k] [Field L] [Algebra k L] {M : Type*} [AddCommGroup M]

theorem le_of_exists_eq_div (P Q : M → Submodule k L)
    (hPmul : ∀ u u' x y, x ∈ P u → y ∈ P u' → x * y ∈ P (u + u'))
    (hPind : iSupIndep P) (hle : ∀ u, Q u ≤ P u)
    (hQmul : ∀ u u' x y, x ∈ Q u → y ∈ Q u' → x * y ∈ Q (u + u'))
    (hQinv : ∀ u x, x ∈ Q u → x⁻¹ ∈ Q (-u))
    (hfrac : ∀ x : L, ∃ a ∈ ⨆ u, Q u, ∃ b ∈ ⨆ u, Q u, b ≠ 0 ∧ x = a / b) (w : M) :
    P w ≤ Q w := by
  classical
  intro x hx
  obtain ⟨a, ha, b, hb, hb0, hxab⟩ := hfrac x
  obtain ⟨α, hα, hαs⟩ := (Submodule.mem_iSup_iff_exists_finsupp Q a).mp ha
  obtain ⟨β, hβ, hβs⟩ := (Submodule.mem_iSup_iff_exists_finsupp Q b).mp hb
  have hex : ∃ u0, β u0 ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hb0
    rw [← hβs, Finsupp.sum]
    exact Finset.sum_eq_zero fun u _ => hcon u
  obtain ⟨u0, hu0⟩ := hex
  have hxb : x * b = a := by rw [hxab, div_mul_cancel₀ _ hb0]
  let s : Finset M := β.support.image (· + w) ∪ α.support
  let g : M → L := fun u => x * β (u - w)
  have hg : ∀ u, g u ∈ P u := fun u => by
    have := hPmul w (u - w) x (β (u - w)) hx (hle _ (hβ _))
    rwa [add_sub_cancel] at this
  have hsum_g : ∑ u ∈ s, g u = x * b := by
    rw [← hβs, Finsupp.sum, Finset.mul_sum]
    rw [← Finset.sum_subset (Finset.subset_union_left) ?_]
    · rw [Finset.sum_image (fun a _ b _ h => add_right_cancel h)]
      refine Finset.sum_congr rfl fun u _ => ?_
      simp only [g, add_sub_cancel_right]
    · intro u _ hu
      have h0 : β (u - w) = 0 := by
        by_contra h
        exact hu (Finset.mem_image.mpr ⟨u - w, Finsupp.mem_support_iff.mpr h, sub_add_cancel u w⟩)
      simp only [g, h0, mul_zero]
  have hsum_a : ∑ u ∈ s, α u = a := by
    rw [← hαs, Finsupp.sum]
    exact (Finset.sum_subset Finset.subset_union_right
      (fun u _ hu => Finsupp.notMem_support_iff.mp hu)).symm
  have heq := (iSupIndep_iff_finsetSum_eq_imp_eq P).mp hPind s g α
    (fun u _ => ⟨hg u, hle _ (hα u)⟩) (by rw [hsum_g, hsum_a, hxb])
  have hmem : u0 + w ∈ s :=
    Finset.mem_union_left _ (Finset.mem_image.mpr ⟨u0, Finsupp.mem_support_iff.mpr hu0, rfl⟩)
  have h1 := heq _ hmem
  simp only [g, add_sub_cancel_right] at h1
  have hx' : x = α (u0 + w) * (β u0)⁻¹ := by rw [← h1, mul_assoc, mul_inv_cancel₀ hu0, mul_one]
  rw [hx']
  have h2 := hQmul _ _ _ _ (hα (u0 + w)) (hQinv _ _ (hβ u0))
  have e : u0 + w + -u0 = w := by abel
  rwa [e] at h2
end

section
variable {k L : Type*} [Field k] [Field L] [Algebra k L] {M : Type*} [AddCommGroup M]

theorem mul_mem_iSup (Q : M → Submodule k L)
    (hQmul : ∀ u u' x y, x ∈ Q u → y ∈ Q u' → x * y ∈ Q (u + u')) {a b : L}
    (ha : a ∈ ⨆ u, Q u) (hb : b ∈ ⨆ u, Q u) : a * b ∈ ⨆ u, Q u := by
  refine Submodule.iSup_induction Q (motive := fun a => a * b ∈ ⨆ u, Q u) ha ?_ (by simp) ?_
  · intro u a hau
    refine Submodule.iSup_induction Q (motive := fun b => a * b ∈ ⨆ u, Q u) hb ?_ (by simp) ?_
    · intro u' b hbu'
      exact Submodule.mem_iSup_of_mem _ (hQmul _ _ _ _ hau hbu')
    · intro x y hx hy
      rw [mul_add]
      exact add_mem hx hy
  · intro x y hx hy
    rw [add_mul]
    exact add_mem hx hy

def gradedFractionField (Q : M → Submodule k L)
    (hQmul : ∀ u u' x y, x ∈ Q u → y ∈ Q u' → x * y ∈ Q (u + u')) (hone : (1 : L) ∈ Q 0) :
    IntermediateField k L where
  carrier := {x | ∃ a ∈ ⨆ u, Q u, ∃ b ∈ ⨆ u, Q u, b ≠ 0 ∧ x = a / b}
  mul_mem' := by
    rintro _ _ ⟨a, ha, b, hb, hb0, rfl⟩ ⟨c, hc, d, hd, hd0, rfl⟩
    exact ⟨a * c, mul_mem_iSup Q hQmul ha hc, b * d, mul_mem_iSup Q hQmul hb hd,
      mul_ne_zero hb0 hd0, by rw [div_mul_div_comm]⟩
  one_mem' := ⟨1, Submodule.mem_iSup_of_mem 0 hone, 1, Submodule.mem_iSup_of_mem 0 hone,
    one_ne_zero, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, b, hb, hb0, rfl⟩ ⟨c, hc, d, hd, hd0, rfl⟩
    exact ⟨a * d + b * c, add_mem (mul_mem_iSup Q hQmul ha hd) (mul_mem_iSup Q hQmul hb hc),
      b * d, mul_mem_iSup Q hQmul hb hd, mul_ne_zero hb0 hd0, by rw [div_add_div _ _ hb0 hd0]⟩
  zero_mem' := ⟨0, zero_mem _, 1, Submodule.mem_iSup_of_mem 0 hone, one_ne_zero, by simp⟩
  algebraMap_mem' := by
    intro r
    refine ⟨r • 1, Submodule.smul_mem _ r (Submodule.mem_iSup_of_mem 0 hone), 1,
      Submodule.mem_iSup_of_mem 0 hone, one_ne_zero, ?_⟩
    rw [div_one, Algebra.algebraMap_eq_smul_one]
  inv_mem' := by
    rintro _ ⟨a, ha, b, hb, hb0, rfl⟩
    by_cases ha0 : a = 0
    · exact ⟨0, zero_mem _, 1, Submodule.mem_iSup_of_mem 0 hone, one_ne_zero, by simp [ha0]⟩
    · exact ⟨b, hb, a, ha, ha0, by rw [inv_div]⟩

theorem exists_eq_div_of_adjoin_eq_top (Q : M → Submodule k L)
    (hQmul : ∀ u u' x y, x ∈ Q u → y ∈ Q u' → x * y ∈ Q (u + u')) (hone : (1 : L) ∈ Q 0)
    (T : Set L) (hT : IntermediateField.adjoin k T = ⊤)
    (hTf : ∀ t ∈ T, ∃ a ∈ ⨆ u, Q u, ∃ b ∈ ⨆ u, Q u, b ≠ 0 ∧ t = a / b) :
    ∀ x : L, ∃ a ∈ ⨆ u, Q u, ∃ b ∈ ⨆ u, Q u, b ≠ 0 ∧ x = a / b := by
  intro x
  have hle : IntermediateField.adjoin k T ≤ gradedFractionField Q hQmul hone :=
    IntermediateField.adjoin_le_iff.mpr hTf
  rw [hT] at hle
  exact hle (IntermediateField.mem_top (x := x))
end
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeGradingDetermined
