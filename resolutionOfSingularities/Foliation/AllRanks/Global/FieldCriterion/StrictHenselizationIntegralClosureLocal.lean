import Foliation.AllRanks.Global.FieldCriterion.RootDescentStrictHenselization

noncomputable section

universe u

open Polynomial Classical Finset

namespace Foliation.AllRanks.Global.FieldCriterion

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem aeval_isSymmetric_mem_of_esymm_mem {d : ℕ} (p : MvPolynomial (Fin d) ℤ) (hp : p.IsSymmetric) (A : Subring E)
    (x : Fin d → E) (hx : ∀ j : ℕ, (Finset.univ.val.map x).esymm j ∈ A) : MvPolynomial.aeval x p ∈ A := by
  obtain ⟨q, hq⟩ := MvPolynomial.esymmAlgHom_surjective ℤ (σ := Fin d) (n := d) (by simp) ⟨p, hp⟩
  have hq' : p = MvPolynomial.aeval (fun i : Fin d => MvPolynomial.esymm (Fin d) ℤ (i + 1)) q := by
    rw [← MvPolynomial.esymmAlgHom_apply, hq]
  rw [hq']
  have key : ∀ q' : MvPolynomial (Fin d) ℤ,
      MvPolynomial.aeval x (MvPolynomial.aeval (fun i : Fin d => MvPolynomial.esymm (Fin d) ℤ (i + 1)) q') ∈ A := by
    intro q'
    induction q' using MvPolynomial.induction_on with
    | C a => rw [MvPolynomial.aeval_C, AlgHom.commutes, eq_intCast]; exact intCast_mem A a
    | add p q hp hq =>
      rw [_root_.map_add, _root_.map_add]; exact A.add_mem hp hq
    | mul_X p i hp =>
      rw [_root_.map_mul, _root_.map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_esymm_eq_multiset_esymm]
      exact A.mul_mem hp (hx _)
  exact key q

theorem integralClosureStrictHenselizationLocal [CharZero k] : IntegralClosureStrictHenselizationLocal k E := by
  intro hac V htriv S hS hSn y hy hv
  have := hac
  set H := Curves.LocalToGlobal.strictHenselizationAlongValuation hac htriv S hS hSn with hHdef
  have hHV : ∀ c ∈ H, c ∈ V := fun c hc => Curves.LocalToGlobal.StrictHenselisationInClosure.mem_valuationSubring_of_mem_strictHenselizationAlongValuation hc
  obtain ⟨f, hfm, hf⟩ := hy
  set fE := f.map (algebraMap H E) with hfE
  have hfEm : fE.Monic := hfm.map _
  have hfEc : ∀ i, fE.coeff i ∈ H := fun i => by rw [hfE, coeff_map]; exact (f.coeff i).2
  set R := fE.roots with hR
  have hsplit : fE = (R.map (fun t => X - C t)).prod := (IsAlgClosed.splits fE).eq_prod_roots_of_monic hfEm
  set Lr := R.toList with hLr
  set d := Lr.length with hd
  let x : Fin d → E := fun i => Lr.get i
  have hxR : Finset.univ.val.map x = R := by
    rw [Fin.univ_val_map]
    show ((List.ofFn (fun i : Fin Lr.length => Lr.get i) : List E) : Multiset E) = R
    rw [List.ofFn_get, Multiset.coe_toList]

  have hesymm : ∀ j : ℕ, (Finset.univ.val.map x).esymm j ∈ H.toSubring := by
    intro j
    rw [hxR]
    show R.esymm j ∈ H
    rcases le_or_gt j (Multiset.card R) with hj | hj
    · have hc := Multiset.prod_X_sub_C_coeff R (k := Multiset.card R - j) (Nat.sub_le _ _)
      rw [← hsplit, Nat.sub_sub_self hj] at hc
      have e : R.esymm j = (-1) ^ j * fE.coeff (Multiset.card R - j) := by
        rw [hc, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
      rw [e]
      exact H.mul_mem (H.pow_mem (H.neg_mem H.one_mem) _) (hfEc _)
    · rw [Multiset.esymm, Multiset.powersetCard_eq_empty _ hj]; simp

  have hxroot : ∀ i, fE.IsRoot (x i) := by
    intro i
    have hm : x i ∈ R := by rw [← hxR]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ i)
    exact (mem_roots hfEm.ne_zero).1 hm
  have hxV : ∀ i, x i ∈ V := fun i =>
    Foliation.Curves.LocalToGlobal.mem_of_isRoot_of_monic_of_coeff_mem V fE hfEm (fun j => hHV _ (hfEc j)) (hxroot i)
  have hxI : ∀ i, IsIntegral H (x i) := fun i => ⟨f, hfm, by
    have := hxroot i
    rw [IsRoot, hfE, eval_map] at this
    exact this⟩
  have hxle : ∀ i, V.valuation (x i) ≤ 1 := fun i => (V.valuation_le_one_iff _).2 (hxV i)

  set U : Finset (Fin d) := Finset.univ.filter (fun i => V.valuation (x i) = 1) with hU
  set r := U.card with hr
  set P : Finset (Finset (Fin d)) := Finset.powersetCard r Finset.univ with hP
  have hUP : U ∈ P := Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, rfl⟩
  set c₀ := ∏ i ∈ U, x i with hc₀
  have hc₀v : V.valuation c₀ = 1 := by
    rw [hc₀, _root_.map_prod]
    exact Finset.prod_eq_one (fun i hi => (Finset.mem_filter.1 hi).2)
  have hother : ∀ s ∈ P.erase U, V.valuation (∏ i ∈ s, x i) < 1 := by
    intro s hs
    obtain ⟨hsU, hsP⟩ := Finset.mem_erase.1 hs
    have hcard : s.card = U.card := (Finset.mem_powersetCard.1 hsP).2
    have hex : ∃ i ∈ s, i ∉ U := by
      by_contra hno
      push Not at hno
      exact hsU (Finset.eq_of_subset_of_card_le hno (by rw [hcard]))
    obtain ⟨i, his, hiU⟩ := hex
    have hilt : V.valuation (x i) < 1 := by
      refine lt_of_le_of_ne (hxle i) (fun h1 => hiU ?_)
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩
    rw [← Finset.mul_prod_erase s x his, _root_.map_mul, _root_.map_prod]
    calc V.valuation (x i) * ∏ j ∈ s.erase i, V.valuation (x j) ≤ V.valuation (x i) * 1 :=
          mul_le_mul' le_rfl (Finset.prod_le_one' (fun j _ => hxle j))
      _ < 1 := by rw [mul_one]; exact hilt

  let Φ : Polynomial (MvPolynomial (Fin d) ℤ) := ∏ s ∈ P, (X - C (∏ i ∈ s, MvPolynomial.X i))
  have hΦsym : ∀ j, (Φ.coeff j).IsSymmetric := by
    intro j e
    have hmap : Φ.map (MvPolynomial.rename e).toRingHom = Φ := by
      simp only [Φ, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, _root_.map_prod, MvPolynomial.rename_X]
      refine Finset.prod_bij' (fun s _ => s.map e.toEmbedding) (fun s _ => s.map e.symm.toEmbedding)
        ?_ ?_ ?_ ?_ ?_
      · intro s hs
        rw [hP, Finset.mem_powersetCard] at hs ⊢
        exact ⟨Finset.subset_univ _, by rw [Finset.card_map]; exact hs.2⟩
      · intro s hs
        rw [hP, Finset.mem_powersetCard] at hs ⊢
        exact ⟨Finset.subset_univ _, by rw [Finset.card_map]; exact hs.2⟩
      · intro s _; ext i; simp
      · intro s _; ext i; simp
      · intro s _
        rw [Finset.prod_map]; rfl
    have := congrArg (fun q => q.coeff j) hmap
    simp only [coeff_map] at this
    exact this

  set G : E[X] := Φ.map (MvPolynomial.aeval x).toRingHom with hG
  have hGprod : G = ∏ s ∈ P, (X - C (∏ i ∈ s, x i)) := by
    simp only [hG, Φ, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, _root_.map_prod, MvPolynomial.aeval_X]
  have hGc : ∀ j, G.coeff j ∈ H := by
    intro j
    rw [hG, coeff_map]
    exact aeval_isSymmetric_mem_of_esymm_mem _ (hΦsym j) H.toSubring x hesymm
  have hGm : G.Monic := by
    rw [hGprod]; exact monic_prod_of_monic _ _ (fun s _ => monic_X_sub_C _)
  have hGsplit : G = (X - C c₀) * ∏ s ∈ P.erase U, (X - C (∏ i ∈ s, x i)) := by
    rw [hGprod, ← Finset.mul_prod_erase P _ hUP]
  have hGroot : G.IsRoot c₀ := by
    rw [hGsplit, IsRoot, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul]
  have hGd : V.valuation (G.derivative.eval c₀) = 1 := by
    rw [hGsplit, derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul, eval_add,
      eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero, eval_prod, _root_.map_prod]
    refine Finset.prod_eq_one (fun s hs => ?_)
    rw [eval_sub, eval_X, eval_C, sub_eq_add_neg,
      Valuation.map_add_eq_of_lt_left _ (by rw [Valuation.map_neg, hc₀v]; exact hother s hs), hc₀v]
  have hc₀H : c₀ ∈ H := Curves.LocalToGlobal.StrictHenselisationInClosure.mem_strictHenselizationAlongValuation_of_simple_root G hGm hGc hGroot hGd
  have hc₀i : c₀⁻¹ ∈ H := Curves.LocalToGlobal.StrictHenselisationInClosure.inv_mem_strictHenselizationAlongValuation hc₀H hc₀v

  have hyR : y ∈ R := by
    rw [hR, mem_roots hfEm.ne_zero, IsRoot, hfE, eval_map]; exact hf
  rw [← hxR] at hyR
  obtain ⟨i₀, -, hi₀⟩ := Multiset.mem_map.1 hyR
  have hi₀U : i₀ ∈ U := Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [hi₀]; exact hv⟩
  have hc₀0 : c₀ ≠ 0 := Foliation.Curves.LocalToGlobal.ne_zero_of_valuation_eq_one V hc₀v
  have hyinv : y⁻¹ = c₀⁻¹ * ∏ i ∈ U.erase i₀, x i := by
    have e : c₀ = y * ∏ i ∈ U.erase i₀, x i := by rw [hc₀, ← Finset.mul_prod_erase U x hi₀U, hi₀]
    have hy0 : y ≠ 0 := Foliation.Curves.LocalToGlobal.ne_zero_of_valuation_eq_one V hv
    refine inv_eq_of_mul_eq_one_right ?_
    rw [mul_left_comm, ← e, inv_mul_cancel₀ hc₀0]
  rw [hyinv]
  have hmem : c₀⁻¹ * ∏ i ∈ U.erase i₀, x i ∈ integralClosure H E := by
    refine Subalgebra.mul_mem _ ?_ (Subalgebra.prod_mem _ (fun i _ => hxI i))
    have := (isIntegral_algebraMap : IsIntegral H (algebraMap H E ⟨c₀⁻¹, hc₀i⟩))
    exact this
  exact hmem

end Foliation.AllRanks.Global.FieldCriterion
