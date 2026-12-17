import Desingularization.LogResolution.PurelyInseparableApproximation.PurelyInseparableClosureApproximation
open Polynomial

universe u
namespace Desingularization.LogResolution.DeckTransformations.RestrictedSeriesEvaluation

section
variable {F : Type u} [NormedField F] [IsUltrametricDist F] {p : ℕ} [Fact p.Prime] [CharP F p]

omit [IsUltrametricDist F] [Fact p.Prime] [CharP F p] in
lemma taylor_prod_X_sub_C (α : F) (R : Multiset F) :
    taylor α ((R.map fun ρ => X - C ρ).prod) =
      ((R.map fun ρ => ρ - α).map fun d => X - C d).prod := by
  induction R using Multiset.induction_on with
  | empty => simp [taylor_one]
  | cons a R ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, taylor_mul, ih, map_sub, taylor_X, taylor_C]
    ring

omit [Fact p.Prime] [CharP F p] in
lemma norm_sub_le_of_hasseDeriv_eval_eq_zero (p : ℕ) [Fact p.Prime] [CharP F p] (f : F[X]) (hf : f.Monic) (α : F) {r : ℝ} (hr : 0 ≤ r)
    (hroot : ∀ ρ ∈ f.roots, ‖α - ρ‖ ≤ r) (hsplit : Multiset.card f.roots = f.natDegree)
    (j : ℕ) (hj : j ≤ f.natDegree) (hc : ((f.natDegree.choose j : ℕ) : F) ≠ 0) (ζ : F)
    (hζ : (Polynomial.hasseDeriv j f).eval ζ = 0) : ‖α - ζ‖ ≤ r := by
  by_contra hlt
  push Not at hlt
  set n := f.natDegree with hn
  set T := taylor α f with hTdef
  have hT : T = ((f.roots.map fun ρ => ρ - α).map fun d => X - C d).prod := by
    rw [hTdef, ← taylor_prod_X_sub_C]; congr 1
    exact (prod_multiset_X_sub_C_of_monic_of_roots_card_eq hf hsplit).symm
  have hTb : ∀ k, ‖T.coeff k‖ ≤ r ^ (n - k) := by
    intro k
    have := norm_coeff_prod_X_sub_C_le_pow hr (f.roots.map fun ρ => ρ - α) ?_ k
    · rwa [Multiset.card_map, hsplit, ← hT] at this
    · intro d hd
      obtain ⟨ρ, hρ, rfl⟩ := Multiset.mem_map.1 hd
      rw [norm_sub_rev]; exact hroot ρ hρ
  have hTn : T.coeff n = 1 := by
    have hm : ((f.roots.map fun ρ => ρ - α).map fun d => X - C d).prod.Monic :=
      monic_multiset_prod_of_monic _ _ (fun d _ => monic_X_sub_C d)
    have hd := natDegree_multiset_prod_X_sub_C_eq_card (f.roots.map fun ρ => ρ - α)
    rw [Multiset.card_map, hsplit] at hd
    have := hm.leadingCoeff
    rw [leadingCoeff, hd] at this
    rw [hT]; exact this
  set g := Polynomial.hasseDeriv j f with hg
  have hgc : ∀ i, (taylor α g).coeff i = ((i + j).choose i : F) * T.coeff (i + j) := by
    intro i
    rw [taylor_coeff, hTdef, taylor_coeff]
    have := congrArg (fun L => L f) (hasseDeriv_comp (R := F) i j)
    simp only [LinearMap.comp_apply, LinearMap.smul_apply] at this
    rw [hg, this, eval_smul, nsmul_eq_mul]
  set Y := ζ - α with hYdef
  have hY : ‖Y‖ = ‖α - ζ‖ := norm_sub_rev _ _
  have hev : (taylor α g).eval Y = 0 := by
    rw [taylor_eval, hYdef, sub_add_cancel]; exact hζ
  have hdeg : (taylor α g).natDegree < n - j + 1 := by
    rw [natDegree_taylor]; exact Nat.lt_succ_of_le (natDegree_hasseDeriv_le f j)
  rw [eval_eq_sum_range' hdeg, Finset.sum_range_succ] at hev
  have hcoef : (taylor α g).coeff (n - j) = ((n.choose j : ℕ) : F) := by
    rw [hgc, Nat.sub_add_cancel hj, Nat.choose_symm hj, hTn, mul_one]
  set top := (taylor α g).coeff (n - j) * Y ^ (n - j) with htopdef
  have htop : ‖top‖ = ‖Y‖ ^ (n - j) := by
    rw [htopdef, norm_mul, norm_pow, hcoef, norm_natCast_eq_one_of_ne_zero p hc, one_mul]
  have hYpos : 0 < ‖Y‖ := hY ▸ (hr.trans_lt hlt)
  have hrest : ‖∑ i ∈ Finset.range (n - j), (taylor α g).coeff i * Y ^ i‖ < ‖Y‖ ^ (n - j) := by
    apply norm_sum_lt_of_forall_lt _ _ (by positivity)
    intro i hi
    rw [Finset.mem_range] at hi
    rw [hgc, norm_mul, norm_mul, norm_pow]
    have h1 : ‖((i + j).choose i : F)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one (R := F) _
    have h2 : ‖T.coeff (i + j)‖ ≤ r ^ (n - (i + j)) := hTb _
    have h3 : r ^ (n - (i + j)) * ‖Y‖ ^ i < ‖Y‖ ^ (n - j) := by
      have : n - j = (n - (i + j)) + i := by omega
      rw [this, pow_add]
      exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ (hY ▸ hlt) hr (by omega)) (by positivity)
    calc ‖((i + j).choose i : F)‖ * ‖T.coeff (i + j)‖ * ‖Y‖ ^ i
        ≤ 1 * r ^ (n - (i + j)) * ‖Y‖ ^ i := by gcongr
      _ < _ := by rw [one_mul]; exact h3
  have hfin := norm_add_eq_left_of_lt (a := top) (hrest.trans_le htop.ge)
  rw [add_comm] at hev
  rw [hev, norm_zero, htop] at hfin
  exact absurd hfin.symm (pow_pos hYpos _).ne'

end

section
variable {F : Type u} [NormedField F] [IsUltrametricDist F] [IsAlgClosed F] {p : ℕ}
  [Fact p.Prime] [CharP F p]

theorem exists_near_mem_purelyInseparableClosure_of_roots_near (K : Subfield F) (f : F[X]) (hf : f.Monic) (hdeg : 0 < f.natDegree)
    (hK : ∀ n, f.coeff n ∈ K) (α : F) {r r' : ℝ} (hr : 0 ≤ r) (hrr : r < r')
    (hroot : ∀ ρ ∈ f.roots, ‖α - ρ‖ ≤ r) : ∃ t ∈ purelyInseparableClosure p K, ‖α - t‖ ≤ r' := by
  have hp := (Fact.out : p.Prime)
  obtain ⟨s, m, hnm, hm⟩ := Nat.exists_eq_pow_mul_and_not_dvd hdeg.ne' p hp.ne_one
  set n := f.natDegree with hn
  have hsn : p ^ s ≤ n := by
    rw [hm]; exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero fun h => by simp [h] at hm; omega)
  set j := n - p ^ s with hj
  have hjn : j ≤ n := Nat.sub_le _ _
  have hsplit : Multiset.card f.roots = f.natDegree := IsAlgClosed.card_roots_eq_natDegree
  set c : F := ((n.choose j : ℕ) : F) with hcdef
  have hc : c ≠ 0 := by
    rw [hcdef, hj, Nat.choose_symm hsn, hm, natCast_choose_pow_mul_pow_eq]
    exact fun h => hnm ((CharP.cast_eq_zero_iff F p m).1 h)
  set g0 := Polynomial.hasseDeriv j f with hg0
  have hg0c : ∀ i, g0.coeff i = ((i + j).choose j : F) * f.coeff (i + j) := fun i => by
    rw [hg0, hasseDeriv_coeff]
  have hg0top : g0.coeff (p ^ s) = c := by
    rw [hg0c, show p ^ s + j = n by omega, hf.coeff_natDegree, mul_one]
  have hg0deg : g0.natDegree = p ^ s :=
    natDegree_eq_of_le_of_coeff_ne_zero ((natDegree_hasseDeriv_le f j).trans (by omega))
      (by rw [hg0top]; exact hc)
  set g := C c⁻¹ * g0 with hgdef
  have hgdeg : g.natDegree = p ^ s := by rw [hgdef, natDegree_C_mul (inv_ne_zero hc), hg0deg]
  have hgm : g.Monic := by
    rw [Monic, leadingCoeff, hgdeg, hgdef, coeff_C_mul, hg0top, inv_mul_cancel₀ hc]
  have hgK : ∀ i, g.coeff i ∈ purelyInseparableClosure p K := by
    intro i
    apply le_purelyInseparableClosure K
    rw [hgdef, coeff_C_mul, hg0c]
    exact K.mul_mem (K.inv_mem (natCast_mem K _)) (K.mul_mem (natCast_mem K _) (hK _))
  have hgroot : ∀ ρ ∈ g.roots, ‖α - ρ‖ ≤ r := by
    intro ρ hρ
    have h1 := isRoot_of_mem_roots hρ
    rw [IsRoot, hgdef, eval_mul, eval_C] at h1
    have h2 : g0.eval ρ = 0 := (mul_eq_zero.1 h1).resolve_left (inv_ne_zero hc)
    exact norm_sub_le_of_hasseDeriv_eval_eq_zero p f hf α hr hroot hsplit j hjn hc ρ h2
  exact exists_near_mem_purelyInseparableClosure_of_natDegree_eq_pow K g s hgm hgdeg hgK α hr hrr hgroot

end
end Desingularization.LogResolution.DeckTransformations.RestrictedSeriesEvaluation
