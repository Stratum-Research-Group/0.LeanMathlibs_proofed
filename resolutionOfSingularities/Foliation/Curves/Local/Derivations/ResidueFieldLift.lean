import Foliation.Curves.Local.Derivations.UltrametricSums

open Polynomial

universe u

namespace Foliation.Curves.Local.Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [Algebra k Ω]

def IsTrivialNormOn (E : IntermediateField k Ω) : Prop := ∀ e ∈ E, e ≠ 0 → ‖e‖ = 1

theorem one_le_multiset_prod (m : Multiset ℝ) (h : ∀ x ∈ m, 1 ≤ x) : 1 ≤ m.prod := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    rw [Multiset.prod_cons]
    have ha := h a (Multiset.mem_cons_self a m)
    have hm := ih fun x hx => h x (Multiset.mem_cons_of_mem hx)
    nlinarith

theorem norm_multiset_prod_eq_prod_norm (m : Multiset Ω) : ‖m.prod‖ = (m.map (fun x => ‖x‖)).prod := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih => rw [Multiset.prod_cons, norm_mul, ih, Multiset.map_cons, Multiset.prod_cons]

theorem mem_relAlgClosure_of_root {E : IntermediateField k Ω} {p : Polynomial Ω} (hp : p ≠ 0)
    (hcoef : ∀ i, p.coeff i ∈ E) {r : Ω} (hr : p.IsRoot r) : r ∈ relAlgClosure E := by
  rw [mem_relAlgClosure_iff]
  have hl : p ∈ lifts (algebraMap E Ω) := by
    rw [lifts_iff_coeff_lifts]
    intro n
    exact ⟨⟨p.coeff n, hcoef n⟩, rfl⟩
  obtain ⟨q, hq⟩ := (mem_lifts p).mp hl
  have hq0 : q ≠ 0 := by rintro rfl; exact hp (by rw [← hq, Polynomial.map_zero])
  refine IsAlgebraic.isIntegral ⟨q, hq0, ?_⟩
  rw [aeval_def, eval₂_eq_eval_map, hq]
  exact hr

section
variable {K : IntermediateField k Ω} {F : MonomialFrame K}

theorem isTrivialNormOn_adjoin_t (hF : F.IsMonomialFrame) :
    IsTrivialNormOn (IntermediateField.adjoin k (Set.range F.residueCoord)) := by
  intro e he hne
  obtain ⟨r, s, rfl⟩ := (IntermediateField.mem_adjoin_range_iff _ _ _).mp he
  have hs : MvPolynomial.aeval F.residueCoord s ≠ 0 := by intro h0; apply hne; rw [h0, div_zero]
  have hr : MvPolynomial.aeval F.residueCoord r ≠ 0 := by intro h0; apply hne; rw [h0, zero_div]
  have hs' : s ≠ 0 := by rintro rfl; exact hs (_root_.map_zero _)
  have hr' : r ≠ 0 := by rintro rfl; exact hr (_root_.map_zero _)
  rw [norm_div, hF.residueCoord_algIndep r hr', hF.residueCoord_algIndep s hs', div_one]
end

variable [IsUltrametricDist Ω]

theorem norm_eq_one_of_isIntegral {E : IntermediateField k Ω} (hE : IsTrivialNormOn E) {c : Ω}
    (hc : IsIntegral E c) (hc0 : c ≠ 0) : ‖c‖ = 1 := by
  classical
  obtain ⟨p, hpm, hp⟩ := hc
  by_contra hne1
  let f : ℕ → Ω := fun i => algebraMap E Ω (p.coeff i) * c ^ i
  have hsum : ∑ i ∈ Finset.range (p.natDegree + 1), f i = 0 := by
    rw [← hp, eval₂_eq_sum_range]
  have hfn : f p.natDegree ≠ 0 := by
    simp only [f, hpm.coeff_natDegree, _root_.map_one, one_mul]
    exact pow_ne_zero _ hc0
  obtain ⟨i, -, j, -, hij, hfi, heq, -⟩ := exists_ne_norm_eq_max_of_sum_eq_zero _ f hsum
    ⟨p.natDegree, Finset.self_mem_range_succ _, hfn⟩
  have hfj : f j ≠ 0 := by
    intro h0; rw [h0, norm_zero] at heq; exact hfi (norm_eq_zero.mp heq)
  have hci : ((p.coeff i : E) : Ω) ≠ 0 := fun h0 => hfi (by simp [f, h0])
  have hcj : ((p.coeff j : E) : Ω) ≠ 0 := fun h0 => hfj (by simp [f, h0])
  have hi1 := hE _ (p.coeff i).2 hci
  have hj1 := hE _ (p.coeff j).2 hcj
  simp only [f, norm_mul, norm_pow, IntermediateField.algebraMap_apply] at heq
  rw [hi1, hj1, one_mul, one_mul] at heq
  exact hij ((pow_right_inj₀ (norm_pos_iff.mpr hc0) hne1).mp heq)

theorem isTrivialNormOn_relAlgClosure {E : IntermediateField k Ω} (hE : IsTrivialNormOn E) : IsTrivialNormOn (relAlgClosure E) :=
  fun _ hc hc0 => norm_eq_one_of_isIntegral hE ((mem_relAlgClosure_iff _ _).mp hc) hc0

theorem exists_root_mem_relAlgClosure_near [IsAlgClosed Ω] {E : IntermediateField k Ω} (hE : IsTrivialNormOn E) {p : Polynomial Ω}
    (hp : p ≠ 0) (hcoef : ∀ i, p.coeff i ∈ E) {b : Ω} (hb : ‖p.eval b‖ < 1) :
    ∃ r, p.IsRoot r ∧ r ∈ relAlgClosure E ∧ ‖b - r‖ < 1 := by
  classical
  have hlead : ‖p.leadingCoeff‖ = 1 := hE _ (hcoef _) (leadingCoeff_ne_zero.mpr hp)
  have hfac := C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (k := Ω) (p := p))
  have hev : p.eval b = p.leadingCoeff * (p.roots.map fun a => b - a).prod := by
    conv_lhs => rw [← hfac]
    rw [eval_mul, eval_C, eval_multiset_prod, Multiset.map_map]
    congr 2
    exact Multiset.map_congr rfl fun a _ => by simp
  by_contra hcon
  push_neg at hcon
  have hge : 1 ≤ ‖p.eval b‖ := by
    rw [hev, norm_mul, hlead, one_mul, norm_multiset_prod_eq_prod_norm, Multiset.map_map]
    refine one_le_multiset_prod _ fun x hx => ?_
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hx
    have hroot : p.IsRoot r := (mem_roots hp).mp hr
    exact hcon r hroot (mem_relAlgClosure_of_root hp hcoef hroot)
  linarith

section
variable {K : IntermediateField k Ω} {F : MonomialFrame K}

theorem isTrivialNormOn_residueCoordAlgClosure (hF : F.IsMonomialFrame) : IsTrivialNormOn (residueCoordAlgClosure F) := isTrivialNormOn_relAlgClosure (isTrivialNormOn_adjoin_t hF)

theorem relAlgClosure_residueCoordAlgClosure : relAlgClosure (residueCoordAlgClosure F) = residueCoordAlgClosure F := relAlgClosure_relAlgClosure _

theorem exists_residueCoordAlgClosure_near_of_mem_K [IsAlgClosed Ω] (hF : F.IsMonomialFrame) {a : Ω} (ha : a ∈ K)
    (ha1 : ‖a‖ ≤ 1) : ∃ c ∈ residueCoordAlgClosure F, ‖a - c‖ < 1 := by
  obtain ⟨P, hP0, hP⟩ := hF.residueField_algebraic a ha ha1
  set p := P.map (MvPolynomial.aeval F.residueCoord).toRingHom with hpdef
  have hcoef : ∀ i, p.coeff i ∈ IntermediateField.adjoin k (Set.range F.residueCoord) := by
    intro i
    rw [hpdef, coeff_map]
    exact (IntermediateField.mem_adjoin_range_iff _ _ _).mpr ⟨P.coeff i, 1, by simp⟩
  have hp0 : p ≠ 0 := by
    intro h0
    have h1 := congrArg (fun q => q.coeff P.natDegree) h0
    simp only [hpdef, coeff_map, coeff_zero] at h1
    have h2 := hF.residueCoord_algIndep P.leadingCoeff (leadingCoeff_ne_zero.mpr hP0)
    rw [leadingCoeff] at h2
    have h3 : (MvPolynomial.aeval F.residueCoord) (P.coeff P.natDegree) = 0 := h1
    rw [h3, norm_zero] at h2
    exact zero_ne_one h2
  obtain ⟨r, -, hr, hnear⟩ := exists_root_mem_relAlgClosure_near (isTrivialNormOn_adjoin_t hF) hp0 hcoef hP
  exact ⟨r, hr, hnear⟩

theorem exists_residueCoordAlgClosure_near_of_mem_Ka [IsAlgClosed Ω] (hF : F.IsMonomialFrame) {b : Ω} (hb : b ∈ algClosureInCompletion K)
    (hb1 : ‖b‖ ≤ 1) : ∃ c ∈ residueCoordAlgClosure F, ‖b - c‖ < 1 := by
  classical
  have hint : IsIntegral K b := (mem_relAlgClosure_iff _ _).mp hb
  set f := minpoly K b with hfdef
  set n := f.natDegree with hndef
  let e : ℕ → Ω := fun i => ((f.coeff i : K) : Ω)
  obtain ⟨i0, hi0, hmax⟩ := (Finset.range (n + 1)).exists_max_image (fun i => ‖e i‖)
    ⟨n, Finset.self_mem_range_succ n⟩
  have hen : e n = 1 := by
    simp only [e, hndef, (minpoly.monic hint).coeff_natDegree, hfdef]
    rfl
  have hM : e i0 ≠ 0 := by
    intro h0
    have := hmax n (Finset.self_mem_range_succ n)
    rw [h0, hen] at this
    norm_num at this
  let g : ℕ → Ω := fun i => e i / e i0
  have hgK : ∀ i, g i ∈ K := fun i => div_mem (f.coeff i).2 (f.coeff i0).2
  have hg1 : ∀ i ∈ Finset.range (n + 1), ‖g i‖ ≤ 1 := fun i hi => by
    simp only [g]
    rw [norm_div, div_le_one (norm_pos_iff.mpr hM)]
    exact hmax i hi
  have hgi0 : g i0 = 1 := div_self hM
  have hgsum : ∑ i ∈ Finset.range (n + 1), g i * b ^ i = 0 := by
    have h0 : ∑ i ∈ Finset.range (n + 1), e i * b ^ i = 0 := by
      have := minpoly.aeval K b
      rw [aeval_def, eval₂_eq_sum_range] at this
      simpa [e, hfdef, hndef] using this
    simp only [g, div_mul_eq_mul_div, ← Finset.sum_div, h0, zero_div]
  have hex : ∀ i, ∃ κ ∈ residueCoordAlgClosure F, i ∈ Finset.range (n + 1) → ‖g i - κ‖ < 1 := by
    intro i
    by_cases hi : i ∈ Finset.range (n + 1)
    · obtain ⟨κ, hκ, hnear⟩ := exists_residueCoordAlgClosure_near_of_mem_K hF (hgK i) (hg1 i hi)
      exact ⟨κ, hκ, fun _ => hnear⟩
    · exact ⟨0, zero_mem _, fun h => absurd h hi⟩
  choose κ hκ hnear using hex
  let P : Polynomial Ω := ∑ i ∈ Finset.range (n + 1), C (κ i) * X ^ i
  have hPcoef : ∀ j, P.coeff j = if j ∈ Finset.range (n + 1) then κ j else 0 := by
    intro j
    simp only [P, finsetSum_coeff, coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
  have hκi0 : κ i0 ≠ 0 := by
    intro h0
    have := hnear i0 hi0
    rw [h0, sub_zero, hgi0, norm_one] at this
    exact lt_irrefl _ this
  have hP0 : P ≠ 0 := fun h0 => hκi0 (by
    have := hPcoef i0
    rw [h0, coeff_zero, if_pos hi0] at this
    exact this.symm)
  have hPin : ∀ j, P.coeff j ∈ residueCoordAlgClosure F := fun j => by
    rw [hPcoef]
    split_ifs
    · exact hκ j
    · exact zero_mem _
  have hPev : ‖P.eval b‖ < 1 := by
    have hPe : P.eval b = ∑ i ∈ Finset.range (n + 1), (κ i - g i) * b ^ i := by
      simp only [P, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, sub_mul,
        Finset.sum_sub_distrib, hgsum, sub_zero]
    rw [hPe]
    have hne : (Finset.range (n + 1)).Nonempty := ⟨0, by simp⟩
    obtain ⟨j, hj, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty
      hne (fun i => (κ i - g i) * b ^ i)
    refine lt_of_le_of_lt hle ?_
    rw [norm_mul, norm_pow, norm_sub_rev]
    calc ‖g j - κ j‖ * ‖b‖ ^ j ≤ ‖g j - κ j‖ * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hb1) (norm_nonneg _)
      _ < 1 := by rw [mul_one]; exact hnear j hj
  obtain ⟨r, -, hr, hrn⟩ := exists_root_mem_relAlgClosure_near (isTrivialNormOn_residueCoordAlgClosure hF) hP0 hPin hPev
  rw [relAlgClosure_residueCoordAlgClosure] at hr
  exact ⟨r, hr, hrn⟩

theorem exists_residueCoordAlgClosure_near (hS : IsCompletedAlgClosureSetup K) (hF : F.IsMonomialFrame) {a : Ω} (ha : ‖a‖ ≤ 1) :
    ∃ c ∈ residueCoordAlgClosure F, ‖a - c‖ < 1 := by
  have := hS.isAlgClosed
  obtain ⟨b, hb, hab⟩ := hS.dense_relAlgClosure.exists_dist_lt a one_pos
  rw [dist_eq_norm] at hab
  have hb1 : ‖b‖ ≤ 1 := by
    have := IsUltrametricDist.norm_add_le_max a (b - a)
    rw [add_sub_cancel] at this
    rw [norm_sub_rev] at hab
    exact this.trans (max_le ha hab.le)
  obtain ⟨c, hc, hbc⟩ := exists_residueCoordAlgClosure_near_of_mem_Ka hF hb hb1
  refine ⟨c, hc, ?_⟩
  have := IsUltrametricDist.norm_add_le_max (a - b) (b - c)
  rw [sub_add_sub_cancel] at this
  exact lt_of_le_of_lt this (max_lt hab hbc)

end

end Foliation.Curves.Local.Derivations
