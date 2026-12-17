import Desingularization.OrthogonalPBasis.SeparableOrthonormalPBasis

open Desingularization.NonarchimedeanAnalysis

universe u
namespace Desingularization.PowerSeriesHomomorphisms.OrthonormalPBasis

variable {p : ℕ} [hp : Fact p.Prime]

theorem norm_coeff_le_norm_eval (N : Type u) [NormedField N] [IsUltrametricDist N] [CharP N p] (K'' : Subfield N)
    (j e : ℕ) (u : Fin j → K'') (s : Fin e → N) (hu : IsOrthonormalPBasis p u)
    (hus : IsOrthonormalPBasis p (Sum.elim (fun a => (u a : N)) s)) (G : MvPolynomial (Fin e) N)
    (hG : ∀ I, G.coeff I ∈ K'') : ∀ I, ‖G.coeff I‖ ≤ ‖MvPolynomial.eval s G‖ := by
  set w : Fin j ⊕ Fin e → N := Sum.elim (fun a => (u a : N)) s with hw
  set D := ∑ t, G.degreeOf t with hD
  have hlt : ∀ I ∈ G.support, ∀ t, I t < p ^ D := fun I hI t =>
    lt_of_le_of_lt ((MvPolynomial.le_degreeOf_of_mem_support t hI).trans
      (Finset.single_le_sum (f := fun t => G.degreeOf t) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ t))) (Nat.lt_pow_self hp.out.one_lt)
  have hpD : 0 < p ^ D := pow_pos hp.out.pos _
  choose a ha using fun I => (hasOrthogonalPowExpansion_pow hu D).1 ⟨G.coeff I, hG I⟩
  have hc : ∀ I, G.coeff I = ∑ J, basisMonomial (fun m => (u m : N)) J * (a I J : N) ^ (p ^ D) := by
    intro I
    have := congrArg (fun t : K'' => (t : N)) (ha I)
    simp only at this
    rw [this]; unfold basisMonomial; push_cast; rfl
  let k : (Fin e →₀ ℕ) × (Fin j → Fin (p ^ D)) → Fin j ⊕ Fin e → Fin (p ^ D) := fun x =>
    Sum.elim x.2 (fun t => ⟨min (x.1 t) (p ^ D - 1), by omega⟩)
  have hmon : ∀ I ∈ G.support, ∀ J, basisMonomial w (k (I, J)) = basisMonomial (fun m => (u m : N)) J * ∏ t, s t ^ I t := by
    intro I hI J
    unfold basisMonomial
    rw [Fintype.prod_sum_type]
    congr 1
    refine Finset.prod_congr rfl fun t _ => ?_
    have := hlt I hI t
    simp only [k, Sum.elim_inr, hw]
    rw [min_eq_left (by omega)]
  have hev : MvPolynomial.eval s G = ∑ x ∈ G.support ×ˢ (Finset.univ : Finset (Fin j → Fin (p ^ D))),
      basisMonomial w (k x) * (a x.1 x.2 : N) ^ (p ^ D) := by
    rw [MvPolynomial.eval_eq', Finset.sum_product]
    refine Finset.sum_congr rfl fun I hI => ?_
    rw [hc I, Finset.sum_mul]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [hmon I hI J]; ring
  rw [sum_basisMonomial_mul_pow_eq_sum_filter (N := D)] at hev
  intro I0
  by_cases hI0 : I0 ∈ G.support
  swap
  · rw [MvPolynomial.notMem_support_iff.mp hI0, norm_zero]; exact norm_nonneg _
  have hbound : ∀ J0, ‖(a I0 J0 : N)‖ ^ (p ^ D) ≤ ‖MvPolynomial.eval s G‖ := by
    intro J0
    have h2 := (hasOrthogonalPowExpansion_pow hus D).2 (fun K => ∑ i ∈ G.support ×ˢ (Finset.univ : Finset (Fin j → Fin (p ^ D)))
      with k i = K, (a i.1 i.2 : N)) (k (I0, J0))
    rw [← hev] at h2
    refine le_of_eq_of_le ?_ h2
    congr 2
    rw [Finset.sum_eq_single (I0, J0)]
    · rintro ⟨I, J⟩ hx hne
      exfalso; apply hne
      obtain ⟨hx1, hx2⟩ := Finset.mem_filter.mp hx
      have hI := (Finset.mem_product.mp hx1).1
      simp only [k] at hx2
      have hJ : J = J0 := by
        funext m; have := congrFun hx2 (Sum.inl m); simpa using this
      have hII : I = I0 := by
        ext t
        have := congrArg Fin.val (congrFun hx2 (Sum.inr t))
        simp only [Sum.elim_inr] at this
        have h1 := hlt I hI t; have h2 := hlt I0 hI0 t
        rw [min_eq_left (by omega), min_eq_left (by omega)] at this
        exact this
      rw [hII, hJ]
    · intro h; exfalso; apply h
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hI0, Finset.mem_univ _⟩, rfl⟩
  rw [hc I0]
  exact norm_sum_basisMonomial_mul_pow_le (z := fun m => (u m : N)) (fun m => norm_le_one_of_isOrthonormalPBasis hp.out.pos hu m)
    (fun J => (a I0 J : N)) (norm_nonneg _) hbound

end Desingularization.PowerSeriesHomomorphisms.OrthonormalPBasis
