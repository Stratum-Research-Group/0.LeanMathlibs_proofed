import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.CompletedLocalizationCoefficients
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.CompletedChartLocalization

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

section
variable {p n : ℕ} {S T : Type*} [CommRing S] [CommRing T] {C : StrictLogChart p n S} {h : S} {ι : S →+* T}

theorem span_pair_le_sup_adicIdeal_pow (m : ℕ) : Ideal.span {(p : T), ι C.monomial ^ m} ≤ Ideal.span {(p : T)} ⊔ adicIdeal C ι ^ m := by
  refine Ideal.span_le.mpr ?_
  intro z hz
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl
  · exact Submodule.mem_sup_left (Ideal.subset_span rfl)
  · exact Submodule.mem_sup_right (Ideal.pow_mem_pow monomial_mem_adicIdeal m)

theorem sup_adicIdeal_pow_le_span_pair (m : ℕ) : Ideal.span {(p : T)} ⊔ adicIdeal C ι ^ m ≤ Ideal.span {(p : T), ι C.monomial ^ m} :=
  sup_le (Ideal.span_mono (by simp)) (adicIdeal_pow_le_span_monomial_pow _)

theorem exists_sub_sum_pow_mul_monomial_mem_sup_adicIdeal_pow (hp : p.Prime) (hL : IsCompletedLocalization C h T ι) (M : ℕ) (a : T) :
    ∃ c : (Fin n → Fin p) → T, a - ∑ α, c α ^ p * NilpotentLifting.monomial (fun i => ι (C.coord i)) α ∈
      Ideal.span {(p : T)} ⊔ adicIdeal C ι ^ M := by
  obtain ⟨s, k, hs⟩ := hL.surj M a
  obtain ⟨v, hv⟩ := hL.unit.exists_left_inv
  have pb := C.fpair.2.2
  obtain ⟨cb, hcb, -⟩ := pb (Ideal.Quotient.mk (Ideal.span {(p : S)}) (h ^ (p * k - k) * s))
  choose d hd using fun α => Ideal.Quotient.mk_surjective (cb α)
  have hmem : h ^ (p * k - k) * s - ∑ α, d α ^ p * NilpotentLifting.monomial C.coord α ∈ Ideal.span {(p : S)} := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hcb, map_sum, sub_eq_zero]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [map_mul, map_pow, hd, ← monomial_map]; rfl
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hmem
  have hkk : k ≤ p * k := by have := hp.pos; nlinarith
  have e0 : ι h ^ (p * k) = ι h ^ (p * k - k) * ι h ^ k := by rw [← pow_add, Nat.sub_add_cancel hkk]
  have hvk : (v ^ k) ^ p * ι h ^ (p * k) = 1 := by
    rw [← pow_mul, mul_comm p k, ← mul_pow, hv, one_pow]
  refine ⟨fun α => v ^ k * ι (d α), ?_⟩
  have e1 : ∑ α, (v ^ k * ι (d α)) ^ p * NilpotentLifting.monomial (fun i => ι (C.coord i)) α =
      (v ^ k) ^ p * ι (∑ α, d α ^ p * NilpotentLifting.monomial C.coord α) := by
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [map_mul, map_pow, ← monomial_map]; ring
  have e2 : ι (∑ α, d α ^ p * NilpotentLifting.monomial C.coord α) = ι h ^ (p * k - k) * ι s - ι r * (p : T) := by
    have := congrArg ι hr
    rw [map_mul, map_natCast] at this
    rw [this, map_sub, map_mul, map_pow]; ring
  have e : a - ∑ α, (v ^ k * ι (d α)) ^ p * NilpotentLifting.monomial (fun i => ι (C.coord i)) α =
      ((v ^ k) ^ p * ι r) * (p : T) + (v ^ k) ^ p * (ι h ^ (p * k - k) * (a * ι h ^ k - ι s)) := by
    rw [e1, e2]
    linear_combination (-a) * hvk + (a * (v ^ k) ^ p) * e0
  rw [e]
  exact Submodule.add_mem_sup (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl))
    (Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ hs))

theorem exists_sub_sum_pow_mul_monomial_mem_span (hp : p.Prime) (hL : IsCompletedLocalization C h T ι) [IsNoetherianRing T] (a : T) :
    ∃ c : (Fin n → Fin p) → T, a - ∑ α, c α ^ p * NilpotentLifting.monomial (fun i => ι (C.coord i)) α ∈ Ideal.span {(p : T)} := by
  choose c' hc' using fun M => exists_sub_sum_pow_mul_monomial_mem_sup_adicIdeal_pow hp hL M a
  have hdiff : ∀ m α, c' (p * (m + 1)) α - c' (p * m) α ∈ Ideal.span {(p : T)} ⊔ adicIdeal C ι ^ m := by
    intro m
    have hpm : p * m ≤ p * (m + 1) := Nat.mul_le_mul_left p (Nat.le_succ m)
    have hsum : ∑ α, (c' (p * (m + 1)) α - c' (p * m) α) ^ p * NilpotentLifting.monomial (fun i => ι (C.coord i)) α ∈
        Ideal.span {(p : T), ι C.monomial ^ (p * m)} := by
      have e : ∑ α, (c' (p * (m + 1)) α - c' (p * m) α) ^ p * NilpotentLifting.monomial (fun i => ι (C.coord i)) α =
          ((a - ∑ α, c' (p * m) α ^ p * NilpotentLifting.monomial (fun i => ι (C.coord i)) α) -
            (a - ∑ α, c' (p * (m + 1)) α ^ p * NilpotentLifting.monomial (fun i => ι (C.coord i)) α)) +
          ∑ α, ((c' (p * (m + 1)) α - c' (p * m) α) ^ p - (c' (p * (m + 1)) α ^ p - c' (p * m) α ^ p)) *
            NilpotentLifting.monomial (fun i => ι (C.coord i)) α := by
        simp only [sub_mul, Finset.sum_sub_distrib]; ring
      rw [e]
      refine Ideal.add_mem _ (sup_adicIdeal_pow_le_span_pair _ (Ideal.sub_mem _ (hc' _) ?_))
        (Ideal.sum_mem _ fun α _ => Ideal.mul_mem_right _ _ (Ideal.span_mono (by simp) (sub_pow_sub_sub_pow_mem_span_prime hp _ _)))
      have hs : Ideal.span {(p : T)} ⊔ adicIdeal C ι ^ (p * (m + 1)) ≤ Ideal.span {(p : T)} ⊔ adicIdeal C ι ^ (p * m) :=
        sup_le_sup_left (Ideal.pow_le_pow_right hpm) _
      exact hs (hc' _)
    intro α
    exact span_pair_le_sup_adicIdeal_pow m (coeff_mem_span_map_monomial_pow_of_sum_mem hp hL m _ hsum α)
  have hlim : ∀ α, ∃ L, ∀ m, L - c' (p * m) α ∈ Ideal.span {(p : T)} ⊔ adicIdeal C ι ^ m :=
    fun α => exists_sub_mem_sup_adicIdeal_pow_of_cauchy hL _ (fun m => c' (p * m) α) (fun m => hdiff m α)
  choose c hc using hlim
  refine ⟨c, mem_of_forall_mem_sup_adicIdeal_pow hL _ _ (fun M => ?_)⟩
  have hMle : M ≤ p * M := by have := hp.pos; nlinarith
  have e : a - ∑ α, c α ^ p * NilpotentLifting.monomial (fun i => ι (C.coord i)) α =
      (a - ∑ α, c' (p * M) α ^ p * NilpotentLifting.monomial (fun i => ι (C.coord i)) α) +
      ∑ α, (c' (p * M) α ^ p - c α ^ p) * NilpotentLifting.monomial (fun i => ι (C.coord i)) α := by
    simp only [sub_mul, Finset.sum_sub_distrib]; ring
  have hs : Ideal.span {(p : T)} ⊔ adicIdeal C ι ^ (p * M) ≤ Ideal.span {(p : T)} ⊔ adicIdeal C ι ^ M :=
    sup_le_sup_left (Ideal.pow_le_pow_right hMle) _
  rw [e]
  refine Ideal.add_mem _ (hs (hc' _))
    (Ideal.sum_mem _ fun α _ => Ideal.mul_mem_right _ _ (pow_sub_pow_mem_of_sub_mem ?_ p))
  have := hc α M
  rw [← neg_sub]; exact neg_mem this

theorem sub_mem_span_of_sum_pow_mul_monomial_sub_mem (hp : p.Prime) (hL : IsCompletedLocalization C h T ι) [IsNoetherianRing T] (c c' : (Fin n → Fin p) → T)
    (hcc : ∑ α, c α ^ p * NilpotentLifting.monomial (fun i => ι (C.coord i)) α - ∑ α, c' α ^ p * NilpotentLifting.monomial (fun i => ι (C.coord i)) α ∈
      Ideal.span {(p : T)}) : ∀ α, c α - c' α ∈ Ideal.span {(p : T)} := by
  intro α
  refine mem_of_forall_mem_sup_adicIdeal_pow hL _ _ (fun m => ?_)
  have hsum : ∑ α, (c α - c' α) ^ p * NilpotentLifting.monomial (fun i => ι (C.coord i)) α ∈ Ideal.span {(p : T), ι C.monomial ^ (p * m)} := by
    have e : ∑ α, (c α - c' α) ^ p * NilpotentLifting.monomial (fun i => ι (C.coord i)) α =
        (∑ α, c α ^ p * NilpotentLifting.monomial (fun i => ι (C.coord i)) α - ∑ α, c' α ^ p * NilpotentLifting.monomial (fun i => ι (C.coord i)) α) +
        ∑ α, ((c α - c' α) ^ p - (c α ^ p - c' α ^ p)) * NilpotentLifting.monomial (fun i => ι (C.coord i)) α := by
      simp only [sub_mul, Finset.sum_sub_distrib]; ring
    rw [e]
    exact Ideal.add_mem _ (Ideal.span_mono (by simp) hcc)
      (Ideal.sum_mem _ fun α _ => Ideal.mul_mem_right _ _ (Ideal.span_mono (by simp) (sub_pow_sub_sub_pow_mem_span_prime hp _ _)))
  exact span_pair_le_sup_adicIdeal_pow m (coeff_mem_span_map_monomial_pow_of_sum_mem hp hL m _ hsum α)

theorem isPBasisOfRing_quotient (hp : p.Prime) (hL : IsCompletedLocalization C h T ι) [IsNoetherianRing T] :
    IsPBasisOfRing p (fun i => Ideal.Quotient.mk (Ideal.span {(p : T)}) (ι (C.coord i))) := by
  have hrep : ∀ c : (Fin n → Fin p) → T,
      Ideal.Quotient.mk (Ideal.span {(p : T)}) (∑ α, c α ^ p * NilpotentLifting.monomial (fun i => ι (C.coord i)) α) =
        ∑ α, (Ideal.Quotient.mk (Ideal.span {(p : T)}) (c α)) ^ p *
          NilpotentLifting.monomial (fun i => Ideal.Quotient.mk (Ideal.span {(p : T)}) (ι (C.coord i))) α := by
    intro c; simp only [map_sum, map_mul, map_pow, monomial_map]
  intro abar
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective abar
  obtain ⟨c, hc⟩ := exists_sub_sum_pow_mul_monomial_mem_span hp hL a
  refine ⟨fun α => Ideal.Quotient.mk (Ideal.span {(p : T)}) (c α), ?_, ?_⟩
  · show _ = _
    rw [← hrep]; exact Ideal.Quotient.eq.mpr hc
  · intro cb hcb
    choose c2 hc2 using fun α => Ideal.Quotient.mk_surjective (cb α)
    have hcb' : Ideal.Quotient.mk (Ideal.span {(p : T)}) a =
        Ideal.Quotient.mk (Ideal.span {(p : T)}) (∑ α, c2 α ^ p * NilpotentLifting.monomial (fun i => ι (C.coord i)) α) := by
      rw [hrep]; rw [hcb]; simp only [hc2]
    have h1 : ∑ α, c2 α ^ p * NilpotentLifting.monomial (fun i => ι (C.coord i)) α - ∑ α, c α ^ p * NilpotentLifting.monomial (fun i => ι (C.coord i)) α ∈
        Ideal.span {(p : T)} :=
      Ideal.Quotient.eq.mp (hcb'.symm.trans (Ideal.Quotient.eq.mpr hc))
    funext α
    rw [← hc2 α]
    exact Ideal.Quotient.eq.mpr (sub_mem_span_of_sum_pow_mul_monomial_sub_mem hp hL c2 c h1 α)

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.CompletedChartLocalization

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.CompletedChartLocalization

universe u

theorem completedLocalizationIsChart (p : ℕ) [hp : Fact p.Prime] : CompletedLocalizationIsChart.{u} p := by
  intro n S T _ _ C h ι hL hT
  have hx : ι C.monomial = ∏ i, (ι.comp C.τ) (MvPolynomial.X i) ^ C.α i := by
    simp only [StrictLogChart.monomial, StrictLogChart.coord, map_prod, map_pow, RingHom.comp_apply]
  have hcomp : IsAdicComplete (Ideal.span {(p : T), ∏ i, (ι.comp C.τ) (MvPolynomial.X i) ^ C.α i}) T := by
    have := hL.complete
    rw [adicIdeal, hx] at this; exact this
  exact ⟨StrictLogChart.mk C.xs C.xs_ne (ι.comp C.τ) ⟨isSMulRegular_natCast hL, isAdicComplete_span_natCast hL, isPBasisOfRing_quotient hp.out hL⟩ hT C.α C.α_pos
    C.α_zero (ι C.g) hcomp, rfl, rfl, rfl, rfl⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison
