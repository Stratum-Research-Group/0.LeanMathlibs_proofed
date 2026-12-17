import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.GradedInjectivity
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.AdicFormallyEtaleLifting.ExtendedReesAlgebra
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToroidalChart
universe u v

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
namespace FlatToricModelOfRegularQuotient
open IsLocalRing

section
variable {O : Type u} [CommRing O] {M : Type v} [AddCancelCommMonoid M]

theorem degreeGeIdeal_mul_le (χ : Multiplicative M →* O) (lam : M →+ ℕ) (a b : ℕ) :
    degreeGeIdeal χ lam a * degreeGeIdeal χ lam b ≤ degreeGeIdeal χ lam (a + b) := by
  unfold degreeGeIdeal
  rw [Ideal.span_mul_span', Ideal.span_le]
  rintro _ ⟨_, ⟨q, hq, rfl⟩, _, ⟨q', hq', rfl⟩, rfl⟩
  exact Ideal.subset_span ⟨q + q', by rw [map_add]; omega, by rw [ofAdd_add, map_mul]⟩

theorem monomialSum_sub (χ : Multiplicative M →* O) (c d : M →₀ O) : monomialSum χ (c - d) = monomialSum χ c - monomialSum χ d := by
  unfold monomialSum; rw [Finsupp.sum_sub_index (fun _ _ _ => sub_mul _ _ _)]

theorem monomialSum_mapDomain_add (χ : Multiplicative M →* O) (α : M) (e : M →₀ O) :
    monomialSum χ (e.mapDomain (α + ·)) = χ (Multiplicative.ofAdd α) * monomialSum χ e := by
  classical
  unfold monomialSum
  rw [Finsupp.sum_mapDomain_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _), Finsupp.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  show e q * χ (Multiplicative.ofAdd (α + q)) = χ (Multiplicative.ofAdd α) * (e q * χ (Multiplicative.ofAdd q))
  rw [ofAdd_add, map_mul]; ring

theorem apply_eq_add_of_mem_support_mapDomain_add (lam : M →+ ℕ) (α : M) (e : M →₀ O) {k : ℕ} (he : ∀ q ∈ e.support, lam q = k) :
    ∀ q ∈ (e.mapDomain (α + ·)).support, lam q = lam α + k := by
  classical
  intro q hq
  obtain ⟨q', hq', rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hq)
  rw [map_add, he q' hq']

theorem isGradedInjectiveOn_quotient_span_monomial (χ : Multiplicative M →* O) (lam : M →+ ℕ) (hlam : ∀ q, lam q = 0 → q = 0) (α : M)
    (hgr : IsGradedInjectiveOn χ lam Set.univ) :
    IsGradedInjectiveOn ((Ideal.Quotient.mk (Ideal.span {χ (Multiplicative.ofAdd α)})).toMonoidHom.comp χ) lam
      {q | ∀ q', q ≠ α + q'} := by
  classical
  set J := Ideal.span {χ (Multiplicative.ofAdd α)}
  set mk := Ideal.Quotient.mk J
  set χb := mk.toMonoidHom.comp χ
  set χα := χ (Multiplicative.ofAdd α)
  intro s cb hcb hmem
  let f : M → O := fun q => if q ∈ cb.support then Function.surjInv Ideal.Quotient.mk_surjective (cb q) else 0
  let c : M →₀ O := Finsupp.onFinset cb.support f (fun q hq => by
    by_contra h; exact hq (by simp only [f, if_neg h]))
  have hcq : ∀ q, mk (c q) = cb q := by
    intro q
    simp only [c, Finsupp.onFinset_apply, f]
    split_ifs with h
    · exact Function.surjInv_eq _ _
    · rw [map_zero]; exact (Finsupp.notMem_support_iff.mp h).symm
  have hcs : c.support ⊆ cb.support := Finsupp.support_onFinset_subset
  have hmr : c.mapRange mk (map_zero mk) = cb := by ext q; exact hcq q
  have hcl : ∀ q ∈ c.support, lam q = s := fun q hq => (hcb q (hcs hq)).1
  have hle : degreeGeIdeal χb lam (s + 1) ≤ Ideal.map mk (degreeGeIdeal χ lam (s + 1)) := by
    rw [degreeGeIdeal, Ideal.span_le]
    rintro _ ⟨q, hq, rfl⟩
    exact Ideal.mem_map_of_mem mk (monomial_mem_degreeGeIdeal χ lam hq)
  have h1 : monomialSum χ c ∈ degreeGeIdeal χ lam (s + 1) ⊔ J := by
    have : mk (monomialSum χ c) ∈ Ideal.map mk (degreeGeIdeal χ lam (s + 1)) := by
      rw [map_monomialSum, hmr]; exact hle hmem
    rw [← Ideal.mem_comap, Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective] at this
    rwa [← RingHom.ker_eq_comap_bot, Ideal.mk_ker] at this
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp h1
  obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.mp hv
  set d := lam α
  have hαk : ∀ k w, w ∈ degreeGeIdeal χ lam k → χα * w ∈ degreeGeIdeal χ lam (d + k) := fun k w hw =>
    degreeGeIdeal_mul_le χ lam d k (Ideal.mul_mem_mul (monomial_mem_degreeGeIdeal χ lam le_rfl) hw)
  have hcsum : monomialSum χ c ∈ degreeGeIdeal χ lam s := monomialSum_mem_degreeGeIdeal χ lam c fun q hq => (hcl q hq).ge
  have hmapaa : ∀ x ∈ nonzeroMonomialIdeal χ, mk x ∈ nonzeroMonomialIdeal χb := by
    intro x hx
    have : Ideal.map mk (nonzeroMonomialIdeal χ) ≤ nonzeroMonomialIdeal χb := by
      rw [nonzeroMonomialIdeal, Ideal.map_span, Ideal.span_le]
      rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      exact Ideal.subset_span ⟨q, hq, rfl⟩
    exact this (Ideal.mem_map_of_mem mk hx)
  suffices hc : ∀ q ∈ cb.support, c q ∈ nonzeroMonomialIdeal χ by
    intro q
    by_cases hq : q ∈ cb.support
    · rw [← hcq q]; exact hmapaa _ (hc q hq)
    · rw [Finsupp.notMem_support_iff.mp hq]; exact Ideal.zero_mem _
  by_cases hds : s + 1 ≤ d
  · have : monomialSum χ c ∈ degreeGeIdeal χ lam (s + 1) := by
      rw [← huv]
      refine Ideal.add_mem _ hu (degreeGeIdeal_le_of_le χ lam hds ?_)
      rw [mul_comm]; simpa using hαk 0 t (by rw [degreeGeIdeal_zero]; exact Submodule.mem_top)
    exact fun q _ => hgr s c (fun q hq => ⟨hcl q hq, trivial⟩) this q
  push Not at hds
  have key : ∀ k, k + d ≤ s → t ∈ degreeGeIdeal χ lam k := by
    intro k
    induction k with
    | zero => intro _; rw [degreeGeIdeal_zero]; exact Submodule.mem_top
    | succ k ih =>
      intro hk
      obtain ⟨e, he, hte⟩ := exists_monomialSum_sub_mem_degreeGeIdeal_succ χ lam k (ih (by omega))
      have hsh : monomialSum χ (e.mapDomain (α + ·)) ∈ degreeGeIdeal χ lam (d + k + 1) := by
        rw [monomialSum_mapDomain_add]
        have e1 : χα * monomialSum χ e = monomialSum χ c - u - χα * (t - monomialSum χ e) := by rw [← huv]; ring
        rw [e1]
        refine Ideal.sub_mem _ (Ideal.sub_mem _ (degreeGeIdeal_le_of_le χ lam (by omega) hcsum)
          (degreeGeIdeal_le_of_le χ lam (by omega) hu)) ?_
        have := hαk (k + 1) _ hte
        rwa [← add_assoc] at this
      have hco := hgr (d + k) _ (fun q hq => ⟨apply_eq_add_of_mem_support_mapDomain_add lam α e he q hq, trivial⟩) hsh
      have he' : ∀ q, e q ∈ nonzeroMonomialIdeal χ := fun q => by
        have := hco (α + q); rwa [Finsupp.mapDomain_apply_of_injective (add_right_injective α)] at this
      have hce : monomialSum χ e ∈ degreeGeIdeal χ lam (k + 1) :=
        Ideal.sum_mem _ fun q hq => nonzeroMonomialIdeal_mul_degreeGeIdeal_le_succ χ lam hlam k
          (Ideal.mul_mem_mul (he' q) (monomial_mem_degreeGeIdeal χ lam (he q hq).ge))
      have := Ideal.add_mem _ hte hce
      rwa [sub_add_cancel] at this
  obtain ⟨e, he, hte⟩ := exists_monomialSum_sub_mem_degreeGeIdeal_succ χ lam (s - d) (key (s - d) (by omega))
  have hg : monomialSum χ (c - e.mapDomain (α + ·)) ∈ degreeGeIdeal χ lam (s + 1) := by
    rw [monomialSum_sub, monomialSum_mapDomain_add]
    have e1 : monomialSum χ c - χα * monomialSum χ e = u + χα * (t - monomialSum χ e) := by rw [← huv]; ring
    rw [e1]
    refine Ideal.add_mem _ hu ?_
    have := hαk (s - d + 1) _ hte
    rwa [show d + (s - d + 1) = s + 1 by omega] at this
  have hgs : ∀ q ∈ (c - e.mapDomain (α + ·)).support, lam q = s ∧ q ∈ Set.univ := by
    intro q hq
    refine ⟨?_, trivial⟩
    rcases Finset.mem_union.mp (Finsupp.support_sub hq) with h | h
    · exact hcl q h
    · rw [apply_eq_add_of_mem_support_mapDomain_add lam α e he q h]; omega
  intro q hq
  have := hgr s _ hgs hg q
  rwa [Finsupp.sub_apply, Finsupp.mapDomain_of_notMem_range _ _ (by
    rintro ⟨q', rfl⟩; exact (hcb _ hq).2 q' rfl), sub_zero] at this

end

section
variable {O : Type u} [CommRing O] {M : Type v} [AddCancelCommMonoid M]

theorem injective_of_isGradedInjectiveOn {A' : Type u} [CommRing A'] [IsLocalRing A'] [IsNoetherianRing A'] [AddMonoid.FG M]
    (χ : Multiplicative M →* O) (lam : M →+ ℕ) (hlam : ∀ q, lam q = 0 → q = 0) (α : M)
    (hgr : IsGradedInjectiveOn χ lam Set.univ) (χ' : Multiplicative M →* A') (hα : χ' (Multiplicative.ofAdd α) = 0)
    (haa : nonzeroMonomialIdeal χ' ≤ maximalIdeal A')
    (φ : A' →+* O ⧸ Ideal.span {χ (Multiplicative.ofAdd α)})
    (hcomp : φ.toMonoidHom.comp χ' = (Ideal.Quotient.mk (Ideal.span {χ (Multiplicative.ofAdd α)})).toMonoidHom.comp χ)
    (hbar : ∀ a, φ a ∈ nonzeroMonomialIdeal ((Ideal.Quotient.mk (Ideal.span {χ (Multiplicative.ofAdd α)})).toMonoidHom.comp χ) →
      a ∈ nonzeroMonomialIdeal χ') : Function.Injective φ := by
  refine injective_of_isGradedInjectiveOn_of_isLocalRing φ χ' lam hlam {q | ∀ q', q ≠ α + q'} (fun q hq => ?_) haa (by rwa [hcomp]) (by
    rw [hcomp]; exact isGradedInjectiveOn_quotient_span_monomial χ lam hlam α hgr)
  simp only [Set.mem_ofPred_eq, not_forall, not_not] at hq
  obtain ⟨q', rfl⟩ := hq
  rw [ofAdd_add, map_mul, hα, zero_mul]

end

section

theorem exists_mem_apply_sub_eq_zero_of_map_eq {P A : Type*} [CommRing P] [CommRing A] (ψ : P →+* A) (hψ : Function.Surjective ψ)
    (aP : Ideal P) (aA : Ideal A) (h : aP.map ψ = aA) (g : P) (hg : ψ g ∈ aA) :
    ∃ h' ∈ aP, ψ (g - h') = 0 := by
  rw [← h, Ideal.mem_map_iff_of_surjective ψ hψ] at hg
  obtain ⟨h', hh', e⟩ := hg
  exact ⟨h', hh', by rw [map_sub, e, sub_self]⟩

end
end FlatToricModelOfRegularQuotient
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
