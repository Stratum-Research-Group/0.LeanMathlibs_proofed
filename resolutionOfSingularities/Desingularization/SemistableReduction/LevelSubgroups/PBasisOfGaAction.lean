import Desingularization.BoundedPowerSeries.MonomialPowSum
import Desingularization.SemistableReduction.LevelSubgroups.AffinoidCurveData

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames

open Polynomial Desingularization.PolydiscAutomorphisms.AdditiveGroupInvariants

theorem exists_pBasis_localization_of_gaAction {p : ℕ} [Fact p.Prime] : ExistsPBasisLocalizationOfGaAction p := by
  intro κ R _ _ _ _ _ _ j u hu γ h0 hit
  have : CharP R p := charP_of_injective_algebraMap (algebraMap κ R).injective p
  have hu' : ∀ x : κ, ∃ c : (Fin j → Fin p) → κ, x = ∑ I, Desingularization.PolydiscAutomorphisms.AdditiveGroupInvariants.monomialProd u I * c I ^ p := hu
  by_cases htriv : ∀ g, (γ g).natDegree = 0
  · obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := κ) (A := R)
    let x : Fin s.card → R := fun i => (s.equivFin.symm i : R)
    have hx : Set.range x = (s : Set R) := by
      ext y; constructor
      · rintro ⟨i, rfl⟩; exact (s.equivFin.symm i).2
      · intro hy; exact ⟨s.equivFin ⟨y, hy⟩, by simp [x]⟩
    obtain ⟨hv, hspan⟩ := Desingularization.PolydiscAutomorphisms.AdditiveGroupInvariants.isPowCombination_of_mem_adjoin (p := p) u hu' x
    obtain ⟨s', w, hw, d, hind, hd, hd0, hsp⟩ := Desingularization.PolydiscAutomorphisms.AdditiveGroupInvariants.exists_powIndependent_pow_mul_isPowCombination _ _ hv hspan
    have htop : ∀ y : R, y ∈ (Algebra.adjoin κ (Set.range x)).toSubring := fun y => by
      rw [Subalgebra.mem_toSubring, hx, hs]; trivial
    refine ⟨d, s', w, hd0, (Desingularization.PolydiscAutomorphisms.AdditiveGroupInvariants.mem_invariants_iff γ).1 (Desingularization.PolydiscAutomorphisms.AdditiveGroupInvariants.mem_invariants_of_natDegree_eq_zero γ h0 (htriv d)),
      fun c hc => hind c (fun I => htop _) hc, fun y => ?_⟩
    obtain ⟨c, -, hc⟩ := hsp y (htop y)
    exact ⟨1, c, by rw [mul_one]; exact hc⟩
  · classical
    have hex : ∃ n, 0 < n ∧ ∃ g, (γ g).natDegree = n := by
      simp only [not_forall] at htriv
      obtain ⟨g, hg⟩ := htriv
      exact ⟨_, Nat.pos_of_ne_zero hg, g, rfl⟩
    obtain ⟨hq, S, hS⟩ := Nat.find_spec hex
    have hqS : 0 < (γ S).natDegree := hS ▸ hq
    have hmin : ∀ g, 0 < (γ g).natDegree → (γ S).natDegree ≤ (γ g).natDegree := fun g hg =>
      hS ▸ Nat.find_min' hex ⟨hg, g, rfl⟩
    have ha0 : (γ S).coeff (γ S).natDegree ≠ 0 := leadingCoeff_ne_zero.2 (Desingularization.PolydiscAutomorphisms.AdditiveGroupInvariants.ne_zero_of_natDegree_pos γ h0 hqS)
    have haI := Desingularization.PolydiscAutomorphisms.AdditiveGroupInvariants.leadingCoeff_mem_invariants γ h0 hit S
    obtain ⟨n, x, hxI, haT, hgood⟩ := Desingularization.PolydiscAutomorphisms.AdditiveGroupInvariants.exists_adjoin_invariants_powMulIsPolynomialIn γ _ S haI (Desingularization.PolydiscAutomorphisms.AdditiveGroupInvariants.exists_leadingCoeff_pow_mul_eq_eval (p := p) γ h0 hit S hqS hmin)
    have hAdjoinLeInvariants : Algebra.adjoin κ (Set.range x) ≤ Desingularization.PolydiscAutomorphisms.AdditiveGroupInvariants.invariants γ :=
      Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact hxI i)
    obtain ⟨hv, hspan⟩ := Desingularization.PolydiscAutomorphisms.AdditiveGroupInvariants.isPowCombination_of_mem_adjoin (p := p) u hu' x
    obtain ⟨s', w, hw, d, hind, hd, hd0, hsp⟩ := Desingularization.PolydiscAutomorphisms.AdditiveGroupInvariants.exists_powIndependent_pow_mul_isPowCombination _ _ hv hspan
    refine ⟨(γ S).coeff (γ S).natDegree * d, s' + 1, Fin.cons S w, mul_ne_zero ha0 hd0, ?_, ?_, ?_⟩
    · exact (Desingularization.PolydiscAutomorphisms.AdditiveGroupInvariants.mem_invariants_iff γ).1 ((Desingularization.PolydiscAutomorphisms.AdditiveGroupInvariants.invariants γ).mul_mem haI (hAdjoinLeInvariants hd))
    · intro c hc
      exact Desingularization.PolydiscAutomorphisms.AdditiveGroupInvariants.eq_zero_of_sum_monomial_mul_pow_eq_zero _ w hw S _ ha0 haT hind hgood
        (fun Q hQ h => Desingularization.PolydiscAutomorphisms.AdditiveGroupInvariants.eq_zero_of_eval_eq_zero_of_coeff_mem_invariants γ S hqS Q (fun k => hAdjoinLeInvariants (hQ k)) h) c hc
    · exact Desingularization.PolydiscAutomorphisms.AdditiveGroupInvariants.exists_pow_mul_eq_sum_monomial_mul_pow _ w S _ d haT hsp hgood

end Desingularization.SemistableReduction.AnalyticFrames
