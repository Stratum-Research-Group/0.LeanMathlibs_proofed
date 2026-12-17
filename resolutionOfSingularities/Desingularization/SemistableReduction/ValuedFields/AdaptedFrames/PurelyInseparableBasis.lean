import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.PBasisLinearIndependence
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.ReductionSetup
universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame

open Polynomial Desingularization.SemistableReduction.RegularModels.AnalyticFrame.InseparableMap

theorem exists_pBasis_of_purelyInseparable {p : ℕ} [Fact p.Prime] : IsGaussOrthogonalBasis p := by
  intro κ R _ _ _ _ _ _ j u hu γ h0 hit
  have : CharP R p := charP_of_injective_algebraMap (algebraMap κ R).injective p
  have hu' : ∀ x : κ, ∃ c : (Fin j → Fin p) → κ, x = ∑ I, signedSum u I * c I ^ p := hu
  by_cases htriv : ∀ g, (γ g).natDegree = 0
  · obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := κ) (A := R)
    let x : Fin s.card → R := fun i => (s.equivFin.symm i : R)
    have hx : Set.range x = (s : Set R) := by
      ext y; constructor
      · rintro ⟨i, rfl⟩; exact (s.equivFin.symm i).2
      · intro hy; exact ⟨s.equivFin ⟨y, hy⟩, by simp [x]⟩
    obtain ⟨hv, hspan⟩ := span_fg (p := p) u hu' x
    obtain ⟨s', w, hw, d, hind, hd, hd0, hsp⟩ := pBasis_zero _ _ hv hspan
    have htop : ∀ y : R, y ∈ (Algebra.adjoin κ (Set.range x)).toSubring := fun y => by
      rw [Subalgebra.mem_toSubring, hx, hs]; trivial
    refine ⟨d, s', w, hd0, (mem_invariants γ).1 (isUnit_of_degree_eq_zero γ h0 (htriv d)),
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
    have ha0 : (γ S).coeff (γ S).natDegree ≠ 0 := leadingCoeff_ne_zero.2 (gamma_ne γ h0 hqS)
    have haI := isUnit_leadingCoeff γ h0 hit S
    obtain ⟨n, x, hxI, haT, hgood⟩ := exists_constant γ _ S haI (exists_representation (p := p) γ h0 hit S hqS hmin)
    have hAdjoinLeInvariants : Algebra.adjoin κ (Set.range x) ≤ IsInvariant γ :=
      Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact hxI i)
    obtain ⟨hv, hspan⟩ := span_fg (p := p) u hu' x
    obtain ⟨s', w, hw, d, hind, hd, hd0, hsp⟩ := pBasis_zero _ _ hv hspan
    refine ⟨(γ S).coeff (γ S).natDegree * d, s' + 1, Fin.cons S w, mul_ne_zero ha0 hd0, ?_, ?_, ?_⟩
    · exact (mem_invariants γ).1 ((IsInvariant γ).mul_mem haI (hAdjoinLeInvariants hd))
    · intro c hc
      exact linearIndependent _ w hw S _ ha0 haT hind hgood
        (fun Q hQ h => Desingularization.SemistableReduction.RegularModels.AnalyticFrame.InseparableMap.transcendental γ S hqS Q (fun k => hAdjoinLeInvariants (hQ k)) h) c hc
    · exact span_eq_top _ w S _ d haT hsp hgood

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame
