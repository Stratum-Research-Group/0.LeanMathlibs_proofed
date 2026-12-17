import Desingularization.SemistableReduction.WeightedGaussCompletion.HenselLift
open Polynomial Filter Topology

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.UnramifiedResidueBasis

variable {Kb : Type u} [NormedField Kb] [IsUltrametricDist Kb]

theorem exists_monic_simple_root_generator_of_isIntegral [CompleteSpace Kb] (p : ℕ) [Fact p.Prime] [CharP Kb p] (Kc L : Subfield Kb)
    (hLc : L ≤ Kc) (hc : IsClosed (Kc : Set Kb)) (hnt : ∃ x ∈ Kc, 1 < ‖x‖)
    (hdense : ∀ x ∈ Kc, ∀ ε : ℝ, 0 < ε → ∃ y ∈ L, ‖x - y‖ < ε) (θ₁ : Kb) (hθ₁ : IsIntegral Kc θ₁)
    (K1 : Subfield Kb) (hK1 : K1 = Kc ⊔ Subfield.closure {θ₁})
    {r : ℕ} (β : Fin r → Kb) (hob : IsOrthonormalBasis Kc K1 β) {σ : Type} [Fintype σ]
    [DecidableEq σ] (z : σ → K1) (hz : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p z) (hzc : ∀ m, ((z m : K1) : Kb) ∈ Kc) :
    ∃ (θ : Kb) (g : Kb[X]), Kc ⊔ Subfield.closure {θ} = Kc ⊔ Subfield.closure {θ₁} ∧ g.Monic ∧
      (∀ i, g.coeff i ∈ L ∧ ‖g.coeff i‖ ≤ 1) ∧ g.eval θ = 0 ∧ ‖g.derivative.eval θ‖ = 1 := by
  have h : Kc ≤ K1 := hK1 ▸ le_sup_left
  have hK1c : IsClosed (K1 : Set Kb) := hK1 ▸ Desingularization.PowerSeriesHomomorphisms.UnramifiedExtensions.isClosed_sup_closure_of_isIntegral Kc hc hnt hθ₁
  haveI := (finrank_residueField_eq h hob).1
  have hr := (finrank_residueField_eq h hob).2
  haveI := isSeparable_residueField_of_orthogonalPBasis p h hob z hz hzc
  obtain ⟨α, hα⟩ := Field.exists_primitive_element (residueSubfield Kc K1 h) (residueField K1)
  have hαs : IsSeparable (residueSubfield Kc K1 h) α := Algebra.IsSeparable.isSeparable _ α
  have hd : (minpoly (residueSubfield Kc K1 h) α).natDegree = r := by
    rw [← IntermediateField.adjoin.finrank hαs.isIntegral, hα, IntermediateField.finrank_top', hr]
  obtain ⟨θ, hθO, hθα, g, hgm, hgc, hg0, hgd⟩ := exists_hensel_lift_of_isSeparable h hLc hK1c hdense α hαs
  refine ⟨θ, g, ?_, hgm, hgc, hg0, hgd⟩
  rw [← hK1]
  set E := IntermediateField.adjoin Kc {θ}
  set E1 := IntermediateField.adjoin Kc {θ₁}
  have hmem1 : ∀ x, x ∈ K1 → x ∈ E1 := fun x hx => by rw [hK1, Desingularization.PowerSeriesHomomorphisms.UnramifiedExtensions.sup_closure_singleton_eq_adjoin] at hx; exact hx
  have hθE1 : θ ∈ E1 := hmem1 θ (mem_unitBallSubring.1 hθO).1
  have hθint : IsIntegral Kc θ := Desingularization.PowerSeriesHomomorphisms.UnramifiedExtensions.isIntegral_of_mem_sup_closure Kc hθ₁ (by rw [← hK1]; exact (mem_unitBallSubring.1 hθO).1)
  haveI : FiniteDimensional Kc E1 := IntermediateField.adjoin.finiteDimensional hθ₁
  haveI : FiniteDimensional Kc E := IntermediateField.adjoin.finiteDimensional hθint
  have hle : E ≤ E1 := IntermediateField.adjoin_simple_le_iff.2 hθE1
  have h1 : Module.finrank Kc E1 ≤ r := by
    set β' : Fin r → E1 := fun i => ⟨β i, hmem1 _ (hob.1 i).1⟩
    have hsp : Submodule.span Kc (Set.range β') = ⊤ := by
      refine eq_top_iff.2 fun x _ => ?_
      obtain ⟨c, hcK, hxc⟩ := hob.2.2 x.1 (by rw [hK1, Desingularization.PowerSeriesHomomorphisms.UnramifiedExtensions.sup_closure_singleton_eq_adjoin]; exact x.2)
      have hx : x = ∑ i, (⟨c i, hcK i⟩ : Kc) • β' i := by
        apply Subtype.ext
        rw [hxc]
        simp only [IntermediateField.coe_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        show _ = (c i) * β i
        ring
      rw [hx]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have := finrank_range_le_card (R := Kc) β'
    rw [Set.finrank, hsp, finrank_top] at this
    simpa using this
  have h2 : r ≤ Module.finrank Kc E := by
    set d := (minpoly (residueSubfield Kc K1 h) α).natDegree
    set y : Fin d → unitBallSubring K1 := fun i => (⟨θ, hθO⟩ : unitBallSubring K1) ^ (i : ℕ)
    have hli : LinearIndependent (residueSubfield Kc K1 h) fun i => residue K1 (y i) := by
      have := linearIndependent_pow (K := residueSubfield Kc K1 h) α
      have hfun : (fun i : Fin d => residue K1 (y i)) = fun i : Fin d => α ^ (i : ℕ) := by
        funext i; simp only [y, map_pow, hθα]
      rw [hfun]; exact this
    have hli2 := linearIndependent_of_linearIndependent_residue h y hli
    have hpow : ∀ i : Fin d, θ ^ (i : ℕ) ∈ E := fun i =>
      pow_mem (IntermediateField.mem_adjoin_simple_self Kc θ) _
    set w : Fin d → E := fun i => ⟨θ ^ (i : ℕ), hpow i⟩
    have hw : LinearIndependent Kc w := by
      refine LinearIndependent.of_comp E.val.toLinearMap ?_
      have hfun2 : (E.val.toLinearMap ∘ w) = fun i => ((y i : unitBallSubring K1) : Kb) := by
        ext i
        show θ ^ (i : ℕ) = ((⟨θ, hθO⟩ ^ (i : ℕ) : unitBallSubring K1) : Kb)
        rw [SubmonoidClass.coe_pow]
      rw [hfun2]; exact hli2
    have := hw.fintype_card_le_finrank
    rw [Fintype.card_fin] at this
    rw [← hd]; exact this
  have heq : E = E1 := IntermediateField.eq_of_le_of_finrank_le hle (h1.trans h2)
  rw [hK1, Desingularization.PowerSeriesHomomorphisms.UnramifiedExtensions.sup_closure_singleton_eq_adjoin, Desingularization.PowerSeriesHomomorphisms.UnramifiedExtensions.sup_closure_singleton_eq_adjoin]
  exact congrArg IntermediateField.toSubfield heq

end Desingularization.SemistableReduction.AdditivePolynomials.UnramifiedResidueBasis
