import Foliation.Curves.Local.Derivations.FormValuationFinite

universe u

namespace Foliation.Curves.Local.Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K}

section sums
variable [IsUltrametricDist Ω] (L : IntermediateField k Ω) {ι : Type*}

lemma le_differentialVal_sum (S : Finset ι) (f : ι → BoundedDifferentials L) (c : EReal) (hc : ∀ t ∈ S, c ≤ differentialVal L (f t)) :
    c ≤ differentialVal L (∑ t ∈ S, f t) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty, differentialVal_zero]; exact le_top
  | insert a S ha ih =>
    rw [Finset.sum_insert ha]
    exact le_trans (le_min (hc a (Finset.mem_insert_self a S))
      (ih fun t ht => hc t (Finset.mem_insert_of_mem ht))) (min_differentialVal_le_differentialVal_add L _ _)

lemma lt_differentialVal_sum (S : Finset ι) (f : ι → BoundedDifferentials L) (c : EReal) (hc0 : c < ⊤)
    (hc : ∀ t ∈ S, c < differentialVal L (f t)) : c < differentialVal L (∑ t ∈ S, f t) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty, differentialVal_zero]; exact hc0
  | insert a S ha ih =>
    rw [Finset.sum_insert ha]
    exact lt_of_lt_of_le (lt_min (hc a (Finset.mem_insert_self a S))
      (ih fun t ht => hc t (Finset.mem_insert_of_mem ht))) (min_differentialVal_le_differentialVal_add L _ _)

end sums

variable (K F) in

theorem formsOrthogonalOfGradedIndependent (h : IsStandardFramedSetup K F) (hL15 : MaxThickTowerDerivationStructure K F) : FormsOrthogonalOfGradedIndependent K F := by
  classical
  have := h.1.2.1
  intro L hM s ω hne hgr
  have hfin : ∀ t, differentialVal L (ω t) ≠ ⊥ := fun t => differentialVal_ne_bot h hL15 hM (ω t)
  have htop : ∀ t, differentialVal L (ω t) ≠ ⊤ := fun t => by
    rw [Ne, differentialVal_eq_top_iff L (fun θ hθ => bdd_of_maxThickTowerDerivationStructure hL15 hθ)]; exact hne t
  have hsm : ∀ (g : Ω) t, differentialVal L (g • ω t) = addVal g + differentialVal L (ω t) := fun g t => differentialVal_smul_of_isMember h hL15 hM g _
  have orth : ∀ g : Fin s → Ω, differentialVal L (∑ t, g t • ω t) = ⨅ t, (addVal (g t) + differentialVal L (ω t)) := by
    intro g
    set lam := ⨅ t, (addVal (g t) + differentialVal L (ω t)) with hlam
    have hge : lam ≤ differentialVal L (∑ t, g t • ω t) :=
      le_differentialVal_sum L _ _ _ fun t _ => by rw [hsm]; exact iInf_le _ t
    refine le_antisymm ?_ hge
    by_cases hl : lam = ⊤
    · rw [hl]; exact le_top
    have hlt : lam < ⊤ := lt_top_iff_ne_top.mpr hl
    have hs : Nonempty (Fin s) := by
      by_contra hs
      rw [not_nonempty_iff] at hs
      exact hl (by rw [hlam]; exact iInf_of_empty _)
    obtain ⟨t0, ht0⟩ := Finite.exists_min fun t => addVal (g t) + differentialVal L (ω t)
    have hlam0 : lam = addVal (g t0) + differentialVal L (ω t0) := le_antisymm (iInf_le _ t0) (le_iInf ht0)
    let P : Fin s → Prop := fun t => addVal (g t) + differentialVal L (ω t) = lam
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin s)) P
      (fun t => g t • ω t)
    rw [← hsplit]
    have hA : differentialVal L (∑ t ∈ Finset.univ.filter P, g t • ω t) = lam := by
      refine le_antisymm ?_ (le_differentialVal_sum L _ _ _ fun t _ => by rw [hsm]; exact iInf_le _ t)
      refine hgr _ g lam ⟨t0, by simp [P, hlam0]⟩ fun t ht => ⟨?_, (Finset.mem_filter.mp ht).2⟩
      intro hg0
      have := (Finset.mem_filter.mp ht).2
      simp only [P, hg0, nu_zero', EReal.top_add_of_ne_bot (hfin t)] at this
      exact hl this.symm
    have hB : lam < differentialVal L (∑ t ∈ Finset.univ.filter (fun t => ¬ P t), g t • ω t) := by
      refine lt_differentialVal_sum L _ _ _ hlt fun t ht => ?_
      rw [hsm]
      exact lt_of_le_of_ne (iInf_le _ t) (Ne.symm (Finset.mem_filter.mp ht).2)
    rw [differentialVal_add_eq_of_lt L (by rw [hA]; exact hB), hA]
  refine ⟨orth, ?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg t
    have h1 := orth g
    rw [hg, differentialVal_zero] at h1
    have h2 : addVal (g t) + differentialVal L (ω t) = ⊤ := top_le_iff.mp (h1 ▸ iInf_le _ t)
    rw [← nu_eq_top_iff']
    by_contra hn
    have h3 := EReal.add_lt_top hn (htop t)
    exact h3.ne h2
  · have := finiteDimensional_boundedDerivationsKilling hL15 hM
    have hli : LinearIndependent Ω ω := by
      rw [Fintype.linearIndependent_iff]
      intro g hg t
      have h1 := orth g
      rw [hg, differentialVal_zero] at h1
      have h2 : addVal (g t) + differentialVal L (ω t) = ⊤ := top_le_iff.mp (h1 ▸ iInf_le _ t)
      rw [← nu_eq_top_iff']
      by_contra hn
      exact (EReal.add_lt_top hn (htop t)).ne h2
    simpa using hli.fintype_card_le_finrank

end Foliation.Curves.Local.Derivations
