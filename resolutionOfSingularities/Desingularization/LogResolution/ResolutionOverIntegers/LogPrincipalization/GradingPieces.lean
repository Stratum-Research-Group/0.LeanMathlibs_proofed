import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.BoundaryIdealStability
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.BaseRestriction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormSphereAxioms Set
open Classical
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {j : ℕ}

theorem eq_zero_of_sum_eq_zero (G : TorusGrading k K j) (u : Finset (Fin j → ℤ)) (c : (Fin j → ℤ) → K) (hc : ∀ d, c d ∈ G.pc d)
    (hs : ∑ d ∈ u, c d = 0) : ∀ d ∈ u, c d = 0 := by
  intro d hd
  have e : c d = -∑ d' ∈ u.erase d, c d' := by
    rw [← Finset.add_sum_erase u c hd] at hs
    exact eq_neg_of_add_eq_zero_left hs
  have hnot : d ∉ ((u.erase d : Finset _) : Set (Fin j → ℤ)) := by simp
  have hdis := G.indep.disjoint_biSup hnot
  have h2 : c d ∈ ⨆ i ∈ ((u.erase d : Finset _) : Set (Fin j → ℤ)), G.pc i := by
    rw [e]
    refine Submodule.neg_mem _ (Submodule.sum_mem _ (fun d' hd' => ?_))
    exact (le_biSup G.pc (show d' ∈ ((u.erase d : Finset _) : Set (Fin j → ℤ)) from hd')) (hc d')
  exact (Submodule.disjoint_def.1 hdis) _ (hc d) h2

theorem piece_eq_of_le (G1 G2 : TorusGrading k K j) (h : ∀ m, G1.pc m ≤ G2.pc m) : G1.pc = G2.pc := by
  funext m
  refine le_antisymm (h m) ?_
  intro x hx
  obtain ⟨a, ha, b, hb, hb0, hxab⟩ := G1.frac x
  obtain ⟨fa, hfa, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 ha
  obtain ⟨fb, hfb, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 hb
  have hxb : x * (fb.sum fun _ y => y) = fa.sum fun _ y => y := by
    rw [hxab]; exact div_mul_cancel₀ _ hb0
  obtain ⟨n, hn⟩ : ∃ n, fb n ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hb0
    have : fb = 0 := by ext n; exact hcon n
    rw [this]; simp
  set u := fb.support.image (· + m) ∪ fa.support with hu
  let c : (Fin j → ℤ) → K := fun d => x * fb (d - m) - fa d
  have hc : ∀ d, c d ∈ G2.pc d := by
    intro d
    refine Submodule.sub_mem _ ?_ (h d (hfa d))
    have := G2.mul m (d - m) x (fb (d - m)) hx (h _ (hfb _))
    rwa [add_sub_cancel] at this
  have hs : ∑ d ∈ u, c d = 0 := by
    simp only [c, Finset.sum_sub_distrib]
    have h1 : ∑ d ∈ u, fa d = fa.sum fun _ y => y := by
      rw [Finsupp.sum]; symm
      refine Finset.sum_subset Finset.subset_union_right (fun d _ hd => ?_)
      simpa using hd
    have h2 : ∑ d ∈ u, x * fb (d - m) = x * (fb.sum fun _ y => y) := by
      rw [Finsupp.sum, Finset.mul_sum]
      have h3 : ∑ d ∈ u, x * fb (d - m) = ∑ d ∈ fb.support.image (· + m), x * fb (d - m) := by
        symm
        refine Finset.sum_subset Finset.subset_union_left (fun d _ hd => ?_)
        have : fb (d - m) = 0 := by
          by_contra h0
          apply hd
          exact Finset.mem_image.2 ⟨d - m, Finsupp.mem_support_iff.2 h0, sub_add_cancel d m⟩
        rw [this, mul_zero]
      rw [h3, Finset.sum_image (fun a _ b _ hab => add_right_cancel hab)]
      simp
    rw [h1, h2, hxb, sub_self]
  have hmem : n + m ∈ u :=
    Finset.mem_union_left _ (Finset.mem_image.2 ⟨n, Finsupp.mem_support_iff.2 hn, rfl⟩)
  have h0 := eq_zero_of_sum_eq_zero G2 u c hc hs (n + m) hmem
  simp only [c, add_sub_cancel_right] at h0
  have hx' : x = fa (n + m) * (fb n)⁻¹ := by
    rw [← sub_eq_zero.1 h0]; field_simp
  have := G1.mul (n + m) (-n) _ _ (hfa (n + m)) (G1.inv n _ (hfb n))
  rw [hx']
  have e : n + m + -n = m := by abel
  rwa [e] at this

end
end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.BaseRestriction
