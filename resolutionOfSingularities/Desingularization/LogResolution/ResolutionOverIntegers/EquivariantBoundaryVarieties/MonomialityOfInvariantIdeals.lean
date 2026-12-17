import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.HomogeneousComponentsInMonomialIdeal
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u
variable {k : Type u} [CommRing k]

theorem monomialIdealInvariant_of_homogeneousComponents (hG : GradingProperties k) (hC : HomogeneousComponentsMemMonomialIdeal k) : MonomialIdealInvariant k := by
  intro K _ _ _ j F W V m hW hV hInv hGood hI hMono A hA hGA hsub
  obtain ⟨S0, -, hS0A, -, hS0⟩ := hI A hA hsub
  refine ⟨{f | f ∈ A ∧ (∃ l, f ∈ F.G.pc l) ∧ ∀ R ∈ spec A, f ∈ m R}, fun f hf => hf.1,
    fun f hf => hf.2.1, ?_⟩
  intro R hR
  apply Set.Subset.antisymm
  · rw [hS0 R hR]
    intro x hx
    have key : S0 ⊆ spanIn R {f | f ∈ A ∧ (∃ l, f ∈ F.G.pc l) ∧ ∀ R ∈ spec A, f ∈ m R} := by
      intro s hs
      obtain ⟨t, c, hc, hsum⟩ := hG.decomp hGA (hS0A hs)
      have hsec : ∀ R' ∈ spec A, (∑ l ∈ t, c l) ∈ m R' := by
        intro R' hR'
        rw [← hsum, hS0 R' hR']
        exact Submodule.subset_span hs
      have hcomp := hC K j F W V m hW hV hInv hGood hI hMono A hA hGA hsub t c hc hsec
      rw [hsum]
      exact Submodule.sum_mem _ fun l hl =>
        Submodule.subset_span ⟨(hc l).2, ⟨l, (hc l).1⟩, hcomp l hl⟩
    exact (Submodule.span_le.mpr key) hx
  · intro x hx
    have hle : Submodule.span R {f | f ∈ A ∧ (∃ l, f ∈ F.G.pc l) ∧ ∀ R ∈ spec A, f ∈ m R} ≤
        Submodule.span R S0 := by
      rw [Submodule.span_le]
      intro f hf
      have := hf.2.2 R hR
      rw [hS0 R hR] at this
      exact this
    rw [hS0 R hR]
    exact hle hx

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
