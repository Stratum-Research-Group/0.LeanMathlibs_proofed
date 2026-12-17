import Mathlib
import Desingularization.SemistableReduction.StrictSemistability.KnudsenMumfordWaterman
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.ConeComplexes
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.FiniteConeMembership

namespace Desingularization.SemistableReduction.RationalConeComplexes

theorem existsMarkingOfIndexGeTwo_of_existsUniqueBoxRepresentative (hBR : ExistsUniqueBoxRepresentative) : ExistsMarkingOfIndexGeTwo := by
  classical
  intro n r X s hX hs hsimp i₀ ρ hρ hidx
  obtain ⟨H, home, hinj, hcomp, hht⟩ := hX.home
  have hle : ¬ X.spanLattice i₀ s.c ρ ≤ intSpan ρ := fun h => by
    have := AddSubgroup.relIndex_eq_one.2 h
    unfold RationalConeComplex.index at hidx
    omega
  obtain ⟨p, hpN, hpz⟩ := SetLike.not_le_iff_exists.1 hle
  have hpN' : p ∈ X.lattice i₀ s.c ∧ p ∈ ratSpan ρ := hpN
  have hind : IsLinearIndep ρ := hsimp i₀ ρ hρ
  have hρA : ρ ⊆ s.A i₀ := hρ.1
  obtain ⟨q, ⟨hqbox, hpq⟩, _⟩ := hBR (r i₀) ρ p hind hpN'.2
  have hzN : intSpan ρ ≤ X.spanLattice i₀ s.c ρ := by
    rw [AddSubgroup.closure_le]
    intro a ha
    have hA := hs.mem i₀ a (hρA ha)
    show a ∈ X.lattice i₀ s.c ∧ a ∈ ratSpan ρ
    exact ⟨⟨hA.1, 1, by rw [hA.2.2]; simp⟩, Submodule.subset_span ha⟩
  have hqN : q ∈ X.spanLattice i₀ s.c ρ := by
    have := (X.spanLattice i₀ s.c ρ).sub_mem hpN (hzN hpq)
    rwa [sub_sub_cancel] at this
  have hqN' : q ∈ X.lattice i₀ s.c ∧ q ∈ ratSpan ρ := hqN
  have hq0 : q ≠ 0 := by
    rintro rfl
    exact hpz (by simpa using hpq)
  have hqσ : q ∈ X.cellCone i₀ := by
    rw [← hs.gen i₀]
    exact mem_finiteCone_of_subset hρA (mem_finiteCone_of_mem_halfOpenBox hqbox)
  have hqpts : q ∈ X.nonzeroLatticePoints i₀ := ⟨hqN'.1.1, hqσ, hq0⟩
  refine ⟨fun i => {p | p ∈ X.nonzeroLatticePoints i ∧ home i p = home i₀ q}, ⟨?_, ?_, ?_⟩, ⟨q, ⟨hqpts, rfl⟩, hqbox⟩⟩
  · rintro i p ⟨hp, hh⟩
    obtain ⟨k, hk⟩ := hqN'.1.2
    exact ⟨⟨hp.1, k, by rw [hht i i₀ p hp q hqpts hh, hk]⟩, hp.2.1, hp.2.2⟩
  · intro j i hji
    ext p
    constructor
    · rintro ⟨q', ⟨hq'pts, hq'h⟩, rfl⟩
      refine ⟨⟨⟨hX.gint j i hji q' hq'pts.1, ?_, ?_⟩, by rw [hcomp j i hji q' hq'pts, hq'h]⟩,
        ⟨q', hq'pts.2.1, rfl⟩⟩
      · exact map_mem_finiteCone_of_map_mem (X.g j i) (fun v hv => ((hX.vface j i hji (X.g j i v)).1
          (Finset.mem_image_of_mem _ hv)).1) hq'pts.2.1
      · intro h0
        exact hq'pts.2.2 (hX.inj j i hji (by rw [h0, map_zero]))
    · rintro ⟨⟨hp, hh⟩, hpf⟩
      obtain ⟨q', hq'σ, rfl⟩ := hpf
      have hq'int := hX.isIntegralOfIntegralTransition j i hji q' hq'σ hp.1
      have hq'0 : q' ≠ 0 := by
        rintro rfl
        exact hp.2.2 (map_zero _)
      have hq'pts : q' ∈ X.nonzeroLatticePoints j := ⟨hq'int, hq'σ, hq'0⟩
      exact ⟨q', ⟨hq'pts, by rw [← hcomp j i hji q' hq'pts, hh]⟩, rfl⟩
  · rintro i ρ' _ x ⟨⟨hx, hxh⟩, _⟩ y ⟨⟨hy, hyh⟩, _⟩
    exact hinj i hx hy (hxh.trans hyh.symm)

end Desingularization.SemistableReduction.RationalConeComplexes
