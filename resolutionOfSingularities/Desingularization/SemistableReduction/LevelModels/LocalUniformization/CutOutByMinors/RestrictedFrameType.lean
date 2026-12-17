import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.MinorsIdealHypotheses
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EquivariantBlowups.StableSncRefinement
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.RestrictedFrameBoundaryImage
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.ResidueCodimensionBound
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u

theorem restrictedFrameTypeDropsOfCoherent_of_codimBoundOfResidue {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] (hL : TrdegResidueFieldBound vk) (hCB : CutConsequencesOfHorizontal vk)
    (hRC : CodimBoundOfResidue vk) (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) : RestrictedFrameTypeDropsOfCoherent vk := by
  intro A K' _ _ F' c' pp ξ ρ φ r c m s hres hφ hone hcut hs hcod hsm
  apply hsm
  have hcutξ := hcut ξ hres.mem le_rfl hone
  obtain ⟨C, -, -, -, -⟩ := id hcutξ
  obtain ⟨O, hO, hξO, -⟩ := hV.pt A.F.var hres.mem
  have hloc : IsLocalSubalgebra ξ := (hB.spec_iff.1 hξO).1
  have hess : IsEssentiallyFiniteType ξ := ⟨O, hO.1, hO.2.1, hξO⟩
  have hπ1 : (1 : A.K) ∈ A.F.π ξ := by
    have hnrm := A.F.nrm
    have hle : vk A.F.ϖ ≤ 1 := by
      have h : ((vk A.F.ϖ : NNReal) : ℝ) ≤ 1 := by
        rw [hnrm]
        exact Real.exp_le_one_iff.2 (by norm_num)
      exact_mod_cast h
    have hne : A.F.ϖ ≠ 0 := by
      intro h0
      rw [h0, map_zero, NNReal.coe_zero] at hnrm
      exact (Real.exp_pos (-1)).ne hnrm
    have hU := hres.hor A.F.ϖ hle hne
    have h2 := Submodule.smul_mem (Submodule.span ξ {algebraMap k A.K A.F.ϖ}) (⟨_, hU.2.2⟩ : ξ)
      (Submodule.subset_span (Set.mem_singleton _))
    rw [Subalgebra.smul_def, smul_eq_mul, inv_mul_cancel₀ hU.2.1] at h2
    rw [A.F.const ξ hres.mem]
    exact h2
  obtain ⟨htr, -⟩ := hCB A.F.π ξ ξ ρ r c hess (hB.self hloc) hres.res hcutξ hπ1
  obtain ⟨hle, htr'⟩ := hL A.K K' A.j A.F F'.G ξ ρ hres.mem hres.res.1 (fun l x hx => (hres.pc l x).1 hx)
  obtain ⟨-, htr0⟩ := hL A.K A.K A.j A.F A.F.G ⊤ (Subalgebra.val ⊤) (hV.top A.F.var)
    (fun x => ⟨⟨x, Algebra.mem_top⟩, rfl⟩) (fun l x hx => ⟨⟨x, Algebra.mem_top⟩, hx, rfl⟩)
  have hdim := C.dim
  have hE : A.F.G.degreeZeroTrdeg < Cardinal.aleph0 := by
    have h1 : A.F.G.degreeZeroTrdeg ≤ A.F.G.degreeZeroTrdeg + (A.F.G.rank : Cardinal) := le_self_add
    rw [← htr0, hdim] at h1
    exact lt_of_le_of_lt h1 Cardinal.natCast_lt_aleph0
  obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.1 hE
  obtain ⟨n', hn'⟩ := Cardinal.lt_aleph0.1 (lt_of_le_of_lt hle hE)
  rw [hn, hn'] at hle
  rw [hn] at htr0
  rw [hn'] at htr'
  have e1 : n + A.F.G.rank = C.r + C.c + C.d := by
    have := htr0.symm.trans hdim
    exact_mod_cast this
  have e2 : C.r + C.c + C.d = r + c + (n' + F'.G.rank) := by
    have := hdim.symm.trans (htr.trans (by rw [htr']))
    exact_mod_cast this
  have e3 : n' ≤ n := by exact_mod_cast hle
  show F'.G.degreeZeroTrdeg.toNat < A.F.G.degreeZeroTrdeg.toNat ∨
    (F'.G.degreeZeroTrdeg.toNat = A.F.G.degreeZeroTrdeg.toNat ∧ F'.G.rank + s < A.F.G.rank ∧ LocalizedFrame.CodimLE ⟨K', A.j, F', c', pp⟩ m)
  rw [hn, hn', Cardinal.toNat_natCast, Cardinal.toNat_natCast]
  by_cases hlt : n' < n
  · exact Or.inl hlt
  · refine Or.inr ⟨by omega, by omega, ?_⟩
    exact hRC A K' F' c' ξ ρ φ r c m hres pp hφ hcut hone hcod

end Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups
