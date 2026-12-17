import Desingularization.SemistableReduction.SncBlowups.ResolutionFrameOfCutStratum
import Desingularization.FunctorialResolution.BlockChains.GlobalPresentations.StableRefinement
import Desingularization.FunctorialResolution.BlockChains.SncBlowups.CutStratumFrameDefs
namespace Desingularization.SemistableReduction.SingularLocusIdeals
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.BallFamilies
universe u

theorem _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.resolutionFrameOfCutStratum {k : Type u} [Field k] [Desingularization.PerfectBaseField k] (hL : TrdegResidueEqEffPlusRank k) (hCB : ConsequencesOfCut k)
    (hRC : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CodimLEOfRestriction k) (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ResolutionFrameOfCutStratum k := by
  intro A K' _ _ F' c' pp ξ ρ φ r c m s hres hφ hone hcut hs hcod hsm
  apply hsm
  have hcutξ := hcut ξ hres.mem le_rfl hone
  obtain ⟨C, -, -, -, -⟩ := id hcutξ
  have hloc : IsLocalSubalgebra ξ := StableIdealsRestrictAndPullBack.isLocalSubalgebra_of_mem hB hV A.F.var hres.mem
  have hess : IsEssentiallyFiniteType ξ := by
    obtain ⟨O, hO, hξO, -⟩ := hV.pt A.F.var hres.mem
    exact ⟨O, hO.1, hO.2.1, hξO⟩
  obtain ⟨htr, -⟩ := hCB A.F.π ξ ξ ρ r c hess (hB.self hloc) hres.res hcutξ
  obtain ⟨hle, htr'⟩ := hL A.K K' A.j A.F F'.G ξ ρ hres.mem hres.res.1
    (fun l x hx => (hres.pc l x).1 hx)
  obtain ⟨-, htr0⟩ := hL A.K A.K A.j A.F A.F.G ⊤ (Subalgebra.val ⊤) (hV.top A.F.var)
    (fun x => ⟨⟨x, Algebra.mem_top⟩, rfl⟩) (fun l x hx => ⟨⟨x, Algebra.mem_top⟩, hx, rfl⟩)
  have hdim := C.dim
  have hE : A.F.G.effectiveDim < Cardinal.aleph0 := by
    have h1 : A.F.G.effectiveDim ≤ A.F.G.effectiveDim + (A.F.G.torusRank : Cardinal) := le_self_add
    rw [← htr0, hdim] at h1
    exact lt_of_le_of_lt h1 Cardinal.natCast_lt_aleph0
  obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.1 hE
  obtain ⟨n', hn'⟩ := Cardinal.lt_aleph0.1 (lt_of_le_of_lt hle hE)
  rw [hn, hn'] at hle
  rw [hn] at htr0
  rw [hn'] at htr'
  have e1 : n + A.F.G.torusRank = C.r + C.c + C.d := by
    have := htr0.symm.trans hdim
    exact_mod_cast this
  have e2 : C.r + C.c + C.d = r + c + (n' + F'.G.torusRank) := by
    have := hdim.symm.trans (htr.trans (by rw [htr']))
    exact_mod_cast this
  have e3 : n' ≤ n := by exact_mod_cast hle
  show F'.G.effectiveDim.toNat < A.F.G.effectiveDim.toNat ∨
    (F'.G.effectiveDim.toNat = A.F.G.effectiveDim.toNat ∧ F'.G.torusRank + s < A.F.G.torusRank ∧ _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame.CodimLE ⟨K', A.j, F', c', pp⟩ m)
  rw [hn, hn', Cardinal.toNat_natCast, Cardinal.toNat_natCast]
  by_cases hlt : n' < n
  · exact Or.inl hlt
  · refine Or.inr ⟨by omega, by omega, ?_⟩
    exact hRC A K' F' c' ξ ρ φ r c m hres pp hφ hcut hone hcod

end Desingularization.SemistableReduction.SingularLocusIdeals
