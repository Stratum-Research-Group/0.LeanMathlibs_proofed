import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.CoherentMinorsIdealStability
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.PresentationChains.CodimensionBoundsAndStableIdeals
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.PresentationsAtPoint
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.PDegree
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u

theorem restrictionIsResolvableOfCoherent_of_properties {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (hL : ResidueGradingTrdeg k) (hCB : TransverseCutProperties k)
    (hRC : CodimLEOnRestriction k) (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) : RestrictionIsResolvableOfCoherent k := by
  intro A K' _ _ F' c' pp ξ ρ φ r c m s hres hφ hone hcut hs hcod hsm
  apply hsm
  have hcutξ := hcut ξ hres.mem le_rfl hone
  obtain ⟨C, -, -, -, -⟩ := id hcutξ
  have hloc : IsLocalSubalgebra ξ := StableIdealsRestrict.isLocalSubalgebra_of_mem hB hV A.F.var hres.mem
  obtain ⟨O, hO, hξO, -⟩ := hV.pt A.F.var hres.mem
  have hess : IsEssentiallyFiniteType ξ := ⟨O, hO.1, hO.2.1, hξO⟩
  obtain ⟨htr, -⟩ := hCB A.F.π ξ ξ ρ r c hess (hB.self hloc) hres.res hcutξ
  obtain ⟨hle, htr'⟩ :=
    hL A.K K' A.j A.F F'.G ξ ρ hres.mem hres.res.1 (fun l x hx => (hres.pc l x).1 hx)
  obtain ⟨-, htr0⟩ := hL A.K A.K A.j A.F A.F.G ⊤ (Subalgebra.val ⊤) (hV.top A.F.var)
    (fun x => ⟨⟨x, Algebra.mem_top⟩, rfl⟩) (fun l x hx => ⟨⟨x, Algebra.mem_top⟩, hx, rfl⟩)
  have hfin : Algebra.trdeg k A.K < Cardinal.aleph0 := by
    haveI := Desingularization.LogResolution.FFiniteRings.PDegree.essFiniteType_of_fg_of_isFractionSubalgebra hO.1 hO.2.1
    exact trdeg_lt_aleph0 k A.K
  obtain ⟨N, hdim⟩ := Cardinal.lt_aleph0.1 hfin
  have hE : A.F.G.effectiveDimension < Cardinal.aleph0 := by
    have h1 : A.F.G.effectiveDimension ≤ A.F.G.effectiveDimension + (A.F.G.rank : Cardinal) := le_self_add
    rw [← htr0, hdim] at h1
    exact lt_of_le_of_lt h1 Cardinal.natCast_lt_aleph0
  obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.1 hE
  obtain ⟨n', hn'⟩ := Cardinal.lt_aleph0.1 (lt_of_le_of_lt hle hE)
  rw [hn, hn'] at hle
  rw [hn] at htr0
  rw [hn'] at htr'
  have e1 : n + A.F.G.rank = N := by
    have := htr0.symm.trans hdim
    exact_mod_cast this
  have e2 : N = r + c + (n' + F'.G.rank) := by
    have := hdim.symm.trans (htr.trans (by rw [htr']))
    exact_mod_cast this
  have e3 : n' ≤ n := by exact_mod_cast hle
  show F'.G.effectiveDimension.toNat < A.F.G.effectiveDimension.toNat ∨
    (F'.G.effectiveDimension.toNat = A.F.G.effectiveDimension.toNat ∧ F'.G.rank + s + 1 < A.F.G.rank ∧ LocalizedFrame.HasCodimLE ⟨K', A.j, F', c', pp⟩ m)
  rw [hn, hn', Cardinal.toNat_natCast, Cardinal.toNat_natCast]
  by_cases hlt : n' < n
  · exact Or.inl hlt
  · refine Or.inr ⟨by omega, by omega, ?_⟩
    exact hRC A K' F' c' ξ ρ φ r c m hres pp hφ hcut hone hcod

end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
