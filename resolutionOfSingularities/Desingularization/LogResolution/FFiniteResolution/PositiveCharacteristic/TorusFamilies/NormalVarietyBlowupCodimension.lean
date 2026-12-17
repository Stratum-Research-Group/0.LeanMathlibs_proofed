import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CodimensionUnderBlowup
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.DominatingMonomialPullback
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.MonomialPullbacks
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem codimLEStableUnderBlowup_of_normalVariety (hB : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.SubalgebraSpecProperties k) (hV : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.VarietyProperties k) (hI : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IdealSheafProperties k)
    (hP : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ValuativePointProperties k) (hM : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ModelProperties k) (hN : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.NormalizedBlowupIsVariety k)
    (hGaussPointExistsUnique : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.GaussPointExistsUnique k) : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CodimLEStableUnderBlowup k := by
  intro K _ _ j F W V c hW hVW hInv w hw J m hJ hcod
  rcases hcod with ⟨R, hR, hwR, hU⟩ | ⟨R, hR, hwR, l, hl, η, hη, ξ, hξ, hηξ, ρ, n, d, a, b, htr, hcond, hind⟩
  all_goals
    obtain ⟨hWvar, -, hMod, -, -, hiff⟩ := hM.var hW
    have hVvar : IsNormalSeparatedVariety V := hV.openVar K V W hWvar hVW ⟨R, hR⟩
    have hVV : IsOpenIn V V := ⟨subset_rfl, hVW.2⟩
    obtain ⟨⟨hJidl, hJinv, hJcos⟩, -⟩ := hJ
    have hone : ∀ S ∈ V, S ∈ F.X → (1 : K) ∈ F.π S → (1 : K) ∈ J S := by
      intro S hS hSX h1
      have h1' : (1 : K) ∈ pullback F.X F.π S := ((hiff S).2 ⟨hSX, h1⟩).2
      obtain ⟨-, e, he⟩ := hJcos S hS h1'
      rw [one_pow, (hI.at_pt hVV hJidl hS).2.1] at he
      exact he
    have hwW : w.R ∈ W := ((hiff w.R).2 ⟨hw.1, hw.2.1⟩).1
    have hwspec : w.R ∈ spec R := (hV.gen hWvar (hVW.1 hR)).2 ⟨hwW, hwR.1⟩
    obtain ⟨A, -, hRA, hAV⟩ := hVW.2 R hR
    have hwV : w.R ∈ V := hAV (hB.trans hRA hwspec)
    obtain ⟨-, -, -, -, hcen⟩ := hN K j F V J hVvar hInv hJidl hJinv
    obtain ⟨R', ⟨hR'n, hwR'⟩, -⟩ := hcen w ⟨R, hR, hwR⟩ ⟨w.R, hwV, rfl, hone w.R hwV hw.1 hw.2.1⟩
    have hRR' : Dominates R' R := by
      obtain ⟨R₀, hR₀, -, -, -, -, -, -, hdom⟩ := hR'n
      rw [hP.cen_uniq hVvar hR₀ hR (hasCenter_of_dominates hwR' hdom) hwR] at hdom
      exact hdom
  · obtain ⟨mm, hmm, p, hp, hpU⟩ := hU
    refine Or.inl ⟨R', hR'n, hwR', mm, hmm, p, ?_, hRR'.1 hpU.1, hpU.2.1, hRR'.1 hpU.2.2⟩
    obtain ⟨i, hi, R₀, hR₀, hd⟩ := hp
    exact ⟨i, hi, R₀, hR₀, dominates_trans hRR' hd⟩
  · have hηt : η ∈ F.tube V := ((hGaussPointExistsUnique K j F W V c hW hVW hInv w hw).2 η hη).1
    have hηV : η.R ∈ V := by
      obtain ⟨-, -, -, -, h, -⟩ := hη
      exact h
    obtain ⟨ξ', ⟨hξ'n, hηξ'⟩, -⟩ := hcen η ⟨ξ, hξ, hηξ⟩ ⟨η.R, hηV, rfl, hone η.R hηV hηt.1 hηt.2.1⟩
    have hξξ' : Dominates ξ' ξ := by
      obtain ⟨R₀, hR₀, -, -, -, -, -, -, hdom⟩ := hξ'n
      rw [hP.cen_uniq hVvar hR₀ hξ (hasCenter_of_dominates hηξ' hdom) hηξ] at hdom
      exact hdom
    obtain ⟨X₀, hX₀, hξX₀⟩ := hMod.1 ξ (hVW.1 hξ)
    have hlξ : IsLocalSubalgebra ξ := hP.cen_loc hηξ
    have hlξ' : IsLocalSubalgebra ξ' := hP.cen_loc hηξ'
    have hl' : c.IsPresentationWordAt R' l := by
      obtain ⟨l', rfl, hF⟩ := hl
      refine ⟨l', rfl, hF.imp fun mm p hp => ?_⟩
      obtain ⟨i, hi, R₀, hR₀, hd⟩ := hp
      exact ⟨i, hi, R₀, hR₀, dominates_trans hRR' hd⟩
    refine Or.inr ⟨R', hR'n, hwR', l, hl', η, hη, ξ', hξ'n, hηξ', ρ, n, d, a, b, htr, fun i => ?_, hind⟩
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hcond i
    exact ⟨hRR'.1 h1, hRR'.1 h2, mem_monomials_pullback_of_dominates hI F.var hX₀ hlξ hlξ' hξX₀ hξξ' h3,
      mem_monomials_pullback_of_dominates hI F.var hX₀ hlξ hlξ' hξX₀ hξξ' h4, h5, h6, h7, h8⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
