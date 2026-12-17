import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.PGeneratingSets
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.LogSubmersiveExpansions
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.HomogenizedSums
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.LogBlowupTaylorProperties
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.LogSubmersions
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem codimZeroOfUnitRadius_of_taylorMap (hB : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.SubalgebraSpecProperties k) (hV : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.VarietyProperties k) (hI : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IdealSheafProperties k) (hIcl : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IntegralClosureProperties k)
    (hM : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ModelProperties k) (hTP : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.TaylorMapExistsUniqueAtPoint k) (hMonomialsMemMono : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.MonomialsMemMono k) (hK : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.PreservationProperties k)
    (hCh : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ChainProperties k) (hSA : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.PowerSeriesMapProperties k) (hPowerSeriesHomExtensionLaws : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.PowerSeriesHomExtensionLaws k) (hST : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.TaylorSubstitutionOfLogSubmersive k)
    (hStabilityProperties : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.StabilityProperties k) (hRC : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CodimLEOfRankCodim k) : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CodimZeroOfUnitRadius k := by
  intro K _ _ j F W V c hW hVW hInv w hw z hz hwz hex
  obtain ⟨m, hm, p, hp, hpT⟩ := hex
  obtain ⟨hWvar, -, -, hQ, -, -⟩ := hM.var hW
  have hVvar : IsNormalSeparatedVariety V := hV.openVar K V W hWvar hVW ⟨z, hz⟩
  have hzW : z ∈ W := hVW.1 hz
  have hWW : IsOpenIn W W := ⟨subset_rfl, fun R hR => hV.pt hWvar hR⟩
  have hVV : IsOpenIn V V := ⟨subset_rfl, hVW.2⟩
  obtain ⟨hπz, -, T, -, ⟨f0, hf0T, hf0⟩, hπT⟩ := hI.at_pt hWW hQ.1 hzW
  have hnz : ∃ f ∈ pullback F.X F.π z, f ≠ 0 := ⟨f0, by rw [hπT]; exact Submodule.subset_span hf0T, hf0⟩
  have hpt : IsPoint z := by
    obtain ⟨A, hA, hzA, -⟩ := hV.pt hWvar hzW
    exact ⟨A, hA, hzA⟩
  have hmem : IsMember c z p := Or.inr ⟨m, hm, hp⟩
  obtain ⟨l, hl, hpl⟩ := hCh.word_with c hVvar hz hmem
  have hlet := hCh.word_ok c hz hl
  have hkeepP : ∀ q ∈ l, Preserves q.τ (z : Set K) := fun q hq => (hCh.mapsCoeffsInto_of_isMember c hVvar hInv hz (hlet.1 q hq)).1
  have hkeep : Preserves (wordExpansion l).τ (z : Set K) := hSA.word_keeps l z.zero_mem hkeepP
  have hpi := hCh.pi c hW hVW hInv
  have hsub : IsLogSubmersive (pullback F.X F.π) z (wordExpansion l) :=
    isLogSubmersive_wordExpansion_of_pair _ z l c.tor p hlet.2.2.1 hpl (c.unit m hm z hz p hp hpT)
  refine ⟨Or.inl ⟨z, hz, hwz, m, hm, p, hp, hpT⟩, ?_⟩
  intro I hIst
  obtain ⟨⟨hIidl, hIinv, -⟩, hIm⟩ := hIst
  have hInvI : IsStable c V I := ⟨hIidl, hIinv, hIm⟩
  have hEqv : IsEquivariant c V := fun R hR q hq => (hCh.mapsCoeffsInto_of_isMember c hVvar hInv hR hq).1
  obtain ⟨hS, -⟩ := hStabilityProperties.icl_rad c hVvar hInv hEqv hInvI
  have hkI : ∀ q ∈ l, Preserves q.τ (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal z (I z)) := fun q hq => hS.2 z hz q (hlet.1 q hq)
  have h0 : (0 : K) ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal z (I z) := hIcl.span.2.2.1 (Submodule.zero_mem _)
  have hkw : Preserves (wordExpansion l).τ (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal z (I z)) := hSA.word_keeps l h0 hkI
  obtain ⟨L0, -, -⟩ := id hsub
  obtain ⟨τ₀, hτ₀m, hτ₀T, -⟩ := (hTP K (pullback F.X F.π) z hpt L0).1 1
  obtain ⟨τ, hτ, hτm⟩ := hSA.word_hom l
  have hτe : (⇑τ) = (wordExpansion l).τ := funext hτ
  have hπrad : pullback F.X F.π z ⊆ radicalIn z (pullback F.X F.π z) := fun f hf =>
    ⟨hπz hf, 1, by rw [pow_one]; exact Submodule.subset_span hf⟩
  have hkrad : ∀ q ∈ l, Preserves q.τ (radicalIn z (pullback F.X F.π z)) := fun q hq =>
    hK.krad q.τ (hkeepP q hq) hπz (hpi.2 z hz q (hlet.1 q hq)).1
  have h0r : (0 : K) ∈ radicalIn z (pullback F.X F.π z) := ⟨z.zero_mem, 1, by rw [pow_one]; exact Submodule.zero_mem _⟩
  have hwr : Preserves (wordExpansion l).τ (radicalIn z (pullback F.X F.π z)) := hSA.word_keeps l h0r hkrad
  obtain ⟨-, -, hT⟩ := hST (pullback F.X F.π) z L0 τ₀ hpt hπz hnz hτ₀m hτ₀T (wordExpansion l) τ hτ hτm
    (by rw [hτe]; exact hkeep) (fun f hf => by rw [hτe]; exact hwr f (hπrad hf))
  have hIz : I z ⊆ z := (hI.at_pt hVV hIidl hz).1
  have hsubz : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal z (I z) ⊆ z := fun f hf => (hIcl.sub (hB.pt hpt).2.1 hIz hf).1
  show Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal z (I z) = spanIn z (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal z (I z) ∩ monomials (pullback F.X F.π) z)
  exact (hT hsub).2 (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal z (I z)) hsubz hIcl.span.1 (by rw [hτe]; exact hkw)

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
