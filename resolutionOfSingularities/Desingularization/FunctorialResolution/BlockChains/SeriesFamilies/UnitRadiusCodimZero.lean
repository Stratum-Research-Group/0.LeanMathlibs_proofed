import Desingularization.SemistableReduction.SeriesFamilies.UnitRadiusCodimZero
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.LogSubmersiveCodimZero
namespace Desingularization.SemistableReduction.BallFamilies
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies.LogSubmersive
universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.codimZeroOfUnitRadius_of_logSubmersiveTaylorSubstitution (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) (hV : Desingularization.SemistableReduction.BirationalAlgebra.NormalVarietyProperties k) (hI : Desingularization.SemistableReduction.BirationalAlgebra.CoherentIdealProperties k) (hIcl : Desingularization.SemistableReduction.BirationalAlgebra.IntegralClosureProperties k)
    (hM : Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupModelProperties k) (hTP : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.ExistsUniqueTaylorMapAtPoint k) (hMonoidMonomialsAreMonomial : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.MonoidMonomialsAreMonomial k) (hK : Desingularization.SemistableReduction.BallFamilies.CoeffPreservationProperties k)
    (hCh : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.PresentationChainWordProperties k) (hSA : Desingularization.SemistableReduction.BallFamilies.CoeffSpanProperties k) (hDeformationExtension : Desingularization.SemistableReduction.BallFamilies.DeformationExtensionProperties k) (hST : Desingularization.SemistableReduction.BallFamilies.LogSubmersiveTaylorSubstitution k)
    (hStableIdealSheafProperties : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.StableIdealSheafProperties k) (hRC : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CodimLEOfCodAt k) : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CodimZeroOfUnitRadius k := by
  intro K _ _ j F W V c hW hVW hInv w hw z hz hwz hex
  obtain ⟨m, hm, p, hp, hpT⟩ := hex
  obtain ⟨hWvar, -, -, hQ, -, -⟩ := hM.var hW
  have hVvar : Desingularization.LogRegularModels.IsNormalVariety V := hV.openVar K V W hWvar hVW ⟨z, hz⟩
  have hzW : z ∈ W := hVW.1 hz
  have hWW : Desingularization.LogRegularModels.IsOpenSubspace W W := ⟨subset_rfl, fun R hR => hV.pt hWvar hR⟩
  have hVV : Desingularization.LogRegularModels.IsOpenSubspace V V := ⟨subset_rfl, hVW.2⟩
  obtain ⟨hπz, -, T, -, ⟨f0, hf0T, hf0⟩, hπT⟩ := hI.at_pt hWW hQ.1 hzW
  have hnz : ∃ f ∈ Desingularization.LogRegularModels.pullback F.X F.π z, f ≠ 0 :=
    ⟨f0, by rw [hπT]; exact Submodule.subset_span hf0T, hf0⟩
  have hpt : IsPoint z := by
    obtain ⟨A, hA, hzA, -⟩ := hV.pt hWvar hzW
    exact ⟨A, hA, hzA⟩
  have hmem : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsMember c z p := Or.inr ⟨m, hm, hp⟩
  obtain ⟨l, hl, hpl⟩ := hCh.word_with c hVvar hz hmem
  have hlet := hCh.word_ok c hz hl
  have hkeepP : ∀ q ∈ l, PreservesCoeffs q.τ (z : Set K) := fun q hq =>
    (hCh.mapsCoeffsInto_of_isMember c hVvar hInv hz (hlet.1 q hq)).1
  have hkeep : PreservesCoeffs (composeList l).τ (z : Set K) := hSA.word_keeps l z.zero_mem hkeepP
  have hpi := hCh.pi c hW hVW hInv
  have hsc : ∀ m ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback F.X F.π) z, MapsToUnitMultiple (z : Set K) (composeList l).τ m := fun m hm =>
    hSA.word_scales l hkeepP (fun q hq => (hpi.2 z hz q (hlet.1 q hq)).2 m hm)
  have hsub : IsLogSubmersive (Desingularization.LogRegularModels.pullback F.X F.π) z (composeList l) :=
    isLogSubmersive_composeList_of_pair _ z l c.tor p hlet.2.2.1 hpl (c.unit m hm z hz p hp hpT)
  refine ⟨hRC K j F W V c V hW hVW hInv (Or.inl rfl) w hw z hz hwz 0
    (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.LogSubmersive.codimLEAt_zero_of_isLogSubmersive hB hSA hDeformationExtension hMonoidMonomialsAreMonomial c z l hl hpt hπz hkeep hsc hsub), ?_⟩
  intro I hIst
  obtain ⟨⟨hIidl, hIinv, -⟩, hIm⟩ := hIst
  have hInvI : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsStable c V I := ⟨hIidl, hIinv, hIm⟩
  have hEqv : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsEquivariant c V := fun R hR q hq => (hCh.mapsCoeffsInto_of_isMember c hVvar hInv hR hq).1
  obtain ⟨hS, -⟩ := hStableIdealSheafProperties.icl_rad c hVvar hInv hEqv hInvI
  have hkI : ∀ q ∈ l, PreservesCoeffs q.τ (Desingularization.LogRegularModels.integralClosureIdeal z (I z)) := fun q hq => hS.2 z hz q (hlet.1 q hq)
  have h0 : (0 : K) ∈ Desingularization.LogRegularModels.integralClosureIdeal z (I z) := hIcl.span.2.2.1 (Submodule.zero_mem _)
  have hkw : PreservesCoeffs (composeList l).τ (Desingularization.LogRegularModels.integralClosureIdeal z (I z)) := hSA.word_keeps l h0 hkI
  obtain ⟨L0, -, -⟩ := id hsub
  obtain ⟨τ₀, hτ₀m, hτ₀T, -⟩ := (hTP K (Desingularization.LogRegularModels.pullback F.X F.π) z hpt L0).1 1
  obtain ⟨τ, hτ, hτm⟩ := hSA.word_hom l
  have hτe : (⇑τ) = (composeList l).τ := funext hτ
  have hπrad : Desingularization.LogRegularModels.pullback F.X F.π z ⊆ Desingularization.LogRegularModels.radical z (Desingularization.LogRegularModels.pullback F.X F.π z) := fun f hf =>
    ⟨hπz hf, 1, by rw [pow_one]; exact Submodule.subset_span hf⟩
  have hkrad : ∀ q ∈ l, PreservesCoeffs q.τ (Desingularization.LogRegularModels.radical z (Desingularization.LogRegularModels.pullback F.X F.π z)) := fun q hq =>
    hK.krad q.τ (hkeepP q hq) hπz (hpi.2 z hz q (hlet.1 q hq)).1
  have h0r : (0 : K) ∈ Desingularization.LogRegularModels.radical z (Desingularization.LogRegularModels.pullback F.X F.π z) :=
    ⟨z.zero_mem, 1, by rw [pow_one]; exact Submodule.zero_mem _⟩
  have hwr : PreservesCoeffs (composeList l).τ (Desingularization.LogRegularModels.radical z (Desingularization.LogRegularModels.pullback F.X F.π z)) := hSA.word_keeps l h0r hkrad
  obtain ⟨-, -, hT⟩ := hST (Desingularization.LogRegularModels.pullback F.X F.π) z L0 τ₀ hpt hπz hnz hτ₀m hτ₀T (composeList l) τ hτ hτm
    (by rw [hτe]; exact hkeep) (fun f hf => by rw [hτe]; exact hwr f (hπrad hf))
  have hIz : I z ⊆ z := (hI.at_pt hVV hIidl hz).1
  have hsubz : Desingularization.LogRegularModels.integralClosureIdeal z (I z) ⊆ z := fun f hf => (hIcl.sub (hB.pt hpt).2.1 hIz hf).1
  show Desingularization.LogRegularModels.integralClosureIdeal z (I z) = Desingularization.LogRegularModels.spanIn z (Desingularization.LogRegularModels.integralClosureIdeal z (I z) ∩ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback F.X F.π) z)
  exact (hT hsub).2 (Desingularization.LogRegularModels.integralClosureIdeal z (I z)) hsubz hIcl.span.1 (by rw [hτe]; exact hkw)

end Desingularization.SemistableReduction.BallFamilies
