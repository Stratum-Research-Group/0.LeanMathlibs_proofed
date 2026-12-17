import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.NormalizedBlowupCharts.IntertwiningCoefficients
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
open Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.PresentationChainMapsCoeffsIntoCellAdjoin
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem presentationChainMapsCoeffsIntoCellAdjoin_of_chainProperties (hPt : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ValuationPointProperties vk) (hMod : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ModelProperties vk) (hCh : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ChainProperties vk)
    (hK : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CoeffPreservationProperties vk) : PresentationChainMapsCoeffsIntoCellAdjoin vk := by
  intro A₀ Ac ι _ ic μ η Ξ J₀ Q hIn X A₁ i₁ v η₁ κ hcube hG hκi hκμ s R l hs hCn hW hκR γ q hq
  obtain ⟨l', hll, hF⟩ := hW
  obtain rfl : l = l' := (List.cons.inj hll).2
  have h1 := hcube.lifts
  have h2 := hIn.cube.lifts
  unfold LiftsFamilies at h1 h2
  obtain ⟨m, m', mc, -, hmcM, hL1, hLc, hqm⟩ := exists_mem_of_forall₂_of_forall₂_of_forall₂ h1 h2 hF q hq
  obtain ⟨i', rfl, R₀, hR₀s, hRR₀⟩ := hqm
  have hR₀X : R₀ ∈ A₁.variety := (m'.chart i').2.1 hR₀s
  obtain ⟨p, hp, hind1⟩ := (hL1 R₀ hR₀X).1 (m'.p i') ⟨i', rfl, R₀, hR₀s, dominates_refl R₀⟩
  have hc₁ : η.HasCenter (R₀.comap i₁) := hasCenter_comap i₁ hG.1 (hasCenter_of_dominates hCn.2 hRR₀)
  have hR₀X' : R₀ ∈ cubeModelSpace i₁ A₀.variety A₀.F.π v (fun _ => 1) := hcube.X_eq ▸ hR₀X
  obtain ⟨y, hyX, hdy⟩ := exists_dominates_comap_of_mem_cubeModelSpace i₁ hR₀X'
  have hGc := (X.cell γ).2.1
  have hCnc := (X.cell γ).2.2.1
  obtain ⟨R'', hR''X, -, -, -, -, -, -, hdR''⟩ := hCnc.1
  have hc₂ : η.HasCenter (R''.comap ic) := hasCenter_comap ic hGc.1 (hasCenter_of_dominates hCnc.2 hdR'')
  have hR''X' : R'' ∈ cubeModelSpace ic A₀.variety A₀.F.π μ (fun _ => 1) := hIn.cube.X_eq ▸ hR''X
  obtain ⟨z, hzX, hdz⟩ := exists_dominates_comap_of_mem_cubeModelSpace ic hR''X'
  obtain rfl : y = z := hPt.cen_uniq A₀.F.var hyX hzX (hasCenter_of_dominates hc₁ hdy) (hasCenter_of_dominates hc₂ hdz)
  have hp' : p ∈ m.presentationsAt (R''.comap ic) := by
    rw [hCh.at_dom m A₀.F.var hyX (hPt.cen_loc hc₂) hdz, ← hCh.at_dom m A₀.F.var hyX (hPt.cen_loc hc₁) hdy]
    exact hp
  obtain ⟨pc, hpc, hindc⟩ := (hLc R'' hR''X).2 p hp'
  have hpcC : pc ∈ mc.presentationsAt (X.C γ).R := by
    obtain ⟨i'', rfl, R₃, h3, hd3⟩ := hpc
    exact ⟨i'', rfl, R₃, h3, dominates_trans hdR'' hd3⟩
  have hMem : IsMember Ac.c (X.C γ).R pc := Or.inr ⟨mc, hmcM, hpcC⟩
  have hInv : IsStable Ac.c Ac.variety X.Ξ₁ := ⟨X.st.1.1, X.st.1.2.1, X.st.2⟩
  have hkeep : MapsCoeffsInto pc.τ (X.C γ).R := (hCh.isEquivariant_and_isEquivariant_blowup Ac.c Ac.F.var Ac.F.inv hInv).2 _ hCnc.1 pc hMem
  have hmono : ∀ i, (X.C γ).x i ∈ monomials (pullback Ac.F.X Ac.F.π) (X.C γ).R :=
    boundaryCoord_mem_monomials _ _ (pullback_boundaryIdeal_subset Ac.F _) (X.cell γ).2.2.2.1
  have hsc : ∀ i, ScalesByUnit (X.C γ).R pc.τ ((X.C γ).x i) := fun i =>
    (hCh.mono_eqv Ac.c (hMod.self Ac.F).1 (isOpenSubspace_self Ac.F) Ac.F.inv _ (X.C γ).pt ⟨R'', hR''X, hdR''⟩ pc hMem
      hkeep).2 _ (hmono i)
  obtain ⟨⟨e₁, -, -, hco₁⟩, hv₁⟩ := hind1
  obtain ⟨⟨e₂, -, -, hco₂⟩, hμc⟩ := hindc
  have T := hasCoeffsIn_and_scalesByUnit_of_intertwines ic μ i₁ (κ γ) hIn.cube.gen (hκi γ) e₁ e₂ (fun f => p.τ f) (m'.p i').τ pc.τ
    (fun f d => by
      obtain ⟨_, e⟩ := hco₁ ⟨f, Algebra.mem_top⟩ d
      simpa using e)
    (fun f d => by
      obtain ⟨_, e⟩ := hco₂ ⟨f, Algebra.mem_top⟩ d
      simpa using e)
    (fun b => by rw [hκμ]; exact hv₁ _) hμc
  set S := Algebra.adjoin vk.integer (κ γ '' ((X.C γ).R : Set Ac.K) ∪ Set.range v) with hSdef
  have hsub : ∀ g ∈ ((X.C γ).R : Set Ac.K), κ γ g ∈ (S : Set A₁.K) := fun g hg =>
    Algebra.subset_adjoin (Or.inl ⟨g, hg, rfl⟩)
  have T' := T _ _ hsub
  refine ⟨?_, fun i => T'.2 _ (hsc i), hv₁⟩
  intro f hf
  refine hK.kadjoin (m'.p i').τ (B := S) ?_ f hf
  rintro g (⟨g, hg, rfl⟩ | ⟨a, rfl⟩)
  · exact T'.1 g (hkeep g hg)
  · rw [hv₁ a]
    intro d
    classical
    rw [MvPowerSeries.coeff_C]
    split_ifs
    · exact Algebra.subset_adjoin (Or.inr ⟨a, rfl⟩)
    · exact S.zero_mem
end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
