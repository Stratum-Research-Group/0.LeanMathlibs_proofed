import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.NormalizedBlowupModels.ToricLogRegularity
import Desingularization.SemistableReduction.BallFamilies.RestrictionAbsorption.RestrictionAbsorption
import Desingularization.SemistableReduction.GlobalPresentations.StablePresentations
import Desingularization.SemistableReduction.GlobalPresentations.Torification
import Desingularization.SemistableReduction.LogChartAlgebra.IntegralClosureAndIdealSheaves
import Desingularization.SemistableReduction.LogChartAlgebra.SubalgebraSpectrumAxioms
import Desingularization.SemistableReduction.SeriesFamilies.BallPresentations
import Desingularization.SemistableReduction.SeriesFamilies.CarrierDefs
import Desingularization.SemistableReduction.SeriesFamilies.DeformationDefs
import Desingularization.SemistableReduction.SeriesFamilies.Forall₂Existence
import Desingularization.SemistableReduction.SeriesFamilies.InducedPresentationRestriction
import Desingularization.SemistableReduction.SeriesFamilies.ResidueImage
import Desingularization.SemistableReduction.SeriesFamilies.RestrictFamilyLifts
import Desingularization.SemistableReduction.SeriesFamilies.RestrictFamilyStability
import Desingularization.SemistableReduction.SeriesFamilies.RestrictionToClosure
import Desingularization.SemistableReduction.SncBlowups.StableSncModelDefs
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.BallPresentations
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.FunctorialResolution.BlockChains
universe u
variable (k : Type u) [Field k] [_root_.Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.existsRestrictionToClosure (hB : _root_.Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) (hV : _root_.Desingularization.SemistableReduction.BirationalAlgebra.NormalVarietyProperties k) (hId : _root_.Desingularization.SemistableReduction.BirationalAlgebra.CoherentIdealProperties k) (hIc : _root_.Desingularization.SemistableReduction.BirationalAlgebra.IntegralClosureProperties k) (hK : _root_.Desingularization.SemistableReduction.BallFamilies.CoeffPreservationProperties k)
    (hAlg : _root_.Desingularization.SemistableReduction.BallFamilies.CarrierBaseChange k) (hT : _root_.Desingularization.SemistableReduction.BallFamilies.HasTorusPresentations k) (hI : _root_.Desingularization.SemistableReduction.BallFamilies.ResidueMapInducedPresentationProperties k) (hRF : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.ExistsRestrictedFrame k) (hRU : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.RestrictionPreservesUnitCondition k) (hRB : _root_.Desingularization.SemistableReduction.SingularLocusIdeals.NormalizedClosureProperties k) :
    _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsRestrictionToClosure k := by
  intro A ξ K' _ _ ρ φ r c hξ hρ hSS hPφ h1 hcut hU
  obtain ⟨F', hpp, hX', hπ', hpc⟩ := hRF A ξ K' ρ φ r c hξ hρ hSS hPφ h1 hcut
  have hX := A.F.var
  have hTξ : A.c.tor.T ∈ ξ := by rw [A.c.isTor.1]; exact one_mem ξ
  have hNξ : ∀ p, (p = A.c.tor ∨ ∃ m ∈ A.c.M, p ∈ m.presentationsAt ξ) → _root_.Desingularization.SemistableReduction.BallFamilies.PreservesCoeffs p.τ (_root_.Desingularization.LogRegularModels.nonUnits ξ) := fun p hp => by
    have := hSS ξ hξ p hp
    rwa [_root_.Desingularization.SemistableReduction.BallFamilies.RestrictedFamilies.closureIdeal_self] at this
  obtain ⟨tor', htor'⟩ := hI.ex ξ ρ A.c.tor hρ (hT.keeps_sp A.c.isTor A.F.inv ξ hξ) (hNξ _ (Or.inl rfl)) hTξ
  have hUnit := hRU A ξ K' ρ φ r c hξ hρ hSS hPφ h1 hcut hU
  have hfam : ∀ m ∈ A.c.M, ∃ m' : _root_.Desingularization.SemistableReduction.BallPresentations.PresentationFamily F'.X,
      (∀ R' ∈ F'.X, ∀ R, _root_.Desingularization.SemistableReduction.SingularLocusIdeals.LiesOverPoint A.F.X ρ R' R → (∀ p' ∈ m'.presentationsAt R', ∃ p ∈ m.presentationsAt R, _root_.Desingularization.SemistableReduction.BallPresentations.Induces ξ ρ p p') ∧
        ∀ p ∈ m.presentationsAt R, ∃ p' ∈ m'.presentationsAt R', _root_.Desingularization.SemistableReduction.BallPresentations.Induces ξ ρ p p') ∧
      m'.IsStable F'.X (_root_.Desingularization.LogRegularModels.pullback F'.X F'.π) ∧
      ∀ i, (m'.p i).T = 0 ∨ ∀ R' ∈ _root_.Desingularization.LogRegularModels.spec (m'.A i), (m'.p i).T ∈ _root_.Desingularization.LogRegularModels.monomials (_root_.Desingularization.LogRegularModels.pullback F'.X F'.π) R' := by
    intro m hm
    have hex : ∀ i : {i : m.ι // m.A i ≤ ξ}, ∃ p', _root_.Desingularization.SemistableReduction.BallPresentations.Induces ξ ρ (m.p i.1) p' := by
      intro i
      obtain ⟨hk, hTm, hsp⟩ := _root_.Desingularization.SemistableReduction.BallFamilies.RestrictedFamilies.preservesCoeffs_and_radius_mem_of_chartAlgebra_le hB hV hK hX hξ m i.1 i.2
      exact hI.ex ξ ρ _ hρ hk (hNξ _ (Or.inr ⟨m, hm, _root_.Desingularization.SemistableReduction.BallFamilies.RestrictedFamilies.presentation_mem_presentationsAt_of_mem_spec m i.1 hsp⟩)) hTm
    exact ⟨_root_.Desingularization.SemistableReduction.BallFamilies.RestrictedFamilies.restrictFamily hB hK hAlg hI hRB hX hξ hρ m hex F'.X hX',
      _root_.Desingularization.SemistableReduction.BallFamilies.RestrictedFamilies.restrictFamily_lifts_presentations hB hK hAlg hI hRB hV hX hξ hρ m hex F'.X hX',
      _root_.Desingularization.SemistableReduction.BallFamilies.RestrictedFamilies.restrictFamily_isStable hB hK hAlg hI hRB hV hIc hId hX hξ hρ m hex F' hX' φ hπ' (hPφ.1.2 m hm) hPφ.2,
      _root_.Desingularization.SemistableReduction.BallFamilies.RestrictedFamilies.restrictFamily_radius_eq_zero_or_mem_mono hB hK hAlg hI hRB hV hId hX hξ hρ m hex F' hX' φ A.F.π hπ'
        (fun R hR => hId.pull_self hX A.F.idl hR) (fun R' hR' R hBel => (hUnit R' hR' R hBel).1) (A.c.rad m hm)⟩
  obtain ⟨M', hM'⟩ := _root_.Desingularization.SemistableReduction.BallFamilies.RestrictedFamilies.exists_forall₂_of_forall_exists A.c.M hfam
  let c' : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain F' F'.X :=
    { tor := tor'
      isTor := hI.tor ξ ρ A.F.G F'.G A.c.tor tor' hpc htor' A.c.isTor
      M := M'
      πst := fun m' hm' => by
        obtain ⟨m, -, h⟩ := _root_.Desingularization.SemistableReduction.BallFamilies.RestrictedFamilies.exists_mem_of_forall₂_of_mem_right hM' hm'
        exact h.2.1
      rad := fun m' hm' => by
        obtain ⟨m, -, h⟩ := _root_.Desingularization.SemistableReduction.BallFamilies.RestrictedFamilies.exists_mem_of_forall₂_of_mem_right hM' hm'
        exact h.2.2
      commT := fun m' hm' R' hR' q' hq' => by
        obtain ⟨m, hm, h⟩ := _root_.Desingularization.SemistableReduction.BallFamilies.RestrictedFamilies.exists_mem_of_forall₂_of_mem_right hM' hm'
        obtain ⟨R, hBel, -⟩ := id (hX' ▸ hR' : R' ∈ _root_.Desingularization.SemistableReduction.SingularLocusIdeals.restrictSpace A.F.X ρ)
        obtain ⟨q, hq, hind⟩ := (h.1 R' hR' R hBel).1 q' hq'
        exact (hI.rep ξ ρ A.c.tor tor' q q' R R' hρ.1 hBel.2.1 hBel.2.2.1 htor' hind).2
          (A.c.commT m hm R hBel.1 q hq)
      blk := A.c.blk
      blk_le := hM'.length_eq ▸ A.c.blk_le
      comm := _root_.Desingularization.SemistableReduction.BallFamilies.RestrictedFamilies.pairwise_of_forall₂ (List.forall₂_drop A.c.blk hM') A.c.comm
        (fun m₁ m₂ m₁' m₂' h₁ h₂ hc R' hR' p' hp' q' hq' => by
        obtain ⟨R, hBel, -⟩ := id (hX' ▸ hR' : R' ∈ _root_.Desingularization.SemistableReduction.SingularLocusIdeals.restrictSpace A.F.X ρ)
        obtain ⟨p, hp, hpi⟩ := (h₁.1 R' hR' R hBel).1 p' hp'
        obtain ⟨q, hq, hqi⟩ := (h₂.1 R' hR' R hBel).1 q' hq'
        exact (hI.rep ξ ρ p p' q q' R R' hρ.1 hBel.2.1 hBel.2.2.1 hpi hqi).2 (hc R hBel.1 p hp q hq))
      commB := fun m₁' hm₁' m₂' hm₂' R' hR' p' hp' q' hq' => by
        obtain ⟨m₁, hm₁, h₁⟩ := _root_.Desingularization.SemistableReduction.BallFamilies.RestrictedFamilies.exists_mem_of_forall₂_of_mem_right (List.forall₂_take A.c.blk hM') hm₁'
        obtain ⟨m₂, hm₂, h₂⟩ := _root_.Desingularization.SemistableReduction.BallFamilies.RestrictedFamilies.exists_mem_of_forall₂_of_mem_right (List.forall₂_drop A.c.blk hM') hm₂'
        obtain ⟨R, hBel, -⟩ := id (hX' ▸ hR' : R' ∈ _root_.Desingularization.SemistableReduction.SingularLocusIdeals.restrictSpace A.F.X ρ)
        obtain ⟨p, hp, hpi⟩ := (h₁.1 R' hR' R hBel).1 p' hp'
        obtain ⟨q, hq, hqi⟩ := (h₂.1 R' hR' R hBel).1 q' hq'
        exact (hI.rep ξ ρ p p' q q' R R' hρ.1 hBel.2.1 hBel.2.2.1 hpi hqi).2
          (A.c.commB m₁ hm₁ m₂ hm₂ R hBel.1 p hp q hq)
      abs := fun hb R' hR' l' hl' => by
        obtain ⟨R, hBel, -⟩ := id (hX' ▸ hR' : R' ∈ _root_.Desingularization.SemistableReduction.SingularLocusIdeals.restrictSpace A.F.X ρ)
        obtain ⟨l, hl, hind⟩ := _root_.Desingularization.SemistableReduction.BallFamilies.RestrictionAbsorption.forall₂_compose_exists
          (S := fun (m : _root_.Desingularization.SemistableReduction.BallPresentations.PresentationFamily A.F.X) p => p ∈ m.presentationsAt R) (T := _root_.Desingularization.SemistableReduction.BallPresentations.Induces ξ ρ)
          (fun m m' p' h hp' => (h.1 R' hR' R hBel).1 p' hp') (List.forall₂_take A.c.blk hM') hl'
        exact _root_.Desingularization.SemistableReduction.BallFamilies.RestrictionAbsorption.absorption_of_restriction ξ ρ hρ A.c.tor l tor' l' (List.Forall₂.cons htor' hind)
          (A.c.abs hb R hBel.1 l hl)
      unit := fun m' hm' R' hR' q' hq' hu => by
        obtain ⟨m, hm, h⟩ := _root_.Desingularization.SemistableReduction.BallFamilies.RestrictedFamilies.exists_mem_of_forall₂_of_mem_right hM' hm'
        have hR'' : R' ∈ _root_.Desingularization.SemistableReduction.SingularLocusIdeals.restrictSpace A.F.X ρ := hX' ▸ hR'
        obtain ⟨R, hBel, -⟩ := id hR''
        obtain ⟨q, hq, hind⟩ := (h.1 R' hR' R hBel).1 q' hq'
        have := (hUnit R' hR'' R hBel).2 m hm q hq tor' q' htor' hind hu
        refine _root_.Desingularization.SemistableReduction.BallFamilies.RestrictedFamilies.isLogSubmersive_congr ?_ this
        rw [hId.pull_self F'.var F'.idl hR', hπ'] }
  refine ⟨F', c', hpp, ?_⟩
  exact { mem := hξ, res := hρ, X_eq := hX', π_eq := fun R' _ => by rw [hπ'], pc := hpc, tor := htor',
          lifts := hM'.imp (fun _ _ h => h.1) }

end Desingularization.FunctorialResolution.BlockChains
