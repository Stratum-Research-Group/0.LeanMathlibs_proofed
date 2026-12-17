import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.SeriesFamilies.Forall₂Existence
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.SingularLocusIdeals Desingularization.SemistableReduction.BallFamilies.RestrictedFamilies Desingularization.SemistableReduction.Cubes
universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem existsRestrictionToClosure (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hId : CoherentIdealProperties k) (hIc : IntegralClosureProperties k) (hK : CoeffPreservationProperties k)
    (hAlg : CarrierBaseChange k) (hT : HasTorusPresentations k) (hI : ResidueMapInducedPresentationProperties k) (hRF : ExistsRestrictedFrame k) (hRU : RestrictionPreservesUnitCondition k) (hRB : NormalizedClosureProperties k) :
    SingularLocusIdeals.ExistsRestrictionToClosure k := by
  intro A ξ K' _ _ ρ φ r c hξ hρ hSS hPφ h1 hcut hU
  obtain ⟨F', hpp, hX', hπ', hpc⟩ := hRF A ξ K' ρ φ r c hξ hρ hSS hPφ h1 hcut
  have hX := A.F.var
  have hTξ : A.c.tor.T ∈ ξ := by
    rw [A.c.isTor.1]
    exact one_mem ξ
  have hNξ : ∀ p, (p = A.c.tor ∨ ∃ m ∈ A.c.M, p ∈ m.presentationsAt ξ) → PreservesCoeffs p.τ (Desingularization.LogRegularModels.nonUnits ξ) := fun p hp => by
    have h := hSS ξ hξ p hp
    rwa [closureIdeal_self] at h
  obtain ⟨tor', htor'⟩ :=
    hI.ex ξ ρ A.c.tor hρ (hT.keeps_sp A.c.isTor A.F.inv ξ hξ) (hNξ _ (Or.inl rfl)) hTξ
  have hUnit := hRU A ξ K' ρ φ r c hξ hρ hSS hPφ h1 hcut hU
  have hfam : ∀ m ∈ A.c.M, ∃ m' : PresentationFamily F'.X,
      (∀ R' ∈ F'.X, ∀ R, LiesOverPoint A.F.X ρ R' R → (∀ p' ∈ m'.presentationsAt R', ∃ p ∈ m.presentationsAt R, Induces ξ ρ p p') ∧
        ∀ p ∈ m.presentationsAt R, ∃ p' ∈ m'.presentationsAt R', Induces ξ ρ p p') ∧
      m'.IsStable F'.X (Desingularization.LogRegularModels.pullback F'.X F'.π) ∧
      ∀ i, (m'.p i).T = 0 ∨ ∀ R' ∈ Desingularization.LogRegularModels.spec (m'.A i), (m'.p i).T ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback F'.X F'.π) R' := by
    intro m hm
    have hex : ∀ i : {i : m.ι // m.A i ≤ ξ}, ∃ p', Induces ξ ρ (m.p i.1) p' := by
      intro i
      obtain ⟨hk, hTm, hsp⟩ := preservesCoeffs_and_radius_mem_of_chartAlgebra_le hB hV hK hX hξ m i.1 i.2
      exact hI.ex ξ ρ _ hρ hk (hNξ _ (Or.inr ⟨m, hm, presentation_mem_presentationsAt_of_mem_spec m i.1 hsp⟩)) hTm
    exact ⟨restrictFamily hB hK hAlg hI hRB hX hξ hρ m hex F'.X hX',
      restrictFamily_lifts_presentations hB hK hAlg hI hRB hV hX hξ hρ m hex F'.X hX',
      restrictFamily_isStable hB hK hAlg hI hRB hV hIc hId hX hξ hρ m hex F' hX' φ hπ' (hPφ.1.2 m hm) hPφ.2,
      restrictFamily_radius_eq_zero_or_mem_mono hB hK hAlg hI hRB hV hId hX hξ hρ m hex F' hX' φ A.F.π hπ'
        (fun R hR => hId.pull_self hX A.F.idl hR)
        (fun R' hR' R hBel => (hUnit R' hR' R hBel).1) (A.c.rad m hm)⟩
  obtain ⟨M', hM'⟩ := exists_forall₂_of_forall_exists A.c.M hfam
  let c' : PresentationChain F' F'.X :=
    { tor := tor'
      isTor := hI.tor ξ ρ A.F.G F'.G A.c.tor tor' hpc htor' A.c.isTor
      M := M'
      πst := fun m' hm' => by
        obtain ⟨m, -, h⟩ := exists_mem_of_forall₂_of_mem_right hM' hm'
        exact h.2.1
      rad := fun m' hm' => by
        obtain ⟨m, -, h⟩ := exists_mem_of_forall₂_of_mem_right hM' hm'
        exact h.2.2
      commT := fun m' hm' R' hR' q' hq' => by
        obtain ⟨m, hm, h⟩ := exists_mem_of_forall₂_of_mem_right hM' hm'
        obtain ⟨R, hBel, -⟩ := id (hX' ▸ hR' : R' ∈ restrictSpace A.F.X ρ)
        obtain ⟨q, hq, hind⟩ := (h.1 R' hR' R hBel).1 q' hq'
        exact (hI.rep ξ ρ A.c.tor tor' q q' R R' hρ.1 hBel.2.1 hBel.2.2.1 htor' hind).2
          (A.c.commT m hm R hBel.1 q hq)
      comm := pairwise_of_forall₂ hM' A.c.comm
        (fun m₁ m₂ m₁' m₂' h₁ h₂ hc R' hR' p' hp' q' hq' => by
          obtain ⟨R, hBel, -⟩ := id (hX' ▸ hR' : R' ∈ restrictSpace A.F.X ρ)
          obtain ⟨p, hp, hpi⟩ := (h₁.1 R' hR' R hBel).1 p' hp'
          obtain ⟨q, hq, hqi⟩ := (h₂.1 R' hR' R hBel).1 q' hq'
          exact (hI.rep ξ ρ p p' q q' R R' hρ.1 hBel.2.1 hBel.2.2.1 hpi hqi).2
            (hc R hBel.1 p hp q hq))
      unit := fun m' hm' R' hR' q' hq' hu => by
        obtain ⟨m, hm, h⟩ := exists_mem_of_forall₂_of_mem_right hM' hm'
        have hR'' : R' ∈ restrictSpace A.F.X ρ := hX' ▸ hR'
        obtain ⟨R, hBel, -⟩ := id hR''
        obtain ⟨q, hq, hind⟩ := (h.1 R' hR' R hBel).1 q' hq'
        have hlog := (hUnit R' hR'' R hBel).2 m hm q hq tor' q' htor' hind hu
        refine isLogSubmersive_congr ?_ hlog
        rw [hId.pull_self F'.var F'.idl hR', hπ'] }
  refine ⟨F', c', hpp, ?_⟩
  exact { mem := hξ, res := hρ, X_eq := hX', π_eq := fun R' _ => by rw [hπ'], pc := hpc,
          tor := htor', lifts := hM'.imp (fun _ _ h => h.1) }

end Desingularization.SemistableReduction.BallFamilies
