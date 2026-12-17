import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.LogSubmersiveLists
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.RestrictionAbsorption
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.RationalMonomialScaling
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.RestrictedFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem existsRestrictionToClosure_of_restrictionPreservesUnit (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hId : IdealSheafProperties k) (hIc : IntegralClosureProperties k) (hK : PreservationProperties k)
    (hAlg : CarrierBaseChange k) (hT : TorusPresentationProperties k) (hI : InducedPresentationProperties k) (hRF : ExistsRestrictedFrame k) (hRU : RestrictionPreservesUnit k) (hRB : ClosureNormalizationProperties k) :
    GaussPointCharts.ExistsRestrictionToClosure k := by
  intro A ξ K' _ _ ρ φ r c hξ hρ hSS hPφ h1 hcut hU
  obtain ⟨F', hpp, hX', hπ', hpc⟩ := hRF A ξ K' ρ φ r c hξ hρ hSS hPφ h1 hcut
  have hX := A.F.var
  have hTξ : A.c.tor.T ∈ ξ := by rw [A.c.isTor.1]; exact one_mem ξ
  have hNξ : ∀ p, (p = A.c.tor ∨ ∃ m ∈ A.c.M, p ∈ m.presentationsAt ξ) → Preserves p.τ (nonUnitsIn ξ) := fun p hp => by
    have := hSS ξ hξ p hp
    rwa [closureIdeal_self] at this
  obtain ⟨tor', htor'⟩ := hI.ex ξ ρ A.c.tor hρ (hT.keeps_sp A.c.isTor A.F.inv ξ hξ) (hNξ _ (Or.inl rfl)) hTξ
  have hUnit := hRU A ξ K' ρ φ r c hξ hρ hSS hPφ h1 hcut hU
  have hfam : ∀ m ∈ A.c.M, ∃ m' : PresentationFamily F'.X,
      (∀ R' ∈ F'.X, ∀ R, LiesOverInClosure A.F.X ρ R' R → (∀ p' ∈ m'.presentationsAt R', ∃ p ∈ m.presentationsAt R, InducesPresentation ξ ρ p p') ∧
        ∀ p ∈ m.presentationsAt R, ∃ p' ∈ m'.presentationsAt R', InducesPresentation ξ ρ p p') ∧
      m'.StabilizesIdeal F'.X (pullback F'.X F'.π) ∧
      ∀ i, (m'.p i).T = 0 ∨ ∀ R' ∈ spec (m'.A i), (m'.p i).T ∈ monomials (pullback F'.X F'.π) R' := by
    intro m hm
    have hex : ∀ i : {i : m.ι // m.A i ≤ ξ}, ∃ p', InducesPresentation ξ ρ (m.p i.1) p' := by
      intro i
      obtain ⟨hk, hTm, hsp⟩ := preserves_expansion_and_radius_mem_of_chartAlgebra_le hB hV hK hX hξ m i.1 i.2
      exact hI.ex ξ ρ _ hρ hk (hNξ _ (Or.inr ⟨m, hm, presentation_mem_presentationsAt_of_mem_spec m i.1 hsp⟩)) hTm
    exact ⟨restrictFamily hB hK hAlg hI hRB hX hξ hρ m hex F'.X hX',
      restrictFamily_presentationsAt_correspond hB hK hAlg hI hRB hV hX hξ hρ m hex F'.X hX',
      restrictFamily_stable hB hK hAlg hI hRB hV hIc hId hX hξ hρ m hex F' hX' φ hπ' (hPφ.1.2 m hm) hPφ.2,
      restrictFamily_radius_mem_monomials hB hK hAlg hI hRB hV hId hX hξ hρ m hex F' hX' φ A.F.π hπ'
        (fun R hR => hId.pull_self hX A.F.idl hR) (fun R' hR' R hBel => (hUnit R' hR' R hBel).1) (A.c.rad m hm)⟩
  obtain ⟨M', hM'⟩ := exists_forall₂_of_forall_exists A.c.M hfam
  let c' : PresentationChain F' F'.X :=
    { tor := tor'
      isTor := hI.tor ξ ρ A.F.G F'.G A.c.tor tor' hpc htor' A.c.isTor
      M := M'
      πst := fun m' hm' => by
        obtain ⟨m, -, h⟩ := exists_mem_of_forall₂_of_mem hM' hm'
        exact h.2.1
      rad := fun m' hm' => by
        obtain ⟨m, -, h⟩ := exists_mem_of_forall₂_of_mem hM' hm'
        exact h.2.2
      commT := fun m' hm' R' hR' q' hq' => by
        obtain ⟨m, hm, h⟩ := exists_mem_of_forall₂_of_mem hM' hm'
        obtain ⟨R, hBel, -⟩ := id (hX' ▸ hR' : R' ∈ restrictSpace A.F.X ρ)
        obtain ⟨q, hq, hind⟩ := (h.1 R' hR' R hBel).1 q' hq'
        exact (hI.rep ξ ρ A.c.tor tor' q q' R R' hρ.1 hBel.2.1 hBel.2.2.1 htor' hind).2
          (A.c.commT m hm R hBel.1 q hq)
      blk := A.c.blk
      blk_le := hM'.length_eq ▸ A.c.blk_le
      comm := pairwise_of_forall₂ (List.forall₂_drop A.c.blk hM') A.c.comm
        (fun m₁ m₂ m₁' m₂' h₁ h₂ hc R' hR' p' hp' q' hq' => by
        obtain ⟨R, hBel, -⟩ := id (hX' ▸ hR' : R' ∈ restrictSpace A.F.X ρ)
        obtain ⟨p, hp, hpi⟩ := (h₁.1 R' hR' R hBel).1 p' hp'
        obtain ⟨q, hq, hqi⟩ := (h₂.1 R' hR' R hBel).1 q' hq'
        exact (hI.rep ξ ρ p p' q q' R R' hρ.1 hBel.2.1 hBel.2.2.1 hpi hqi).2 (hc R hBel.1 p hp q hq))
      commB := fun m₁' hm₁' m₂' hm₂' R' hR' p' hp' q' hq' => by
        obtain ⟨m₁, hm₁, h₁⟩ := exists_mem_of_forall₂_of_mem (List.forall₂_take A.c.blk hM') hm₁'
        obtain ⟨m₂, hm₂, h₂⟩ := exists_mem_of_forall₂_of_mem (List.forall₂_drop A.c.blk hM') hm₂'
        obtain ⟨R, hBel, -⟩ := id (hX' ▸ hR' : R' ∈ restrictSpace A.F.X ρ)
        obtain ⟨p, hp, hpi⟩ := (h₁.1 R' hR' R hBel).1 p' hp'
        obtain ⟨q, hq, hqi⟩ := (h₂.1 R' hR' R hBel).1 q' hq'
        exact (hI.rep ξ ρ p p' q q' R R' hρ.1 hBel.2.1 hBel.2.2.1 hpi hqi).2
          (A.c.commB m₁ hm₁ m₂ hm₂ R hBel.1 p hp q hq)
      abs := fun hb R' hR' l' hl' => by
        obtain ⟨R, hBel, -⟩ := id (hX' ▸ hR' : R' ∈ restrictSpace A.F.X ρ)
        obtain ⟨l, hl, hind⟩ := InducedSeriesMaps.exists_forall₂_forall₂_of_forall₂_forall₂
          (S := fun (m : PresentationFamily A.F.X) p => p ∈ m.presentationsAt R) (T := InducesPresentation ξ ρ)
          (fun m m' p' h hp' => (h.1 R' hR' R hBel).1 p' hp') (List.forall₂_take A.c.blk hM') hl'
        exact InducedSeriesMaps.absorbsBySubstitution_of_isResidueMap ξ ρ hρ A.c.tor l tor' l' (List.Forall₂.cons htor' hind)
          (A.c.abs hb R hBel.1 l hl)
      unit := fun m' hm' R' hR' q' hq' hu => by
        obtain ⟨m, hm, h⟩ := exists_mem_of_forall₂_of_mem hM' hm'
        have hR'' : R' ∈ restrictSpace A.F.X ρ := hX' ▸ hR'
        obtain ⟨R, hBel, -⟩ := id hR''
        obtain ⟨q, hq, hind⟩ := (h.1 R' hR' R hBel).1 q' hq'
        have := (hUnit R' hR'' R hBel).2 m hm q hq tor' q' htor' hind hu
        refine logSubmersive_congr ?_ this.1
        rw [hId.pull_self F'.var F'.idl hR', hπ']
      rat := fun m' hm' R' hR' q' hq' hu => by
        obtain ⟨m, hm, h⟩ := exists_mem_of_forall₂_of_mem hM' hm'
        have hR'' : R' ∈ restrictSpace A.F.X ρ := hX' ▸ hR'
        obtain ⟨R, hBel, -⟩ := id hR''
        obtain ⟨q, hq, hind⟩ := (h.1 R' hR' R hBel).1 q' hq'
        have := ((hUnit R' hR'' R hBel).2 m hm q hq tor' q' htor' hind hu).2
        have e : pullback F'.X F'.π R' = restrictIdeal A.F.X ρ φ R' := by rw [hId.pull_self F'.var F'.idl hR', hπ']
        exact RationalScaling.isRationalAt_of_monomials_subset this fun x hx => ⟨hx.1, hx.2.1, e ▸ hx.2.2⟩ }
  refine ⟨F', c', hpp, ?_⟩
  exact { mem := hξ, res := hρ, X_eq := hX', π_eq := fun R' _ => by rw [hπ'], pc := hpc, tor := htor',
          lifts := hM'.imp (fun _ _ h => h.1) }

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
