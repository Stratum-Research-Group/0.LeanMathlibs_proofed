import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.PrincipalAtCenter
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.MonomialHullBound
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricClosingProperties
open scoped BigOperators

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.CommonCenterOfHullBlowups

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.InvariantMonomialIdeal Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.PrincipalAtCenter Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialHullDescent

universe u

variable (k : Type u) [CommRing k] {mm : ℕ} (t : Fin mm → k)

theorem monomialBoundOnBlowupOfPrincipal_of_logRegularPrincipal (hV : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties k) (hI : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheafProperties k) (hN : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupProperties k) (hP : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativePointProperties k)
    (hM : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ModelProperties k) (hLG : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.LogRegularPrincipalOfNormalizedBlowup k t) : MonomialBoundOnBlowupOfPrincipal k t := by
  intro K _ _ _ j F hsc I V m J w T hl hm hJ hwL hTN cT hprin
  obtain ⟨hW, -, -⟩ := isBlowupModel_and_isNormalVariety_of_isRegularInvariantOpen k hV hN hl
  have hgood : IsLogRegular (pullback F.X F.π) T :=
    (hLG K j F hsc _ V m hW hl.2.1 (fun R hR => isLogRegularPrincipal_of_isStrictNormalCrossingsPrincipal (hl.2.2.2.2 R hR)) hm.1 hm.2.2 T hTN).1
  obtain ⟨R, hRV, hd⟩ := exists_dominates_of_mem_normalizedBlowup hTN
  obtain ⟨R1, hR1, hd1⟩ := exists_dominates_mem_space_of_isBlowupModel hM hW (hl.2.1.1 hRV)
  have hd1' : Dominates T R1 := dominates_trans hd hd1
  have c1 : w.IsCentredAt R1 := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.isCentredAt_of_dominates cT hd1'
  have hlT := hP.cen_loc cT
  have ePT : pullback F.X J T = spanIn T (J R1) := hI.pull_at F.var hR1 hlT hd1'
  obtain ⟨g, hg⟩ := hprin
  obtain ⟨hgT, hg0⟩ := mem_and_ne_zero_of_pullback_eq_spanIn_singleton F.var hJ.1 hR1 hd1' hg
  have hgsp : g ∈ spanIn T (J R1) := by
    rw [← ePT, hg]
    exact subset_spanIn (Set.mem_singleton g)
  have hJ0 : 0 ≤ idealNorm F.X J w := (hP.norm_ops F.var hJ.1 hJ.1 ⟨R1, hR1, c1⟩).2.2.2.2.1
  obtain ⟨S, hSf, hSR, ⟨f1, hf1, -⟩, hS⟩ := exists_finite_spanIn_eq_of_isCoherentIdeal F.var hJ.1 hR1
  have hb := (hP.norm (J := J) F.var hR1 c1 hSf ⟨f1, hf1⟩ hSR hS).2
  refine ⟨T, hTN, hgood, cT, {g}, ?_, ?_, ?_⟩
  · intro x hx
    rw [Finset.coe_singleton, Set.mem_singleton_iff] at hx
    rw [hx]
    refine ⟨hgT, hg0, ?_⟩
    have ePiT : pullback F.X F.π T = spanIn T (F.π R1) := hI.pull_at F.var hR1 hlT hd1'
    rw [ePiT]
    apply spanIn_subset_radical_of_subset hgT
    intro s hs
    have hs' : s ∈ pullback F.X F.π R1 := by
      rw [hI.pull_self F.var F.idl hR1]
      exact hs
    obtain ⟨-, n, hn⟩ := hJ.2.2 R1 hR1 hs'
    refine ⟨hd1'.1 (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.subset_of_isCoherentIdeal F.var F.idl hR1 hs), n, ?_⟩
    rw [← hg, ePT]
    exact spanIn_subset_spanIn_of_le hd1'.1 hn
  · rw [hg, Finset.coe_singleton]
  · intro x hx
    rw [Finset.mem_singleton] at hx
    rw [hx]
    exact toFun_le_of_mem_spanIn cT (fun f hf => hd1'.1 (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.subset_of_isCoherentIdeal F.var hJ.1 hR1 hf)) hJ0 hb g hgsp

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.CommonCenterOfHullBlowups
