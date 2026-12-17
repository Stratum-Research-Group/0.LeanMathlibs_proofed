import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.StrictStabilityOfIntegralClosure
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CubeTowers MvPowerSeries
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

namespace WallValuationRings

theorem exists_lift_localPresentation (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) {A B : LocalizedFrame vk} {i : A.K →ₐ[k] B.K} {μ : B.K} {N : ℕ}
    (hc : IsCubeInOneVariable A B i μ N) {R Rc Rx : Subalgebra vk.integer A.K} (hRloc : IsLocalSubalgebra R) (hRc : Rc ∈ A.variety)
    (hdRc : Dominates R Rc) (hRx : Rx ∈ spec Rc) {R'' Rs : Subalgebra vk.integer B.K} (hR'' : R'' ∈ B.variety)
    (hd'' : Dominates R'' (Rx.map (i.restrictScalars vk.integer))) (hds : Dominates Rs R'') {p : LocalPresentation vk A.K} (hp : IsMember A.c R p) :
    ∃ p', IsMember B.c Rs p' ∧ ∀ f : A.K, ∀ d, ∃ d', coeff d' (p'.τ (i f)) = i (coeff d (p.τ f)) := by
  rcases hp with rfl | ⟨m, hm, hpm⟩
  · exact ⟨B.c.tor, Or.inl rfl, torusPresentation_coeff_map hc⟩
  · obtain ⟨m', hm', hlift⟩ := exists_mem_of_forall₂ hc.lifts hm
    obtain ⟨i0, rfl, R0, hR0s, hdR0⟩ := hpm
    have hR0X : R0 ∈ A.variety := (m.chart i0).2.1 hR0s
    have e : R0 = Rc := hV.dom_eq A.F.var hR0X hRc hRloc hdR0 hdRc
    subst e
    have hRxs : Rx ∈ spec (m.A i0) := hB.trans hR0s hRx
    have hdc : Dominates (R''.comap (i.restrictScalars vk.integer)) Rx := by
      refine ⟨fun x hx => hd''.1 (Subalgebra.mem_map.mpr ⟨x, hx, rfl⟩), ?_⟩
      rintro x ⟨hx, hxu⟩
      have h1 : i x ∈ nonunitsIn R'' :=
        hd''.2 ⟨Subalgebra.mem_map.mpr ⟨x, hx, rfl⟩, fun h => hxu ((isUnitIn_map_iff i).mp h)⟩
      exact ⟨h1.1, fun h => h1.2 ((isUnitIn_comap_iff i).mp h)⟩
    obtain ⟨p', hp', hind⟩ := (hlift R'' hR'').2 (m.p i0) ⟨i0, rfl, Rx, hRxs, hdc⟩
    obtain ⟨i1, rfl, R1, hR1, hdR1⟩ := hp'
    refine ⟨m'.p i1, Or.inr ⟨m', hm', i1, rfl, R1, hR1, dominates_trans hds hdR1⟩, ?_⟩
    obtain ⟨⟨hN, -, -, hco⟩, -⟩ := hind
    intro f d
    refine ⟨Finsupp.equivMapDomain (finCongr hN).symm d, ?_⟩
    obtain ⟨hf, he⟩ := hco ⟨f, trivial⟩ (Finsupp.equivMapDomain (finCongr hN).symm d)
    have e2 : Finsupp.equivMapDomain (finCongr hN) (Finsupp.equivMapDomain (finCongr hN).symm d) = d := by
      ext x; simp
    have e3 : ((i.restrictScalars vk.integer).comp (Subalgebra.val ⊤)) ⟨f, trivial⟩ = i f := rfl
    rw [← e3, he]
    simp only [AlgHom.comp_apply, Subalgebra.coe_val, e2]
    rfl

end WallValuationRings

open Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.WallValuationRings in
theorem presentationsPreserveDescentIdeal (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hI : IdealSheafProperties vk) (hN : NormalizedBlowupProperties vk) (hIc : IntegralClosureOfIdealProperties vk) (hChF : ChainProperties vk)
    (hSt : StabilityProperties vk) (hCF : CubeProperties vk) (hQU : QuotientOfWallLiesOverOpen vk) : DescentIdeals.PresentationsPreserveDescentIdeal vk := by
  intro A B i μ N M a b Ξ hc hM ha hb hΞ R hR p hp h hh d
  obtain ⟨hs, -, -⟩ := hQU A B i μ N M a b Ξ hc hM ha hb hΞ
  have hEqvA : IsEquivariant A.c (normalizedBlowup A.variety (wallQuotientIdeal A N M a b)) :=
    (hChF.isEquivariant_and_isEquivariant_blowup A.c A.F.var A.F.inv ⟨hs.1.1, hs.1.2.1, hs.2⟩).2
  refine ⟨hEqvA R hR.1 p hp h hh.1 d, ?_⟩
  intro O hO
  obtain ⟨hJ, hSI⟩ := isStrictlyStable_normalizedBlowup_integralClosureIdeal hN hChF hSt hCF hc ha hb hs hΞ
  obtain ⟨Rs, hRsW, hdORs, hall, R'', hR''X, hdRsR'', Rc, hRc, hdRc, Rx, hRxX, hRxs, hdR''x⟩ :=
    exists_mem_normalizedBlowup_dominated hB hV hI hN hc hM ha hb hs hJ hR hO
  have hRloc : IsLocalSubalgebra R := by
    obtain ⟨_, _, _, _, _, _, _, hRs, _⟩ := hR.1
    exact (hB.spec_iff.mp hRs).1
  obtain ⟨p', hp', hco⟩ := exists_lift_localPresentation hB hV hc hRloc hRc hdRc hRxs hR''X hdR''x hdRsR'' hp
  have hXB : IsSeparatedVariety B.variety := B.F.var
  have hΞI : IsCoherentIdealSheaf B.variety Ξ := hΞ.1.1
  have hRsloc : IsLocalSubalgebra Rs := by
    obtain ⟨Ach, hAch, hRsAch, -⟩ := hV.pt (hN.var hXB hJ).1 hRsW
    exact (hB.pt ⟨Ach, hAch, hRsAch⟩).1
  have hih : i h ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal Rs (pullback B.variety (idealPow Ξ M) Rs) := by
    rw [hIc.val]
    intro O' hO'v hle
    rw [span_pullback_idealPow hB hV hI hXB hΞI hR''X hRsloc hdRsR'' (hB.val hO'v).1 hle M]
    exact hh.2 O' (hall O' hO'v hle)
  obtain ⟨d', hd'⟩ := hco h d
  have hc1 := hSI.2 Rs hRsW p' hp' (i h) hih d'
  rw [hd'] at hc1
  have hc2 := hIc.val.mp hc1 O hO.1 hdORs.1
  rwa [span_pullback_idealPow hB hV hI hXB hΞI hR''X hRsloc hdRsR'' (hB.val hO.1).1 hdORs.1 M] at hc2

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
