import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.StrictlyStableIntegralClosure
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending MvPowerSeries
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

namespace StrictlyStableIntegralClosure

theorem exists_localPresentation_lift (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {μ : B.K} {N : ℕ}
    (hc : IsCubeOneVariable A B i μ N) {R Rc Rx : Subalgebra k A.K} (hRloc : IsLocalSubalgebra R) (hRc : Rc ∈ A.space)
    (hdRc : Dominates R Rc) (hRx : Rx ∈ spec Rc) {R'' Rs : Subalgebra k B.K} (hR'' : R'' ∈ B.space)
    (hd'' : Dominates R'' (Rx.map i)) (hds : Dominates Rs R'') {p : LocalPresentation k A.K} (hp : IsMember A.c R p) :
    ∃ p', IsMember B.c Rs p' ∧ ∀ f : A.K, ∀ d, ∃ d', coeff d' (p'.τ (i f)) = i (coeff d (p.τ f)) := by
  rcases hp with rfl | ⟨m, hm, hpm⟩
  · exact ⟨B.c.tor, Or.inl rfl, exists_coeff_torus_expansion_apply_eq hc⟩
  · obtain ⟨m', hm', hlift⟩ := exists_mem_of_forall₂ hc.lifts hm
    obtain ⟨i0, rfl, R0, hR0s, hdR0⟩ := hpm
    have hR0X : R0 ∈ A.space := (m.chart i0).2.1 hR0s
    have e : R0 = Rc := hV.dom_eq A.F.var hR0X hRc hRloc hdR0 hdRc
    subst e
    have hRxs : Rx ∈ spec (m.A i0) := hB.trans hR0s hRx
    have hdc : Dominates (R''.comap i) Rx := by
      refine ⟨fun x hx => hd''.1 (Subalgebra.mem_map.mpr ⟨x, hx, rfl⟩), ?_⟩
      rintro x ⟨hx, hxu⟩
      have h1 : i x ∈ nonUnitsIn R'' :=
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
    have e3 : (i.comp (Subalgebra.val ⊤)) ⟨f, trivial⟩ = i f := rfl
    rw [← e3, he]
    simp only [AlgHom.comp_apply, Subalgebra.coe_val, e2]

end StrictlyStableIntegralClosure

open Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.StrictlyStableIntegralClosure in
theorem descentIdealPreserved_of_chainProperties (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hN : NormalizedBlowupProperties k) (hIc : IntegralClosureProperties k) (hChF : ChainProperties k)
    (hSt : StabilityProperties k) (hCF : CubeProperties k) (hQU : QuotientOpenLiesOver k) : DescentIdeals.DescentIdealPreserved k := by
  intro A B i μ N M a b Ξ hc hM ha hb hΞ R hR p hp h hh d
  obtain ⟨hs, -, -⟩ := hQU A B i μ N M a b Ξ hc hM ha hb hΞ
  have hEqvA : IsEquivariant A.c (normalizedBlowup A.space (quotientCenterIdeal A N M a b)) :=
    (hChF.isEquivariant_and_blowup_of_isStable A.c A.F.var A.F.inv ⟨hs.1.1, hs.1.2.1, hs.2⟩).2
  refine ⟨hEqvA R hR.1 p hp h hh.1 d, ?_⟩
  intro O hO
  obtain ⟨hJ, hSI⟩ := isStrictlyStable_integralClosureIdeal_pullback_powIdeal hN hChF hSt hCF hc ha hb hs hΞ
  obtain ⟨Rs, hRsW, hdORs, hall, R'', hR''X, hdRsR'', Rc, hRc, hdRc, Rx, hRxX, hRxs, hdR''x⟩ :=
    exists_normalizedBlowup_point_of_mem_wallValuationRings hB hV hI hN hc hM ha hb hs hJ hR hO
  have hRloc : IsLocalSubalgebra R := by
    obtain ⟨_, _, _, _, _, _, _, hRs, _⟩ := hR.1
    exact (hB.spec_iff.mp hRs).1
  obtain ⟨p', hp', hco⟩ := exists_localPresentation_lift hB hV hc hRloc hRc hdRc hRxs hR''X hdR''x hdRsR'' hp
  have hXB : IsNormalSeparatedVariety B.space := B.F.var
  have hΞI : IsCoherentIdeal B.space Ξ := hΞ.1.1
  have hRsloc : IsLocalSubalgebra Rs := by
    obtain ⟨Ach, hAch, hRsAch, -⟩ := hV.pt (hN.var hXB hJ).1 hRsW
    exact (hB.pt ⟨Ach, hAch, hRsAch⟩).1
  have hih : i h ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal Rs (pullback B.space (powIdeal Ξ M) Rs) := by
    rw [hIc.val]
    intro O' hO'v hle
    rw [spanIn_pullback_powIdeal_eq hB hV hI hXB hΞI hR''X hRsloc hdRsR'' (hB.val hO'v).1 hle M]
    exact hh.2 O' (hall O' hO'v hle)
  obtain ⟨d', hd'⟩ := hco h d
  have hc1 := hSI.2 Rs hRsW p' hp' (i h) hih d'
  rw [hd'] at hc1
  have hc2 := hIc.val.mp hc1 O hO.1 hdORs.1
  rwa [spanIn_pullback_powIdeal_eq hB hV hI hXB hΞI hR''X hRsloc hdRsR'' (hB.val hO.1).1 hdORs.1 M] at hc2

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
