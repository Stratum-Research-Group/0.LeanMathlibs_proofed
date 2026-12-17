import Desingularization.SemistableReduction.SeriesFamilies.WeightZeroIdealPreservation
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.IntegralClosurePowIdeal
namespace Desingularization.SemistableReduction.BallFamilies
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.Cubes MvPowerSeries
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

namespace IntegralClosurePowers

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IntegralClosurePowers.exists_lift_localPresentation (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) {A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {i : A.K →ₐ[k] B.K} {μ : B.K} {N : ℕ}
    (hc : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsOneVariableCube A B i μ N) {R Rc Rx : Subalgebra k A.K} (hRloc : IsLocalSubalgebra R) (hRc : Rc ∈ A.space)
    (hdRc : Desingularization.LogRegularModels.Dominates R Rc) (hRx : Rx ∈ Desingularization.LogRegularModels.spec Rc) {R'' Rs : Subalgebra k B.K} (hR'' : R'' ∈ B.space)
    (hd'' : Desingularization.LogRegularModels.Dominates R'' (Rx.map i)) (hds : Desingularization.LogRegularModels.Dominates Rs R'') {p : LocalPresentation k A.K} (hp : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsMember A.c R p) :
    ∃ p', _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsMember B.c Rs p' ∧ ∀ f : A.K, ∀ d, ∃ d', coeff d' (p'.τ (i f)) = i (coeff d (p.τ f)) := by
  rcases hp with rfl | ⟨m, hm, hpm⟩
  · exact ⟨B.c.tor, Or.inl rfl, _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IntegralClosurePowers.exists_coeff_expand_algHom_eq_map_coeff hc⟩
  · obtain ⟨m', hm', hlift⟩ := exists_mem_rel_of_forall₂ hc.lifts hm
    obtain ⟨i0, rfl, R0, hR0s, hdR0⟩ := hpm
    have hR0X : R0 ∈ A.space := (m.chart i0).2.1 hR0s
    have e : R0 = Rc := hV.dom_eq A.F.var hR0X hRc hRloc hdR0 hdRc
    subst e
    have hRxs : Rx ∈ Desingularization.LogRegularModels.spec (m.A i0) := hB.trans hR0s hRx
    have hdc : Desingularization.LogRegularModels.Dominates (R''.comap i) Rx := by
      refine ⟨fun x hx => hd''.1 (Subalgebra.mem_map.mpr ⟨x, hx, rfl⟩), ?_⟩
      rintro x ⟨hx, hxu⟩
      have h1 : i x ∈ Desingularization.LogRegularModels.nonUnits R'' :=
        hd''.2 ⟨Subalgebra.mem_map.mpr ⟨x, hx, rfl⟩, fun h => hxu ((isUnit_map_iff i).mp h)⟩
      exact ⟨h1.1, fun h => h1.2 ((isUnit_comap_iff i).mp h)⟩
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

end IntegralClosurePowers

open Desingularization.SemistableReduction.BallFamilies.IntegralClosurePowers in
theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.weightZeroIdealKept (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) (hN : NormalizedBlowupChartDescription k) (hIc : IntegralClosureProperties k) (hChF : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.PresentationChainWordProperties k)
    (hSt : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.StableIdealSheafProperties k) (hCF : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeProperties k) (hQU : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.WallQuotientLiesOverOpen k) : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.WallValuations.WeightZeroIdealKept k := by
  intro A B i μ N M a b Ξ hc hM ha hb hΞ R hR p hp h hh d
  obtain ⟨hs, -, -⟩ := hQU A B i μ N M a b Ξ hc hM ha hb hΞ
  have hEqvA : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsEquivariant A.c (Desingularization.LogRegularModels.normalizedBlowup A.space (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.wallQuotientIdeal A N M a b)) :=
    (hChF.eqv_of_inv_blowup A.c A.F.var A.F.inv ⟨hs.1.1, hs.1.2.1, hs.2⟩).2
  refine ⟨hEqvA R hR.1 p hp h hh.1 d, ?_⟩
  intro O hO
  obtain ⟨hJ, hSI⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IntegralClosurePowers.isIdeal_and_isStrictlyStable_integralClosure_pow hN hChF hSt hCF hc ha hb hs hΞ
  obtain ⟨Rs, hRsW, hdORs, hall, R'', hR''X, hdRsR'', Rc, hRc, hdRc, Rx, hRxX, hRxs, hdR''x⟩ :=
    _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IntegralClosurePowers.exists_mem_normalizedBlowup_dominated_by_valuation hB hV hI hN hc hM ha hb hs hJ hR hO
  have hRloc : IsLocalSubalgebra R := by
    obtain ⟨_, _, _, _, _, _, _, hRs, _⟩ := hR.1
    exact (hB.spec_iff.mp hRs).1
  obtain ⟨p', hp', hco⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IntegralClosurePowers.exists_lift_localPresentation hB hV hc hRloc hRc hdRc hRxs hR''X hdR''x hdRsR'' hp
  have hXB : Desingularization.LogRegularModels.IsNormalVariety B.space := B.F.var
  have hΞI : Desingularization.LogRegularModels.IsCoherentIdeal B.space Ξ := hΞ.1.1
  have hRsloc : IsLocalSubalgebra Rs := by
    obtain ⟨Ach, hAch, hRsAch, -⟩ := hV.pt (hN.var hXB hJ).1 hRsW
    exact (hB.pt ⟨Ach, hAch, hRsAch⟩).1
  have hih : i h ∈ Desingularization.LogRegularModels.integralClosureIdeal Rs (Desingularization.LogRegularModels.pullback B.space (powIdeal Ξ M) Rs) := by
    rw [hIc.val]
    intro O' hO'v hle
    rw [spanIn_pull_powIdeal_eq_powIdeal_pull hB hV hI hXB hΞI hR''X hRsloc hdRsR'' (hB.val hO'v).1 hle M]
    exact hh.2 O' (hall O' hO'v hle)
  obtain ⟨d', hd'⟩ := hco h d
  have hc1 := hSI.2 Rs hRsW p' hp' (i h) hih d'
  rw [hd'] at hc1
  have hc2 := hIc.val.mp hc1 O hO.1 hdORs.1
  rwa [spanIn_pull_powIdeal_eq_powIdeal_pull hB hV hI hXB hΞI hR''X hRsloc hdRsR'' (hB.val hO.1).1 hdORs.1 M] at hc2

end Desingularization.SemistableReduction.BallFamilies
