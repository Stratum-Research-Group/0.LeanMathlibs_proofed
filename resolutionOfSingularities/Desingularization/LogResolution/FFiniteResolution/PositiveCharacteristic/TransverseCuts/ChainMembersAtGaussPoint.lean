import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.UnitPolydiscInvariance
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.RationalPBasisMoves
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.ModelsAtPoints
universe u

theorem chainMembersAtGaussPoint_of_gaussPointExistsUnique {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hM : ModelProperties k)
    (hI : IdealSheafProperties k) (hPt : ValuativePointProperties k) (hCh : ChainProperties k) (hGaussPointExistsUnique : GaussPointExistsUnique k) (hGaussBoundRules : LocalCubeCharts.GaussBoundRules k) (hAW : LocalCubeCharts.MoveAlgebraicity k) :
    LocalCubeCharts.ChainMembersAtGaussPoint k := by
  intro A s η R l p hs hG hπη hCn hw hπ hT
  obtain ⟨hR, hcen⟩ := hCn
  have hXv : IsNormalSeparatedVariety A.space := A.F.var
  have hmodX : A.F.IsNormalizedBlowup A.space := (hM.self A.F).1
  have hmodW : A.F.IsNormalizedBlowup (normalizedBlowup A.space s) := hM.isModel_normalizedBlowup hmodX hs.1
  obtain ⟨hWv, hWinv, hWmod, hWπ, -, hWone⟩ := hM.var hmodW
  have hWo : IsOpenIn (normalizedBlowup A.space s) (normalizedBlowup A.space s) := isOpenIn_self hV hWv
  obtain ⟨R'', hR''X, -, -, -, -, -, -, hdom⟩ := id hR
  have hRloc : BirationalSubalgebras.IsLocalSubalgebra R := isLocalSubalgebra_of_mem hB hV hWv hR
  have hcen'' : η.HasCenterOn R'' := hasCenter_of_dominates hcen hdom
  obtain ⟨hηX, hηone, -⟩ := hG.1
  have hηW : η.R ∈ normalizedBlowup A.space s := ((hWone η.R).2 ⟨hηX, hηone⟩).1
  have hηR : IsLocalizationOf R η.R := (hB.spec_iff.1 ((hV.gen hWv hR).2 ⟨hηW, hcen.1⟩)).2
  have hηR'' : IsLocalizationOf R'' η.R := (hB.spec_iff.1 ((hV.gen hXv hR''X).2 ⟨hηX, hcen''.1⟩)).2
  obtain ⟨l', hll', hl'⟩ := hw
  obtain ⟨-, rfl⟩ := List.cons.inj hll'
  have hmemR : ∀ q ∈ l, ∃ m ∈ A.c.M, q ∈ m.presentationsAt R := fun q hq => forall₂_exists_of_mem_right hl' q hq
  have hInv : BallFamilies.IsStable A.c A.space s := ⟨hs.1.1, hs.1.2.1, hs.2⟩
  have hEqv : IsEquivariant A.c (normalizedBlowup A.space s) := (hCh.isEquivariant_and_blowup_of_isStable A.c hXv A.F.inv hInv).2
  have hgauss : ∀ q, IsMember A.c R'' q → ∀ f ∈ R'', Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm η (q.τ f) = η.v f := fun q hq =>
    ((hGaussPointExistsUnique A.K A.j A.F A.space A.space A.c hmodX (isOpenIn_self hV hXv) A.F.inv η hG.1).2 η hG.2).2.2 R'' hR''X hcen'' q hq
  have hfix : ∀ q, IsMember A.c R'' q → LocalCubeCharts.IsInvariantUnderUnitPolydisc η q.τ := fun q hq =>
    isInvariantUnderUnitPolydisc_of_gaussNorm_eq hGaussBoundRules q.τ q.id0 hηR'' hcen'' (hCh.mapsCoeffsInto_of_isMember A.c hXv A.F.inv hR''X hq).1 (hgauss q hq)
  have hmem'' : ∀ m ∈ A.c.M, ∀ q ∈ m.presentationsAt R, IsMember A.c R'' q := fun m hm q hq =>
    Or.inr ⟨m, hm, (hCh.at_dom m hXv hR''X hRloc hdom) ▸ hq⟩
  have hpπ : p ∈ A.boundaryIdeal R := by rw [hπ]; exact Submodule.subset_span rfl
  have hpR : p ∈ R := (hI.at_pt hWo hWπ.1 hR).1 hpπ
  obtain ⟨⟨g, hg, hgeq⟩, -⟩ := hPt.norm hWv hR hcen (Set.finite_singleton p) (Set.singleton_nonempty p)
    (Set.singleton_subset_iff.2 hpR) hπ
  rw [Set.mem_singleton_iff.1 hg] at hgeq
  have hpull : idealNorm (normalizedBlowup A.space s) A.boundaryIdeal η = idealNorm A.space A.F.π η :=
    hPt.norm_pull hXv hWv hWmod.1 A.F.idl ⟨R, hR, hcen⟩
  have hvp1 : η.v p < 1 := by rw [← hgeq, hpull]; exact hπη
  have hvp0 : 0 < η.v p := by
    rw [← hgeq]
    have hηt : η ∈ A.F.tube (normalizedBlowup A.space s) := ⟨hηX, hηone, R, hR, hcen⟩
    exact hM.pos hmodW hWo hWπ.1 hWπ.2.2 hηt
  have hpNU : p ∈ nonUnitsIn R := ⟨hpR, ((hcen.2 p hpR).2).1 hvp1⟩
  have hpU : IsUnitIn η.R p := by
    by_contra hn
    exact hvp0.ne' ((η.supp p (hcen.1 hpR)).2 hn)
  obtain ⟨S₀, hS₀, hS₀inv, hRS₀, -⟩ := hWinv R hR
  refine ⟨⟨S₀, hS₀, hRS₀⟩, hηR, hpNU, hpU,
    ⟨hfix _ (Or.inl rfl), hEqv R hR _ (Or.inl rfl), S₀, (hB.spec_iff.1 hRS₀).2.1, hS₀inv, hS₀.2.1⟩, ?_⟩
  intro q hq
  obtain ⟨m, hm, hqm⟩ := hmemR q hq
  have hkeepR : Preserves q.τ R := hEqv R hR q (Or.inr ⟨m, hm, hqm⟩)
  refine ⟨?_, hkeepR, ?_⟩
  · obtain ⟨i, rfl, R₀, hR₀, hdom₀⟩ := id hqm
    obtain ⟨hAc, -, hAlg, hGrp⟩ := m.chart i
    have hAR₀ : m.A i ≤ R₀ := (hB.spec_iff.1 hR₀).2.1
    have hTR : (m.p i).T ∈ R := hdom₀.1 (hAR₀ hAlg.1)
    have hTNU : (m.p i).T ∈ nonUnitsIn R₀ :=
      ⟨hAR₀ hAlg.1, fun hu => hT _ hq ⟨hdom₀.1 hu.1, hu.2.1, hdom₀.1 hu.2.2⟩⟩
    have hp : 1 < ringExpChar A.K := by rw [Desingularization.LogResolution.ringExpChar_eq_of_algebra k A.K]; exact Desingularization.LogResolution.FFiniteCharPos.pos
    have hsa : LocalCubeCharts.MovesPBasisRationally k (m.p i).τ := by
      by_cases hT0 : (m.p i).T = 0
      · exact RationalPBasis.movesPBasisRationally_of_radius_eq_zero hp hAc hAlg hT0
      · have hTop : (⊤ : Subalgebra k A.K) ∈ A.space := hV.top hXv
        have hqTop : m.p i ∈ m.presentationsAt ⊤ := ⟨i, rfl, ⊤, hB.top hAc.2.1, le_rfl, fun _ h => h⟩
        have hU : IsUnitIn (⊤ : Subalgebra k A.K) (m.p i).T := ⟨Algebra.mem_top, hT0, Algebra.mem_top⟩
        have hRA := A.c.rat m hm ⊤ hTop (m.p i) hqTop hU
        exact ⟨_, hRA.1, fun f hf => RationalPBasis.isRationalModulo_univ hf.2⟩
    obtain ⟨S, hAS, hcar⟩ := hAW.ofAlg (m.p i) (m.A i) R₀ hAc hAlg hR₀ hTNU hsa
    refine ⟨S, ⟨hGrp, (hcen.2 _ hTR).1, hfix _ (hmem'' m hm _ hqm), ?_, hAW.car_mono _ hdom₀ hcar⟩⟩
    intro x
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hAc.2.1 x
    exact ⟨a, hAS ha, b, hAS hb, hb0, rfl⟩
  · exact (hCh.mono_eqv A.c hmodX (isOpenIn_self hV hXv) A.F.inv R ⟨S₀, hS₀, hRS₀⟩ ⟨R'', hR''X, hdom⟩ q
      (Or.inr ⟨m, hm, hqm⟩) hkeepR).2

end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
