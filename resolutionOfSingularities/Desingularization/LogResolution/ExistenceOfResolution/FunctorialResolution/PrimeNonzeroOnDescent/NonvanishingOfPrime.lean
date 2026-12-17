import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentChartRings.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrimeNonzeroOnDescent.BasicOpenNilpotence
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrimeNonzeroOnDescent.FlatUpgrades
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.TwoTowerConditions
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatum
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumWithBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstructionSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTower
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrimeNonzeroOnDescent.NonvanishingOfPrime
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrimeNonzeroOnDescent.natCast_ne_zero_on_descent_domains (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentChartRings.ChartPrimeNeZero.{u} p := by
  intro _hR Tr κ δ E X hFb U hdom h0
  obtain ⟨hRules, hFF, ⟨hD, -⟩, -⟩ := hFb
  obtain ⟨hup, hκ, hr, -, hrun, -⟩ := hD
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, -, a12, a13, a14⟩ := hrun
  have hb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.TwoTowerBaseHypotheses Tr κ X.D.Er X.D.U :=
    ⟨hRules, hκ, hr, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a12, a13, a14⟩
  have hFx := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrimeNonzeroOnDescent.flat_subscheme_structureMap E X.D.Er X.D.q X.D.t hup hFF
  have hsat : ∀ (W : (X.D.U.T2.level κ.L').2.V.affineOpens) (g : Γ((X.D.U.T2.level κ.L').2.V, W.1)) (k : ℕ),
      ((X.D.U.T2.level κ.L').2.V.presheaf.map (homOfLE le_top).op (X.D.U.secondTowerToBase.appTop X.D.Er.T')) ^ k * g ∈
        X.D.U.Ifff.ideal W → g ∈ X.D.U.Ifff.ideal W := by
    intro W g k hk
    obtain ⟨m, hm⟩ := (a14 W _).mp hk
    refine (a14 W g).mpr ⟨m + k, ?_⟩
    rw [pow_add, mul_assoc]
    exact hm
  have hxU : U.2.fromSpec.base (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum Γ(X.D.U.Ifff.subscheme, U.1)) ∈ U.1 := by
    rw [← SetLike.mem_coe, ← U.2.range_fromSpec]
    exact ⟨_, rfl⟩
  obtain ⟨z, hzU, hzT⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrimeNonzeroOnDescent.exists_mem_basicOpen_of_saturated X.D.U.Ifff (X.D.U.secondTowerToBase.appTop X.D.Er.T') hsat U.1 _ hxU
  have hP := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrimeNonzeroOnDescent.natCastNeZeroInStalk_off_divisor hb hFx z (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrimeNonzeroOnDescent.not_mem_divisor_of_mem_basicOpen hb z hzT)
  apply hP
  have h1 := congrArg (X.D.U.Ifff.subscheme.presheaf.germ U.1 z hzU).hom h0
  rwa [map_natCast, map_zero] at h1

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrimeNonzeroOnDescent.NonvanishingOfPrime
