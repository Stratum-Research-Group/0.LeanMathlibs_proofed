import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentExistence.ExistenceConditions
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatum
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentExistence.DescentExists
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentExistence.descent_exists_of_normalization_and_blowup (p : ℕ) [Fact p.Prime] (hNu : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentExistence.NormalizationOfFiberExists.{u} p) (hFb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentExistence.NormalizedBlowupOfFiberExists.{u} p) (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentExistence.DescentLiftExists.{u} p)
    (hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentExistence.DescentGradingExists.{u} p) (hW : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentExistence.DescentWeightIdealsExist.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatumExists.{u} p := by
  intro Tr hTr κ E hFl hAdm δ
  obtain ⟨Er, q, t, hUp, hκ, hr0, hExp, U, hRun⟩ := hAdm
  obtain ⟨Nu, ν, hν⟩ := hNu E Er q t hFl hUp
  obtain ⟨φ, hφ⟩ := hL Tr hTr κ E Er q t U hFl hUp hκ hr0 hExp hRun Nu ν hν
  obtain ⟨gN, gY, hgN, hgY, hN, hY⟩ :=
    hG Tr hTr κ E Er q t U hFl hUp hκ hr0 hExp hRun Nu ν hν φ hφ
  have hI := hW Tr hTr κ E Er q t U hFl hUp hκ hr0 hExp hRun Nu ν hν φ hφ gN gY hgN hgY hN hY
  choose Il hIl using hI
  let D0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatum κ E :=
    { Er := Er, q := q, t := t, U := U, Nu := Nu, ν := ν, φ := φ, gN := gN, gY := gY, Il := Il,
      Fb := E.I.subscheme, πb := 𝟙 _ }
  obtain ⟨Fb, πb, hπb⟩ := hFb E hFl ((D0.weightZeroIdeal δ).comap E.I.subschemeι)
  refine ⟨{ D0 with Fb := Fb, πb := πb }, ?_⟩
  exact ⟨hUp, hκ, hr0, hExp, hRun, hν, hφ, hgN, hgY, hN, hY, hIl, hπb⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentExistence.DescentExists
