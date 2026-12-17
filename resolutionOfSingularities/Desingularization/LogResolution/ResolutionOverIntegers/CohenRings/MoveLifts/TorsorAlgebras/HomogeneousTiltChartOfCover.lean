import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.HomogeneousChartCover
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.KernelOfBoundaryReduction
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation)

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem tiltChartHomogeneous_of_cover (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [Field kb] (hC : ExistsFiniteHomogeneousGradedDoubleChartCover Vp Λ kb)
    (hP : NonemptyProductDoubleChartOverData.{u} (p := p)) (hQ : ExistsChartResidueMapOfResidueChar Vp Λ kb) : ExistsFiniteHomogeneousTiltChartCover Vp Λ kb := by
  intro red mt t KV _ _ j FV TD ek hH hp hek good hgood
  obtain ⟨m, zc, R0, D, g, hb, hA, hcov, xa, hxa, hone⟩ := hC red t FV TD hH good hgood
  have hkap : ∀ a, KerLeKerReduction red (zc a) := fun a =>
    kerLeKerReductionOfBoundary p Λ kb red t KV (pullback FV.X FV.π) FV.X (zc a) ek
      (fun R hR i => Submodule.subset_span ⟨R, hR, ⟨le_rfl, fun _ h => h⟩, hek R hR i⟩)
  have hPa : ∀ a, Nonempty (ProductDoubleChartOverData FV TD.T.F.G TD.ι TD.coord (D a) (zc a)) := fun a =>
    hP FV TD.T.F.G TD.ι TD.coord (D a) (zc a) (hA a).2.2.2.2.2.1
  let P : ∀ a, ProductDoubleChartOverData FV TD.T.F.G TD.ι TD.coord (D a) (zc a) := fun a => (hPa a).some
  have hQa := fun a => hQ red t FV TD ek hp hek (zc a) (hkap a) (D a) (P a) (g a) (hb a) (hA a).2.2.2.2.1
    (hA a).2.1 (hA a).2.2.2.2.2.2.2.2.1 (hA a).2.2.2.2.2.2.2.2.2.1 (hA a).2.2.2.2.2.2.2.2.2.2.2.1
    (hA a).2.2.2.2.2.2.2.2.2.2.2.2.1 (hA a).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  choose q φb hq using hQa
  have hx : ∀ a, ∃ xb : Fin (D a).n → (D a).Rb, (∀ l, (D a).ιb (xb l) = Ideal.Quotient.mk _ ((D a).C.coord l)) ∧
      (∀ l, ∃ w, ((xb l : (D a).Rb) : TD.Kb) ∈ TD.T.Fb.G.pc w) ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsPBasisOfRing p xb :=
    fun a => (hA a).2.2.2.2.2.2.2.1.2.2.2
  choose xbD hxbD hxbW hpb using hx
  let CD : Fin m → TiltChart TD ek := fun a =>
    { zc := zc a
      kap := hkap a
      gradedStrictChart := (hA a).2.1
      R0 := R0 a
      R0_mem := (hA a).2.2.1
      R0_bd := (hA a).2.2.2.1
      D := D a
      mem := (hA a).2.2.2.2.1
      P := P a
      grD := (hA a).2.2.2.2.2.2.1
      g := g a
      hb := hb a
      g_ne := (hA a).2.2.2.2.2.2.2.2.1
      hR := (hA a).2.2.2.2.2.2.2.2.2.1
      invR := (hA a).2.2.2.2.2.2.2.2.2.2.1
      hb_ne := (hA a).2.2.2.2.2.2.2.2.2.2.2.1
      hRb := (hA a).2.2.2.2.2.2.2.2.2.2.2.2.1
      invRb := (hA a).2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hκ := (hA a).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      overR := (hA a).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      q := q a
      φb := φb a
      q_kb := (hq a).1
      q_S := (hq a).2.1
      q_lam := (hq a).2.2.1
      q_X := (hq a).2.2.2.1
      φb_cpt := (hq a).2.2.2.2.1
      gen := (hq a).2.2.2.2.2
      xbD := xbD a
      hxbD := hxbD a
      hxbW := hxbW a
      pb := hpb a }
  exact ⟨m, CD, fun a => (hA a).1, fun a => (hA a).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hcov, xa, hxa, hone⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
