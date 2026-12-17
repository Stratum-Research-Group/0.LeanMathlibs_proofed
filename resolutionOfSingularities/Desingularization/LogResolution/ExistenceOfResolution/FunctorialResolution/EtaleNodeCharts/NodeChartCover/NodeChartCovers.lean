import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.FlatOverBase
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.HorizontalAndVerticalParts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.SingularLocusAndCenters
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.StageConditions
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverInt
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.Basic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.NodeChartCover.NodeChartCovers
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

section

section

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.restrictedParameter {p : ℕ} [Fact p.Prime] (E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p) : Γ(E.I.subscheme, ⊤) := E.I.subschemeι.appTop E.T

structure _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.NodeChartCover (p : ℕ) [Fact p.Prime] (XX : Scheme.{u}) (π : XX.IdealSheafData) where
  n : ℕ
  R : ℕ
  E : Fin n → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p
  e : ∀ k, (E k).EE ⟶ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.{u} p R
  e_open : ∀ k, IsOpenImmersion (e k)
  e_coord : ∀ k, (e k).appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.coord p R 0) = (E k).T
  quasiProjective : ∀ k, _root_.Desingularization.LogResolution.ExistenceOfResolution.IsQuasiProjectiveOver (E k).s
  flatOverBase : ∀ k, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsFlatOverBase (E k)
  codim_injective : ∀ k l, (E k).c = (E l).c → k = l
  ι : ∀ k, (E k).I.subscheme ⟶ XX
  flat : ∀ k, Flat (ι k)
  quasiCompact : ∀ k, QuasiCompact (ι k)
  stalk : ∀ k (x : (E k).I.subscheme), IsIso ((ι k).stalkMap x)
  comap_eq_parameterIdeal : ∀ k, π.comap (ι k) = Scheme.IdealSheafData.ofIdealTop (Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.restrictedParameter (E k)})
  mem_support_iff : ∀ k (x : (E k).I.subscheme),
    ι k x ∈ (π.support : Set XX) ↔ (E k).I.subschemeι x ∈ (E k).EE.zeroLocus (U := ⊤) {(E k).T}
  range_disjoint_fiber : ∀ k, Set.range (ι k) ∩ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.fiberOverPrime XX p = ∅
  cover : (π.support : Set XX) \ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.fiberOverPrime XX p ⊆ ⋃ k, Set.range (ι k)
  isClosed_support_diff : IsClosed ((π.support : Set XX) \ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.fiberOverPrime XX p)
  etale_pullback : ∀ k l, Etale (pullback.fst (ι k) (ι l)) ∧ Etale (pullback.snd (ι k) (ι l))
  etale_refinement : ∀ k l (F : Scheme.{u}) (A B : F ⟶ XX), Etale A → Etale B →
    ∃ (F0 : Scheme.{u}) (g : F0 ⟶ F) (a0 : F0 ⟶ (E k).I.subscheme) (b0 : F0 ⟶ (E l).I.subscheme),
      Flat g ∧ QuasiCompact g ∧ Etale a0 ∧ Etale b0 ∧ a0 ≫ ι k = g ≫ A ∧ b0 ≫ ι l = g ≫ B ∧
      A ⁻¹' Set.range (ι k) ∩ B ⁻¹' Set.range (ι l) ⊆ Set.range g

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.NodeChartCoverExists (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (j : ℕ) (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerRule.{u} j) (W : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (w : W.X), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.IsShrunkNeighborhood R p W w →
  ∀ (XX : Scheme.{u}) (q : XX ⟶ (R.T W).Y j), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.IsCanonicalNormalizedBlowup R p W q →
    Nonempty (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.NodeChartCover.{u} p XX ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.singularLocusIdeal R W).comap q))

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.IsPairwiseInvariant {p : ℕ} [Fact p.Prime] {XX : Scheme.{u}} {π : XX.IdealSheafData} (ch : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.NodeChartCover.{u} p XX π)
    (Jd : ∀ k, (ch.E k).EE.IdealSheafData) : Prop :=
  ∀ (k l : Fin ch.n) (F : Scheme.{u}) (a : F ⟶ (ch.E k).I.subscheme) (b : F ⟶ (ch.E l).I.subscheme),
    Etale a → Etale b → π.comap (a ≫ ch.ι k) = π.comap (b ≫ ch.ι l) →
    (Jd k).comap (a ≫ (ch.E k).I.subschemeι) = (Jd l).comap (b ≫ (ch.E l).I.subschemeι)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.IsEtaleInvariant {XX : Scheme.{u}} (π J : XX.IdealSheafData) : Prop :=
  ∀ (F : Scheme.{u}) (A B : F ⟶ XX), Etale A → Etale B → π.comap A = π.comap B → J.comap A = J.comap B

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.CenterIdealDescends (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (XX : Scheme.{u}) (π : XX.IdealSheafData) (ch : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.NodeChartCover.{u} p XX π) (Jd : ∀ k, (ch.E k).EE.IdealSheafData),
    (∀ k, ((Jd k).support : Set (ch.E k).EE) ⊆ (ch.E k).EE.zeroLocus (U := ⊤) {(ch.E k).T}) →
    (∀ k l, (Jd k).comap (pullback.fst (ch.ι k) (ch.ι l) ≫ (ch.E k).I.subschemeι) =
      (Jd l).comap (pullback.snd (ch.ι k) (ch.ι l) ≫ (ch.E l).I.subschemeι)) →
    ∃ Jf : XX.IdealSheafData, (∀ k, Jf.comap (ch.ι k) = (Jd k).comap (ch.E k).I.subschemeι) ∧
      (Jf.support : Set XX) ⊆ (π.support : Set XX) \ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.fiberOverPrime XX p

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.NormalizedBlowupRegularOfLocal (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (j : ℕ) (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerRule.{u} j) (W : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (w : W.X), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.IsShrunkNeighborhood R p W w →
  ∀ (XX : Scheme.{u}) (q : XX ⟶ (R.T W).Y j), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.IsCanonicalNormalizedBlowup R p W q →
  ∀ (ch : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.NodeChartCover.{u} p XX ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.singularLocusIdeal R W).comap q)) (Jf : XX.IdealSheafData),
    (Jf.support : Set XX) ⊆ (((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.singularLocusIdeal R W).comap q).support : Set XX) \ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.fiberOverPrime XX p →
    (∀ k, ∃ (B : Scheme.{u}) (b : B ⟶ (ch.E k).I.subscheme), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong b (Jf.comap (ch.ι k)) ∧
      ∀ y : B, IsRegularLocalRing (B.presheaf.stalk y)) →
    ∃ (Xf : Scheme.{u}) (πf : Xf ⟶ XX), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup πf Jf ∧
      (∀ x : Xf, πf x ∉ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.fiberOverPrime XX p → IsRegularLocalRing (Xf.presheaf.stalk x)) ∧
      IsNowhereDense (Jf.support : Set XX)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.EtaleInvariantOfPairwiseInvariant (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (XX : Scheme.{u}) (π : XX.IdealSheafData) (ch : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.NodeChartCover.{u} p XX π) (Jd : ∀ k, (ch.E k).EE.IdealSheafData),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.IsPairwiseInvariant ch Jd → ∀ Jf : XX.IdealSheafData, (∀ k, Jf.comap (ch.ι k) = (Jd k).comap (ch.E k).I.subschemeι) →
    (Jf.support : Set XX) ⊆ (π.support : Set XX) \ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.fiberOverPrime XX p → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.IsEtaleInvariant π Jf

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.EtaleLocalInvariantOfEtaleInvariant : Prop :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.SingularLocusIdealComap.{u} → ∀ (j : ℕ) (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerRule.{u} j) (W : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (w : W.X) (XX : Scheme.{u})
    (q : XX ⟶ (R.T W).Y j) (Jf : XX.IdealSheafData), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.IsEtaleInvariant ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.singularLocusIdeal R W).comap q) Jf → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.IsEtaleLocalInvariant R W w q Jf

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.ExistsSetupWithExtraCoordinate (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p) (R : ℕ) (e : E.EE ⟶ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.{u} p R), IsOpenImmersion e →
    e.appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.coord p R 0) = E.T → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsFlatOverBase E → _root_.Desingularization.LogResolution.ExistenceOfResolution.IsQuasiProjectiveOver E.s →
    ∀ (F : Scheme.{u}) (a b : F ⟶ E.I.subscheme), Etale a → Etale b →
      (Scheme.IdealSheafData.ofIdealTop (Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.restrictedParameter E})).comap a =
        (Scheme.IdealSheafData.ofIdealTop (Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.restrictedParameter E})).comap b →
      ∃ (E' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p) (e' : E'.EE ⟶ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.{u} p (R + 1)) (pr : E'.EE ⟶ E.EE) (F' : Scheme.{u})
        (g : F' ⟶ F) (σ : F ⟶ F') (a' b' : F' ⟶ E'.I.subscheme),
        IsOpenImmersion e' ∧ e'.appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.coord p (R + 1) 0) = E'.T ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsFlatOverBase E' ∧
        _root_.Desingularization.LogResolution.ExistenceOfResolution.IsQuasiProjectiveOver E'.s ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsSetupHom pr ∧ Surjective pr ∧ SmoothOfRelativeDimension 1 pr ∧
        σ ≫ g = 𝟙 F ∧ Etale a' ∧ Etale b' ∧
        (a' ≫ E'.I.subschemeι ≫ e').appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.coord p (R + 1) 0) =
          (b' ≫ E'.I.subschemeι ≫ e').appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.coord p (R + 1) 0) ∧
        (a' ≫ E'.I.subschemeι ≫ e').appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.coord p (R + 1) 1) =
          (b' ≫ E'.I.subschemeι ≫ e').appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.coord p (R + 1) 1) ∧
        a' ≫ E'.I.subschemeι ≫ pr = g ≫ a ≫ E.I.subschemeι ∧ b' ≫ E'.I.subschemeι ≫ pr = g ≫ b ≫ E.I.subschemeι

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.CodimEqOfEtaleOverlap (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (E E' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p) (R R' : ℕ) (e : E.EE ⟶ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.{u} p R) (e' : E'.EE ⟶ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.{u} p R'),
    IsOpenImmersion e → IsOpenImmersion e' →
    ∀ (F : Scheme.{u}) (a : F ⟶ E.I.subscheme) (b : F ⟶ E'.I.subscheme), Etale a → Etale b →
    ∀ z : F, E.I.subschemeι (a z) ∈ E.EE.zeroLocus (U := ⊤) {E.T} →
      E'.I.subschemeι (b z) ∈ E'.EE.zeroLocus (U := ⊤) {E'.T} → R + E'.c = R' + E.c

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.IdealEqOfLocallyEq : Prop :=
  ∀ (X : Scheme.{u}) (I J : X.IdealSheafData),
    (∀ x : X, ∃ (U : Scheme.{u}) (f : U ⟶ X), IsOpenImmersion f ∧ x ∈ Set.range f ∧ I.comap f = J.comap f) → I = J

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.FlatOverBaseOfEtale (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (E U : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p) (al : U.EE ⟶ E.EE) (F : Scheme.{u}) (a : F ⟶ E.I.subscheme) (ι : U.I.subscheme ⟶ F),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsFlatOverBase E → Etale a → IsOpenImmersion ι → U.I.subschemeι ≫ al = ι ≫ a ≫ E.I.subschemeι → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsFlatOverBase U

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.NodeChartCover.NodeChartCovers
