import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.OpenMovesAtResidueField
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.TorusEigenvectorsOfPresentations
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.GaussPointNormBound
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

universe u

namespace ResidueFieldGaussNorm

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusGaussNorm

def ExistsGaussPointNormLeOrbitBoundAtResidueField (kb : Type u) [Field kb] [Desingularization.LogResolution.FFiniteCharPos kb] : Prop := ∀ (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p]
  (Vp : PerfectCompleteValuation p O) (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] [CharP kb p]
  (red : Λ →+* kb) {m : ℕ} (t : Fin m → Λ) (KV : Type u) [Field KV] [Algebra Λ KV] [FaithfulSMul Λ KV] {j : ℕ} (F : EquivariantBoundaryVariety Λ KV j)
  (eqv : PointSpace Λ KV → Prop) (V : PointSpace Λ KV) (Tv : IdealSheaf Λ KV) (r₀ : ℕ) (om : UntiltPointRel Vp Λ KV t),
  TiltStandingHypotheses Vp red F eqv V Tv r₀ om om → ∀ yy : TiltFrame Vp Λ kb red F V Tv r₀ om,
  ∀ (JG : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IdealSheaf kb yy.A.K), Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsCoherentIdeal yy.A.space JG → yy.A.F.G.IsHomogeneousIdeal yy.A.space JG →
    Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsCosupportedIn yy.A.space JG yy.A.boundaryIdeal →
  ∀ (ζ : yy.A.Point) (z : TubeTiltPoint Vp yy.A), ζ ∈ yy.A.F.tube yy.A.space → LiesOverSeminormPoint z.1 ζ →
    ∃ η, yy.A.c.IsGaussPoint ζ η ∧ ∀ t : ℝ, (∀ (z' : TubeTiltPoint Vp yy.A) (ζ' : yy.A.Point),
      Relation.ReflTransGen yy.dict.omY z z' → LiesOverSeminormPoint z'.1 ζ' → ζ' ∈ yy.A.F.tube yy.A.space → yy.A.idealNorm JG ζ' ≤ t) →
      yy.A.idealNorm JG η ≤ t

def ExistsGaussPointNormLeOfMoveInvariantAtResidueField (kb : Type u) [Field kb] [Desingularization.LogResolution.FFiniteCharPos kb] : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O)
  (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] [CharP kb p]
  (red : Λ →+* kb) {m : ℕ} (t : Fin m → Λ)
  (KV : Type u) [Field KV] [Algebra Λ KV] [FaithfulSMul Λ KV] {j : ℕ} (F : EquivariantBoundaryVariety Λ KV j) (eqv : PointSpace Λ KV → Prop)
  (V : PointSpace Λ KV) (Tv : IdealSheaf Λ KV) (r₀ : ℕ) (om : UntiltPointRel Vp Λ KV t),
  TiltStandingHypotheses Vp red F eqv V Tv r₀ om om → ∀ yy : TiltFrame Vp Λ kb red F V Tv r₀ om,
  ∀ (JG : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IdealSheaf kb yy.A.K), Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsCoherentIdeal yy.A.space JG → yy.A.F.G.IsHomogeneousIdeal yy.A.space JG →
    Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsCosupportedIn yy.A.space JG yy.A.boundaryIdeal → ∀ (TTT : Set (UntiltPoint Vp Λ KV t)) (f : UntiltPoint Vp Λ KV t → ℝ), TTT ⊆ boundaryPoints F V →
    (∀ P ∈ TTT, ∀ Q ∈ boundaryPoints (Vp := Vp) (t := t) F V, IsMonomialRadiusMove F om V Tv P Q → Q ∈ TTT ∧ f Q = f P) →
    (∀ ζ P, P ∈ TTT → SeminormPointLiesOver yy ζ P → yy.A.idealNorm JG ζ = f P) →
    ∀ ζ P, P ∈ TTT → SeminormPointLiesOver yy ζ P → ∃ η, yy.A.c.IsGaussPoint ζ η ∧ yy.A.idealNorm JG η ≤ yy.A.idealNorm JG ζ

theorem tiltGaussPointNormLeAt_of_gaussReachAt (kb : Type u) [Field kb] [Desingularization.LogResolution.FFiniteCharPos kb] (hR : ExistsGaussPointNormLeOrbitBoundAtResidueField kb) : ExistsGaussPointNormLeOfMoveInvariantAtResidueField kb := by
  intro p _ O _ _ _ Vp Λ _ _ _ red m tt KV _ _ _ j F eqv V Tv r₀ om hstd yy JG hJ hJi hJc TTT f hTZ hTT hv ζ P hPT hl
  obtain ⟨hζt, hP, z, hzo, hzl⟩ := hl
  obtain ⟨η, hη, hb⟩ := hR p O Vp Λ red _ KV F eqv V Tv r₀ om hstd yy JG hJ hJi hJc ζ z hζt hzo
  refine ⟨η, hη, hb _ ?_⟩
  intro z' ζ' hzz hzo' hζ't
  let TT' : Set {P : UntiltPoint Vp Λ KV tt // P ∈ boundaryPoints (Vp := Vp) (t := tt) F V} := {Q | Q.1 ∈ TTT}
  have hT' : ∀ Q Q', Q ∈ TT' → (yy.dict.tball Q Q' ∨ yy.dict.om Q Q') → Q' ∈ TT' ∧ f Q'.1 = f Q.1 := by
    intro Q Q' hQ hs
    have hm : IsMonomialRadiusMove F om V Tv Q.1 Q'.1 := by
      refine ⟨?_, Q'.2⟩
      rcases hs with hs | hs
      · exact Or.inr ((yy.tball_eq Q Q').1 hs)
      · exact Or.inl ((yy.om_eq Q Q').1 hs)
    exact hTT Q.1 hQ Q'.1 Q'.2 hm
  obtain ⟨P', hP'⟩ := yy.dict.ex_under z'
  obtain ⟨hP'T, hfP'⟩ := mem_and_eq_of_reflTransGen_openMove yy.dict TT' (fun Q => f Q.1) hT' hzz ⟨P, hP⟩ hPT hzl P' hP'
  have e1 := hv ζ' P'.1 hP'T ⟨hζ't, P'.2, z', hzo', hP'⟩
  have e2 := hv ζ P hPT ⟨hζt, hP, z, hzo, hzl⟩
  rw [e1, e2]
  exact le_of_eq hfP'

theorem gaussReachAt_of_wordMovesAt (kb : Type u) [Field kb] [Desingularization.LogResolution.FFiniteCharPos kb] (hGaussPointExistsUnique : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.GaussPointExistsUnique (k := kb))
    (hM : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ModelProperties kb) (hG : IdealNormGaussPointLeOfGenerators kb)
    (hT : GaussNormTorusWordLeOfHomogeneous.{u}) (hW : GaussNormWordLeOfMovesAtResidueField kb) : ExistsGaussPointNormLeOrbitBoundAtResidueField kb := by
  intro p _ O _ _ _ Vp Λ _ _ _ red m tt KV _ _ _ j F eqv V Tv r₀ om hstd yy JG hJ hJi hJc ζ z hζt hzo
  have hinv : yy.A.F.G.IsCoveredByGradedCharts yy.A.space := yy.A.F.inv
  have hopen : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsOpenIn yy.A.space yy.A.space := by
    refine ⟨le_refl _, fun R hR => ?_⟩
    obtain ⟨A', h1, -, h2, h3⟩ := hinv R hR
    exact ⟨A', h1, h2, h3⟩
  have hmod : yy.A.F.IsNormalizedBlowup yy.A.space := (hM.self yy.A.F).1
  obtain ⟨⟨η, hη, -⟩, hη2⟩ := hGaussPointExistsUnique yy.A.K yy.A.j yy.A.F yy.A.space yy.A.space yy.A.c hmod hopen hinv ζ hζt
  have hηt : η ∈ yy.A.F.tube yy.A.space := (hη2 η hη).1
  refine ⟨η, hη, fun t ht => ?_⟩
  obtain ⟨R, hRX, hζR, hRη, hηX, l, hl, hv⟩ := hη
  obtain ⟨mA, mB, hMM, -, -⟩ := yy.chain
  obtain ⟨l', rfl, hl'⟩ := hl
  rw [hMM] at hl'
  obtain ⟨pA, pB, hpA, hpB, rfl⟩ : ∃ pA pB, pA ∈ mA.presentationsAt R ∧ pB ∈ mB.presentationsAt R ∧ l' = [pA, pB] := by
    rcases hl' with _ | ⟨hpA, hl2⟩
    rcases hl2 with _ | ⟨hpB, hl3⟩
    obtain rfl := List.forall₂_nil_left_iff.1 hl3
    exact ⟨_, _, hpA, hpB, rfl⟩
  obtain ⟨A', hA'c, hA'i, hRA', hA'X⟩ := hinv R hRX
  obtain ⟨S, hSA, hShom, hSgen⟩ := hJi A' hA'c hA'i hA'X
  have hJsub := subset_of_isCoherentIdeal yy.A.F.var hJ
  have h0 : 0 ≤ t := (idealNorm_nonneg _ _ _).trans (ht z ζ Relation.ReflTransGen.refl hzo hζt)
  have hA'R : A' ≤ R := by
    obtain ⟨q, -, rfl⟩ := hRA'
    exact Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates.le_localizationAt A' q
  refine hG yy.A ζ η R _ hRX hζR hRη hηX ⟨_, rfl, ?_⟩ hv hηt JG A' S hA'c hA'i hA'X hRA' hSA hSgen t h0 ?_
  · rw [hMM]; exact List.Forall₂.cons hpA (List.Forall₂.cons hpB List.Forall₂.nil)
  intro s hs
  have hsR : s ∈ R := hA'R (hSA hs)
  have hsJ : s ∈ JG R := by
    rw [hSgen R hRA']
    exact Submodule.subset_span hs
  refine (hT p O Vp Λ kb red _ KV F eqv V Tv r₀ om hstd yy R ζ mA mB pA pB hRX hζR hMM hpA hpB s hsR
    (hShom s hs)).trans ?_
  refine hW p O Vp Λ red _ KV F eqv V Tv r₀ om hstd yy R ζ z mA mB pA pB hRX hζR hζt hzo hMM hpA hpB s hsR t ?_
  intro z' ζ' hzz hzo' hζ't hc
  exact (Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.ChartsNearGaussPointWithSupport.le_idealNorm hRX hc hJsub hsJ).trans (ht z' ζ' hzz hzo' hζ't)

end ResidueFieldGaussNorm

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusGaussNorm Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ResidueFieldGaussNorm in
theorem tiltGaussPointNormLe_of_forall_at (h : ∀ (kb : Type u) [Field kb] [Desingularization.LogResolution.FFiniteCharPos kb], ExistsGaussPointNormLeOfMoveInvariantAtResidueField kb) : TiltGaussPointNormLe.{u} := by
  intro p _ O _ _ _ Vp Λ kb _ _ _ _ _ red m tt KV _ _ _ j F eqv V Tv r₀ om hstd yy
  exact h kb p O Vp Λ red _ KV F eqv V Tv r₀ om hstd yy

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusGaussNorm Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ResidueFieldGaussNorm in
theorem tiltGaussPointNormLeAt_of_moveLiftsAt (kb : Type u) [Field kb] [Desingularization.LogResolution.FFiniteCharPos kb] (hGaussPointExistsUnique : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.GaussPointExistsUnique (k := kb)) (hM : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ModelProperties kb)
    (hCh : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ChainProperties kb) (hB : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.SubalgebraSpecProperties kb) (hL : OpenMoveLiftsAtResidueField kb) : ExistsGaussPointNormLeOfMoveInvariantAtResidueField kb :=
  tiltGaussPointNormLeAt_of_gaussReachAt kb (gaussReachAt_of_wordMovesAt kb hGaussPointExistsUnique hM (idealNormGaussPointLeOfGenerators kb hCh hB) (gaussNormTorusWordLeOfHomogeneous_of_mixedPresentation fun k _ _ => presentationPreservesTorusEigenvectors k)
    (wordMovesAt_of_moveLiftsAt kb hL))

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
