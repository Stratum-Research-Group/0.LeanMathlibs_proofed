import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.GaussNormAsSupremumOverMoves
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.GaussNormOfWords
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.MixedPresentationCoefficients
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.MixedPresentationExistence
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.ValuativePointCenter
open MvPowerSeries

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

namespace ResidueFieldGaussNorm

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {kb K : Type u} [Field kb] [Field K] [Algebra kb K]

def AgreeOn (R : Subalgebra kb K) (a b : TiltPoint Vp kb K) : Prop :=
  R ≤ a.R ∧ R ≤ b.R ∧ ∀ f (_ : f ∈ R) (h1 : f ∈ a.R) (h2 : f ∈ b.R), a.η ⟨f, h1⟩ = b.η ⟨f, h2⟩

theorem AgreeOn.seminorm_eq {R : Subalgebra kb K} {a b : TiltPoint Vp kb K} (h : AgreeOn R a b) {f : K} (hf : f ∈ R) :
    a.seminorm f = b.seminorm f := by
  unfold TiltPoint.seminorm
  rw [dif_pos (h.1 hf), dif_pos (h.2.1 hf), h.2.2 f hf (h.1 hf) (h.2.1 hf)]

theorem AgreeOn.refl_of_le {R : Subalgebra kb K} {a : TiltPoint Vp kb K} (h : R ≤ a.R) : AgreeOn R a a :=
  ⟨h, h, fun _ _ _ _ => rfl⟩

theorem openMove_of_agree {R : Subalgebra kb K} {q : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.LocalPresentation kb K} {a b c : TiltPoint Vp kb K} (hab : AgreeOn R a b)
    (h : IsOpenMove Vp R q b c) : IsOpenMove Vp R q a c := by
  obtain ⟨-, hc, hco, x, ψ, hx, hψ, hev⟩ := h
  refine ⟨hab.1, hc, hco, x, ψ, hx, hψ, fun f hf => ?_⟩
  obtain ⟨cc, h1, h2⟩ := hev f hf
  refine ⟨cc, fun d hd => ?_, h2⟩
  rw [hab.2.2 _ (hco f hf d) hd (hab.2.1 (hco f hf d))]
  exact h1 d _

theorem openMove_restrict {R A : Subalgebra kb K} (hAR : A ≤ R) {q : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.LocalPresentation kb K} {a c d : TiltPoint Vp kb K}
    (hco : ∀ f ∈ A, Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.HasCoeffsIn (A : Set K) (q.τ f)) (h : IsOpenMove Vp R q a c) (hdc : AgreeOn R d c) :
    IsOpenMove Vp A q a d := by
  obtain ⟨ha, -, -, x, ψ, hx, hψ, hev⟩ := h
  refine ⟨hAR.trans ha, hAR.trans hdc.1, hco, x, ψ, hx, hψ, fun f hf => ?_⟩
  obtain ⟨cc, h1, h2⟩ := hev f (hAR hf)
  refine ⟨cc, h1, fun hf' => ?_⟩
  rw [hdc.2.2 f (hAR hf) hf' (hdc.2.1 (hAR hf))]
  exact h2 _

theorem center_of_dominates {w : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.SeminormPoint kb K} {R R₀ : Subalgebra kb K} (hc : w.HasCenterOn R)
    (hd : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.Dominates R R₀) : w.HasCenterOn R₀ := by
  refine ⟨hd.1.trans hc.1, fun f hf => ⟨(hc.2 f (hd.1 hf)).1, ?_⟩⟩
  rw [(hc.2 f (hd.1 hf)).2]
  constructor
  · intro hn hu; exact hn ⟨hd.1 hu.1, hu.2.1, hd.1 hu.2.2⟩
  · intro hn; exact (hd.2 ⟨hf, hn⟩).2

theorem isIntegralOn_of_center {R : Subalgebra kb K} {z : TiltPoint Vp kb K} {w : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.SeminormPoint kb K} (hzw : LiesOverSeminormPoint z w)
    (hc : w.HasCenterOn R) : GaussNormWordLeSupOpenMoves.IsIntegralOnChart R z := by
  have hR : R ≤ z.R := by rw [← hzw.1]; exact hc.1
  refine ⟨hR, fun x => ?_⟩
  have h1 := (hc.2 x x.2).1
  rw [hzw.2] at h1
  unfold TiltPoint.seminorm at h1
  rw [dif_pos (hR x.2)] at h1
  obtain ⟨c, hc'⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsChartFormOfTiltPoint.exists_algebraMap_eq_of_norm_le_one Vp (z.η ⟨x, hR x.2⟩) (by exact_mod_cast h1)
  exact ⟨c, hc'.symm⟩

end

def OpenMoveLiftsAtResidueField (kb : Type u) [Field kb] [Desingularization.LogResolution.FFiniteCharPos kb] : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p]
  (Vp : PerfectCompleteValuation p O) (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] [CharP kb p]
  (red : Λ →+* kb) {m : ℕ} (t : Fin m → Λ) (KV : Type u) [Field KV] [Algebra Λ KV] [FaithfulSMul Λ KV] {j : ℕ} (F : EquivariantBoundaryVariety Λ KV j)
  (V : PointSpace Λ KV) (Tv : IdealSheaf Λ KV) (r₀ : ℕ) (om : UntiltPointRel Vp Λ KV t) (yy : TiltFrame Vp Λ kb red F V Tv r₀ om)
  (R : Subalgebra kb yy.A.K) (i : yy.D.ι) (q : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.LocalPresentation kb yy.A.K) (z : TubeTiltPoint Vp yy.A) (ζ : yy.A.Point)
  (ζ'' : TiltPoint Vp kb yy.A.K), R ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spec (yy.D.A i) →
    (IsMixedTaylorPresentation (yy.D.CA i) yy.D.T q ∨ IsMixedTaylorPresentation (yy.D.CB i) yy.D.T q) →
    LiesOverSeminormPoint z.1 ζ → ζ ∈ yy.A.F.tube yy.A.space → ζ.HasCenterOn R → IsOpenMove Vp R q z.1 ζ'' →
    ∃ (z' : TubeTiltPoint Vp yy.A) (ζ' : yy.A.Point), AgreeOn R z'.1 ζ'' ∧ LiesOverSeminormPoint z'.1 ζ' ∧ ζ' ∈ yy.A.F.tube yy.A.space ∧
      ζ'.HasCenterOn R

def GaussNormWordLeOfMovesAtResidueField (kb : Type u) [Field kb] [Desingularization.LogResolution.FFiniteCharPos kb] : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p]
  (Vp : PerfectCompleteValuation p O) (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] [CharP kb p]
  (red : Λ →+* kb) {m : ℕ} (t : Fin m → Λ) (KV : Type u) [Field KV] [Algebra Λ KV] [FaithfulSMul Λ KV] {j : ℕ} (F : EquivariantBoundaryVariety Λ KV j)
  (eqv : PointSpace Λ KV → Prop) (V : PointSpace Λ KV) (Tv : IdealSheaf Λ KV) (r₀ : ℕ) (om : UntiltPointRel Vp Λ KV t),
  TiltStandingHypotheses Vp red F eqv V Tv r₀ om om → ∀ yy : TiltFrame Vp Λ kb red F V Tv r₀ om,
  ∀ (R : Subalgebra kb yy.A.K) (ζ : yy.A.Point) (z : TubeTiltPoint Vp yy.A) (mA mB : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.PresentationFamily yy.A.F.X)
    (pA pB : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.LocalPresentation kb yy.A.K),
    R ∈ yy.A.space → ζ.HasCenterOn R → ζ ∈ yy.A.F.tube yy.A.space → LiesOverSeminormPoint z.1 ζ → yy.A.c.M = [mA, mB] → pA ∈ mA.presentationsAt R →
    pB ∈ mB.presentationsAt R → ∀ s ∈ R, ∀ t : ℝ, (∀ (z' : TubeTiltPoint Vp yy.A) (ζ' : yy.A.Point), Relation.ReflTransGen yy.dict.omY z z' →
      LiesOverSeminormPoint z'.1 ζ' → ζ' ∈ yy.A.F.tube yy.A.space → ζ'.HasCenterOn R → ζ'.v s ≤ t) →
      Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm ζ ((Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.wordExpansion [pA, pB]).τ s) ≤ t

end ResidueFieldGaussNorm

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ResidueFieldGaussNorm in
theorem wordMovesAt_of_moveLiftsAt (kb : Type u) [Field kb] [Desingularization.LogResolution.FFiniteCharPos kb] (hL : OpenMoveLiftsAtResidueField kb) : GaussNormWordLeOfMovesAtResidueField kb := by
  intro p _ O _ _ _ Vp Λ _ _ _ red m tt KV _ _ _ j F eqv V Tv r₀ om hstd yy R ζ z mA mB pA pB hRX hζR hζt hzo
    hM hpA hpB s hs t ht
  classical
  obtain ⟨mA', mB', hM', hAm, hBm⟩ := yy.chain
  rw [hM] at hM'
  obtain ⟨rfl, rfl⟩ : mA = mA' ∧ mB = mB' := by simpa using hM'
  have hEq := mixedPresentationHasCoeffsInChart_of_exists kb (ringHomToPowerSeriesUniqueOnPBasis kb) (existsMixedPresentation kb)
  have key : ∀ i : yy.D.ι, (∃ R₀ ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spec (yy.D.A i), Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.Dominates R R₀) →
      R ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spec (yy.D.A i) := by
    rintro i ⟨R₀, hR₀, hd⟩
    have h := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ValuativePointProperties.eq_of_hasCenter_of_mem yy.A.F.var hRX ((yy.D.chart i).2 hR₀) hζR (center_of_dominates hζR hd)
    rw [h]; exact hR₀
  have hEqv : ∀ (q : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.LocalPresentation kb yy.A.K) (i : yy.D.ι), R ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spec (yy.D.A i) →
      (IsMixedTaylorPresentation (yy.D.CA i) yy.D.T q ∨ IsMixedTaylorPresentation (yy.D.CB i) yy.D.T q) →
      (∀ f ∈ yy.D.A i, Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.HasCoeffsIn (yy.D.A i : Set yy.A.K) (q.τ f)) ∧ q.PreservesSubalgebra R := by
    rintro q i hR (h | h)
    · have e := hEq yy.A.K (yy.D.A i) (yy.D.CA i) yy.D.T q (yy.D.chart i).1 (yy.D.etale i).1 (yy.D.sep i).1
        (yy.D.T_mem i) h
      exact ⟨e.1, e.2 R hR⟩
    · have e := hEq yy.A.K (yy.D.A i) (yy.D.CB i) yy.D.T q (yy.D.chart i).1 (yy.D.etale i).2 (yy.D.sep i).2
        (yy.D.T_mem i) h
      exact ⟨e.1, e.2 R hR⟩
  have hmem : ∀ q ∈ [pA, pB], ∃ i, R ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spec (yy.D.A i) ∧
      (IsMixedTaylorPresentation (yy.D.CA i) yy.D.T q ∨ IsMixedTaylorPresentation (yy.D.CB i) yy.D.T q) := by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · obtain ⟨i, hd, h⟩ := hAm R q hpA
      exact ⟨i, key i hd, Or.inl h⟩
    · obtain ⟨i, hd, h⟩ := hBm R q hpB
      exact ⟨i, key i hd, Or.inr h⟩
  have hl : ∀ q ∈ [pA, pB], ∀ f ∈ R, Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.HasCoeffsIn (R : Set yy.A.K) (q.τ f) := by
    intro q hq
    obtain ⟨i, hR, hqi⟩ := hmem q hq
    exact (hEqv q i hR hqi).2
  have hInt := isIntegralOn_of_center hzo hζR
  have hg := gauss_word_presentation_le_sSup (gauss_le_sSup_openMoves Vp) R [pA, pB] hl z.1 ζ hInt hzo s hs
  refine hg.trans (Real.sSup_le ?_ ((ζ.nonneg s).trans (ht z ζ .refl hzo hζt hζR)))
  rintro x ⟨ζ'', hr, rfl⟩
  have claim : ∃ (z' : TubeTiltPoint Vp yy.A) (ζ' : yy.A.Point), Relation.ReflTransGen yy.dict.omY z z' ∧
      AgreeOn R z'.1 ζ'' ∧ LiesOverSeminormPoint z'.1 ζ' ∧ ζ' ∈ yy.A.F.tube yy.A.space ∧ ζ'.HasCenterOn R := by
    induction hr with
    | refl => exact ⟨z, ζ, .refl, AgreeOn.refl_of_le hInt.1, hzo, hζt, hζR⟩
    | tail _ hst ih =>
      obtain ⟨z', ζ', hr', hag, hzo', hζt', hζR'⟩ := ih
      obtain ⟨q, hq, hmv⟩ := hst
      obtain ⟨i, hRi, hqi⟩ := hmem q hq
      have hmv' := openMove_of_agree hag hmv
      obtain ⟨z'', ζ''', hag', hzo'', hζt'', hζR''⟩ :=
        hL p O Vp Λ red _ KV F V Tv r₀ om yy R i q z' ζ' _ hRi hqi hzo' hζt' hζR' hmv'
      refine ⟨z'', ζ''', hr'.tail ?_, hag', hzo'', hζt'', hζR''⟩
      have hAR : yy.D.A i ≤ R := by
        obtain ⟨P, -, hP⟩ := hRi
        rw [hP]; exact Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates.le_localizationAt _ P
      rw [yy.omY_eq]
      exact ⟨i, q, hqi, openMove_restrict hAR (hEqv q i hRi hqi).1 hmv' hag'⟩
  obtain ⟨z', ζ', hr', hag, hzo', hζt', hζR'⟩ := claim
  rw [← hag.seminorm_eq hs, ← hzo'.2 s]
  exact ht z' ζ' hr' hzo' hζt' hζR'

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
