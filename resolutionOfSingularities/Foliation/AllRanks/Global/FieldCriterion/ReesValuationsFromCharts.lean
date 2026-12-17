import Foliation.AllRanks.Global.FieldCriterion.DerivationsAndDVRs
import Foliation.AllRanks.Global.FieldCriterion.InvariantBlowup

noncomputable section

universe u

namespace Foliation.AllRanks.Global.FieldCriterion

open Desingularization.LogRegularModels Compat.Torification Compat.Algebra Statement.RationalCharts Curves.GlobalStep LocalGoodness Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)

def ReesValuationsChartForm : Prop :=
  FoliationSetting K F X π → ∀ (ff : FrameData K F X π) (V : Model k K) (La : DivisorList k K) (af : IdealSheaf k K)
    (Mb : DivisorList k K), ListedBlowupData K F X π ff V La af Mb →
    ∀ CS : Stages.ChartSystem k E K, IsKummerChartSystem K F X π ff V La af Mb CS →
      Stages.IsCoveredPair K goodAdmissibleCoverFn F X π V (normalizedBlowup V af) CS →
    ∀ S : Stages.ResolutionSequence k E K, IsResolutionOutput K F X π (normalizedBlowup V af) CS S →
    ∀ i : IdealSheaf k K, IsCoherentIdeal (normalizedBlowup V af) i → IsCosupportedIn (normalizedBlowup V af) i (pullback ff.model ff.β) → S.coarseSpace S.length = normalizedBlowup (normalizedBlowup V af) i →
    ∀ U : Model k K, IsOpenSubspace U (normalizedBlowup V af) → IsListedPiece ff U (listOnBlowup V La Mb) →
    ∀ (A : Subalgebra k K) (h : Fin (listOnBlowup V La Mb).length → K), IsTrivializedAffine U (listOnBlowup V La Mb) A h →
      Stages.IsEtaleChart K CS.toChartFamily (frameKummerChart ff A (listOnBlowup V La Mb) h) →
      InvariantIdeals.IsGoodAdmissibleCover K F (Statement.mapToExtension K A) (frameKummerChart ff A (listOnBlowup V La Mb) h) (piGens K X π A) →
    ∀ μ : AddValuation (InvariantIdeals.fractionFieldIn (frameKummerChart ff A (listOnBlowup V La Mb) h)) (WithTop ℤ),
      InvariantIdeals.IsReesValuation (frameKummerChart ff A (listOnBlowup V La Mb) h) (InvariantIdeals.sectionsOnPiece K i A) μ →
      ∃ Bl : Subalgebra k E, Stages.IsEtaleChart K (S.charts S.length) Bl ∧ frameKummerChart ff A (listOnBlowup V La Mb) h ≤ Bl ∧
        ∃ P : Ideal Bl, P.IsPrime ∧ IsDiscreteValuationRing (Stages.locE Bl P) ∧
          (∀ x (hx : x ∈ InvariantIdeals.fractionFieldIn (frameKummerChart ff A (listOnBlowup V La Mb) h)),
            (0 ≤ μ ⟨x, hx⟩ ↔ x ∈ Stages.locE Bl P)) ∧
          (∃ b ∈ Stages.idealOnChart K X π Bl, b ≠ 0) ∧ Stages.idealOnChart K X π Bl ⊆ Stages.idealSet P

def KummerTsharpLeTB : Prop :=
  FoliationSetting K F X π → ∀ (ff : FrameData K F X π) (U : Model k K) (La : DivisorList k K), IsListedPiece ff U La →
    ∀ (A : Subalgebra k K) (h : Fin La.length → K), IsTrivializedAffine U La A h →
      InvariantIdeals.foliationLogDerivationExtensions K F (frameKummerChart ff A La h) (piGens K X π A) ⊆ Stages.foliationLogTangent K F X π (frameKummerChart ff A La h)

section GenJ5

variable {k' L : Type u} [Field k'] [Field L] [Algebra k' L]

theorem mem_maximalIdeal_locE {B : Subalgebra k' L} {P : Ideal B} (hP : P.IsPrime) {b : L} (hbB : b ∈ B)
    (hbP : b ∈ Stages.idealSet P) (hbO : b ∈ Stages.locE B P) [IsLocalRing (Stages.locE B P)] :
    (⟨b, hbO⟩ : Stages.locE B P) ∈ IsLocalRing.maximalIdeal (Stages.locE B P) := by
  rw [IsLocalRing.mem_maximalIdeal]
  rintro ⟨w, hw⟩
  obtain ⟨b', hb'P, rfl⟩ := hbP
  have e := congrArg (fun z : Stages.locE B P => (z : L)) w.inv_mul
  simp only [hw, Subalgebra.coe_mul, OneMemClass.coe_one] at e
  obtain ⟨a, s, hs, has⟩ := (Desingularization.SemistableReduction.BallFamilies.ZeroLocusPoints.mem_localizationAt_iff hP).1 ((w⁻¹ : (Stages.locE B P)ˣ) : Stages.locE B P).2
  have hs0 : (s : L) ≠ 0 := fun h0 => hs (by
    have : s = 0 := Subtype.ext h0
    rw [this]; exact P.zero_mem)
  rw [has] at e
  have e2 : (s : L) = (a : L) * (b' : L) := by field_simp at e; linear_combination -e
  have : s = a * b' := Subtype.ext (by rw [e2]; rfl)
  exact hs (this ▸ P.mul_mem_left a hb'P)

end GenJ5

theorem derivationsPreserveReesValuations_of_reesValuationsChartForm (hRC : ReesValuationsChartForm K F X π) (hBr : KummerTsharpLeTB K F X π) : DerivationsPreserveReesValuations K F X π := by
  intro hS ff V La af Mb hD CS hK hCP S hSo i hi hic hYl U hU hLP A h hAh hEt hgc μ hμ θ hθ
  have : CharZero k := hS.2.1
  obtain ⟨Bl, hBlEt, hABl, P, hP, hDVR, hOμ, ⟨b₀, hb₀, hb₀0⟩, hπP⟩ :=
    hRC hS ff V La af Mb hD CS hK hCP S hSo i hi hic hYl U hU hLP A h hAh hEt hgc μ hμ
  have hθA : ∀ c ∈ (frameKummerChart ff A (listOnBlowup V La Mb) h), θ c ∈ (frameKummerChart ff A (listOnBlowup V La Mb) h) := by
    obtain ⟨-, δ, -, hθδ⟩ := hθ
    intro c hc
    rw [hθδ ⟨c, hc⟩]; exact (δ ⟨c, hc⟩).2
  have hθTB : θ ∈ Stages.foliationLogTangent K F X π (frameKummerChart ff A (listOnBlowup V La Mb) h) := hBr hS ff U (listOnBlowup V La Mb) hLP A h hAh hθ
  have hEt0 : Stages.IsEtaleChart K (S.charts 0) (frameKummerChart ff A (listOnBlowup V La Mb) h) := by rw [hSo.2.1]; exact hEt
  obtain ⟨hθB, hθπ, -⟩ := hSo.2.2.2.2.2.2.2.1 (frameKummerChart ff A (listOnBlowup V La Mb) h) hEt0 θ hθTB S.length le_rfl Bl hBlEt hABl
  haveI : IsDiscreteValuationRing (Stages.locE Bl P) := hDVR
  set O := Stages.locE Bl P with hO
  have hBO : ∀ b ∈ Bl, b ∈ O := fun b hb => Algebra.subset_adjoin (Set.mem_union_left _ hb)
  have hθO : ∀ x ∈ O, θ x ∈ O := derivation_mem_locE_of_mapsTo P θ hθB

  let J : Ideal O := Ideal.span {x : O | (x : E) ∈ Stages.idealOnChart K X π Bl}
  have hJ0 : J ≠ ⊥ := by
    intro hJ
    have hmem : (⟨b₀, hBO b₀ hb₀.1⟩ : O) ∈ J := Ideal.subset_span hb₀
    rw [hJ, Ideal.mem_bot] at hmem
    exact hb₀0 (congrArg Subtype.val hmem)
  have hJ1 : J ≠ ⊤ := by
    intro hJ
    have hle : J ≤ IsLocalRing.maximalIdeal O := by
      rw [Ideal.span_le]
      intro x hx
      exact mem_maximalIdeal_locE hP hx.1 (hπP hx) x.2
    exact (IsLocalRing.maximalIdeal.isMaximal O).ne_top (top_le_iff.1 (hJ ▸ hle))
  have hθJ : ∀ x ∈ J, ∃ y ∈ J, θ (x : E) = (y : E) := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      refine ⟨⟨θ x, hθO _ x.2⟩, Ideal.subset_span ?_, rfl⟩
      exact hθπ _ hx
    | zero => exact ⟨0, J.zero_mem, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨x', hx', ex⟩ := hx
      obtain ⟨y', hy', ey⟩ := hy
      exact ⟨x' + y', J.add_mem hx' hy', by simp [ex, ey]⟩
    | smul a x hxJ hx =>
      obtain ⟨x', hx', ex⟩ := hx
      refine ⟨a * x' + x * ⟨θ a, hθO _ a.2⟩, J.add_mem (J.mul_mem_left a hx') (J.mul_mem_right _ hxJ), ?_⟩
      simp only [smul_eq_mul, Subalgebra.coe_mul, Subalgebra.coe_add, Derivation.leibniz, ex]
  have hmax := exists_derivation_maximalIdeal_dvr θ hθO J hJ0 hJ1 hθJ
  have hK' : ∀ x ∈ InvariantIdeals.fractionFieldIn (frameKummerChart ff A (listOnBlowup V La Mb) h), θ x ∈ InvariantIdeals.fractionFieldIn (frameKummerChart ff A (listOnBlowup V La Mb) h) := derivation_mem_adjoin_of_mapsTo θ hθA
  refine mem_valuationLogDerivations_of_isLocalRing (InvariantIdeals.fractionFieldIn (frameKummerChart ff A (listOnBlowup V La Mb) h)) μ hOμ θ hK' hθO ?_
  intro x hxO hxm
  obtain ⟨y, hym, hy⟩ := hmax ⟨x, hxO⟩ hxm
  have hyx : y = ⟨θ x, hθO x hxO⟩ := Subtype.ext hy.symm
  exact ⟨hθO x hxO, hyx ▸ hym⟩

theorem resolutionForListsInvariance_of_reesValuationsChartForm (hb : ListedPieceLocallyGoodCover K F X π) (hEt : KummerChartIsEtaleChart K F X π) (hRC : ReesValuationsChartForm K F X π)
    (hBr : KummerTsharpLeTB K F X π) (hNC : NormalizedBlowupCompositionTrivial K F X π)
    (hNEall : FoliationSetting K F X π → ∀ (ff : FrameData K F X π) (V : Model k K) (La : DivisorList k K) (af : IdealSheaf k K)
      (Mb : DivisorList k K), ListedBlowupData K F X π ff V La af Mb → ∀ CS : Stages.ChartSystem k E K,
      IsKummerChartSystem K F X π ff V La af Mb CS → Stages.IsCoveredPair K goodAdmissibleCoverFn F X π V (normalizedBlowup V af) CS →
      NonEtaleLocusOver K F X π ff V af Mb CS) :
    ResolutionForListsInvariance K F X π :=
  resolutionForListsInvariance_of_derivationsPreserveReesValuations K F X π hb hEt (derivationsPreserveReesValuations_of_reesValuationsChartForm K F X π hRC hBr) hNC hNEall

end Foliation.AllRanks.Global.FieldCriterion
