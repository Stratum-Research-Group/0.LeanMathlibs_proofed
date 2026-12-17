import Desingularization.SemistableReduction.LevelModels.LocalUniformization.NormalizedBlowupCharts.CubeGaussExtension
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExistsCellDecomposition
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

section
variable {K : Type u} [Field K] [Algebra k K]

theorem seminormPoint_toFun_zero (w : SeminormPoint vk K) : w.v 0 = 0 := (w.supp 0 w.R.zero_mem).2 (fun h => h.2.1 rfl)

theorem toFun_le_of_mem_span (w : SeminormPoint vk K) {R : Subalgebra vk.integer K} (hc : w.HasCenter R) {S : Set K} (hS : S ⊆ R) {t : ℝ}
    (ht : 0 ≤ t) (hv : ∀ s ∈ S, w.v s ≤ t) : ∀ f ∈ span R S, f ∈ R ∧ w.v f ≤ t := by
  intro f hf
  have hf' : f ∈ Submodule.span R S := hf
  clear hf
  induction hf' using Submodule.span_induction with
  | mem x hx => exact ⟨hS hx, hv x hx⟩
  | zero => exact ⟨R.zero_mem, by rw [seminormPoint_toFun_zero]; exact ht⟩
  | add x y _ _ hx hy =>
    exact ⟨R.add_mem hx.1 hy.1, (w.add _ (hc.1 hx.1) _ (hc.1 hy.1)).trans (max_le hx.2 hy.2)⟩
  | smul a x _ hx =>
    have e : a • x = (a : K) * x := rfl
    rw [e]
    refine ⟨R.mul_mem a.2 hx.1, ?_⟩
    rw [w.mul _ (hc.1 a.2) _ (hc.1 hx.1)]
    exact (mul_le_of_le_one_left (w.nonneg _) (hc.2 _ a.2).1).trans hx.2

theorem pullback_mono {W : ModelSpace vk K} {J J' : IdealSheaf vk K} (h : ∀ R ∈ W, J R ⊆ J' R) (R' : Subalgebra vk.integer K) :
    pullback W J R' ⊆ pullback W J' R' := by
  unfold pullback span
  exact Submodule.span_mono fun f ⟨R, hR, hd, hf⟩ => ⟨R, hR, hd, h R hR hf⟩

theorem exists_word_bounded_of_isGaussPoint (hWeightedBoundProperties : WeightedBoundProperties vk) (hCh : ChainProperties vk) (hSA : CoeffSpanProperties vk) {j : ℕ} {F : EquivariantVarietyWithBoundary vk K j} {V : ModelSpace vk K}
    (c : PresentationChain F V) (hvar : IsSeparatedVariety V) (hinv : F.G.IsCoveredByHomogeneousCharts V) {w η : SeminormPoint vk K} (h : c.IsGaussPoint w η) :
    ∃ R ∈ V, w.HasCenter R ∧ R ≤ η.R ∧ η.R ∈ V ∧ ∃ l, c.IsPresentationWordAt R l ∧ MapsCoeffsInto (expansionOfList l).τ R ∧
      ∀ f ∈ R, IsBoundedOnPolydisc w (fun _ => 1) ((expansionOfList l).τ f) (η.v f) := by
  obtain ⟨R, hR, hcen, hle, hηR, l, hl, heq⟩ := h
  have hkeep : MapsCoeffsInto (expansionOfList l).τ R := hSA.word_keeps l R.zero_mem
    (fun p hp => (hCh.mapsCoeffsInto_of_isMember c hvar hinv hR ((hCh.word_ok c hR hl).1 p hp)).1)
  refine ⟨R, hR, hcen, hle, hηR, l, hl, hkeep, fun f hf => ?_⟩
  have b1 := hWeightedBoundProperties.keeps hcen (fun _ => ⟨zero_le_one, le_rfl⟩) (hkeep f hf)
  exact (hWeightedBoundProperties.gauss_iff b1).1 (le_of_eq (heq f hf).symm)

theorem idealNorm_le_of_eq_coeffSpan (hWeightedBoundProperties : WeightedBoundProperties vk) (hPt : ValuationPointProperties vk) (hV : CommutativeAlgebra.VarietyProperties vk) (hB : CommutativeAlgebra.SpecLocalizationProperties vk) {X : ModelSpace vk K} (hX : IsSeparatedVariety X)
    {w : SeminormPoint vk K} {J Jst : IdealSheaf vk K} (hJ : IsCoherentIdealSheaf X J) (hJst : IsCoherentIdealSheaf X Jst) {R : Subalgebra vk.integer K} (hR : R ∈ X)
    (hc : w.HasCenter R) {σ : Type} (τ : K → MvPowerSeries σ K) (hkeep : MapsCoeffsInto τ R)
    (hbd : ∀ f ∈ R, IsBoundedOnPolydisc w (fun _ => 1) (τ f) (w.v f)) (hst : Jst R = coeffSpan R τ (J R)) :
    idealNorm X Jst w ≤ idealNorm X J w := by
  obtain ⟨A, hA, hRA, hAX⟩ := hV.pt hX hR
  have hAR : A ≤ R := (hB.spec_iff.1 hRA).2.1
  obtain ⟨S, hSf, hSA, ⟨s0, hs0, -⟩, hSeq⟩ := hJ A hA hAX
  obtain ⟨T, hTf, hTA, ⟨t0, ht0, -⟩, hTeq⟩ := hJst A hA hAX
  have hJR := hSeq R hRA
  have hJstR := hTeq R hRA
  have n1 := hPt.norm hX hR hc hSf ⟨s0, hs0⟩ (hSA.trans hAR) hJR
  have n2 := hPt.norm (J := Jst) hX hR hc hTf ⟨t0, ht0⟩ (hTA.trans hAR) hJstR
  obtain ⟨g, hgT, hg⟩ := n2.1
  have hJsubR : J R ⊆ R := by
    rw [hJR]; intro f hf; exact (toFun_le_of_mem_span w hc (hSA.trans hAR) (le_refl (1:ℝ) |>.trans' zero_le_one)
      (fun s hs => (hc.2 s (hAR (hSA hs))).1) f hf).1
  have h0 : 0 ≤ idealNorm X J w := by
    have := n1.2 0 (by rw [hJR]; exact (Submodule.span R S).zero_mem)
    rwa [seminormPoint_toFun_zero] at this
  have hgJ : g ∈ Jst R := by rw [hJstR]; exact Submodule.subset_span hgT
  rw [hst] at hgJ
  rw [hg]
  refine (toFun_le_of_mem_span w hc ?_ h0 ?_ g hgJ).2
  · rintro _ ⟨f, hf, d, rfl⟩; exact hkeep f (hJsubR hf) d
  · rintro _ ⟨f, hf, d, rfl⟩
    have := (hbd f (hJsubR hf)).2 d
    rw [hWeightedBoundProperties.rp_const, one_pow, mul_one] at this
    exact this.trans (n1.2 f hf)

end
end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExistsCellDecomposition
