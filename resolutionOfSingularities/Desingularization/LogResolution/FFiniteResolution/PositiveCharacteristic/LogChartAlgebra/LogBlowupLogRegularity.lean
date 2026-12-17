import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.NormalizedBlowupChartAdjoin
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.GaussNormAndCarriers
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

namespace NormalizedBlowupCharts
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem preserves_of_isLogTaylorTranslation (hTP : TaylorMapExistsUniqueAtPoint k) {π : IdealSheaf k K} {R : Subalgebra k K} (hR : IsPoint R) (c : LogCoordinates R (π R))
    (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) K) (h0 : ∀ f, constantCoeff (τ f) = f)
    (hT : IsLogTaylorTranslation c 1 τ) : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.Preserves (⇑τ) (R : Set K) := by
  obtain ⟨τ', h0', hT', hk⟩ := (hTP K π R hR c).1 1
  have he : τ = τ' := (hTP K π R hR c).2 τ τ' h0 h0' (fun i => by rw [hT.1 i, hT'.1 i])
    (fun i => by rw [hT.2.1 i, hT'.2.1 i]) (fun i => by rw [hT.2.2 i, hT'.2.2 i])
  subst he
  exact hk R.one_mem

theorem isPoint_and_pullback_boundaryIdeal_of_dominates (hB : SubalgebraSpecProperties k) (hN : NormalizedBlowupProperties k) {j : ℕ} (F : TorusVarietyWithBoundary k K j) {I I' : IdealSheaf k K} {R S : Subalgebra k K}
    (hI : F.IsAdmissibleIdeal F.X I) (hI' : F.IsAdmissibleIdeal F.X I') (hR : R ∈ normalizedBlowup F.X I) (hS : S ∈ normalizedBlowup F.X I')
    (hd : Dominates S R) :
    IsPoint R ∧ IsPoint S ∧ pullback F.X F.π R ⊆ R ∧ pullback F.X F.π S ⊆ S ∧
      (∀ f ∈ pullback F.X F.π R, f ∈ pullback F.X F.π S) ∧ pullback F.X F.π S ⊆ spanIn S (pullback F.X F.π R) := by
  have hX := F.var
  have hW : IsNormalSeparatedVariety (normalizedBlowup F.X I) := (hN.var hX hI.1).1
  have hW' : IsNormalSeparatedVariety (normalizedBlowup F.X I') := (hN.var hX hI'.1).1
  have hRp := ModelProperties.isPoint_of_mem hW hR
  have hSp := ModelProperties.isPoint_of_mem hW' hS
  obtain ⟨R0, h0, d0⟩ := exists_dominates_of_mem_normalizedBlowup hR
  have dS0 := dominates_trans hd d0
  have eR := pullback_eq_spanIn_of_dominates hB hX h0 (hB.pt hRp).1 d0 F.π
  have eS := pullback_eq_spanIn_of_dominates hB hX h0 (hB.pt hSp).1 dS0 F.π
  have hsub : F.π R0 ⊆ R0 := ModelProperties.apply_subset_of_mem (ModelProperties.isOpenIn_self hX) F.idl h0
  refine ⟨hRp, hSp, ?_, ?_, ?_, ?_⟩
  · rw [eR]; exact fun f hf => Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates.mem_of_mem_span_of_subset (hsub.trans d0.1) f hf
  · rw [eS]; exact fun f hf => Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates.mem_of_mem_span_of_subset (hsub.trans dS0.1) f hf
  · rw [eR, eS]; exact spanIn_subset_spanIn_of_le hd.1 _
  · intro f hf
    rw [eS] at hf
    rw [eR, spanIn_spanIn_of_le hd.1]
    exact hf

theorem exists_logCoordinates_isReparametrization_of_dominates (hB : SubalgebraSpecProperties k) (hN : NormalizedBlowupProperties k) (hN2 : NormalizedBlowupUniversalProperties k) (hMo : ModelProperties k) (hMonomialDivisorEqUnitMulMonomial : MonomialDivisorEqUnitMulMonomial k) (hLogBlowupPointHasLogCoord : LogBlowupPointHasLogCoord k)
    {j : ℕ} (F : TorusVarietyWithBoundary k K j) {I I' : IdealSheaf k K} {R S : Subalgebra k K} (hI : F.IsAdmissibleIdeal F.X I)
    (hI' : F.IsAdmissibleIdeal F.X I') (hR : R ∈ normalizedBlowup F.X I) (hS : S ∈ normalizedBlowup F.X I') (hd : Dominates S R) {T : Set K}
    (hT : T ⊆ monomials (pullback F.X F.π) R) (hPullbackEqSpan : pullback F.X I' R = spanIn R T) (C : LogCoordinates R (pullback F.X F.π R)) :
    ∃ C' : LogCoordinates S (pullback F.X F.π S), ∀ τ τ', IsTaylorMap (k := k) C.e C.y C.W 1 τ →
      IsTaylorMap (k := k) C'.e C'.y C'.W 1 τ' →
      ∃ cc : (Fin C'.r ⊕ Fin C'.c ⊕ Fin C'.d) → MvPowerSeries (Fin C.r ⊕ Fin C.c ⊕ Fin C.d) K,
        IsReparametrization S cc ∧ ∀ f, τ f = subst cc (τ' f) := by
  obtain ⟨hRp, hSp, hπR, -, hπRS, hπS⟩ := isPoint_and_pullback_boundaryIdeal_of_dominates hB hN F hI hI' hR hS hd
  obtain ⟨T0, hT0, hf, s, hs, -, hsp⟩ :=
    exists_finite_mem_spec_normalizedBlowupChart hB hN hN2 hMo F hI hI' hR hS hd (fun t ht => (hT ht).1) hPullbackEqSpan
  have hmf : ∀ t ∈ T0, ∃ a, a ∈ C.Q ∧ IsUnitIn R (t / laurentMonomial C.e a) := fun t ht => by
    obtain ⟨a, ha, hu⟩ := hMonomialDivisorEqUnitMulMonomial K (pullback F.X F.π) R hRp C t (hT (hT0 ht)); exact ⟨a, ha, hu⟩
  choose! af haf using hmf
  obtain ⟨q, n, hq, he⟩ := normalizedBlowupChart_eq_normalization_adjoin C hf hs af haf
  rw [he] at hsp
  exact hLogBlowupPointHasLogCoord K (pullback F.X F.π) R S hRp hSp hπR hπRS hπS C q n hq hsp

theorem coeffSpan_eq_of_isReparametrization (hSA : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.PowerSeriesMapProperties k) (hPowerSeriesHomExtensionLaws : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.PowerSeriesHomExtensionLaws k) {S : Subalgebra k K} {σ σ' : Type}
    [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] (τ : K → MvPowerSeries σ' K)
    (τ' : K → MvPowerSeries σ K) (cc : σ → MvPowerSeries σ' K) (hcc : IsReparametrization S cc)
    (hf : ∀ f, τ f = subst cc (τ' f)) (X : Set K) : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.coeffSpan S τ X = Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.coeffSpan S τ' X := by
  obtain ⟨h, hu⟩ := hcc.2
  obtain ⟨c', hc', hinv⟩ := hPowerSeriesHomExtensionLaws.inv cc h.symm hcc.1 hu
  refine Set.Subset.antisymm (hSA.coeffSpan_subst_subset hcc.1 hf) (hSA.coeffSpan_subst_subset hc' fun f => ?_)
  rw [hf, hinv]

theorem coeffSpan_subset {R : Subalgebra k K} {σ : Type} (τ : K → MvPowerSeries σ K) (hk : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.Preserves τ (R : Set K))
    {A : Set K} (hA : A ⊆ R) : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.coeffSpan R τ A ⊆ R := by
  intro g hg
  refine Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates.mem_of_mem_span_of_subset ?_ g hg
  rintro x ⟨f, hf, d, rfl⟩
  exact hk f (hA hf) d

end NormalizedBlowupCharts

open Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.NormalizedBlowupCharts in
theorem logBlowupPreservesLogRegular (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (hB : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.SubalgebraSpecProperties k) (hG2 : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.GradedSubalgebraProperties k)
    (hN : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.NormalizedBlowupProperties k) (hN2 : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.NormalizedBlowupUniversalProperties k) (hMo : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ModelProperties k) (hPt : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ValuativePointProperties k)
    (hGC : LogChartOnBasicOpen k) (hCG : LogChartPointHasLogCoord k) (hCS : LogChartSaturatedBaseChange k) (hLogChartTaylorExistsUnique : LogChartTaylorMapExistsUnique k) (hTP : TaylorMapExistsUniqueAtPoint k)
    (hMonomialDivisorEqUnitMulMonomial : MonomialDivisorEqUnitMulMonomial k) (hMonomialsMemMono : MonomialsMemMono k) (hTaylorMapPreservesMonomialDivisors : TaylorMapPreservesMonomialDivisors k) (hSA : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.PowerSeriesMapProperties k) (hPowerSeriesHomExtensionLaws : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.PowerSeriesHomExtensionLaws k)
    (hGs : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.GaussNormProperties k) (hLogBlowupPointHasLogCoord : LogBlowupPointHasLogCoord k) (hTC : TaylorMapsDifferByReparam k) : Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates.LogBlowupPreservesLogRegular k := by
  intro K _ _ j F I I' R S hI hI' hR hS hd hgood hmono
  obtain ⟨T, hT, hPullbackEqSpan⟩ := hmono
  obtain ⟨hRp, hSp, -, hπS', -, -⟩ := isPoint_and_pullback_boundaryIdeal_of_dominates hB hN F hI hI' hR hS hd
  have hkey := exists_logCoordinates_isReparametrization_of_dominates hB hN hN2 hMo hMonomialDivisorEqUnitMulMonomial hLogBlowupPointHasLogCoord F hI hI' hR hS hd hT hPullbackEqSpan
  have tr : ∀ (C : LogCoordinates R (pullback F.X F.π R)) (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin C.r ⊕ Fin C.c ⊕ Fin C.d) K),
      (∀ f, constantCoeff (τ f) = f) → IsLogTaylorTranslation C 1 τ →
      ∃ (C' : LogCoordinates S (pullback F.X F.π S)) (τ' : K →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin C'.r ⊕ Fin C'.c ⊕ Fin C'.d) K),
        (∀ f, constantCoeff (τ' f) = f) ∧ IsLogTaylorTranslation C' 1 τ' ∧ Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.Preserves (⇑τ') (S : Set K) ∧
        ∀ X, Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.coeffSpan S (⇑τ) X = Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.coeffSpan S (⇑τ') X := by
    intro C τ h0 hT0
    obtain ⟨C', hC'⟩ := hkey C
    obtain ⟨τ', h0', hT', -⟩ := (hTP K (pullback F.X F.π) S hSp C').1 1
    obtain ⟨cc, hcc, hf⟩ := hC' τ τ' ⟨h0, hT0⟩ ⟨h0', hT'⟩
    exact ⟨C', τ', h0', hT', preserves_of_isLogTaylorTranslation hTP hSp C' τ' h0' hT', coeffSpan_eq_of_isReparametrization hSA hPowerSeriesHomExtensionLaws (⇑τ) (⇑τ') cc hcc hf⟩
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨C⟩ := hgood
    obtain ⟨τ, h0, hT0, -⟩ := (hTP K (pullback F.X F.π) R hRp C).1 1
    obtain ⟨C', -⟩ := tr C τ h0 hT0
    exact ⟨C'⟩
  · intro A B hA hM
    obtain ⟨C, τ, h0, hT0, hBe⟩ := hM
    have hBe' : B = Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.coeffSpan R (⇑τ) A := hBe
    obtain ⟨C', τ', h0', hT', hk', hDD⟩ := tr C τ h0 hT0
    refine ⟨C', τ', h0', hT', ?_⟩
    show spanIn S B = Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.coeffSpan S (⇑τ') (spanIn S A)
    rw [(hSA.coeffSpan_spanIn τ' hk' le_rfl).1, ← hDD, hBe']
    exact spanIn_spanIn_of_le hd.1 _
  · intro w _ hwS A hA t ht
    have hwR : w.HasCenterOn R := Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates.hasCenter_of_dominates hwS hd
    have nS := hGs.isNonarchimedeanMulSeminorm_of_hasCenter hwS
    have nR := hGs.isNonarchimedeanMulSeminorm_of_hasCenter hwR
    have hAS : spanIn S A ⊆ S := fun f hf => Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates.mem_of_mem_span_of_subset (hA.trans hd.1) f hf
    constructor
    · rintro ⟨C, τ, h0, hT0, hbd⟩
      obtain ⟨C', τ', h0', hT', hk', hDD⟩ := tr C τ h0 hT0
      have hk := preserves_of_isLogTaylorTranslation hTP hRp C τ h0 hT0
      have hR' := (hGs.gaussNorm_le_iff_coeffSpan_le (⇑τ) nR hk hA ht).1 hbd
      refine ⟨C', τ', h0', hT', (hGs.gaussNorm_le_iff_coeffSpan_le (⇑τ') nS hk' hAS ht).2 ?_⟩
      intro g hg
      rw [(hSA.coeffSpan_spanIn τ' hk' le_rfl).1, ← hDD] at hg
      have hg' : g ∈ spanIn S (Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.coeffSpan R (⇑τ) A) := by
        rw [show spanIn S (Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.coeffSpan R (⇑τ) A) = Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.coeffSpan S (⇑τ) A from spanIn_spanIn_of_le hd.1 _]; exact hg
      exact (hGs.span_le nS ((coeffSpan_subset (⇑τ) hk hA).trans hd.1) ht hR').1 g hg'
    · rintro ⟨C2, τ2, h02, hT2, hbd⟩
      obtain ⟨C⟩ := hgood
      obtain ⟨τ, h0, hT0, -⟩ := (hTP K (pullback F.X F.π) R hRp C).1 1
      obtain ⟨C', τ', h0', hT', -, hDD⟩ := tr C τ h0 hT0
      have hk := preserves_of_isLogTaylorTranslation hTP hRp C τ h0 hT0
      have hk2 := preserves_of_isLogTaylorTranslation hTP hSp C2 τ2 h02 hT2
      obtain ⟨cc, hcc, hf⟩ := hTC K (pullback F.X F.π) S hSp hπS' C' C2 τ' τ2 ⟨h0', hT'⟩ ⟨h02, hT2⟩
      have h2 := (hGs.gaussNorm_le_iff_coeffSpan_le (⇑τ2) nS hk2 hAS ht).1 hbd
      refine ⟨C, τ, h0, hT0, (hGs.gaussNorm_le_iff_coeffSpan_le (⇑τ) nR hk hA ht).2 ?_⟩
      intro g hg
      apply h2
      have g1 : g ∈ Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.coeffSpan S (⇑τ) A := spanIn_subset_spanIn_of_le hd.1 _ hg
      rw [hDD] at g1
      exact hSA.coeffSpan_mono Submodule.subset_span (hSA.coeffSpan_subst_subset hcc.1 hf g1)

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts
