import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LogChartAlgebra.NormalizedBlowupChartAdjoin
import Desingularization.SemistableReduction.SeriesFamilies.CarrierDefs
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BirationalAlgebra.LogCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u

namespace NormalizedBlowupCharts
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem preservesCoeffs_of_isLogTranslation (hTP : ExistsUniqueTaylorMapAtPoint k) {π : Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (hR : IsPoint R) (c : Desingularization.LogRegularModels.LogCoordinates R (π R))
    (τ : K →ₐ[k] MvPowerSeries (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) K) (h0 : ∀ f, constantCoeff (τ f) = f)
    (hT : IsLogTranslation c 1 τ) : Desingularization.SemistableReduction.BallFamilies.PreservesCoeffs (⇑τ) (R : Set K) := by
  obtain ⟨τ', h0', hT', hk⟩ := (hTP K π R hR c).1 1
  have he : τ = τ' := (hTP K π R hR c).2 τ τ' h0 h0' (fun i => by rw [hT.1 i, hT'.1 i])
    (fun i => by rw [hT.2.1 i, hT'.2.1 i]) (fun i => by rw [hT.2.2 i, hT'.2.2 i])
  subst he
  exact hk R.one_mem

theorem isPoint_and_pull_boundary_of_dominates (hB : SubalgebraSpectrumProperties k) (hN : NormalizedBlowupChartDescription k) {j : ℕ} (F : Desingularization.LogRegularModels.TorusInvariantPair k K j) {I I' : Desingularization.LogRegularModels.IdealSheaf k K} {R S : Subalgebra k K}
    (hI : F.IsAdmissibleIdeal F.X I) (hI' : F.IsAdmissibleIdeal F.X I') (hR : R ∈ Desingularization.LogRegularModels.normalizedBlowup F.X I) (hS : S ∈ Desingularization.LogRegularModels.normalizedBlowup F.X I')
    (hd : Desingularization.LogRegularModels.Dominates S R) :
    IsPoint R ∧ IsPoint S ∧ Desingularization.LogRegularModels.pullback F.X F.π R ⊆ R ∧ Desingularization.LogRegularModels.pullback F.X F.π S ⊆ S ∧
      (∀ f ∈ Desingularization.LogRegularModels.pullback F.X F.π R, f ∈ Desingularization.LogRegularModels.pullback F.X F.π S) ∧ Desingularization.LogRegularModels.pullback F.X F.π S ⊆ Desingularization.LogRegularModels.spanIn S (Desingularization.LogRegularModels.pullback F.X F.π R) := by
  have hX := F.var
  have hW : Desingularization.LogRegularModels.IsNormalVariety (Desingularization.LogRegularModels.normalizedBlowup F.X I) := (hN.var hX hI.1).1
  have hW' : Desingularization.LogRegularModels.IsNormalVariety (Desingularization.LogRegularModels.normalizedBlowup F.X I') := (hN.var hX hI'.1).1
  have hRp := NormalizedBlowupModelProperties.isPoint_of_mem_variety hW hR
  have hSp := NormalizedBlowupModelProperties.isPoint_of_mem_variety hW' hS
  obtain ⟨R0, h0, d0⟩ := exists_dominated_of_mem_normalizedBlowup hR
  have dS0 := dominates_trans hd d0
  have eR := pull_eq_spanIn_of_dominates hB hX h0 (hB.pt hRp).1 d0 F.π
  have eS := pull_eq_spanIn_of_dominates hB hX h0 (hB.pt hSp).1 dS0 F.π
  have hsub : F.π R0 ⊆ R0 := NormalizedBlowupModelProperties.subset_of_isIdealSheaf (NormalizedBlowupModelProperties.isOpenSubspace_self hX) F.idl h0
  refine ⟨hRp, hSp, ?_, ?_, ?_, ?_⟩
  · rw [eR]; exact fun f hf => Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.mem_of_mem_span_of_subset (hsub.trans d0.1) f hf
  · rw [eS]; exact fun f hf => Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.mem_of_mem_span_of_subset (hsub.trans dS0.1) f hf
  · rw [eR, eS]; exact spanIn_subset_spanIn_of_le hd.1 _
  · intro f hf
    rw [eS] at hf
    rw [eR, spanIn_spanIn_of_le hd.1]
    exact hf

theorem exists_logCoord_isReparametrization_of_dominates (hB : SubalgebraSpectrumProperties k) (hN : NormalizedBlowupChartDescription k) (hN2 : NormalizedBlowupProperties k) (hMo : NormalizedBlowupModelProperties k) (hMonomialDivUnitTimesMonomial : MonomialDivisorUnitTimesMonomial k) (hLogBlowupReparam : LogBlowupPointReparametrization k)
    {j : ℕ} (F : Desingularization.LogRegularModels.TorusInvariantPair k K j) {I I' : Desingularization.LogRegularModels.IdealSheaf k K} {R S : Subalgebra k K} (hI : F.IsAdmissibleIdeal F.X I)
    (hI' : F.IsAdmissibleIdeal F.X I') (hR : R ∈ Desingularization.LogRegularModels.normalizedBlowup F.X I) (hS : S ∈ Desingularization.LogRegularModels.normalizedBlowup F.X I') (hd : Desingularization.LogRegularModels.Dominates S R) {T : Set K}
    (hT : T ⊆ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback F.X F.π) R) (hPullbackEqSpan : Desingularization.LogRegularModels.pullback F.X I' R = Desingularization.LogRegularModels.spanIn R T) (C : Desingularization.LogRegularModels.LogCoordinates R (Desingularization.LogRegularModels.pullback F.X F.π R)) :
    ∃ C' : Desingularization.LogRegularModels.LogCoordinates S (Desingularization.LogRegularModels.pullback F.X F.π S), ∀ τ τ', IsTaylorMap (k := k) C.e C.y C.W 1 τ →
      IsTaylorMap (k := k) C'.e C'.y C'.W 1 τ' →
      ∃ cc : (Fin C'.r ⊕ Fin C'.c ⊕ Fin C'.d) → MvPowerSeries (Fin C.r ⊕ Fin C.c ⊕ Fin C.d) K,
        IsReparametrization S cc ∧ ∀ f, τ f = subst cc (τ' f) := by
  obtain ⟨hRp, hSp, hπR, -, hπRS, hπS⟩ := isPoint_and_pull_boundary_of_dominates hB hN F hI hI' hR hS hd
  obtain ⟨T0, hT0, hf, s, hs, -, hsp⟩ :=
    exists_finite_mem_spec_normalizedBlowupChart hB hN hN2 hMo F hI hI' hR hS hd (fun t ht => (hT ht).1) hPullbackEqSpan
  have hmf : ∀ t ∈ T0, ∃ a, a ∈ C.Q ∧ Desingularization.LogRegularModels.IsUnitIn R (t / laurentMonomial C.e a) := fun t ht => by
    obtain ⟨a, ha, hu⟩ := hMonomialDivUnitTimesMonomial K (Desingularization.LogRegularModels.pullback F.X F.π) R hRp C t (hT (hT0 ht)); exact ⟨a, ha, hu⟩
  choose! af haf using hmf
  obtain ⟨q, n, hq, he⟩ := normalizedBlowupChart_eq_normalize_adjoin_laurentMonomial C hf hs af haf
  rw [he] at hsp
  exact hLogBlowupReparam K (Desingularization.LogRegularModels.pullback F.X F.π) R S hRp hSp hπR hπRS hπS C q n hq hsp

theorem coeffSpan_eq_of_isReparametrization (hSA : Desingularization.SemistableReduction.BallFamilies.CoeffSpanProperties k) (hDeformationExtension : Desingularization.SemistableReduction.BallFamilies.DeformationExtensionProperties k) {S : Subalgebra k K} {σ σ' : Type}
    [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] (τ : K → MvPowerSeries σ' K)
    (τ' : K → MvPowerSeries σ K) (cc : σ → MvPowerSeries σ' K) (hcc : IsReparametrization S cc)
    (hf : ∀ f, τ f = subst cc (τ' f)) (X : Set K) : Desingularization.SemistableReduction.BallFamilies.coeffSpan S τ X = Desingularization.SemistableReduction.BallFamilies.coeffSpan S τ' X := by
  obtain ⟨h, hu⟩ := hcc.2
  obtain ⟨c', hc', hinv⟩ := hDeformationExtension.inv cc h.symm hcc.1 hu
  refine Set.Subset.antisymm (hSA.coeffSpan_subst_subset hcc.1 hf) (hSA.coeffSpan_subst_subset hc' fun f => ?_)
  rw [hf, hinv]

theorem coeffSpan_subset_of_preservesCoeffs {R : Subalgebra k K} {σ : Type} (τ : K → MvPowerSeries σ K) (hk : Desingularization.SemistableReduction.BallFamilies.PreservesCoeffs τ (R : Set K))
    {A : Set K} (hA : A ⊆ R) : Desingularization.SemistableReduction.BallFamilies.coeffSpan R τ A ⊆ R := by
  intro g hg
  refine Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.mem_of_mem_span_of_subset ?_ g hg
  rintro x ⟨f, hf, d, rfl⟩
  exact hk f (hA hf) d

end NormalizedBlowupCharts

open Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.NormalizedBlowupCharts in
theorem logBlowupLocalProperties (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) (hG2 : Desingularization.SemistableReduction.BirationalAlgebra.GradingProperties k)
    (hN : Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupChartDescription k) (hN2 : Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupProperties k) (hMo : Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupModelProperties k) (hPt : Desingularization.SemistableReduction.BirationalAlgebra.SeminormPointProperties k)
    (hGC : ExistsLogChartNearPoint k) (hCG : LogChartPointHasLogCoord k) (hCS : LogChartSaturatedExtension k) (hLogChartTaylorExistsUnique : LogChartTaylorExistsUnique k) (hTP : ExistsUniqueTaylorMapAtPoint k)
    (hMonomialDivUnitTimesMonomial : MonomialDivisorUnitTimesMonomial k) (hMonoidMonomialsAreMonomial : MonoidMonomialsAreMonomial k) (hTaylorPreservesMonomialDivisor : TaylorPreservesMonomialDivisor k) (hSA : Desingularization.SemistableReduction.BallFamilies.CoeffSpanProperties k) (hDeformationExtension : Desingularization.SemistableReduction.BallFamilies.DeformationExtensionProperties k)
    (hGs : Desingularization.SemistableReduction.BallFamilies.GaussNormProperties k) (hLogBlowupReparam : LogBlowupPointReparametrization k) (hTC : TaylorMapUniqueUpToReparametrization k) : Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.LogBlowupLocalProperties k := by
  intro K _ _ j F I I' R S hI hI' hR hS hd hgood hmono
  obtain ⟨T, hT, hPullbackEqSpan⟩ := hmono
  obtain ⟨hRp, hSp, -, hπS', -, -⟩ := isPoint_and_pull_boundary_of_dominates hB hN F hI hI' hR hS hd
  have hkey := exists_logCoord_isReparametrization_of_dominates hB hN hN2 hMo hMonomialDivUnitTimesMonomial hLogBlowupReparam F hI hI' hR hS hd hT hPullbackEqSpan
  have tr : ∀ (C : Desingularization.LogRegularModels.LogCoordinates R (Desingularization.LogRegularModels.pullback F.X F.π R)) (τ : K →ₐ[k] MvPowerSeries (Fin C.r ⊕ Fin C.c ⊕ Fin C.d) K),
      (∀ f, constantCoeff (τ f) = f) → IsLogTranslation C 1 τ →
      ∃ (C' : Desingularization.LogRegularModels.LogCoordinates S (Desingularization.LogRegularModels.pullback F.X F.π S)) (τ' : K →ₐ[k] MvPowerSeries (Fin C'.r ⊕ Fin C'.c ⊕ Fin C'.d) K),
        (∀ f, constantCoeff (τ' f) = f) ∧ IsLogTranslation C' 1 τ' ∧ Desingularization.SemistableReduction.BallFamilies.PreservesCoeffs (⇑τ') (S : Set K) ∧
        ∀ X, Desingularization.SemistableReduction.BallFamilies.coeffSpan S (⇑τ) X = Desingularization.SemistableReduction.BallFamilies.coeffSpan S (⇑τ') X := by
    intro C τ h0 hT0
    obtain ⟨C', hC'⟩ := hkey C
    obtain ⟨τ', h0', hT', -⟩ := (hTP K (Desingularization.LogRegularModels.pullback F.X F.π) S hSp C').1 1
    obtain ⟨cc, hcc, hf⟩ := hC' τ τ' ⟨h0, hT0⟩ ⟨h0', hT'⟩
    exact ⟨C', τ', h0', hT', preservesCoeffs_of_isLogTranslation hTP hSp C' τ' h0' hT', coeffSpan_eq_of_isReparametrization hSA hDeformationExtension (⇑τ) (⇑τ') cc hcc hf⟩
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨C⟩ := hgood
    obtain ⟨τ, h0, hT0, -⟩ := (hTP K (Desingularization.LogRegularModels.pullback F.X F.π) R hRp C).1 1
    obtain ⟨C', -⟩ := tr C τ h0 hT0
    exact ⟨C'⟩
  · intro A B hA hM
    obtain ⟨C, τ, h0, hT0, hBe⟩ := hM
    have hBe' : B = Desingularization.SemistableReduction.BallFamilies.coeffSpan R (⇑τ) A := hBe
    obtain ⟨C', τ', h0', hT', hk', hDD⟩ := tr C τ h0 hT0
    refine ⟨C', τ', h0', hT', ?_⟩
    show Desingularization.LogRegularModels.spanIn S B = Desingularization.SemistableReduction.BallFamilies.coeffSpan S (⇑τ') (Desingularization.LogRegularModels.spanIn S A)
    rw [(hSA.coeffSpan_spanIn τ' hk' le_rfl).1, ← hDD, hBe']
    exact spanIn_spanIn_of_le hd.1 _
  · intro w _ hwS A hA t ht
    have hwR : w.HasCenter R := Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.hasCenter_of_dominates hwS hd
    have nS := hGs.isNonarchimedeanMulSeminorm_toFun_of_hasCenter hwS
    have nR := hGs.isNonarchimedeanMulSeminorm_toFun_of_hasCenter hwR
    have hAS : Desingularization.LogRegularModels.spanIn S A ⊆ S := fun f hf => Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.mem_of_mem_span_of_subset (hA.trans hd.1) f hf
    constructor
    · rintro ⟨C, τ, h0, hT0, hbd⟩
      obtain ⟨C', τ', h0', hT', hk', hDD⟩ := tr C τ h0 hT0
      have hk := preservesCoeffs_of_isLogTranslation hTP hRp C τ h0 hT0
      have hR' := (hGs.gaussNorm_le_iff_coeffSpan_le (⇑τ) nR hk hA ht).1 hbd
      refine ⟨C', τ', h0', hT', (hGs.gaussNorm_le_iff_coeffSpan_le (⇑τ') nS hk' hAS ht).2 ?_⟩
      intro g hg
      rw [(hSA.coeffSpan_spanIn τ' hk' le_rfl).1, ← hDD] at hg
      have hg' : g ∈ Desingularization.LogRegularModels.spanIn S (Desingularization.SemistableReduction.BallFamilies.coeffSpan R (⇑τ) A) := by
        rw [show Desingularization.LogRegularModels.spanIn S (Desingularization.SemistableReduction.BallFamilies.coeffSpan R (⇑τ) A) = Desingularization.SemistableReduction.BallFamilies.coeffSpan S (⇑τ) A from spanIn_spanIn_of_le hd.1 _]; exact hg
      exact (hGs.span_le nS ((coeffSpan_subset_of_preservesCoeffs (⇑τ) hk hA).trans hd.1) ht hR').1 g hg'
    · rintro ⟨C2, τ2, h02, hT2, hbd⟩
      obtain ⟨C⟩ := hgood
      obtain ⟨τ, h0, hT0, -⟩ := (hTP K (Desingularization.LogRegularModels.pullback F.X F.π) R hRp C).1 1
      obtain ⟨C', τ', h0', hT', -, hDD⟩ := tr C τ h0 hT0
      have hk := preservesCoeffs_of_isLogTranslation hTP hRp C τ h0 hT0
      have hk2 := preservesCoeffs_of_isLogTranslation hTP hSp C2 τ2 h02 hT2
      obtain ⟨cc, hcc, hf⟩ := hTC K (Desingularization.LogRegularModels.pullback F.X F.π) S hSp hπS' C' C2 τ' τ2 ⟨h0', hT'⟩ ⟨h02, hT2⟩
      have h2 := (hGs.gaussNorm_le_iff_coeffSpan_le (⇑τ2) nS hk2 hAS ht).1 hbd
      refine ⟨C, τ, h0, hT0, (hGs.gaussNorm_le_iff_coeffSpan_le (⇑τ) nR hk hA ht).2 ?_⟩
      intro g hg
      apply h2
      have g1 : g ∈ Desingularization.SemistableReduction.BallFamilies.coeffSpan S (⇑τ) A := spanIn_subset_spanIn_of_le hd.1 _ hg
      rw [hDD] at g1
      exact hSA.coeffSpan_mono Submodule.subset_span (hSA.coeffSpan_subst_subset hcc.1 hf g1)

end Desingularization.SemistableReduction.BirationalAlgebra.LogCharts
