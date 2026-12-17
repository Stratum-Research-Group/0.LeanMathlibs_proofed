import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.UntiltIdealNormGenerators
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ClosedUnitBallRing
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SchwarzLemma
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MoveSeminorm
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartSchwarzLemma (map_mem_spanIn_image_of_le_comapBase)
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IdealOfSpan (pullToExtension_subset)
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → k}

theorem seminorm_le_of_mem_spanIn (P : UntiltPoint V k K' t) {R : Subalgebra k K'} (hR : IsCenter P R) {T : Set K'} (hT : T ⊆ P.R)
    {M : ℝ} (hM : 0 ≤ M) (hTM : ∀ t ∈ T, P.seminorm t ≤ M) : ∀ x ∈ spanIn R T, x ∈ P.R ∧ P.seminorm x ≤ M := by
  have hCy := ChartDistanceProperties.untiltFieldIsValued V
  intro x hx
  change x ∈ Submodule.span R T at hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact ⟨hT hx, hTM x hx⟩
  | zero => exact ⟨P.R.zero_mem, by rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MoveSeminorm.seminorm_zero hCy]; exact hM⟩
  | add x y _ _ hx hy =>
      exact ⟨P.R.add_mem hx.1 hy.1, (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MoveSeminorm.seminorm_add_le_max hCy P hx.1 hy.1).trans (max_le hx.2 hy.2)⟩
  | smul a x _ hx =>
      have ha : (a : K') ∈ P.R := hR.1 a.2
      rw [Subalgebra.smul_def, smul_eq_mul]
      refine ⟨P.R.mul_mem ha hx.1, ?_⟩
      rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MoveSeminorm.seminorm_mul hCy P ha hx.1]
      calc P.seminorm a * P.seminorm x ≤ 1 * M := mul_le_mul (hR.2 _ a.2).1 hx.2 (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MoveSeminorm.seminorm_nonneg P x) zero_le_one
        _ = M := one_mul M

variable [FaithfulSMul k K]

theorem pullToExtension_subset_spanIn_image (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hVr : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties k) {X : PointSpace k K} (hX : IsNormalVariety X)
    {J : IdealSheaf k K} {A : Subalgebra k K} (hAX : spec A ⊆ X) {S₀ : Set K}
    (hgen : ∀ R ∈ spec A, J R = spanIn R S₀) {P : UntiltPoint V k K' t}
    (hA : ∀ a ∈ A, algebraMap K K' a ∈ P.R ∧ P.seminorm (algebraMap K K' a) ≤ 1)
    {R₁ : Subalgebra k K'} (hR₁ : IsCenter P R₁) :
    pullToExtension X J R₁ ⊆ spanIn R₁ ((algebraMap K K') '' S₀) := by
  unfold pullToExtension spanIn
  intro f hf
  refine (Submodule.span_le.2 ?_) hf
  rintro _ ⟨g, ⟨R₀, hR₀, hd, hg⟩, rfl⟩
  have hR₀A := center_mem_spec_of_dominates hB hVr hX hAX hA hR₁ hR₀ hd
  rw [hgen R₀ hR₀A] at hg
  exact map_mem_spanIn_image_of_le_comapBase hd.1 g hg

theorem untiltIdealNorm_pullToExtension_le (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hVr : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties k) {X : PointSpace k K} (hX : IsNormalVariety X)
    {J : IdealSheaf k K} {A : Subalgebra k K} (hAX : spec A ⊆ X) {S₀ : Set K} (hS₀ : S₀ ⊆ A)
    (hgen : ∀ R ∈ spec A, J R = spanIn R S₀) (W : PointSpace k K') {P : UntiltPoint V k K' t}
    (hA : ∀ a ∈ A, algebraMap K K' a ∈ P.R ∧ P.seminorm (algebraMap K K' a) ≤ 1)
    {M : ℝ} (hM : 0 ≤ M) (hSeminormBound : ∀ h ∈ S₀, P.seminorm (algebraMap K K' h) ≤ M) :
    untiltIdealNorm W (pullToExtension X J) P ≤ M := by
  unfold untiltIdealNorm
  apply Real.sSup_le _ hM
  rintro t ⟨R₁, -, hR₁, f, hf, rfl⟩
  have hT : (algebraMap K K') '' S₀ ⊆ P.R := by
    rintro _ ⟨h, hh, rfl⟩; exact (hA h (hS₀ hh)).1
  exact (seminorm_le_of_mem_spanIn P hR₁ hT hM (by rintro _ ⟨h, hh, rfl⟩; exact hSeminormBound h hh) f
    (pullToExtension_subset_spanIn_image hB hVr hX hAX hgen hA hR₁ hf)).2

theorem seminorm_le_untiltIdealNorm_pullToExtension (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hVr : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties k) {X : PointSpace k K} (hX : IsNormalVariety X)
    {J : IdealSheaf k K} (hJ : IsCoherentIdeal X J) {A : Subalgebra k K} (hAX : spec A ⊆ X) {S₀ : Set K}
    (hgen : ∀ R ∈ spec A, J R = spanIn R S₀) {W : PointSpace k K'} {P : UntiltPoint V k K' t}
    (hA : ∀ a ∈ A, algebraMap K K' a ∈ P.R ∧ P.seminorm (algebraMap K K' a) ≤ 1)
    {R₁ : Subalgebra k K'} (hR₁W : R₁ ∈ W) (hR₁ : IsCenter P R₁) {R₀ : Subalgebra k K} (hR₀ : R₀ ∈ X)
    (hd : Dominates (comapBase (K := K) R₁) R₀) {h : K} (hh : h ∈ S₀) :
    P.seminorm (algebraMap K K' h) ≤ untiltIdealNorm W (pullToExtension X J) P := by
  have hR₀A := center_mem_spec_of_dominates hB hVr hX hAX hA hR₁ hR₀ hd
  have hJh : h ∈ J R₀ := by rw [hgen R₀ hR₀A]; exact Submodule.subset_span hh
  have hmem : algebraMap K K' h ∈ pullToExtension X J R₁ := Submodule.subset_span ⟨h, ⟨R₀, hR₀, hd, hJh⟩, rfl⟩
  unfold untiltIdealNorm
  refine le_csSup ⟨1, ?_⟩ ⟨R₁, hR₁W, hR₁, _, hmem, rfl⟩
  rintro t ⟨R, -, hc, f, hf, rfl⟩
  exact (hc.2 f (pullToExtension_subset hX hJ R hf)).1

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SchwarzLemma
