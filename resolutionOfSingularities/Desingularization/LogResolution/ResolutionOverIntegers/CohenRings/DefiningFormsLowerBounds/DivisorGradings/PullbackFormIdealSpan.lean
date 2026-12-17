import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.PullbackFormIdeal
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.AmbientChart end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.AmbientChart
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.PullbackFormIdeal
open Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.AmbientChart
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
universe u

section
variable {Λ : Type u} [CommRing Λ] {p e m : ℕ} {t : Fin m → Λ} {S : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.EmbeddedPointData Λ p e t} {j : ℕ}
  {H : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BundledBoundaryVariety Λ p t j}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.PullbackFormIdeal.residueMap_mem_span_formQuotientByCoordinatePow (ym : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.EquivariantMapToProductAffineSpace S H) {d : ℕ} {P : MvPolynomial (Fin (S.N + 1)) Λ} (hP : P.IsHomogeneous d)
    {R : Subalgebra Λ H.K} {a : Fin (S.N + 1)}
    (hya : ∀ i, ∃ y : ym.η, (y : S.KY) = S.s i / S.s a ∧ ym.ρ y ∈ R)
    {RY : Subalgebra Λ S.KY} (hle : RY ≤ ym.η) (hmap : ∀ y : ym.η, (y : S.KY) ∈ RY → ym.ρ y ∈ R) :
    ∀ w ∈ Submodule.span RY {g | ∃ c, (∀ b, S.s b / S.s c ∈ RY) ∧ g = MvPolynomial.aeval S.s P / S.s c ^ d},
      ∃ hw : w ∈ ym.η, ym.ρ ⟨w, hw⟩ ∈ Submodule.span R {ym.ρ (formQuotientByCoordinatePow ym hP a (ratio_mem_domain ym hya))} := by
  intro w hw
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨c, hc, rfl⟩ := hw
    have hcη : ∀ i, S.s i / S.s c ∈ ym.η := fun i => hle (hc i)
    refine ⟨hle (aeval_div_pow_mem_of_forall_div_mem hP S.s c RY hc), ?_⟩
    have e := dehomogenize_eq_ratio_pow_mul ym hP hcη (ratio_mem_domain ym hya)
    have e' : (⟨MvPolynomial.aeval S.s P / S.s c ^ d, hle (aeval_div_pow_mem_of_forall_div_mem hP S.s c RY hc)⟩ : ym.η) = formQuotientByCoordinatePow ym hP c hcη := rfl
    rw [e', e, map_mul, map_pow]
    exact Submodule.smul_mem _ (⟨_, pow_mem (hmap ⟨S.s a / S.s c, hcη a⟩ (hc a)) d⟩ : R) (Submodule.mem_span_singleton_self _)
  | zero =>
    refine ⟨zero_mem _, ?_⟩
    have : (⟨0, zero_mem _⟩ : ym.η) = 0 := rfl
    rw [this, map_zero]; exact zero_mem _
  | add x y _ _ hx hy =>
    obtain ⟨h1, i1⟩ := hx; obtain ⟨h2, i2⟩ := hy
    refine ⟨add_mem h1 h2, ?_⟩
    have : (⟨x + y, add_mem h1 h2⟩ : ym.η) = ⟨x, h1⟩ + ⟨y, h2⟩ := rfl
    rw [this, map_add]; exact add_mem i1 i2
  | smul r x _ hx =>
    obtain ⟨h1, i1⟩ := hx
    have hr : (r : S.KY) ∈ ym.η := hle r.2
    refine ⟨mul_mem hr h1, ?_⟩
    have : (⟨r • x, mul_mem hr h1⟩ : ym.η) = ⟨r, hr⟩ * ⟨x, h1⟩ := rfl
    rw [this, map_mul]
    exact Submodule.smul_mem _ (⟨_, hmap ⟨r, hr⟩ r.2⟩ : R) i1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.PullbackFormIdeal.pullbackFormIdeal_eq_span_dehomogenize (ym : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.EquivariantMapToProductAffineSpace S H) {d : ℕ} {P : MvPolynomial (Fin (S.N + 1)) Λ} (hP : P.IsHomogeneous d)
    {R : Subalgebra Λ H.K} (hR : R ∈ H.F.X) {a : Fin (S.N + 1)}
    (hya : ∀ i, ∃ y : ym.η, (y : S.KY) = S.s i / S.s a ∧ ym.ρ y ∈ R) :
    pullbackFormIdeal ym d P R = spanIn R {ym.ρ (formQuotientByCoordinatePow ym hP a (ratio_mem_domain ym hya))} := by
  apply Set.Subset.antisymm
  · show ((Submodule.span R _ : Submodule R H.K) : Set H.K) ⊆ _
    refine Submodule.span_le.2 ?_
    rintro z ⟨x, RY, _, hle, hx, hmap, rfl⟩
    obtain ⟨hw, hin⟩ := residueMap_mem_span_formQuotientByCoordinatePow ym hP hya hle hmap (x : S.KY) hx
    exact hin
  · show ((Submodule.span R _ : Submodule R H.K) : Set H.K) ⊆ ((Submodule.span R _ : Submodule R H.K) : Set H.K)
    refine Submodule.span_le.2 ?_
    rintro z rfl
    obtain ⟨RY, hRY, hle, hb, hmap⟩ := exists_mem_chart_of_ratio_mem ym hR hya
    exact Submodule.subset_span ⟨_, RY, hRY, hle, Submodule.subset_span ⟨a, hb, rfl⟩, hmap, rfl⟩

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.PullbackFormIdeal
