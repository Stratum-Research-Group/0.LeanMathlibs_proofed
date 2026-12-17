import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.StandardChartRatio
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

abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.PullbackFormIdeal.pullbackFormIdeal (ym : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.EquivariantMapToProductAffineSpace S H) (d : ℕ) (P : MvPolynomial (Fin (S.N + 1)) Λ) : IdealSheaf Λ H.K :=
  pullbackAlong S.FY.X ym.η ym.ρ (formIdeal S.s d P)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.PullbackFormIdeal.ratio_mem_domain (ym : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.EquivariantMapToProductAffineSpace S H) {R : Subalgebra Λ H.K} {a : Fin (S.N + 1)}
    (hya : ∀ i, ∃ y : ym.η, (y : S.KY) = S.s i / S.s a ∧ ym.ρ y ∈ R) : ∀ i, S.s i / S.s a ∈ ym.η := by
  intro i
  obtain ⟨y, hy, _⟩ := hya i
  rw [← hy]
  exact y.2

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.PullbackFormIdeal.formQuotientByCoordinatePow (ym : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.EquivariantMapToProductAffineSpace S H) {d : ℕ} {P : MvPolynomial (Fin (S.N + 1)) Λ} (hP : P.IsHomogeneous d) (a : Fin (S.N + 1))
    (ha : ∀ i, S.s i / S.s a ∈ ym.η) : ym.η :=
  ⟨MvPolynomial.aeval S.s P / S.s a ^ d, aeval_div_pow_mem_of_forall_div_mem hP S.s a ym.η ha⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.PullbackFormIdeal.dehomogenize_eq_ratio_pow_mul (ym : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.EquivariantMapToProductAffineSpace S H) {d : ℕ} {P : MvPolynomial (Fin (S.N + 1)) Λ} (hP : P.IsHomogeneous d)
    {a c : Fin (S.N + 1)} (ha : ∀ i, S.s i / S.s a ∈ ym.η) (hc : ∀ i, S.s i / S.s c ∈ ym.η) :
    formQuotientByCoordinatePow ym hP a ha = (⟨S.s c / S.s a, ha c⟩ : ym.η) ^ d * formQuotientByCoordinatePow ym hP c hc := by
  apply Subtype.ext
  simp only [formQuotientByCoordinatePow, SubmonoidClass.coe_pow, Subalgebra.coe_mul]
  rw [div_pow, div_mul_div_comm, mul_comm (S.s a ^ d) (S.s c ^ d),
    mul_div_mul_left _ _ (pow_ne_zero d (s_ne_zero S c))]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.PullbackFormIdeal.map_ratio_ne_zero (ym : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.EquivariantMapToProductAffineSpace S H) {a c : Fin (S.N + 1)} (ha : ∀ i, S.s i / S.s a ∈ ym.η)
    (hc : ∀ i, S.s i / S.s c ∈ ym.η) : ym.ρ ⟨S.s c / S.s a, ha c⟩ ≠ 0 := by
  have h1 : (⟨S.s c / S.s a, ha c⟩ : ym.η) * ⟨S.s a / S.s c, hc a⟩ = 1 := by
    apply Subtype.ext
    simp only [Subalgebra.coe_mul, Subalgebra.coe_one]
    field_simp [s_ne_zero S a, s_ne_zero S c]
  have h2 : ym.ρ ⟨S.s c / S.s a, ha c⟩ * ym.ρ ⟨S.s a / S.s c, hc a⟩ = 1 := by
    rw [← map_mul, h1, map_one]
  exact left_ne_zero_of_mul_eq_one h2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.PullbackFormIdeal.map_dehomogenize_ne_zero (ym : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.EquivariantMapToProductAffineSpace S H) {d : ℕ} {P : MvPolynomial (Fin (S.N + 1)) Λ} (hP : P.IsHomogeneous d)
    {a a0 : Fin (S.N + 1)} (ha : ∀ i, S.s i / S.s a ∈ ym.η) (ha0 : ∀ i, S.s i / S.s a0 ∈ ym.η)
    (y0 : ym.η) (hy0 : (y0 : S.KY) = MvPolynomial.aeval S.s P / S.s a0 ^ d) (hne : ym.ρ y0 ≠ 0) :
    ym.ρ (formQuotientByCoordinatePow ym hP a ha) ≠ 0 := by
  have e : y0 = formQuotientByCoordinatePow ym hP a0 ha0 := Subtype.ext hy0
  rw [dehomogenize_eq_ratio_pow_mul ym hP ha ha0, map_mul, map_pow, ← e]
  exact mul_ne_zero (pow_ne_zero _ (map_ratio_ne_zero ym ha ha0)) hne

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.PullbackFormIdeal.map_dehomogenize_mem (ym : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.EquivariantMapToProductAffineSpace S H) {d : ℕ} {P : MvPolynomial (Fin (S.N + 1)) Λ} (hP : P.IsHomogeneous d)
    {R : Subalgebra Λ H.K} {a : Fin (S.N + 1)}
    (hya : ∀ i, ∃ y : ym.η, (y : S.KY) = S.s i / S.s a ∧ ym.ρ y ∈ R) :
    ym.ρ (formQuotientByCoordinatePow ym hP a (ratio_mem_domain ym hya)) ∈ R := by
  set t : Fin (S.N + 1) → ym.η := fun i => ⟨S.s i / S.s a, ratio_mem_domain ym hya i⟩
  have e : formQuotientByCoordinatePow ym hP a (ratio_mem_domain ym hya) = MvPolynomial.aeval t P := by
    apply Subtype.ext
    have h := DFunLike.congr_fun (MvPolynomial.comp_aeval (R := Λ) t ym.η.val) P
    simp only [AlgHom.comp_apply] at h
    show _ = ym.η.val _
    rw [h]
    exact aeval_div_pow_eq_aeval_div hP S.s a
  rw [e]
  have h := DFunLike.congr_fun (MvPolynomial.comp_aeval (R := Λ) t ym.ρ) P
  simp only [AlgHom.comp_apply] at h
  rw [h]
  refine aeval_mem_of_forall_mem R _ (fun i => ?_) P
  obtain ⟨y, hy, hyR⟩ := hya i
  have : y = t i := Subtype.ext hy
  rw [← this]
  exact hyR

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.PullbackFormIdeal
