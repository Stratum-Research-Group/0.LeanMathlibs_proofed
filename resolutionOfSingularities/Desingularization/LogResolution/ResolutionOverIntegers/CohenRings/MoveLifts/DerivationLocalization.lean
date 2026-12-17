import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.MixedCoordsLinearTerms
open MvPowerSeries

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.LogCoordinateJacobian

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem derivation_mem_localizationAt {R : Type*} [CommRing R] [Algebra R K] {A : Subalgebra k K} {P : Ideal A} (D : Derivation R K K)
    (hA : ∀ a ∈ A, D a ∈ A) :
    ∀ f ∈ localizationAt A P, D f ∈ localizationAt A P := by
  intro f hf
  have hAle : ∀ a ∈ A, a ∈ localizationAt A P := fun a ha => Algebra.subset_adjoin (Or.inl ha)
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | ⟨b, hb, rfl⟩
    · exact hAle _ (hA x hx)
    · have hb0 : (b : K) ≠ 0 := fun h => hb (by
        have : b = 0 := Subtype.ext h
        rw [this]; exact P.zero_mem)
      have hinv : (b : K)⁻¹ ∈ localizationAt A P := Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)
      have hbb : (b : K) * (b : K)⁻¹ = 1 := mul_inv_cancel₀ hb0
      have h1 := D.leibniz (b : K) (b : K)⁻¹
      rw [hbb, D.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at h1
      have : D ((b : K)⁻¹) = -(D b) * (b : K)⁻¹ * (b : K)⁻¹ := by
        linear_combination (-(b : K)⁻¹) * h1 - D ((b : K)⁻¹) * hbb
      rw [this]
      exact mul_mem (mul_mem (neg_mem (hAle _ (hA b b.2))) hinv) hinv
  | algebraMap r => exact hAle _ (hA _ (A.algebraMap_mem r))
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul x y hx' hy' hx hy =>
    rw [D.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hx' hy) (mul_mem hy' hx)

theorem linearCoeffDerivation_mem_of_isGradedSubalgebra {j : ℕ} {G : TorusGrading k K j} {tor : LocalPresentation k K} (ht : IsTorusPresentation G tor) (v : Fin tor.N)
    {A : Subalgebra k K} (hinv : G.IsGradedSubalgebra A) : ∀ a ∈ A, linearCoeffDerivation tor.τ tor.id0 v a ∈ A := by
  obtain ⟨_, _, h, _⟩ := id ht
  intro a ha
  have ha' : a ∈ ⨆ l, G.pc l ⊓ Subalgebra.toSubmodule A := hinv ha
  refine Submodule.iSup_induction _ (motive := fun x => linearCoeffDerivation tor.τ tor.id0 v x ∈ A) ha' ?_ ?_ ?_
  · intro l x hx
    rw [linearCoeffDerivation_of_mem_component ht h v hx.1]
    exact mul_mem (intCast_mem A _) hx.2
  · rw [map_zero]; exact zero_mem _
  · intro x y hx hy; rw [map_add]; exact add_mem hx hy

theorem linearCoeffDerivation_mem_of_mem_space {j : ℕ} (F : TorusVarietyWithBoundary k K j) {tor : LocalPresentation k K} (ht : IsTorusPresentation F.G tor) (v : Fin tor.N)
    {R : Subalgebra k K} (hR : R ∈ F.X) : ∀ f ∈ R, linearCoeffDerivation tor.τ tor.id0 v f ∈ R := by
  obtain ⟨A, _, hinv, ⟨P, _, rfl⟩, _⟩ := F.inv R hR
  exact derivation_mem_localizationAt _ (linearCoeffDerivation_mem_of_isGradedSubalgebra ht v hinv)

theorem isUnit_of_isUnitIn {R : Subalgebra k K} {a : R} (h : IsUnitIn R (a : K)) : IsUnit a :=
  ⟨⟨a, ⟨(a : K)⁻¹, h.2.2⟩, Subtype.ext (mul_inv_cancel₀ h.2.1), Subtype.ext (inv_mul_cancel₀ h.2.1)⟩, rfl⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.LogCoordinateJacobian
