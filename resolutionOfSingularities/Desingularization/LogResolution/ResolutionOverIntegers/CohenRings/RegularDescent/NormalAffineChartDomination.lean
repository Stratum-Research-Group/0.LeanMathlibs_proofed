import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.JacobianBound
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.UntiltPointSeminorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.GaussNormProperties
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
namespace UnitBallSubalgebra
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
universe u

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]

theorem dominates_trans {A B C : Subalgebra Λ K} (h1 : Dominates A B) (h2 : Dominates B C) : Dominates A C :=
  ⟨h2.1.trans h1.1, fun _ hf => h1.2 (h2.2 hf)⟩

theorem spanIn_subset {R : Subalgebra Λ K} {S : Set K} (hS : S ⊆ R) : spanIn R S ⊆ R := by
  intro f hf
  change f ∈ Submodule.span R S at hf
  induction hf using Submodule.span_induction with
  | mem x hx => exact hS hx
  | zero => exact R.zero_mem
  | add x y _ _ hx hy => exact R.add_mem hx hy
  | smul r x _ hx =>
    rw [Subalgebra.smul_def, smul_eq_mul]
    exact R.mul_mem r.2 hx

theorem le_localizationAt (B : Subalgebra Λ K) (q : Ideal B) : B ≤ localizationAt B q :=
  fun _ hx => Algebra.subset_adjoin (Or.inl hx)

theorem isCoherentIdeal_apply_subset {V : PointSpace Λ K} {J : IdealSheaf Λ K} (hJ : IsCoherentIdeal V J) {R : Subalgebra Λ K}
    (hch : ∃ B : Subalgebra Λ K, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart B ∧ R ∈ spec B ∧ spec B ⊆ V) : J R ⊆ R := by
  obtain ⟨B, hB, hRB, hBV⟩ := hch
  obtain ⟨S, -, hSB, -, hS⟩ := hJ B hB hBV
  rw [hS R hRB]
  obtain ⟨q, -, hq⟩ := hRB
  subst hq
  exact spanIn_subset (fun x hx => le_localizationAt B q (hSB hx))

theorem isUnit_of_inv_mem {S : Subring K} (x : S) (hx : (x : K) ≠ 0) (hinv : (x : K)⁻¹ ∈ S) :
    IsUnit x :=
  IsUnit.of_mul_eq_one (b := (⟨_, hinv⟩ : S)) (Subtype.ext (mul_inv_cancel₀ hx))

theorem inv_mem_of_isUnit {S : Subring K} (x : S) (h : IsUnit x) :
    (x : K) ≠ 0 ∧ (x : K)⁻¹ ∈ S := by
  obtain ⟨y, hy⟩ := h.exists_right_inv
  have e : (x : K) * (y : K) = 1 := by
    have := congrArg (fun z : S => (z : K)) hy
    simpa using this
  refine ⟨left_ne_zero_of_mul_eq_one e, ?_⟩
  rw [inv_eq_of_mul_eq_one_right e]
  exact y.2

end

end UnitBallSubalgebra
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
