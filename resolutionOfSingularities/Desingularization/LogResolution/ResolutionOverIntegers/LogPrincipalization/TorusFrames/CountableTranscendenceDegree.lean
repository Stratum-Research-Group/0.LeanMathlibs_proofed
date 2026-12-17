import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.TorusFrameDescentConditions
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtension
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.TrivialNormalizedBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.StarIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.ProjectiveLift
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.VarietyProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.GradingProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafProperties
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.ProjectiveClosure
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousClosedSubspaceQuasiProjective
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization
universe u

namespace RadiusTorsorChartBase

theorem trdeg_lt_alephZero_of_isNormalAffineChart {k L : Type u} [CommRing k] [Field L] [Algebra k L] (A : Subalgebra k L)
    (hA : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A) : Algebra.trdeg k L < Cardinal.aleph0 := by
  obtain ⟨⟨t, ht⟩, hq, -⟩ := hA
  have : Algebra.IsAlgebraic (Algebra.adjoin k (t : Set L)) L := by
    refine ⟨fun x => ?_⟩
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hq x
    rw [ht]
    refine ⟨Polynomial.C (⟨b, hb⟩ : A) * Polynomial.X - Polynomial.C (⟨a, ha⟩ : A), ?_, ?_⟩
    · intro h
      have h1 := congrArg (fun q => Polynomial.coeff q 1) h
      simp at h1
      exact hb0 (by simpa using congrArg Subtype.val h1)
    · simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
      change b * (a / b) - a = 0
      rw [mul_div_cancel₀ a hb0, sub_self]
  exact (Algebra.IsAlgebraic.trdeg_le_cardinalMk k (t : Set L)).trans_lt
    (Cardinal.mk_coe_finset.trans_lt Cardinal.natCast_lt_aleph0)

section
variable {k K K' : Type u} [CommRing k] [Field K] [Field K'] [Algebra k K] [Algebra K K'] [Algebra k K']
  [IsScalarTower k K K']

theorem isUnitIn_comapBase_iff {R' : Subalgebra k K'} {x : K} : IsUnitIn (comapBase R') x ↔ IsUnitIn R' (algebraMap K K' x) := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, ?_, ?_⟩
    · simpa using h2
    · have : algebraMap K K' x⁻¹ ∈ R' := h3
      simpa [map_inv₀] using this
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, fun h => h2 (by simp [h]), ?_⟩
    show algebraMap K K' x⁻¹ ∈ R'
    simpa [map_inv₀] using h3

theorem isLocalSubalgebra_comapBase {R' : Subalgebra k K'} (h : IsLocalSubalgebra R') : IsLocalSubalgebra (comapBase (K := K) R') := by
  intro x hx
  rcases h _ hx with h1 | h1
  · exact Or.inl (isUnitIn_comapBase_iff.2 h1)
  · refine Or.inr (isUnitIn_comapBase_iff.2 ?_)
    simpa [map_sub, map_one] using h1

theorem algebraMap_mem_radiusTorsorChart {A : Subalgebra k K} {m₁ m₂ : K} {r : ℕ} {T : K'} {a : K} (ha : a ∈ A) :
    algebraMap K K' a ∈ radiusTorsorChart A m₁ m₂ r T := by
  have h1 : algebraMap K K' a ∈ Algebra.adjoin k (((mapToExtensionField (K' := K') A : Subalgebra k K') : Set K') ∪
      {algebraMap K K' (m₂ / m₁) * T ^ r, (algebraMap K K' (m₂ / m₁) * T ^ r)⁻¹}) :=
    Algebra.subset_adjoin (Or.inl ⟨a, ha, rfl⟩)
  refine Algebra.subset_adjoin ?_
  exact isIntegral_algebraMap (x := (⟨_, h1⟩ : Algebra.adjoin k (((mapToExtensionField (K' := K') A : Subalgebra k K') : Set K') ∪
      {algebraMap K K' (m₂ / m₁) * T ^ r, (algebraMap K K' (m₂ / m₁) * T ^ r)⁻¹})))

theorem dominates_comapBase {R R₂ : Subalgebra k K'} (h : Dominates R R₂) : Dominates (comapBase (K := K) R) (comapBase R₂) := by
  refine ⟨fun x hx => h.1 hx, fun x hx => ?_⟩
  refine ⟨h.1 hx.1, fun hu => ?_⟩
  have h2 := h.2 ⟨hx.1, fun hu' => hx.2 (isUnitIn_comapBase_iff.2 hu')⟩
  exact h2.2 (isUnitIn_comapBase_iff.1 hu)

end

theorem dominates_trans {k K : Type u} [CommRing k] [Field K] [Algebra k K] {S T U : Subalgebra k K}
    (h1 : Dominates S T) (h2 : Dominates T U) : Dominates S U :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

end RadiusTorsorChartBase

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
