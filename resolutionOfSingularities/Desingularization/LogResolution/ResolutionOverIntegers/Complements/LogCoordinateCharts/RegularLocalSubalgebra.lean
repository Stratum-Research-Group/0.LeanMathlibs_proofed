import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.HomogeneousAwaySubsetAndNormality
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LogCoordinates
import Desingularization.LogResolution.FunctionFieldModels.RegularIsNormal
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension IsLocalRing
universe u

namespace RegularLocalRingCriterion
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]

theorem isUnitIn_coe_iff {R : Subalgebra Λ K} (a : R) : IsUnitIn R (a : K) ↔ IsUnit a := by
  constructor
  · rintro ⟨-, h0, hi⟩
    exact IsUnit.of_mul_eq_one (⟨_, hi⟩ : R) (Subtype.ext (mul_inv_cancel₀ h0))
  · rintro ⟨u, rfl⟩
    have e : ((u : R) : K) * ((u⁻¹ : Rˣ) : R) = 1 := by
      exact_mod_cast congrArg Subtype.val u.mul_inv
    refine ⟨(u : R).2, left_ne_zero_of_mul_eq_one e, ?_⟩
    rw [inv_eq_of_mul_eq_one_right e]
    exact ((u⁻¹ : Rˣ) : R).2

theorem isLocalRing_of_isLocalSubalgebra {R : Subalgebra Λ K} (h : IsLocalSubalgebra R) : IsLocalRing R :=
  IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => by
    rcases h a a.2 with h | h
    · exact Or.inl ((isUnitIn_coe_iff a).1 h)
    · exact Or.inr ((isUnitIn_coe_iff (1 - a)).1 (by push_cast; exact h))

theorem mem_maximalIdeal_iff {R : Subalgebra Λ K} [IsLocalRing R] (a : R) :
    a ∈ maximalIdeal R ↔ (a : K) ∈ nonUnitsIn R := by
  rw [mem_maximalIdeal, mem_nonunits_iff, ← isUnitIn_coe_iff]
  exact ⟨fun h => ⟨a.2, h⟩, fun h => h.2⟩

theorem isRegularLocalRing_of_spanIn_eq {R : Subalgebra Λ K} [IsLocalRing R] [IsNoetherianRing R] {c : ℕ}
    (y : Fin c → K) (hy : ∀ i, y i ∈ R) (hmax : nonUnitsIn R = spanIn R (Set.range y))
    (hdim : ringKrullDim R = c) : IsRegularLocalRing R := by
  classical
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  let y' : Fin c → R := fun i => ⟨y i, hy i⟩
  let s : Finset R := Finset.univ.image y'
  have hs : maximalIdeal R = Ideal.span (s : Set R) := by
    ext x
    rw [mem_maximalIdeal_iff, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricExtensionRegularity.mem_ideal_span_iff_mem_spanIn, hmax]
    have : Subtype.val '' (s : Set R) = Set.range y := by
      ext z; simp [s, y']
    rw [this]
  have hle : (maximalIdeal R).spanFinrank ≤ c := by
    rw [hs]
    refine (Submodule.spanFinrank_span_le_ncard_of_finite s.finite_toSet).trans ?_
    rw [Set.ncard_coe_finset]
    exact (Finset.card_image_le).trans (by rw [Finset.card_univ, Fintype.card_fin])
  rw [hdim]
  exact_mod_cast hle

end RegularLocalRingCriterion

theorem regularLocalSubalgebra_isIntegrallyClosed (Λ : Type u) [CommRing Λ] : RegularLocalIsNormal Λ := by
  intro K _ _ R n x hF hL hN hx hmax hdim
  have := RegularLocalRingCriterion.isLocalRing_of_isLocalSubalgebra hL
  have := hN
  have : IsRegularLocalRing R := RegularLocalRingCriterion.isRegularLocalRing_of_spanIn_eq x hx hmax hdim
  have : IsFractionRing R K := IsFractionRing.of_field (R := R) (K := K) fun z => by
    obtain ⟨a, ha, b, hb, -, rfl⟩ := hF z
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, rfl⟩
  have hic : IsIntegrallyClosed R := Desingularization.LogResolution.SchemeModels.IsIntegrallyClosedOfIsRegular.isIntegrallyClosed_of_isRegularLocalRing R
  intro z hz
  obtain ⟨y, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff (K := K)).1 hz
  exact y.2

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
