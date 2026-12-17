import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.MonomialLocalizationSubmonoid
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.LogLattice end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.LogLattice
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.LocalToricForm end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.LocalToricForm
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves.LocalToricForm end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves.LocalToricForm
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.UnitDenominatorFractions end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.UnitDenominatorFractions
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves.ToricChartBaseChange end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves.ToricChartBaseChange

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
namespace LogLattice
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.LogLattice
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.LocalToricForm  Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.UnitDenominatorFractions 
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {n : ℕ}
variable {R : Subalgebra k K} {π : IdealSheaf k K} {xs : Finset (Fin n)} {x : Fin n → K} {T : K} {α : Fin n → ℕ}
  {r₀ : ℕ} {w₁ : K}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LogLattice.LocalMonomialHypotheses.exists_unit_laurentMonomial_eq_mul_unitMonomial (H : LocalMonomialHypotheses R π xs x T α r₀ w₁) (C : LogCoordinates R (π R)) (hQ : ∀ a, a ∈ C.Q ↔ ∀ i, 0 ≤ a i)
    {e : (Fin n → ℤ) × ℤ} (he : IsInLogLattice xs e) : ∃ (a : Fin C.r → ℤ) (u : K), IsUnitIn R u ∧ laurentMonomial x T e = u * unitMonomial C.e a := by
  have hxa := H.monomial_ne_zero C hQ
  have hx := H.coord_ne_zero hxa
  have hT := H.torsorCoord_ne_zero hxa
  have hmono : ∀ f, IsInLogLattice xs f → ∃ (a : Fin C.r → ℤ) (u : K), IsUnitIn R u ∧ laurentMonomial x T (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.LogLattice.posPart f) = u * unitMonomial C.e a := by
    intro f hf
    have hm := H.laurentMonomial_mem_boundaryMonoid hx hT (isInLogLattice_posPart hf) (laurentMonomial_posPart_mem H.hxR H.torsorCoord_mem hf)
    obtain ⟨a, -, u, hu, hua⟩ := C.mono _ hm.1 hm.2.1 hm.2.2
    exact ⟨a, u, hu, hua⟩
  obtain ⟨a₁, u₁, hu₁, h₁⟩ := hmono e he
  obtain ⟨a₂, u₂, hu₂, h₂⟩ := hmono (-e) (isInLogLattice_neg he)
  refine ⟨a₁ - a₂, u₁ / u₂, isUnitIn_div hu₁ hu₂, ?_⟩
  have hsplit := eq_posPart_sub_posPart_neg e
  have hc : laurentMonomial x T e = laurentMonomial x T (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.LogLattice.posPart e) / laurentMonomial x T (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.LogLattice.posPart (-e)) := by
    conv_lhs => rw [hsplit]
    exact laurentMonomial_sub hx hT (isInLogLattice_posPart he) (isInLogLattice_posPart (isInLogLattice_neg he))
  rw [hc, h₁, h₂, unitMonomial_sub]
  have := hu₂.2.1; have : unitMonomial C.e a₂ ≠ 0 := Units.ne_zero _
  field_simp

open Classical in
noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LogLattice.LocalMonomialHypotheses.logExponent (H : LocalMonomialHypotheses R π xs x T α r₀ w₁) (C : LogCoordinates R (π R)) (hQ : ∀ a, a ∈ C.Q ↔ ∀ i, 0 ≤ a i)
    (e : (Fin n → ℤ) × ℤ) : Fin C.r → ℤ :=
  if he : IsInLogLattice xs e then (H.exists_unit_laurentMonomial_eq_mul_unitMonomial C hQ he).choose else 0

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LogLattice.LocalMonomialHypotheses.exists_unit_laurentMonomial_eq_mul_logExponent (H : LocalMonomialHypotheses R π xs x T α r₀ w₁) (C : LogCoordinates R (π R)) (hQ : ∀ a, a ∈ C.Q ↔ ∀ i, 0 ≤ a i)
    {e : (Fin n → ℤ) × ℤ} (he : IsInLogLattice xs e) : ∃ u : K, IsUnitIn R u ∧ laurentMonomial x T e = u * unitMonomial C.e (H.logExponent C hQ e) := by
  unfold LocalMonomialHypotheses.logExponent; rw [dif_pos he]; exact (H.exists_unit_laurentMonomial_eq_mul_unitMonomial C hQ he).choose_spec

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LogLattice.LocalMonomialHypotheses.logExponent_eq_of_eq_mul (H : LocalMonomialHypotheses R π xs x T α r₀ w₁) (C : LogCoordinates R (π R)) (hQ : ∀ a, a ∈ C.Q ↔ ∀ i, 0 ≤ a i)
    {e : (Fin n → ℤ) × ℤ} (he : IsInLogLattice xs e) {a : Fin C.r → ℤ} {u : K} (hu : IsUnitIn R u)
    (h : laurentMonomial x T e = u * unitMonomial C.e a) : H.logExponent C hQ e = a := by
  obtain ⟨u', hu', h'⟩ := H.exists_unit_laurentMonomial_eq_mul_logExponent C hQ he
  exact eq_of_mul_unitMonomial_eq C hQ H.boundaryIdeal_subset hu' hu (h' ▸ h)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LogLattice.LocalMonomialHypotheses.logExponent_add (H : LocalMonomialHypotheses R π xs x T α r₀ w₁) (C : LogCoordinates R (π R)) (hQ : ∀ a, a ∈ C.Q ↔ ∀ i, 0 ≤ a i)
    {e e' : (Fin n → ℤ) × ℤ} (he : IsInLogLattice xs e) (he' : IsInLogLattice xs e') :
    H.logExponent C hQ (e + e') = H.logExponent C hQ e + H.logExponent C hQ e' := by
  have hxa := H.monomial_ne_zero C hQ
  obtain ⟨u, hu, h⟩ := H.exists_unit_laurentMonomial_eq_mul_logExponent C hQ he
  obtain ⟨u', hu', h'⟩ := H.exists_unit_laurentMonomial_eq_mul_logExponent C hQ he'
  refine H.logExponent_eq_of_eq_mul C hQ (isInLogLattice_add he he') (isUnitIn_mul hu hu') ?_
  rw [laurentMonomial_add (H.coord_ne_zero hxa) (H.torsorCoord_ne_zero hxa) he he', h, h', unitMonomial_add]; ring

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LogLattice.LocalMonomialHypotheses.laurentMonomial_mem_iff (H : LocalMonomialHypotheses R π xs x T α r₀ w₁) (C : LogCoordinates R (π R)) (hQ : ∀ a, a ∈ C.Q ↔ ∀ i, 0 ≤ a i)
    {e : (Fin n → ℤ) × ℤ} (he : IsInLogLattice xs e) : laurentMonomial x T e ∈ R ↔ ∀ i, 0 ≤ H.logExponent C hQ e i := by
  obtain ⟨u, hu, h⟩ := H.exists_unit_laurentMonomial_eq_mul_logExponent C hQ he
  constructor
  · intro hR
    refine nonneg_of_unitMonomial_mem C hQ H.boundaryIdeal_subset _ ?_
    have : unitMonomial C.e (H.logExponent C hQ e) = u⁻¹ * laurentMonomial x T e := by rw [h]; have := hu.2.1; field_simp
    rw [this]; exact R.mul_mem hu.2.2 hR
  · intro hn; rw [h]; exact R.mul_mem hu.1 (unitMonomial_mem_of_nonneg C hQ hn)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LogLattice.projLogLattice (xs : Finset (Fin n)) : ((Fin n → ℤ) × ℤ) →+ ((Fin n → ℤ) × ℤ) where
  toFun e := (fun i => if i ∈ xs then e.1 i else 0, e.2)
  map_zero' := by ext i <;> simp
  map_add' a b := by
    ext i
    · simp only [Prod.fst_add, Pi.add_apply]; split_ifs <;> simp
    · simp

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LogLattice.isInLogLattice_projLogLattice (e : (Fin n → ℤ) × ℤ) : IsInLogLattice xs (projLogLattice xs e) := fun i hi => by simp [projLogLattice, hi]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LogLattice.projLogLattice_eq_self {e : (Fin n → ℤ) × ℤ} (he : IsInLogLattice xs e) : projLogLattice xs e = e := by
  ext i
  · simp only [projLogLattice, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    split_ifs with h
    · rfl
    · exact (he i h).symm
  · simp [projLogLattice]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LogLattice.LocalMonomialHypotheses.logExponentLinearMap (H : LocalMonomialHypotheses R π xs x T α r₀ w₁) (C : LogCoordinates R (π R)) (hQ : ∀ a, a ∈ C.Q ↔ ∀ i, 0 ≤ a i) :
    ((Fin n → ℤ) × ℤ) →ₗ[ℤ] (Fin C.r → ℤ) :=
  AddMonoidHom.toIntLinearMap
    { toFun := fun e => H.logExponent C hQ (projLogLattice xs e)
      map_zero' := by
        have := H.logExponent_add C hQ (isInLogLattice_zero (xs := xs)) (isInLogLattice_zero (xs := xs))
        rw [add_zero] at this
        simp only [map_zero]
        have h2 : H.logExponent C hQ 0 + H.logExponent C hQ 0 - H.logExponent C hQ 0 = 0 := by rw [← this, sub_self]
        rwa [add_sub_cancel_right] at h2
      map_add' := fun a b => by
        simp only [map_add]
        exact H.logExponent_add C hQ (isInLogLattice_projLogLattice a) (isInLogLattice_projLogLattice b) }

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LogLattice.LocalMonomialHypotheses.logExponentLinearMap_eq_logExponent (H : LocalMonomialHypotheses R π xs x T α r₀ w₁) (C : LogCoordinates R (π R)) (hQ : ∀ a, a ∈ C.Q ↔ ∀ i, 0 ≤ a i)
    {e : (Fin n → ℤ) × ℤ} (he : IsInLogLattice xs e) : H.logExponentLinearMap C hQ e = H.logExponent C hQ e := by
  show H.logExponent C hQ (projLogLattice xs e) = _
  rw [projLogLattice_eq_self he]

end
end LogLattice
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
