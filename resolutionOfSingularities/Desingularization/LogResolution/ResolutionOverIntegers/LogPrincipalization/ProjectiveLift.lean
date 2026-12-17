import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.ResidueImage
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

namespace ExistsClosedEmbeddingIntoAmbient

variable {Λ : Type u} [CommRing Λ] [IsDomain Λ] {N : ℕ} {K : Type u} [Field K] [Algebra Λ K] [FaithfulSMul Λ K]
  (s : Fin (N + 1) → K)

def projectiveLiftSpace (X : PointSpace Λ K) : PointSpace Λ (PolynomialFractionField Λ N) :=
  {R | R ∈ projectiveClosure (k := Λ) (homogeneousCoordinates Λ N) ∧ (R ≤ localizationAtKernel s → residueImage s R ∈ X)}

noncomputable def liftedBoundaryIdeal (π : IdealSheaf Λ K) : IdealSheaf Λ (PolynomialFractionField Λ N) := fun R => by
  classical
  exact if R ≤ localizationAtKernel s then {x | x ∈ R ∧ x ∈ localizationAtKernel s ∧ residue s x ∈ π (residueImage s R)} else (R : Set (PolynomialFractionField Λ N))

theorem liftedBoundaryIdeal_of_le {π : IdealSheaf Λ K} {R : Subalgebra Λ (PolynomialFractionField Λ N)} (h : R ≤ localizationAtKernel s) :
    liftedBoundaryIdeal s π R = {x | x ∈ R ∧ x ∈ localizationAtKernel s ∧ residue s x ∈ π (residueImage s R)} := by
  unfold liftedBoundaryIdeal
  rw [if_pos h]

theorem liftedBoundaryIdeal_of_not_le {π : IdealSheaf Λ K} {R : Subalgebra Λ (PolynomialFractionField Λ N)} (h : ¬ R ≤ localizationAtKernel s) : liftedBoundaryIdeal s π R = (R : Set (PolynomialFractionField Λ N)) := by
  unfold liftedBoundaryIdeal
  rw [if_neg h]

theorem spanIn_eq_of_isUnitIn {L : Type u} [Field L] [Algebra Λ L] {R : Subalgebra Λ L} {S : Set L} (hS : S ⊆ R)
    {g : L} (hg : g ∈ S) (hgU : IsUnitIn R g) : spanIn R S = (R : Set L) := by
  ext x
  constructor
  · intro hx
    refine Submodule.span_induction (p := fun y _ => y ∈ R) (fun y hy => hS hy) R.zero_mem
      (fun _ _ _ _ h1 h2 => R.add_mem h1 h2) (fun r y _ hy => ?_) hx
    rw [Algebra.smul_def]
    exact R.mul_mem r.2 hy
  · intro hx
    have e : x = (⟨x * g⁻¹, R.mul_mem hx hgU.2.2⟩ : R) • g := by
      rw [Algebra.smul_def]
      show x = x * g⁻¹ * g
      rw [inv_mul_cancel_right₀ hgU.2.1]
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span hg)

theorem exists_residue_eq_zero_isUnitIn (hB : ChartAxioms Λ) {A R : Subalgebra Λ (PolynomialFractionField Λ N)} (hA : A ≤ localizationAtKernel s) (hR : R ∈ spec A)
    (hRη : ¬ R ≤ localizationAtKernel s) : ∃ g ∈ A, residue s g = 0 ∧ IsUnitIn R g := by
  by_contra hn
  push Not at hn
  apply hRη
  obtain ⟨-, -, hfr⟩ := (hB.spec_iff).1 hR
  intro x hx
  obtain ⟨a, ha, b, hb, hbU, rfl⟩ := hfr x hx
  have hb0 : residue s b ≠ 0 := fun h0 => hn b hb h0 hbU
  exact (residue_div s (hA ha) (hA hb) hb0).1

end ExistsClosedEmbeddingIntoAmbient
end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
