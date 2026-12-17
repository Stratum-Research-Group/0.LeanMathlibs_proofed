import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.PowerSeriesSystem
open MvPolynomial

universe u

namespace Desingularization.LogResolution.ThickLocalUniformization
open Desingularization.LogResolution.FFiniteRings.SharpClosureProperties Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions

variable {Ω : Type u} [NormedField Ω]

def normLtOneIdeal (B : Subring Ω) : Ideal B := Ideal.span {x : B | ‖(x : Ω)‖ < 1}

def localizationAtNormOne (R : Subring Ω) {N : ℕ} (a : Fin N → Ω) : Subring Ω where
  carrier := {x | ∃ g ∈ Subring.closure ((R : Set Ω) ∪ Set.range a), ∃ h ∈ Subring.closure ((R : Set Ω) ∪ Set.range a),
    ‖h‖ = 1 ∧ x = g / h}
  mul_mem' := by
    rintro _ _ ⟨g, hg, h, hh, h1, rfl⟩ ⟨g', hg', h', hh', h1', rfl⟩
    exact ⟨g * g', mul_mem hg hg', h * h', mul_mem hh hh', by rw [norm_mul, h1, h1', one_mul], div_mul_div_comm _ _ _ _⟩
  one_mem' := ⟨1, one_mem _, 1, one_mem _, norm_one, by simp⟩
  add_mem' := by
    rintro _ _ ⟨g, hg, h, hh, h1, rfl⟩ ⟨g', hg', h', hh', h1', rfl⟩
    have n0 : h ≠ 0 := by rintro rfl; simp at h1
    have n1 : h' ≠ 0 := by rintro rfl; simp at h1'
    exact ⟨g * h' + h * g', add_mem (mul_mem hg hh') (mul_mem hh hg'), h * h', mul_mem hh hh',
      by rw [norm_mul, h1, h1', one_mul], div_add_div _ _ n0 n1⟩
  zero_mem' := ⟨0, zero_mem _, 1, one_mem _, norm_one, by simp⟩
  neg_mem' := by
    rintro _ ⟨g, hg, h, hh, h1, rfl⟩
    exact ⟨-g, neg_mem hg, h, hh, h1, by rw [neg_div]⟩

def IsPresentedFunctionValue (κ : Subfield Ω) (B : Subring Ω) [Algebra κ B] (z : Ω) : Prop :=
  ∃ (F : (B →+* Ω) → Ω) (z₀ : B), IsPresentedFunctionWithResidue κ (normLtOneIdeal B) F z₀ ∧ F B.subtype = z ∧ ‖z - z₀‖ < 1

def HasUniqueSolutions (κ : Subfield Ω) : Prop :=
  ∀ (A : Type u) [CommRing A] [Algebra κ A] (I : Ideal A), ExistsUniqueSolution κ I (F := Ω)

def SharpClosureValueFromFiniteSet : Prop :=
  ∀ (Ω : Type u) [NormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω] (κ L : Subfield Ω), κ ≤ L → HasUniqueSolutions κ →
    (∀ c : κ, ‖(c : Ω)‖ ≤ 1) → (∃ x ∈ L, x ≠ 0 ∧ ‖x‖ < 1) → ∀ z ∈ sharpClosure κ L, ‖z‖ ≤ 1 →
    ∃ T : Finset Ω, (∀ x ∈ T, x ∈ L ∧ ‖x‖ ≤ 1) ∧
      ∀ (B : Subring Ω) [Algebra κ B], (∀ c : κ, ((algebraMap κ B c : B) : Ω) = c) → (∀ x ∈ B, ‖x‖ ≤ 1) →
        (↑T : Set Ω) ⊆ B → IsPresentedFunctionValue κ B z

def SharpClosureValueGaussTuple : Prop :=
  ∀ (Ω : Type u) [NormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω] (κ K : Subfield Ω), κ ≤ K → HasUniqueSolutions κ →
    (∀ c : κ, ‖(c : Ω)‖ ≤ 1) → (∃ x ∈ K, x ≠ 0 ∧ ‖x‖ < 1) → ∀ (N : ℕ) (a : Fin N → Ω), (∀ i, ‖a i‖ ≤ 1) →
    (∀ (P : MvPolynomial (Fin N) K) d, ‖((P.coeff d : K) : Ω)‖ ≤ ‖eval₂ K.subtype a P‖) →
    ∀ z ∈ sharpClosure κ (Subfield.closure ((K : Set Ω) ∪ Set.range a)), ‖z‖ ≤ 1 →
    ∃ S : Finset Ω, (∀ x ∈ S, x ∈ K ∧ ‖x‖ ≤ 1) ∧
      ∀ R : Subring Ω, (↑S : Set Ω) ⊆ R → (∀ x ∈ R, ‖x‖ ≤ 1) →
        ∀ [Algebra κ (localizationAtNormOne R a)], (∀ c : κ, ((algebraMap κ (localizationAtNormOne R a) c : localizationAtNormOne R a) : Ω) = c) → IsPresentedFunctionValue κ (localizationAtNormOne R a) z

end Desingularization.LogResolution.ThickLocalUniformization
