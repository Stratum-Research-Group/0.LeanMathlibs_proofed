import Foliation.Curves.GlobalStep.ZariskiModelSpaces
import Foliation.Curves.GlobalStep.UnitMulDerivationGood

namespace Foliation.Curves.GlobalStep
open Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Statement.CompleteModels

universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isLogCanonicalAt_iff_isLogCanonicalAt_lcLocus_form (O : Subalgebra k K) (θ : K → K) :
    Statement.ProjectiveCoordinates.IsLogCanonicalAt k O θ ↔ IsLogCanonicalAt k O θ := Iff.rfl

theorem derivation_apply_inv (θ : Derivation k K K) (f : K) : θ f⁻¹ = -(f⁻¹ ^ 2) * θ f := by
  rw [Derivation.leibniz_inv, smul_eq_mul]

theorem derivation_mapsTo_of_adjoin (θ : Derivation k K K) (S : Set K) (B : Subalgebra k K)
    (hSB : Algebra.adjoin k S ≤ B) (hS : ∀ s ∈ S, θ s ∈ B) :
    ∀ x ∈ Algebra.adjoin k S, θ x ∈ B := by
  intro x hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact hS x hx
  | algebraMap r => simp
  | add x y _ _ ihx ihy => rw [map_add]; exact B.add_mem ihx ihy
  | mul x y hx hy ihx ihy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact B.add_mem (B.mul_mem (hSB hx) ihy) (B.mul_mem (hSB hy) ihx)

theorem derivation_mapsTo_away (θ : Derivation k K K) (A : Subalgebra k K) {f : K} (hf : f ∈ A)
    (hA : ∀ a ∈ A, θ a ∈ away A f) : ∀ x ∈ away A f, θ x ∈ away A f := by
  have hsub : (A : Set K) ∪ {f⁻¹} ⊆ away A f := Algebra.subset_adjoin
  refine derivation_mapsTo_of_adjoin θ ((A : Set K) ∪ {f⁻¹}) (away A f) le_rfl ?_
  rintro s (hs | hs)
  · exact hA s hs
  · rw [Set.mem_singleton_iff] at hs
    rw [hs, derivation_apply_inv]
    have h1 : f⁻¹ ∈ away A f := hsub (Or.inr rfl)
    exact (away A f).mul_mem ((away A f).neg_mem ((away A f).pow_mem h1 2)) (hA f hf)

theorem derivation_mapsTo_of_isLocalizationOf (θ : Derivation k K K) {A R : Subalgebra k K} (hAR : IsLocalizationOf A R)
    (hA : ∀ a ∈ A, θ a ∈ A) : ∀ x ∈ R, θ x ∈ R := by
  intro x hx
  obtain ⟨a, ha, b, hb, hu, rfl⟩ := hAR.2 x hx
  have hbi : b⁻¹ ∈ R := hu.2.2
  have haR : a ∈ R := hAR.1 ha
  rw [div_eq_mul_inv, Derivation.leibniz, derivation_apply_inv, smul_eq_mul, smul_eq_mul]
  exact R.add_mem (R.mul_mem haR (R.mul_mem (R.neg_mem (R.pow_mem hbi 2)) (hAR.1 (hA b hb))))
    (R.mul_mem hbi (hAR.1 (hA a ha)))

theorem derivation_field_smul_apply (l : K) (D : Derivation k K K) (a : K) : (l • D) a = l * D a := by
  rw [Derivation.smul_apply, smul_eq_mul]

theorem inLogCanonicalLocus_iff_isLogCanonicalAt_generator [CharZero k] (D : Derivation k K K) (O : Subalgebra k K) (hO : IsLocalRing O)
    {l0 : K} (hl0 : l0 ≠ 0) (hg : IsLocalGeneratorAt k D O l0) :
    InLogCanonicalLocus k D O ↔ Statement.ProjectiveCoordinates.IsLogCanonicalAt k O ⇑(l0 • D) := by
  have hθ : ∀ a ∈ O, (l0 • D) a ∈ O := fun a ha => by rw [derivation_field_smul_apply]; exact hg.1 a ha
  constructor
  · rintro ⟨l, hl, hgood⟩
    obtain ⟨c, hc, rfl⟩ := hg.2 l hl.1
    obtain ⟨c', hc', hc'e⟩ := hl.2 l0 hg.1
    have hcc : c' * c = 1 := by
      have h2 : (c' * c) * l0 = 1 * l0 := by rw [one_mul, mul_assoc]; exact hc'e.symm
      exact mul_right_cancel₀ hl0 h2
    have hc0 : c ≠ 0 := by rintro rfl; simp at hcc
    have hci : c⁻¹ ∈ O := by
      have : c' = c⁻¹ := eq_inv_of_mul_eq_one_left hcc
      rw [← this]; exact hc'
    have e1 : (fun a => c * l0 * D a) = (fun a => c * (l0 • D) a) := by
      funext a; rw [derivation_field_smul_apply, mul_assoc]
    have hg' : Statement.ProjectiveCoordinates.IsLogCanonicalAt k O (fun a => c * (l0 • D) a) := by rw [← e1]; exact hgood
    exact (unitMulDerivationLogCanonicalIff k K O hO (l0 • D) hθ c hc0 hc hci).1 hg'
  · intro h
    refine ⟨l0, hg, ?_⟩
    have e1 : (fun a => l0 * D a) = ⇑(l0 • D) := by funext a; rw [derivation_field_smul_apply]
    rw [e1]; exact h

end Foliation.Curves.GlobalStep
