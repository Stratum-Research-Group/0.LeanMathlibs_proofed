import Foliation.Curves.GaloisCharts.SmoothLocalizationRegularJacobson
import Foliation.Curves.GaloisCharts.SaturationModuleLocalRings
import Foliation.Curves.GaloisCharts.SaturationAtRegularLocalRing

set_option linter.style.haveILetI false

universe u

namespace Foliation.Curves.GaloisCharts

open Statement CompleteModels GaloisCharts

theorem saturationLocallyPrincipal : SaturationLocallyPrincipal.{u} := by
  intro k L _ _ _ _ E hfr hsm δ hδ hδE hgood P hP
  haveI := hP.isPrime
  let O := Statement.localizationSubalgebra k E P
  have hOc : (O : Set L) = localizationSet k E P := rfl
  have hreg : IsRegularLocalRing O := smoothLocalizationRegular k L E hsm P hP.isPrime O hOc
  have hle : ∀ a ∈ E, a ∈ O := fun a ha => mem_localizationSet_of_mem P ha
  have hfrO : ∀ x : L, ∃ a ∈ O, ∃ b ∈ O, b ≠ 0 ∧ x = a / b := fun x => by
    obtain ⟨a, ha, b, hb, hb0, e⟩ := hfr x
    exact ⟨a, hle a ha, b, hle b hb, hb0, e⟩
  have hJ1 : MulDerivationMapsInto E δ 1 := fun a ha => by rw [one_mul]; exact hδE a ha
  have hδO : ∀ a ∈ O, δ a ∈ O := fun a ha => by
    have := mulDerivationMapsInto_localizationSet δ hJ1 P ha
    rwa [one_mul] at this
  have hgO : IsLogCanonicalAt k O ⇑δ := hgood O ⟨P, hP, hOc⟩
  obtain ⟨θ, hG, -⟩ := existsLogCanonicalSaturationGenerator k L O hreg hfrO δ hδ hδO hgO
  obtain ⟨cP, hcP⟩ : ∃ c : L, ∀ a : O, algebraMap O L (θ a) = c * δ (algebraMap O L a) :=
    (hG θ).2 ⟨1, (one_smul _ _).symm⟩
  obtain ⟨a0, ha0, hd⟩ := exists_derivation_ne_zero_of_frac O hfrO δ hδ
  have key : ∀ c' : L, (∀ a ∈ O, c' * δ a ∈ O) → ∃ b ∈ O, c' = b * cP := by
    intro c' hc'
    have hc'' : ∀ a ∈ O, (c' • δ) a ∈ O := fun a ha => by
      rw [Derivation.smul_apply, smul_eq_mul]; exact hc' a ha
    let η := derivationRestrictSubalgebra O (c' • δ) hc''
    obtain ⟨b, hb⟩ := (hG η).1 ⟨c', fun a => by
      show ((η a : O) : L) = c' * δ (a : L)
      rw [derivationRestrictSubalgebra_coe, Derivation.smul_apply, smul_eq_mul]⟩
    have e1 := congrArg (fun d : Derivation k O O => ((d ⟨a0, ha0⟩ : O) : L)) hb
    simp only [η, derivationRestrictSubalgebra_coe, Derivation.smul_apply, smul_eq_mul, Subalgebra.coe_mul] at e1
    have e2 := hcP ⟨a0, ha0⟩
    change ((θ ⟨a0, ha0⟩ : O) : L) = cP * δ a0 at e2
    rw [e2] at e1
    refine ⟨b, b.2, mul_right_cancel₀ hd ?_⟩
    rw [e1]; ring
  have hcP0 : cP ≠ 0 := by
    obtain ⟨b, -, hb⟩ := key 1 (fun a ha => by rw [one_mul]; exact hδO a ha)
    intro h
    rw [h, mul_zero] at hb
    exact one_ne_zero hb
  refine ⟨cP, hcP0, fun a ha => ?_, fun c' hc' => ?_⟩
  · have e2 := hcP ⟨a, ha⟩
    change ((θ ⟨a, ha⟩ : O) : L) = cP * δ a at e2
    rw [← hOc, SetLike.mem_coe, ← e2]
    exact (θ ⟨a, ha⟩).2
  · obtain ⟨b, hb, rfl⟩ := key c' hc'
    rw [mul_div_cancel_right₀ _ hcP0]
    exact hb

end Foliation.Curves.GaloisCharts
