import Foliation.Curves.GaloisCharts.SaturationUniformDenominators

set_option linter.style.haveILetI false

universe u

namespace Foliation.Curves.GaloisCharts

open Statement.CompleteModels GaloisCharts

section
variable {k L : Type u} [Field k] [Field L] [Algebra k L] {E : Subalgebra k L}
  {H : Subgroup (L ≃ₐ[k] L)}

def stableSubalgebraAutRestrict (hHE : ∀ σ ∈ H, E.map σ.toAlgHom = E) (σ : H) : E →+* E :=
  ((σ.1.toAlgHom.comp E.val).codRestrict E (fun x =>
    (hHE σ.1 σ.2).le (Subalgebra.mem_map.2 ⟨(x : L), x.2, rfl⟩))).toRingHom

@[simp] lemma stableSubalgebraAutRestrict_coe (hHE : ∀ σ ∈ H, E.map σ.toAlgHom = E) (σ : H) (x : E) :
    ((stableSubalgebraAutRestrict hHE σ x : E) : L) = σ.1 (x : L) := rfl

lemma stableSubalgebraAutRestrict_surjective (hHE : ∀ σ ∈ H, E.map σ.toAlgHom = E) (σ : H) : Function.Surjective (stableSubalgebraAutRestrict hHE σ) := by
  intro y
  refine ⟨stableSubalgebraAutRestrict hHE σ⁻¹ y, Subtype.ext ?_⟩
  rw [stableSubalgebraAutRestrict_coe, stableSubalgebraAutRestrict_coe, Subgroup.coe_inv, ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]

lemma subalgebra_coe_finset_sum {ι : Type*} (s : Finset ι) (f : ι → E) : ((∑ i ∈ s, f i : E) : L) = ∑ i ∈ s, (f i : L) :=
  map_sum E.val f s

lemma subalgebra_coe_finset_prod {ι : Type*} (s : Finset ι) (f : ι → E) : ((∏ i ∈ s, f i : E) : L) = ∏ i ∈ s, (f i : L) :=
  map_prod E.val f s

end

theorem saturationGeneratorOnOrbit : SaturationGeneratorOnOrbit.{u} := by
  classical
  intro k L _ _ _ E hfg hfr H hH hHE δ hδ hδE hloc P hP
  haveI : Fintype H := Fintype.ofFinite H
  let S : Finset (Ideal E) := Finset.univ.image (fun σ : H => P.comap (stableSubalgebraAutRestrict hHE σ))
  have hS : ∀ Q ∈ S, Q.IsMaximal := by
    intro Q hQ
    obtain ⟨σ, -, rfl⟩ := Finset.mem_image.1 hQ
    exact Ideal.comap_isMaximal_of_surjective _ (stableSubalgebraAutRestrict_surjective hHE σ)

  have hex : ∀ Q : Ideal E, ∃ c : L, Q.IsMaximal →
      c ≠ 0 ∧ MulDerivationMapsInto E δ c ∧ ∀ j, MulDerivationMapsInto E δ j → j / c ∈ localizationSet k E Q := by
    intro Q
    by_cases hQ : Q.IsMaximal
    · haveI := hQ.isPrime
      obtain ⟨cP, h0, h1, h2⟩ := hloc Q hQ
      obtain ⟨c, hc⟩ := exists_saturation_generator_at_prime δ hfg Q h0 h1 h2
      exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h => absurd h hQ⟩
  choose cQ hcQ using hex
  obtain ⟨ε, hε⟩ := exists_separating_elements_maximal S hS
  obtain ⟨hcJ, hcS⟩ := sum_saturation_generators_combined δ S hS ε hε cQ (fun Q hQ => hcQ Q (hS Q hQ))
  set c := ∑ Q ∈ S, (ε Q : L) * cQ Q with hcdef
  have hPS : P ∈ S := Finset.mem_image.2 ⟨1, Finset.mem_univ _, by
    ext x; simp only [Ideal.mem_comap]; constructor
    · intro h; convert h using 1; exact Subtype.ext (by simp)
    · intro h; convert h using 1; exact Subtype.ext (by simp)⟩
  have hc0 : c ≠ 0 := (hcS P hPS).1

  have hex2 : ∀ Q : Ideal E, ∃ e : E, Q ∈ S → e ∉ Q ∧ ∀ j, MulDerivationMapsInto E δ j → (e : L) * j / c ∈ E := by
    intro Q
    by_cases hQ : Q ∈ S
    · haveI := (hS Q hQ).isPrime
      obtain ⟨e, he⟩ := exists_uniform_denominator_saturation δ hfg hfr hδ Q hc0 (hcS Q hQ).2
      exact ⟨e, fun _ => he⟩
    · exact ⟨0, fun h => absurd h hQ⟩
  choose e he using hex2
  let h' : E := ∑ Q ∈ S, ε Q * e Q
  have hh'S : ∀ Q ∈ S, h' ∉ Q := sum_mul_not_mem_maximal S hS ε hε e (fun Q hQ => (he Q hQ).1)
  have hh'J : ∀ j, MulDerivationMapsInto E δ j → (h' : L) * j / c ∈ E := by
    intro j hj
    have : (h' : L) * j / c = ∑ Q ∈ S, (ε Q : L) * ((e Q : L) * j / c) := by
      simp only [h', subalgebra_coe_finset_sum, Subalgebra.coe_mul, Finset.sum_mul, Finset.sum_div]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [this]
    exact Subalgebra.sum_mem _ fun Q hQ => Subalgebra.mul_mem _ (ε Q).2 ((he Q hQ).2 j hj)

  let f : H → E := fun σ => stableSubalgebraAutRestrict hHE σ h'
  let h : E := ∏ σ : H, f σ
  have hcoe : (h : L) = ∏ σ : H, σ.1 (h' : L) := by
    simp only [h, f, subalgebra_coe_finset_prod, stableSubalgebraAutRestrict_coe]
  refine ⟨h, ?_, ?_, c, hc0, hcJ, ?_⟩
  · haveI := hP.isPrime
    rw [Ideal.IsPrime.prod_mem_iff]
    rintro ⟨σ, -, hσ⟩
    exact hh'S _ (Finset.mem_image.2 ⟨σ, Finset.mem_univ _, rfl⟩) (Ideal.mem_comap.2 hσ)
  · intro τ hτ
    rw [hcoe, map_prod]
    exact Fintype.prod_equiv (Equiv.mulLeft (⟨τ, hτ⟩ : H)) _ _ (fun σ => by
      simp [AlgEquiv.mul_apply])
  · intro j hj
    have hsplit : (h : L) = (f 1 : L) * ((∏ σ ∈ Finset.univ.erase 1, f σ : E) : L) := by
      rw [← Subalgebra.coe_mul, Finset.mul_prod_erase _ _ (Finset.mem_univ _)]
    have hf1 : (f 1 : L) = (h' : L) := by simp [f]
    rw [hsplit, hf1]
    have : (h' : L) * ((∏ σ ∈ Finset.univ.erase 1, f σ : E) : L) * j / c =
        ((∏ σ ∈ Finset.univ.erase 1, f σ : E) : L) * ((h' : L) * j / c) := by ring
    rw [this]
    exact Subalgebra.mul_mem _ (SetLike.coe_mem _) (hh'J j hj)

end Foliation.Curves.GaloisCharts
