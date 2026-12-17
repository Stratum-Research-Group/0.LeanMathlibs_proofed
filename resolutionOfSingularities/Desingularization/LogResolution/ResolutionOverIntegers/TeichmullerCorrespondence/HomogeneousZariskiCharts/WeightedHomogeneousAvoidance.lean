import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.BundleIdealGenerators
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.StrictNormalCrossingsBundleQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.ConormalProjectivity
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SymmetricAlgebraGrading
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension MvPolynomial IsLocalRing
universe u

section
variable {Λ : Type u} [CommRing Λ] {K₂ : Type u} [Field K₂] [Algebra Λ K₂] {r N₀ : ℕ} {AA₀ : Subalgebra Λ K₂}

theorem exists_isWeightedHomogeneous_not_mem_of_le_prime {n m' : ℕ} (G : TorusGrading Λ K₂ n) (ψ₀ : PresentationRing Λ r N₀ →ₐ[Λ] AA₀) (hs : Function.Surjective ψ₀)
    (w₀ : Fin r ⊕ Fin N₀ → Fin n → ℤ) (hw : ∀ v, ((ψ₀ (X v) : AA₀) : K₂) ∈ G.pc (w₀ v)) (d : Fin m' → Fin n → ℤ)
    (I : Ideal (PresentationRing Λ r (N₀ + m'))) (hI : I.comap (symInclusion (m' := m')).toRingHom = RingHom.ker ψ₀.toRingHom)
    (dg : Fin n → ℤ)
    (h3 : ∀ Q : Ideal AA₀, Q.IsPrime → ∃ (s t : AA₀) (e : Fin n → ℤ), s ∉ Q ∧ t ∉ Q ∧
        ((s : AA₀) : K₂) ∈ G.pc e ∧ ((t : AA₀) : K₂) ∈ G.pc (e - dg)) :
    ∀ Q : Ideal (PresentationRing Λ r (N₀ + m')), Q.IsPrime → I ≤ Q → ∃ (s t : PresentationRing Λ r (N₀ + m')) (e : Fin n → ℤ),
      s ∉ Q ∧ t ∉ Q ∧ IsWeightedHomogeneous (extendedWeights w₀ d) s e ∧ IsWeightedHomogeneous (extendedWeights w₀ d) t (e - dg) := by
  intro Q hQ hIQ
  set Q₁ := Q.comap (symInclusion (m' := m')).toRingHom
  have hker : RingHom.ker ψ₀.toRingHom ≤ Q₁ := hI ▸ Ideal.comap_mono hIQ
  have hQ₀ : (Q₁.map ψ₀.toRingHom).IsPrime := Ideal.map_isPrime_of_surjective hs hker
  obtain ⟨s, t, e, hsQ, htQ, hse, hte⟩ := h3 _ hQ₀
  obtain ⟨S, hS, rfl⟩ := exists_isWeightedHomogeneous_preimage G ψ₀ hs w₀ hw hse
  obtain ⟨T, hT, rfl⟩ := exists_isWeightedHomogeneous_preimage G ψ₀ hs w₀ hw hte
  refine ⟨symInclusion S, symInclusion T, e, fun h => hsQ ?_, fun h => htQ ?_, isWeightedHomogeneous_symInclusion w₀ d hS, isWeightedHomogeneous_symInclusion w₀ d hT⟩
  · exact Ideal.mem_map_of_mem _ (show S ∈ Q₁ from h)
  · exact Ideal.mem_map_of_mem _ (show T ∈ Q₁ from h)
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SymmetricAlgebraGrading
