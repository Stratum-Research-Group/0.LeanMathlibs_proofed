import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.StableCharts.DominatingCharts
open IntermediateField MvPolynomial
open scoped NNReal

universe u

namespace Desingularization.SemistableReduction.FormalFlows

open Desingularization.SemistableReduction.LocalMonomialization

namespace DominatingCharts

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem isSeparable_map (j : Ω ≃ₐ[k] Ω) (F : IntermediateField k Ω) {x : Ω} (hx : IsSeparable F x) :
    IsSeparable (F.map (j : Ω →ₐ[k] Ω)) (j x) := by
  set e := F.equivMap (j : Ω →ₐ[k] Ω)
  have hc : ((algebraMap (F.map (j : Ω →ₐ[k] Ω)) Ω).comp (e : F →+* F.map (j : Ω →ₐ[k] Ω))) =
      ((j : Ω →+* Ω).comp (algebraMap F Ω)) := by
    ext y
    rfl
  have h0 : Polynomial.aeval (j x) ((minpoly F x).map (e : F →+* F.map (j : Ω →ₐ[k] Ω))) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hc]
    calc _ = (j : Ω →+* Ω) ((minpoly F x).eval₂ (algebraMap F Ω) x) :=
          (Polynomial.hom_eval₂ _ _ _ _).symm
      _ = 0 := by rw [← Polynomial.aeval_def, minpoly.aeval, map_zero]
  exact (Polynomial.Separable.map hx).of_dvd (minpoly.dvd _ _ h0)

theorem map_mem_henselization_map (j : Ω ≃ₐ[k] Ω) (hj : ∀ z, ‖j z‖ = ‖z‖) (F : IntermediateField k Ω) {x : Ω}
    (hx : x ∈ Desingularization.henselization (normValuation Ω) F) : j x ∈ Desingularization.henselization (normValuation Ω) (F.map (j : Ω →ₐ[k] Ω)) := by
  refine ⟨isSeparable_map j F hx.1, fun ε hε => ?_⟩
  obtain ⟨c, hc, h⟩ := hx.2 ε hε
  refine ⟨j c, (IntermediateField.mem_map _).2 ⟨c, hc, rfl⟩, ?_⟩
  have hn : ‖j x - j c‖₊ = ‖x - c‖₊ := by
    rw [← map_sub]
    exact Subtype.ext (hj _)
  change ‖j x - j c‖₊ < ε
  rw [hn]
  exact h

theorem map_mem_henselization_of_map_mem (hB : ImmediateExtensions.HenselizationIsImmediateIdempotent k Ω (normValuation Ω)) (j : Ω ≃ₐ[k] Ω) (hj : ∀ z, ‖j z‖ = ‖z‖)
    (F L : IntermediateField k Ω) (hFL : ∀ x ∈ F, j x ∈ Desingularization.henselization (normValuation Ω) L) {x : Ω}
    (hx : x ∈ Desingularization.henselization (normValuation Ω) F) : j x ∈ Desingularization.henselization (normValuation Ω) L := by
  have h1 : ((F.map (j : Ω →ₐ[k] Ω) : IntermediateField k Ω) : Set Ω) ⊆ Desingularization.henselization (normValuation Ω) L := by
    rintro _ hy
    obtain ⟨y, hy', rfl⟩ := (IntermediateField.mem_map _).1 hy
    exact hFL y hy'
  exact (hB L).2.2.1 _ h1 (map_mem_henselization_map j hj F hx)

theorem map_mem_henselization_of_adjoinTuple (hB : ImmediateExtensions.HenselizationIsImmediateIdempotent k Ω (normValuation Ω)) (j : Ω ≃ₐ[k] Ω) (K L : IntermediateField k Ω) {N : ℕ}
    (a : Fin N → Ω) (hK : ∀ f ∈ K, j f ∈ Desingularization.henselization (normValuation Ω) L) (ha : ∀ i, j (a i) ∈ Desingularization.henselization (normValuation Ω) L) :
    ∀ x ∈ adjoinTuple K a, j x ∈ Desingularization.henselization (normValuation Ω) L := by
  obtain ⟨E, hE⟩ := (hB L).1
  have hle : adjoinTuple K a ≤ E.comap (j : Ω →ₐ[k] Ω) := by
    refine sup_le (fun f hf => ?_) ((IntermediateField.adjoin_le_iff).2 ?_)
    · change j f ∈ E
      rw [← SetLike.mem_coe, hE]
      exact hK f hf
    · rintro _ ⟨i, rfl⟩
      change j (a i) ∈ E
      rw [← SetLike.mem_coe, hE]
      exact ha i
  intro x hx
  have hm := hle hx
  change j x ∈ E at hm
  rwa [← SetLike.mem_coe, hE] at hm

theorem coeff_killCompl {σ τ R : Type*} [CommSemiring R] {f : σ → τ} (hf : Function.Injective f)
    (P : MvPolynomial τ R) (d : σ →₀ ℕ) : (killCompl hf P).coeff d = P.coeff (d.mapDomain f) := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial s c =>
    by_cases hs : ↑s.support ⊆ Set.range f
    · rw [killCompl_monomial_eq_monomial_comapDomain_of_subset hf c hs, coeff_monomial,
        coeff_monomial]
      have key : s.comapDomain f hf.injOn = d ↔ s = d.mapDomain f := by
        constructor
        · rintro rfl
          exact (Finsupp.mapDomain_comapDomain f hf s hs).symm
        · rintro rfl
          exact Finsupp.comapDomain_mapDomain f hf d
      by_cases h : s = d.mapDomain f
      · rw [if_pos (key.2 h), if_pos h]
      · rw [if_neg (mt key.1 h), if_neg h]
    · rw [killCompl_monomial_eq_zero_of_not_subset hf c hs, MvPolynomial.coeff_zero_apply, coeff_monomial, if_neg]
      rintro rfl
      apply hs
      intro x hx
      have hm := Finsupp.mapDomain_support hx
      obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hm
      exact ⟨y, rfl⟩
  | add p q hp hq =>
    have h : killCompl hf (p + q) = killCompl hf p + killCompl hf q :=
      (killCompl hf).toRingHom.map_add p q
    rw [h, MvPolynomial.coeff_add_apply, MvPolynomial.coeff_add_apply, hp, hq]

end DominatingCharts

end Desingularization.SemistableReduction.FormalFlows
