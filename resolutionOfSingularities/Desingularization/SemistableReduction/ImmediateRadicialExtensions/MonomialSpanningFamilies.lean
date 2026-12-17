import Desingularization.SemistableReduction.ImmediateRadicialExtensions.PolynomialIndependence
open Polynomial IntermediateField
open scoped Matrix

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields
namespace StableFields

variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {K₀ : Subfield Ω} {e : ℕ} {s : Fin e → Ω}

noncomputable def evalAdjoinClosure (K₀ : Subfield Ω) (s : Fin e → Ω) : MvPolynomial (Fin e) K₀ →+* adjoinClosure K₀ s :=
  MvPolynomial.eval₂Hom (Subfield.inclusion le_adjoinClosure) (fun i => ⟨s i, apply_mem_adjoinClosure i⟩)

theorem coe_evalAdjoinClosure (a : MvPolynomial (Fin e) K₀) : ((evalAdjoinClosure K₀ s a : adjoinClosure K₀ s) : Ω) = MvPolynomial.aeval s a := by
  rw [MvPolynomial.aeval_def]
  change (adjoinClosure K₀ s).subtype (MvPolynomial.eval₂ _ _ a) = _
  rw [MvPolynomial.eval₂_comp_left]; rfl

theorem algebraMap_comp_evalAdjoinClosure : (algebraMap (adjoinClosure K₀ s) Ω).comp (evalAdjoinClosure K₀ s) = (MvPolynomial.aeval s).toRingHom :=
  RingHom.ext fun a => coe_evalAdjoinClosure a

noncomputable def monomialSpanningFamily (s : Fin e → Ω) (t : Ω) (m n : ℕ) : (exponentsTotalDegreeLE e m) × Fin n → Ω :=
  fun q => ((q.1 : Fin e →₀ ℕ).prod fun k d => s k ^ d) * t ^ (q.2 : ℕ)

theorem adjoin_eq_and_isIntegral_and_linearIndependent_pow [CompleteSpace Ω] [IsAlgClosed Ω] (honto : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ K₀, ‖x‖ = r)
    {θ t : Ω} {G : Polynomial (MvPolynomial (Fin e) K₀)} (hGm : G.Monic)
    (hGn : G.natDegree = (minpoly (adjoinClosure K₀ s) θ).natDegree)
    (ht : (G.map (MvPolynomial.aeval s).toRingHom).eval t = 0) (hθt : θ ∈ (adjoinClosure K₀ s)⟮t⟯)
    (hθ : IsIntegral (adjoinClosure K₀ s) θ) :
    (adjoinClosure K₀ s)⟮t⟯ = (adjoinClosure K₀ s)⟮θ⟯ ∧ IsIntegral (adjoinClosure K₀ s) t ∧
      LinearIndependent (adjoinClosure K₀ s) (fun k : Fin G.natDegree => t ^ (k : ℕ)) := by
  set Kc := adjoinClosure K₀ s
  letI := nontriviallyNormedFieldSubfield Kc (exists_one_lt_norm_mem_adjoinClosure honto)
  haveI : CompleteSpace Kc := isClosed_adjoinClosure.completeSpace_coe
  haveI : IsUltrametricDist Kc := ⟨fun a b c => IsUltrametricDist.dist_triangle_max (a : Ω) b c⟩
  set P := G.map (evalAdjoinClosure K₀ s)
  have hPm : P.Monic := hGm.map _
  have hPn : P.natDegree = G.natDegree := hGm.natDegree_map _
  have hPt : aeval t P = 0 := by
    rw [aeval_def, eval₂_eq_eval_map, Polynomial.map_map, algebraMap_comp_evalAdjoinClosure]; exact ht
  obtain ⟨h1, h2⟩ := adjoin_eq_and_natDegree_minpoly_eq_of_mem hθ P hPm (by rw [hPn, hGn]) hPt hθt
  have hti : IsIntegral Kc t := ⟨P, hPm, by rw [← aeval_def]; exact hPt⟩
  refine ⟨h1, hti, ?_⟩
  have hdeg : (minpoly Kc t).natDegree = G.natDegree := h2.trans hGn.symm
  have hli := (linearIndependent_pow (K := Kc) t).comp (Fin.cast hdeg.symm) (Fin.cast_injective _)
  have he : (fun k : Fin G.natDegree => t ^ (k : ℕ)) =
      (fun i : Fin (minpoly Kc t).natDegree => t ^ (i : ℕ)) ∘ Fin.cast hdeg.symm := by
    funext k; simp
  rw [he]; exact hli

theorem linearIndependent_monomialSpanningFamily (hG : ∀ G : MvPolynomial (Fin e) Ω, (∀ I, G.coeff I ∈ K₀) → ∀ I, ‖G.coeff I‖ ≤ ‖MvPolynomial.eval s G‖)
    {t : Ω} {n : ℕ} (hγ : LinearIndependent (adjoinClosure K₀ s) (fun k : Fin n => t ^ (k : ℕ))) (m : ℕ) :
    LinearIndependent K₀ (monomialSpanningFamily s t m n) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc q
  set a : Fin n → MvPolynomial (Fin e) K₀ :=
    fun i => ∑ I : exponentsTotalDegreeLE e m, MvPolynomial.monomial (I : Fin e →₀ ℕ) (c (I, i))
  have hcoef : ∀ i (I : exponentsTotalDegreeLE e m), (a i).coeff I = c (I, i) := by
    intro i I
    simp only [a, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_single I]
    · simp
    · intro J _ hJ; rw [if_neg]; exact fun h => hJ (Subtype.ext h)
    · simp
  have hsum : ∑ i : Fin n, (evalAdjoinClosure K₀ s (a i)) • t ^ (i : ℕ) = 0 := by
    rw [← hc, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_eq_coe_mul (K₀ := adjoinClosure K₀ s), coe_evalAdjoinClosure, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [MvPolynomial.aeval_monomial, smul_eq_coe_mul, monomialSpanningFamily]
    rw [Finsupp.prod]
    change (c (I, i) : Ω) * _ * _ = (c (I, i) : Ω) * _
    ring
  have h0 := Fintype.linearIndependent_iff.1 hγ _ hsum q.2
  have h1 : MvPolynomial.aeval s (a q.2) = 0 := by rw [← coe_evalAdjoinClosure, h0]; rfl
  have h2 := PowerSpanApproximation.norm_coeff_le_norm_aeval hG (a q.2) q.1
  rw [h1, norm_zero, hcoef] at h2
  exact Subtype.ext (norm_le_zero_iff.1 h2)

end StableFields
end Desingularization.SemistableReduction.AlgClosedValuedFields
