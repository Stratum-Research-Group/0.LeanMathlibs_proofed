import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.MinimalPolynomialIdealLift
open Polynomial IntermediateField
open scoped Matrix

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves
namespace StabilizerClosure

variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {K₀ : Subfield Ω} {e : ℕ} {s : Fin e → Ω}

noncomputable def specialFiberMap (K₀ : Subfield Ω) (s : Fin e → Ω) : MvPolynomial (Fin e) K₀ →+* compositeField K₀ s :=
  MvPolynomial.eval₂Hom (Subfield.inclusion groundField_le_topologicalClosure) (fun i => ⟨s i, generator_mem_topologicalClosure i⟩)

theorem residueEmbedding_coe (a : MvPolynomial (Fin e) K₀) : ((specialFiberMap K₀ s a : compositeField K₀ s) : Ω) = MvPolynomial.aeval s a := by
  rw [MvPolynomial.aeval_def]
  change (compositeField K₀ s).subtype (MvPolynomial.eval₂ _ _ a) = _
  rw [MvPolynomial.eval₂_comp_left]
  rfl

theorem residueEmbedding_comp : (algebraMap (compositeField K₀ s) Ω).comp (specialFiberMap K₀ s) = (MvPolynomial.aeval s).toRingHom :=
  RingHom.ext fun a => residueEmbedding_coe a

noncomputable def weightFamily (s : Fin e → Ω) (t : Ω) (m n : ℕ) : (monomialSet e m) × Fin n → Ω :=
  fun q => ((q.1 : Fin e →₀ ℕ).prod fun k d => s k ^ d) * t ^ (q.2 : ℕ)

theorem parameter_spec [CompleteSpace Ω] [IsAlgClosed Ω] (honto : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ K₀, ‖x‖ = r)
    {θ t : Ω} {G : Polynomial (MvPolynomial (Fin e) K₀)} (hGm : G.Monic)
    (hGn : G.natDegree = (minpoly (compositeField K₀ s) θ).natDegree)
    (ht : (G.map (MvPolynomial.aeval s).toRingHom).eval t = 0) (hθt : θ ∈ (compositeField K₀ s)⟮t⟯)
    (hθ : IsIntegral (compositeField K₀ s) θ) :
    (compositeField K₀ s)⟮t⟯ = (compositeField K₀ s)⟮θ⟯ ∧ IsIntegral (compositeField K₀ s) t ∧
      LinearIndependent (compositeField K₀ s) (fun k : Fin G.natDegree => t ^ (k : ℕ)) := by
  set Kc := compositeField K₀ s
  letI := normalizedNormalForm Kc (topologicalClosure_nontrivial honto)
  haveI : CompleteSpace Kc := isClosed_topologicalClosure.completeSpace_coe
  haveI : IsUltrametricDist Kc := ⟨fun a b c => IsUltrametricDist.dist_triangle_max (a : Ω) b c⟩
  set P := G.map (specialFiberMap K₀ s)
  have hPm : P.Monic := hGm.map _
  have hPn : P.natDegree = G.natDegree := hGm.natDegree_map _
  have hPt : aeval t P = 0 := by
    rw [aeval_def, eval₂_eq_eval_map, Polynomial.map_map, residueEmbedding_comp]
    exact ht
  obtain ⟨h1, h2⟩ := adjoin_eq_of_mem hθ P hPm (by rw [hPn, hGn]) hPt hθt
  have hti : IsIntegral Kc t := ⟨P, hPm, by rw [← aeval_def]; exact hPt⟩
  refine ⟨h1, hti, ?_⟩
  have hdeg : (minpoly Kc t).natDegree = G.natDegree := h2.trans hGn.symm
  have hli := (linearIndependent_pow (K := Kc) t).comp (Fin.cast hdeg.symm) (Fin.cast_injective _)
  have he : (fun k : Fin G.natDegree => t ^ (k : ℕ)) =
      (fun i : Fin (minpoly Kc t).natDegree => t ^ (i : ℕ)) ∘ Fin.cast hdeg.symm := by
    funext k
    simp
  rw [he]
  exact hli

theorem linearIndependent_weightedFamily (hG : ∀ G : MvPolynomial (Fin e) Ω, (∀ I, G.coeff I ∈ K₀) → ∀ I, ‖G.coeff I‖ ≤ ‖MvPolynomial.eval s G‖)
    {t : Ω} {n : ℕ} (hγ : LinearIndependent (compositeField K₀ s) (fun k : Fin n => t ^ (k : ℕ))) (m : ℕ) :
    LinearIndependent K₀ (weightFamily s t m n) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc q
  set a : Fin n → MvPolynomial (Fin e) K₀ :=
    fun i => ∑ I : monomialSet e m, MvPolynomial.monomial (I : Fin e →₀ ℕ) (c (I, i))
  have hcoef : ∀ i (I : monomialSet e m), (a i).coeff I = c (I, i) := by
    intro i I
    simp only [a, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_single I]
    · simp
    · intro J _ hJ
      rw [if_neg]
      exact fun h => hJ (Subtype.ext h)
    · simp
  have hsum : ∑ i : Fin n, (specialFiberMap K₀ s (a i)) • t ^ (i : ℕ) = 0 := by
    rw [← hc, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_def (K₀ := compositeField K₀ s), residueEmbedding_coe, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [MvPolynomial.aeval_monomial, smul_def, weightFamily]
    rw [Finsupp.prod]
    change (c (I, i) : Ω) * _ * _ = (c (I, i) : Ω) * _
    ring
  have h0 := Fintype.linearIndependent_iff.1 hγ _ hsum q.2
  have h1 : MvPolynomial.aeval s (a q.2) = 0 := by
    rw [← residueEmbedding_coe, h0]
    rfl
  have h2 := AdmissibleBasis.gaussNorm_le hG (a q.2) q.1
  rw [h1, norm_zero, hcoef] at h2
  exact Subtype.ext (norm_le_zero_iff.1 h2)

end StabilizerClosure
end Desingularization.SemistableReduction.RegularModels.AdditiveCurves
