import Desingularization.LogResolution.UniformizationStates.MvPolyIndependence
open Polynomial IntermediateField
open scoped Matrix

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields
namespace ClosureOfAdjoinRange

variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {K₀ : Subfield Ω} {e : ℕ} {s : Fin e → Ω}

noncomputable def evalIntoClosure (K₀ : Subfield Ω) (s : Fin e → Ω) : MvPolynomial (Fin e) K₀ →+* closureAdjoinRange K₀ s :=
  MvPolynomial.eval₂Hom (Subfield.inclusion le_closureAdjoinRange) (fun i => ⟨s i, apply_mem_closureAdjoinRange i⟩)

theorem coe_evalIntoClosure (a : MvPolynomial (Fin e) K₀) : ((evalIntoClosure K₀ s a : closureAdjoinRange K₀ s) : Ω) = MvPolynomial.aeval s a := by
  rw [MvPolynomial.aeval_def]
  change (closureAdjoinRange K₀ s).subtype (MvPolynomial.eval₂ _ _ a) = _
  rw [MvPolynomial.eval₂_comp_left]; rfl

theorem algebraMap_comp_evalIntoClosure : (algebraMap (closureAdjoinRange K₀ s) Ω).comp (evalIntoClosure K₀ s) = (MvPolynomial.aeval s).toRingHom :=
  RingHom.ext fun a => coe_evalIntoClosure a

noncomputable def monomialSpanFamily (s : Fin e → Ω) (t : Ω) (m n : ℕ) : (monomialExponentsLE e m) × Fin n → Ω :=
  fun q => ((q.1 : Fin e →₀ ℕ).prod fun k d => s k ^ d) * t ^ (q.2 : ℕ)

theorem adjoin_root_eq_adjoin_and_linearIndependent_pow [CompleteSpace Ω] [IsAlgClosed Ω] (honto : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ K₀, ‖x‖ = r)
    {θ t : Ω} {G : Polynomial (MvPolynomial (Fin e) K₀)} (hGm : G.Monic)
    (hGn : G.natDegree = (minpoly (closureAdjoinRange K₀ s) θ).natDegree)
    (ht : (G.map (MvPolynomial.aeval s).toRingHom).eval t = 0) (hθt : θ ∈ (closureAdjoinRange K₀ s)⟮t⟯)
    (hθ : IsIntegral (closureAdjoinRange K₀ s) θ) :
    (closureAdjoinRange K₀ s)⟮t⟯ = (closureAdjoinRange K₀ s)⟮θ⟯ ∧ IsIntegral (closureAdjoinRange K₀ s) t ∧
      LinearIndependent (closureAdjoinRange K₀ s) (fun k : Fin G.natDegree => t ^ (k : ℕ)) := by
  set Kc := closureAdjoinRange K₀ s
  letI := nontriviallyNormedFieldOfExistsOneLtNorm Kc (exists_one_lt_norm_mem_closureAdjoinRange honto)
  haveI : CompleteSpace Kc := isClosed_closureAdjoinRange.completeSpace_coe
  haveI : IsUltrametricDist Kc := ⟨fun a b c => IsUltrametricDist.dist_triangle_max (a : Ω) b c⟩
  set P := G.map (evalIntoClosure K₀ s)
  have hPm : P.Monic := hGm.map _
  have hPn : P.natDegree = G.natDegree := hGm.natDegree_map _
  have hPt : aeval t P = 0 := by
    rw [aeval_def, eval₂_eq_eval_map, Polynomial.map_map, algebraMap_comp_evalIntoClosure]; exact ht
  obtain ⟨h1, h2⟩ := adjoin_simple_eq_of_mem hθ P hPm (by rw [hPn, hGn]) hPt hθt
  have hti : IsIntegral Kc t := ⟨P, hPm, by rw [← aeval_def]; exact hPt⟩
  refine ⟨h1, hti, ?_⟩
  have hdeg : (minpoly Kc t).natDegree = G.natDegree := h2.trans hGn.symm
  have hli := (linearIndependent_pow (K := Kc) t).comp (Fin.cast hdeg.symm) (Fin.cast_injective _)
  have he : (fun k : Fin G.natDegree => t ^ (k : ℕ)) =
      (fun i : Fin (minpoly Kc t).natDegree => t ^ (i : ℕ)) ∘ Fin.cast hdeg.symm := by
    funext k; simp
  rw [he]; exact hli

theorem linearIndependent_monomialSpanFamily (hG : ∀ G : MvPolynomial (Fin e) Ω, (∀ I, G.coeff I ∈ K₀) → ∀ I, ‖G.coeff I‖ ≤ ‖MvPolynomial.eval s G‖)
    {t : Ω} {n : ℕ} (hγ : LinearIndependent (closureAdjoinRange K₀ s) (fun k : Fin n => t ^ (k : ℕ))) (m : ℕ) :
    LinearIndependent K₀ (monomialSpanFamily s t m n) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc q
  set a : Fin n → MvPolynomial (Fin e) K₀ :=
    fun i => ∑ I : monomialExponentsLE e m, MvPolynomial.monomial (I : Fin e →₀ ℕ) (c (I, i))
  have hcoef : ∀ i (I : monomialExponentsLE e m), (a i).coeff I = c (I, i) := by
    intro i I
    simp only [a, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_single I]
    · simp
    · intro J _ hJ; rw [if_neg]; exact fun h => hJ (Subtype.ext h)
    · simp
  have hsum : ∑ i : Fin n, (evalIntoClosure K₀ s (a i)) • t ^ (i : ℕ) = 0 := by
    rw [← hc, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [subfield_smul_eq_mul (K₀ := closureAdjoinRange K₀ s), coe_evalIntoClosure, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [MvPolynomial.aeval_monomial, subfield_smul_eq_mul, monomialSpanFamily]
    rw [Finsupp.prod]
    change (c (I, i) : Ω) * _ * _ = (c (I, i) : Ω) * _
    ring
  have h0 := Fintype.linearIndependent_iff.1 hγ _ hsum q.2
  have h1 : MvPolynomial.aeval s (a q.2) = 0 := by rw [← coe_evalIntoClosure, h0]; rfl
  have h2 := ApproximateSpan.norm_coeff_le_norm_aeval hG (a q.2) q.1
  rw [h1, norm_zero, hcoef] at h2
  exact Subtype.ext (norm_le_zero_iff.1 h2)

end ClosureOfAdjoinRange
end Desingularization.LogResolution.AlgClosedValuedFields
