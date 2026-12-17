import Desingularization.LogResolution.SphericallyCompleteFields.UltrafilterExpBounds
open scoped Topology
open MvPolynomial Filter

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.LiftedCoefficientDescent
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AdditivePolynomials.PivotBasis

section
variable {M : Type u} [NormedField M] [IsUltrametricDist M] (K1 : Subfield M)
  (himm : ∀ x : M, x ≠ 0 → ∃ c ∈ K1, ‖x - c‖ < ‖x‖)

lemma norm_sub_le_max_norm {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] (a b : Ω) :
    ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  rw [sub_eq_add_neg, ← norm_neg b]
  exact IsUltrametricDist.norm_add_le_max _ _

theorem exists_mem_norm_sub_le_of_forall_embeddingPair_le (p : ℕ) [CharP M p] (hPairInvariance : ApproxOfEmbeddingPairInvariant.{u} p) {j : ℕ} (z : Fin j → K1)
    (hz1 : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p z) (hz2 : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (fun s => (z s : M))) (a : M) {r r' : ℝ} (h0 : 0 ≤ r)
    (hlt : r < r') (hall : ∀ Q : IsometricEmbeddingPair M K1, ‖Q.ι₁ a - Q.ι₂ a‖ ≤ r) : ∃ c ∈ K1, ‖a - c‖ ≤ r' :=
  hPairInvariance M K1 j z hz1 hz2 a r r' h0 hlt fun Ω _ _ ι₁ ι₂ hiso hag =>
    hall (IsometricEmbeddingPair.mk Ω ι₁ ι₂ (fun x => (hiso x).1) (fun x => (hiso x).2) hag)

lemma exists_bound_lt_one {r : ℕ} (f : Fin r → ℝ) (hf : ∀ l, f l < 1) (b : ℝ) (hb : b < 1) :
    ∃ θ : ℝ, θ < 1 ∧ b ≤ θ ∧ ∀ l, f l ≤ θ := by
  rcases isEmpty_or_nonempty (Fin r) with h | h
  · exact ⟨b, hb, le_rfl, fun l => isEmptyElim l⟩
  · obtain ⟨l₁, hl₁⟩ := Finite.exists_max f
    exact ⟨max b (f l₁), max_lt hb (hf l₁), le_max_left _ _,
      fun l => (hl₁ l).trans (le_max_right _ _)⟩

lemma norm_firstEmbedding_sub_secondEmbedding_le (Q : IsometricEmbeddingPair M K1) {x c : M} (hc : c ∈ K1) : ‖Q.ι₁ x - Q.ι₂ x‖ ≤ ‖x - c‖ := by
  have h : Q.ι₁ x - Q.ι₂ x = Q.ι₁ (x - c) - Q.ι₂ (x - c) := by
    rw [map_sub, map_sub, Q.ag c hc]; ring
  rw [h]
  refine (norm_sub_le_max_norm _ _).trans (max_le ?_ ?_)
  · rw [Q.iso₁]
  · rw [Q.iso₂]

noncomputable def additiveSystemEvalLifted (p : ℕ) {r : ℕ} (d : Fin r → ℕ) (α : Fin r → ℕ → Desingularization.NonarchimedeanAnalysis.NormResidueField M) (x : Fin r → M) : M :=
  additiveSystemEval p (RingHom.id M) d (fun l i (_ : Fin 1) => ((residueLift K1 himm (α l i) : normValuationSubring M) : M)) x 0

theorem exists_lt_one_forall_norm_evalLiftedCoeffs_le (p : ℕ) [Fact p.Prime] [CharP M p] (hPairInvariance : ApproxOfEmbeddingPairInvariant.{u} p) (hNW : DistLtOneOfAdditiveSystem p K1)
    {j : ℕ} (z : Fin j → K1) (hz1 : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p z) (hz2 : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (fun s => (z s : M)))
    (P0 : Subfield M) (perf : ∀ x ∈ P0, ∃ y ∈ P0, y ^ p = x)
    (onto : ∀ ρ : ℝ, 0 ≤ ρ → ∃ x ∈ P0, ‖x‖ = ρ)
    {m r : ℕ} (Mx : Matrix (Fin m) (Fin m) M) (hMt : IsLowerTriangular Mx) (hMd : ∀ a, Mx a a ≠ 0)
    (happ : ∀ ρ : ℝ, 1 < ρ → ∃ M' : Matrix (Fin m) (Fin m) M, (∀ a l, M' a l ∈ K1) ∧
      M'.det ≠ 0 ∧ ∀ a l, ‖(M' * Mx⁻¹) a l‖ ≤ ρ ∧ ‖(Mx * M'⁻¹) a l‖ ≤ ρ)
    (χ : Fin r → MvPolynomial (Fin m × Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField M)) (d : Fin r → ℕ) (α : Fin r → ℕ → Desingularization.NonarchimedeanAnalysis.NormResidueField M)
    (hA : IsAnisotropicPrincipalPart p d α) (x : Fin r → M) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε < 1)
    (hgood : ∀ Q : IsometricEmbeddingPair M K1, (∀ l, ‖liftedEquationError K1 himm Mx (χ l) Q (x l)‖ ≤ ε) ∧
      ‖Q.ι₁ (additiveSystemEvalLifted K1 himm p d α x) - Q.ι₂ (additiveSystemEvalLifted K1 himm p d α x)‖ ≤ ε) :
    ∃ θ : ℝ, θ < 1 ∧ ∀ (Q : IsometricEmbeddingPair M K1) l,
      ‖evalLiftedCoeffs K1 himm Q.ι₁ (χ l) (entries (embeddingRatioMatrix K1 Mx Q))‖ ≤ θ := by
  have hev1 : ∀ (Q : IsometricEmbeddingPair M K1) l, ‖evalLiftedCoeffs K1 himm Q.ι₁ (χ l) (entries (embeddingRatioMatrix K1 Mx Q))‖ ≤ 1 :=
    fun Q l => norm_evalLiftedCoeffs_le_one K1 himm Q.ι₁ Q.iso₁ (χ l) _ fun i => norm_embeddingRatioMatrix_apply_le_one K1 Mx hMt hMd happ Q _ _
  have hsplit : ∀ (Q : IsometricEmbeddingPair M K1) l, Q.ι₁ (x l) - Q.ι₂ (x l) =
      liftedEquationError K1 himm Mx (χ l) Q (x l) + evalLiftedCoeffs K1 himm Q.ι₁ (χ l) (entries (embeddingRatioMatrix K1 Mx Q)) := by
    intro Q l; simp only [liftedEquationError]; ring
  have hdd1 : ∀ l, distToSubfield (x l) K1 ≤ 1 := fun l => distToSubfield_le_of_forall_lt fun r' hr' => by
    refine exists_mem_norm_sub_le_of_forall_embeddingPair_le K1 p hPairInvariance z hz1 hz2 (x l) zero_le_one hr' fun Q => ?_
    rw [hsplit]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (((hgood Q).1 l).trans hε.le) (hev1 Q l))
  have hdd2 : distToSubfield (additiveSystemEvalLifted K1 himm p d α x) K1 < 1 := by
    obtain ⟨c, hc, hle⟩ := exists_mem_norm_sub_le_of_forall_embeddingPair_le K1 p hPairInvariance z hz1 hz2 (additiveSystemEvalLifted K1 himm p d α x) hε0
      (by linarith : ε < (ε + 1) / 2) fun Q => (hgood Q).2
    exact lt_of_le_of_lt (distToSubfield_le_of_mem hc hle) (by linarith)
  have hnw := hNW r 1 d (fun l i _ => ((residueLift K1 himm (α l i) : normValuationSubring M) : M))
    (fun l i b => ⟨residueLift_mem K1 himm _, norm_residueLift_le_one K1 himm _⟩)
    (fun y l₀ => ⟨0, norm_pow_le_norm_sum_of_isAnisotropicPrincipalPart p P0 perf onto d α hA (fun l => residueLift K1 himm (α l (d l)))
      (fun l => residue_residueLift K1 himm _) y l₀⟩) x hdd1 (fun b => by
        have hb : b = 0 := Subsingleton.elim _ _
        subst hb; exact hdd2)
  choose c hc hlt using fun l => exists_mem_norm_sub_lt_of_distToSubfield_lt (hnw l)
  obtain ⟨θ, hθ1, hεθ, hθ⟩ := exists_bound_lt_one (fun l => ‖x l - c l‖) hlt ε hε
  refine ⟨θ, hθ1, fun Q l => ?_⟩
  have heq : evalLiftedCoeffs K1 himm Q.ι₁ (χ l) (entries (embeddingRatioMatrix K1 Mx Q)) =
      (Q.ι₁ (x l) - Q.ι₂ (x l)) - liftedEquationError K1 himm Mx (χ l) Q (x l) := by
    rw [hsplit]; ring
  rw [heq]
  exact (norm_sub_le_max_norm _ _).trans (max_le ((norm_firstEmbedding_sub_secondEmbedding_le K1 Q (hc l)).trans (hθ l))
    (((hgood Q).1 l).trans hεθ))

end
end Desingularization.LogResolution.AdditivePolynomials.LiftedCoefficientDescent
