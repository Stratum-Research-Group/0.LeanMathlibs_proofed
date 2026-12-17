import Desingularization.SemistableReduction.WeightedGaussCompletion.LimitSubringMembership
open scoped Topology
open MvPolynomial Filter

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.DescentToLimitSubring
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames Desingularization.SemistableReduction.AdditivePolynomials.PivotBasis

section
variable {M : Type u} [NormedField M] [IsUltrametricDist M] (K1 : Subfield M) {m : ℕ}

theorem aeval_character_mem_limitSubring (himm : ∀ x : M, x ≠ 0 → ∃ c ∈ K1, ‖x - c‖ < ‖x‖) (p : ℕ) [Fact p.Prime]
    [CharP M p] (hCone : ExistsRescaledUltralimit.{u}) (hPairInvariance : ApproxOfEmbeddingPairInvariance.{u} p)
    (hNW : AdditiveSystemApprox p K1) {j : ℕ} (z : Fin j → K1) (hz1 : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p z)
    (hz2 : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (fun s => (z s : M)))
    (P0 : Subfield M) (perf : ∀ x ∈ P0, ∃ y ∈ P0, y ^ p = x)
    (onto : ∀ ρ : ℝ, 0 ≤ ρ → ∃ x ∈ P0, ‖x‖ = ρ)
    {t : ℕ → ℝ} {U : Ultrafilter ℕ} (htpos : ∀ n, 0 < t n) (ht0 : Tendsto t U (𝓝 0))
    (hUc : ∀ K : ℕ, {n | K ≤ n} ∈ U)
    {KM : Type u} [NormedField KM] [IsUltrametricDist KM] {RM : Subring (ℕ → M)} {πM : RM →+* KM}
    (hcM : IsGrowthUltralimit (fun _ => M) t U KM RM πM) [Algebra (Desingularization.NonarchimedeanAnalysis.NormResidueField M) KM]
    (halgM : ∀ k, algebraMap (Desingularization.NonarchimedeanAnalysis.NormResidueField M) KM k = residueFieldLift hcM (fun _ => RingHom.id M) (fun _ _ => rfl) k)
    (Mx : Matrix (Fin m) (Fin m) M) (hMt : IsLowerTriangular Mx) (hMd : ∀ a, Mx a a ≠ 0)
    (hMK : ∀ a, Mx a a ∈ K1)
    (I : Set (MvPolynomial (Fin m) M)) (hIK : ∀ P ∈ I, ∀ α, P.coeff α ∈ K1) (hIb : BoundedTotalDegree I)
    (happ : ∀ ρ : ℝ, 1 < ρ → ∃ M' : Matrix (Fin m) (Fin m) M, (∀ a l, M' a l ∈ K1) ∧
      M'.det ≠ 0 ∧ ∀ a l, ‖(M' * Mx⁻¹) a l‖ ≤ ρ ∧ ‖(Mx * M'⁻¹) a l‖ ≤ ρ)
    (Ms : ℕ → Matrix (Fin m) (Fin m) M) (hMsK : ∀ n a l, Ms n a l ∈ K1)
    (hMsd : ∀ n, (Ms n).det ≠ 0)
    (A : Matrix (Fin m) (Fin m) RM) (hA : ∀ n, A.map (evalRingHom RM n) = Mx * (Ms n)⁻¹)
    {nT : ℕ} (T : UnipotentTower (Desingularization.NonarchimedeanAnalysis.NormResidueField M) m nT) (c : MvPolynomial (Fin m × Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField M)) {r : ℕ}
    (χ : Fin r → MvPolynomial (Fin m × Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField M)) (d : Fin r → ℕ) (α : Fin r → ℕ → Desingularization.NonarchimedeanAnalysis.NormResidueField M)
    (hAn : IsAnisotropic p d α) (hchar : ∀ l, T.IsCharacter (χ l))
    (hstab : ∀ (R : Type u) [CommRing R] [Algebra (Desingularization.NonarchimedeanAnalysis.NormResidueField M) R], ∀ g ∈ T.points R,
      StabilizesSpan (algebraMap (Desingularization.NonarchimedeanAnalysis.NormResidueField M) R) (initialReductions Mx I) g → aeval (entries g) c = 0)
    (hsplit : ∀ (R : Type u) [CommRing R] [Algebra (Desingularization.NonarchimedeanAnalysis.NormResidueField M) R], ∀ g ∈ T.points R,
      aeval (entries g) c = additivePolyEval p d α fun l => aeval (entries g) (χ l))
    (h : Matrix (Fin m) (Fin m) KM) (hh : ∀ a l, h a l ∈ limitSubring K1 RM πM)
    (ha' : A.map πM * h ∈ T.points KM) :
    ∀ l, aeval (entries (A.map πM * h)) (χ l) ∈ limitSubring K1 RM πM := by
  classical
  choose xs hxs using fun l => hcM.surj (aeval (entries (A.map πM * h)) (χ l))
  let Xs : RM := ∑ l, ∑ i ∈ Finset.range (d l + 1),
    valuationRingToSubring hcM (fun _ => RingHom.id M) (fun _ _ => rfl) (residueLift K1 himm (α l i)) * xs l ^ p ^ i
  have hXs : πM Xs = additivePolyEval p d α fun l => aeval (entries (A.map πM * h)) (χ l) := by
    simp only [Xs, additivePolyEval, map_sum, map_mul, map_pow, hxs, halgM, residueFieldLift_eq_residueLift hcM K1 himm]
  have hXn : ∀ n, (Xs : ℕ → M) n = evalLiftedAdditiveSystem K1 himm p d α (fun l => (xs l : ℕ → M) n) := by
    intro n
    show evalRingHom RM n Xs = _
    simp only [Xs, map_sum, map_mul, map_pow, evalRingHom_valuationRingToSubring, evalLiftedAdditiveSystem, evalAdditiveSystem, RingHom.id_apply]
    rfl
  have hT := fun P => tendsto_embeddingDifferenceError_zero K1 himm p hCone htpos ht0 hcM halgM Mx hMt hMd hMK I hIK hIb happ
    Ms hMsK hMsd A hA T c χ d α hchar hstab hsplit h hh ha' xs hxs Xs hXs P
  let e : Option (Fin r) → ℕ → IsometricEmbeddingPair M K1 → ℝ := fun i n Q => match i with
    | some l => ‖embeddingDifferenceError K1 himm Mx (χ l) Q ((xs l : ℕ → M) n)‖
    | none => ‖Q.ι₁ ((Xs : ℕ → M) n) - Q.ι₂ ((Xs : ℕ → M) n)‖
  have hTe : ∀ P : ℕ → IsometricEmbeddingPair M K1, ∀ i, Tendsto (fun n => e i n (P n) ^ (1 / t n)) U (𝓝 0) := by
    intro P i
    cases i with
    | none => exact (hT P).2
    | some l => exact (hT P).1 l
  have hgood := fun C : ℝ => eventually_forall_le_exp_neg_of_tendsto K1 htpos e hTe C
  obtain ⟨n₀, hn₀⟩ := Ultrafilter.nonempty_of_mem (hgood 1)
  have hε1 : Real.exp (-1 * t n₀) < 1 :=
    (Real.exp_lt_exp.2 (by nlinarith [htpos n₀] : -1 * t n₀ < 0)).trans_eq Real.exp_zero
  obtain ⟨θ, hθ1, hθ⟩ := exists_lt_one_norm_evalLift_transitionMatrix_le K1 himm p hPairInvariance hNW z hz1 hz2 P0 perf onto Mx hMt hMd happ χ d α
    hAn (fun l => (xs l : ℕ → M) n₀) (Real.exp_pos _).le hε1
    (fun Q => ⟨fun l => hn₀ Q (some l), by rw [← hXn]; exact hn₀ Q none⟩)
  intro l
  rw [← hxs l]
  refine mem_limitSubring_of_embedding_dist_le K1 p hPairInvariance z hz1 hz2 hUc hcM (xs l) (le_max_right θ 0) (max_lt hθ1 one_pos)
    (fun C => {n | ∀ Q i, e i n Q ≤ Real.exp (-(C : ℝ) * t n)}) (fun C => hgood C) ?_
  intro C n hn Q
  have hs : Q.ι₁ ((xs l : ℕ → M) n) - Q.ι₂ ((xs l : ℕ → M) n) =
      embeddingDifferenceError K1 himm Mx (χ l) Q ((xs l : ℕ → M) n) +
        evalLift K1 himm Q.ι₁ (χ l) (entries (transitionMatrix K1 Mx Q)) := by
    simp only [embeddingDifferenceError]; ring
  rw [hs]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · exact (hn Q (some l)).trans (le_max_right _ _)
  · exact (hθ Q l).trans ((le_max_left θ 0).trans (le_max_left _ _))

end
end Desingularization.SemistableReduction.AdditivePolynomials.DescentToLimitSubring
