import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.DiagonalExponent
open scoped Topology
open MvPolynomial Filter

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.DefectDescent
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.ReducedBasisExtension

section
variable {M : Type u} [NormedField M] [IsUltrametricDist M] (K1 : Subfield M) {m : ℕ}

theorem generator_mem (himm : ∀ x : M, x ≠ 0 → ∃ c ∈ K1, ‖x - c‖ < ‖x‖) (p : ℕ) [Fact p.Prime]
    [CharP M p] (hCone : cone.{u}) (hPairInvariant : IsPairInvariant.{u} p)
    (hNW : numWindows p K1) {j : ℕ} (z : Fin j → K1) (hz1 : IsOrthogonalBasis p z)
    (hz2 : IsOrthogonalBasis p (fun s => (z s : M)))
    (P0 : Subfield M) (perf : ∀ x ∈ P0, ∃ y ∈ P0, y ^ p = x)
    (onto : ∀ ρ : ℝ, 0 ≤ ρ → ∃ x ∈ P0, ‖x‖ = ρ)
    {t : ℕ → ℝ} {U : Ultrafilter ℕ} (htpos : ∀ n, 0 < t n) (ht0 : Tendsto t U (𝓝 0))
    (hUc : ∀ K : ℕ, {n | K ≤ n} ∈ U)
    {KM : Type u} [NormedField KM] [IsUltrametricDist KM] {RM : Subring (ℕ → M)} {πM : RM →+* KM}
    (hcM : CauchyData (fun _ => M) t U KM RM πM) [Algebra (residue M) KM]
    (halgM : ∀ k, algebraMap (residue M) KM k = forwardMap hcM (fun _ => RingHom.id M) (fun _ _ => rfl) k)
    (Mx : Matrix (Fin m) (Fin m) M) (hMt : IsLowerTriangular Mx) (hMd : ∀ a, Mx a a ≠ 0)
    (hMK : ∀ a, Mx a a ∈ K1)
    (I : Set (MvPolynomial (Fin m) M)) (hIK : ∀ P ∈ I, ∀ α, P.coeff α ∈ K1) (hIb : BoundedDegree I)
    (happ : ∀ ρ : ℝ, 1 < ρ → ∃ M' : Matrix (Fin m) (Fin m) M, (∀ a l, M' a l ∈ K1) ∧
      M'.det ≠ 0 ∧ ∀ a l, ‖(M' * Mx⁻¹) a l‖ ≤ ρ ∧ ‖(Mx * M'⁻¹) a l‖ ≤ ρ)
    (Ms : ℕ → Matrix (Fin m) (Fin m) M) (hMsK : ∀ n a l, Ms n a l ∈ K1)
    (hMsd : ∀ n, (Ms n).det ≠ 0)
    (A : Matrix (Fin m) (Fin m) RM) (hA : ∀ n, A.map (evaluation RM n) = Mx * (Ms n)⁻¹)
    {nT : ℕ} (T : Tower (residue M) m nT) (c : MvPolynomial (Fin m × Fin m) (residue M)) {r : ℕ}
    (χ : Fin r → MvPolynomial (Fin m × Fin m) (residue M)) (d : Fin r → ℕ) (α : Fin r → ℕ → residue M)
    (hAn : IsAnisotropic p d α) (hchar : ∀ l, T.IsCharacteristic (χ l))
    (hstab : ∀ (R : Type u) [CommRing R] [Algebra (residue M) R], ∀ g ∈ T.image R,
      Stabilizer (algebraMap (residue M) R) (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree.reduction Mx I) g → aeval (entry g) c = 0)
    (hsplit : ∀ (R : Type u) [CommRing R] [Algebra (residue M) R], ∀ g ∈ T.image R,
      aeval (entry g) c = addOne p d α fun l => aeval (entry g) (χ l))
    (h : Matrix (Fin m) (Fin m) KM) (hh : ∀ a l, h a l ∈ coefficientMap K1 RM πM)
    (ha' : A.map πM * h ∈ T.image KM) :
    ∀ l, aeval (entry (A.map πM * h)) (χ l) ∈ coefficientMap K1 RM πM := by
  classical
  choose xs hxs using fun l => hcM.surj (aeval (entry (A.map πM * h)) (χ l))
  let Xs : RM := ∑ l, ∑ i ∈ Finset.range (d l + 1),
    Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.ReducedBasisExtension.backwardMap hcM (fun _ => RingHom.id M) (fun _ _ => rfl) (liftMap K1 himm (α l i)) * xs l ^ p ^ i
  have hXs : πM Xs = addOne p d α fun l => aeval (entry (A.map πM * h)) (χ l) := by
    simp only [Xs, addOne, map_sum, map_mul, map_pow, hxs, halgM, liftHom_eq_lift hcM K1 himm]
  have hXn : ∀ n, (Xs : ℕ → M) n = additiveMap K1 himm p d α (fun l => (xs l : ℕ → M) n) := by
    intro n
    show evaluation RM n Xs = _
    simp only [Xs, map_sum, map_mul, map_pow, eval_ringHom, additiveMap, additiveSystem, RingHom.id_apply]
    rfl
  have hT := fun P => pairing_seq_eq K1 himm p hCone htpos ht0 hcM halgM Mx hMt hMd hMK I hIK hIb happ
    Ms hMsK hMsd A hA T c χ d α hchar hstab hsplit h hh ha' xs hxs Xs hXs P
  let e : Option (Fin r) → ℕ → EmbeddingPair M K1 → ℝ := fun i n Q => match i with
    | some l => ‖errorTerm K1 himm Mx (χ l) Q ((xs l : ℕ → M) n)‖
    | none => ‖Q.ι₁ ((Xs : ℕ → M) n) - Q.ι₂ ((Xs : ℕ → M) n)‖
  have hTe : ∀ P : ℕ → EmbeddingPair M K1, ∀ i, Tendsto (fun n => e i n (P n) ^ (1 / t n)) U (𝓝 0) := by
    intro P i
    cases i with
    | none => exact (hT P).2
    | some l => exact (hT P).1 l
  have hgood := fun C : ℝ => exists_admissible_set K1 htpos e hTe C
  obtain ⟨n₀, hn₀⟩ := Ultrafilter.nonempty_of_mem (hgood 1)
  have hε1 : Real.exp (-1 * t n₀) < 1 :=
    (Real.exp_lt_exp.2 (by nlinarith [htpos n₀] : -1 * t n₀ < 0)).trans_eq Real.exp_zero
  obtain ⟨θ, hθ1, hθ⟩ := newtonIteration_norm_lt K1 himm p hPairInvariant hNW z hz1 hz2 P0 perf onto Mx hMt hMd happ χ d α
    hAn (fun l => (xs l : ℕ → M) n₀) (Real.exp_pos _).le hε1
    (fun Q => ⟨fun l => hn₀ Q (some l), by rw [← hXn]; exact hn₀ Q none⟩)
  intro l
  rw [← hxs l]
  refine diag_mem K1 p hPairInvariant z hz1 hz2 hUc hcM (xs l) (le_max_right θ 0) (max_lt hθ1 one_pos)
    (fun C => {n | ∀ Q i, e i n Q ≤ Real.exp (-(C : ℝ) * t n)}) (fun C => hgood C) ?_
  intro C n hn Q
  have hs : Q.ι₁ ((xs l : ℕ → M) n) - Q.ι₂ ((xs l : ℕ → M) n) =
      errorTerm K1 himm Mx (χ l) Q ((xs l : ℕ → M) n) +
        leftEvaluation K1 himm Q.ι₁ (χ l) (entry (quotientTwist K1 Mx Q)) := by
    simp only [errorTerm]; ring
  rw [hs]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · exact (hn Q (some l)).trans (le_max_right _ _)
  · exact (hθ Q l).trans ((le_max_left θ 0).trans (le_max_left _ _))

end
end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.DefectDescent
