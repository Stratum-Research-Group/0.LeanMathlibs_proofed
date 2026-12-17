import Desingularization.SemistableReduction.WeightedGaussCompletion.IsometricEmbeddingPair
open scoped Topology
open MvPolynomial Filter

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.DescentToLimitSubring
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames Desingularization.SemistableReduction.AdditivePolynomials.PivotBasis

section
variable {M : Type u} [NormedField M] [IsUltrametricDist M] (K1 : Subfield M)
  (himm : ∀ x : M, x ≠ 0 → ∃ c ∈ K1, ‖x - c‖ < ‖x‖) {m : ℕ}

noncomputable def embeddingDifferenceError (Mx : Matrix (Fin m) (Fin m) M) (χ : MvPolynomial (Fin m × Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField M))
    (Q : IsometricEmbeddingPair M K1) (x : M) : Q.Ω :=
  Q.ι₁ x - Q.ι₂ x - evalLift K1 himm Q.ι₁ χ (entries (transitionMatrix K1 Mx Q))

theorem tendsto_embeddingDifferenceError_zero (p : ℕ) [Fact p.Prime] [CharP M p] (hCone : ExistsRescaledUltralimit.{u})
    {t : ℕ → ℝ} {U : Ultrafilter ℕ} (htpos : ∀ n, 0 < t n) (ht0 : Tendsto t U (𝓝 0))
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
    (hchar : ∀ l, T.IsCharacter (χ l))
    (hstab : ∀ (R : Type u) [CommRing R] [Algebra (Desingularization.NonarchimedeanAnalysis.NormResidueField M) R], ∀ g ∈ T.points R,
      StabilizesSpan (algebraMap (Desingularization.NonarchimedeanAnalysis.NormResidueField M) R) (initialReductions Mx I) g → aeval (entries g) c = 0)
    (hsplit : ∀ (R : Type u) [CommRing R] [Algebra (Desingularization.NonarchimedeanAnalysis.NormResidueField M) R], ∀ g ∈ T.points R,
      aeval (entries g) c = additivePolyEval p d α fun l => aeval (entries g) (χ l))
    (h : Matrix (Fin m) (Fin m) KM) (hh : ∀ a l, h a l ∈ limitSubring K1 RM πM)
    (ha' : A.map πM * h ∈ T.points KM)
    (xs : Fin r → RM) (hxs : ∀ l, πM (xs l) = aeval (entries (A.map πM * h)) (χ l))
    (Xs : RM) (hXs : πM Xs = additivePolyEval p d α fun l => aeval (entries (A.map πM * h)) (χ l))
    (P : ℕ → IsometricEmbeddingPair M K1) :
    (∀ l, Tendsto (fun n => ‖embeddingDifferenceError K1 himm Mx (χ l) (P n) ((xs l : ℕ → M) n)‖ ^ (1 / t n)) U
      (𝓝 0)) ∧
    Tendsto (fun n => ‖(P n).ι₁ ((Xs : ℕ → M) n) - (P n).ι₂ ((Xs : ℕ → M) n)‖ ^ (1 / t n)) U
      (𝓝 0) := by
  classical
  let H : ℕ → Type u := fun n => (P n).Ω
  obtain ⟨KP, nfP, umP, RP, πP, hsurj, hmem, hlim⟩ := hCone H t U htpos
  let hcP : IsGrowthUltralimit H t U KP RP πP := ⟨hmem, hlim, htpos, ht0, hsurj⟩
  let ι₁ : ∀ n, M →+* H n := fun n => (P n).ι₁
  let ι₂ : ∀ n, M →+* H n := fun n => (P n).ι₂
  have hι₁ : ∀ n x, ‖ι₁ n x‖ = ‖x‖ := fun n x => (P n).iso₁ x
  have hι₂ : ∀ n x, ‖ι₂ n x‖ = ‖x‖ := fun n x => (P n).iso₂ x
  have hag : ∀ n, ∀ x ∈ K1, ι₁ n x = ι₂ n x := fun n x hx => (P n).ag x hx
  have hτb : ∀ a l n, ‖transitionMatrix K1 Mx (P n) a l‖ ≤ Real.exp (0 * t n) := fun a l n => by
    rw [zero_mul, Real.exp_zero]; exact norm_transitionMatrix_apply_le_one K1 Mx hMt hMd happ (P n) a l
  let τs : Matrix (Fin m) (Fin m) RP := fun a l =>
    ofExpBound hcP (fun n => transitionMatrix K1 Mx (P n) a l) 0 (hτb a l)
  have hτ : ∀ n, τs.map (evalRingHom RP n) = Mx.map (ι₁ n) * (Mx.map (ι₂ n))⁻¹ := fun n => by
    ext a l; rfl
  have hS := stabilizesSpan_initialReductions_transition K1 himm hcP ι₁ ι₂ hι₁ hι₂ hag Mx hMt hMd hMK I hIK hIb τs hτ
  letI : Algebra (Desingularization.NonarchimedeanAnalysis.NormResidueField M) KP := (residueFieldLift hcP ι₁ hι₁).toAlgebra
  have hφ2 : ∀ k, residueFieldLift hcP ι₂ hι₂ k = residueFieldLift hcP ι₁ hι₁ k := fun k =>
    (residueFieldLift_eq_of_eqOn_subfield hcP K1 himm ι₁ ι₂ hι₁ hι₂ hag k).symm
  let j₁ : KM →ₐ[Desingularization.NonarchimedeanAnalysis.NormResidueField M] KP :=
    { toRingHom := limitFieldMap hcM hcP ι₁ hι₁
      commutes' := fun k => by
        show limitFieldMap hcM hcP ι₁ hι₁ (algebraMap (Desingularization.NonarchimedeanAnalysis.NormResidueField M) KM k) = residueFieldLift hcP ι₁ hι₁ k
        rw [halgM, limitFieldMap_residueFieldLift_id] }
  let j₂ : KM →ₐ[Desingularization.NonarchimedeanAnalysis.NormResidueField M] KP :=
    { toRingHom := limitFieldMap hcM hcP ι₂ hι₂
      commutes' := fun k => by
        show limitFieldMap hcM hcP ι₂ hι₂ (algebraMap (Desingularization.NonarchimedeanAnalysis.NormResidueField M) KM k) = residueFieldLift hcP ι₁ hι₁ k
        rw [halgM, limitFieldMap_residueFieldLift_id, hφ2] }
  have hCP : CharP KP p := by
    have := charP_residueField (E := M) p
    exact charP_of_injective_ringHom (residueFieldLift hcP ι₁ hι₁).injective p
  have hh12 : h.map (limitFieldMap hcM hcP ι₁ hι₁) = h.map (limitFieldMap hcM hcP ι₂ hι₂) := by
    ext a l; exact limitFieldMap_eq_of_eqOn_subfield K1 hcM hcP ι₁ ι₂ hι₁ hι₂ hag (hh a l)
  have hmv := map_limitFieldMap_eq_transition_mul K1 hcM hcP ι₁ ι₂ hι₁ hι₂ hag Mx hMt hMd Ms hMsK hMsd A hA τs hτ
  have hτa : (A.map πM * h).map j₁ = τs.map πP * (A.map πM * h).map j₂ := by
    show (A.map πM * h).map (limitFieldMap hcM hcP ι₁ hι₁) =
      τs.map πP * (A.map πM * h).map (limitFieldMap hcM hcP ι₂ hι₂)
    rw [Matrix.map_mul, Matrix.map_mul, hh12, ← Matrix.mul_assoc, hmv]
  obtain ⟨E1, E2⟩ := map_character_eq_and_additivePolyEval_eq p T (initialReductions Mx I) c χ d α hchar (hstab KP) (hsplit KP) j₁ j₂ _ ha'
    (τs.map πP) hτa hS
  refine ⟨fun l => ?_, ?_⟩
  · have e := E1 l
    rw [← hxs l] at e
    change limitFieldMap hcM hcP ι₁ hι₁ (πM (xs l)) = eval₂ (residueFieldLift hcP ι₁ hι₁)
      (fun z => πP (τs z.1 z.2)) (χ l) + limitFieldMap hcM hcP ι₂ hι₂ (πM (xs l)) at e
    rw [limitFieldMap_map_eq_componentwiseMap, limitFieldMap_map_eq_componentwiseMap, eval₂_residueFieldLift_eq_evalLiftSequences K1 himm hcP ι₁ hι₁ (χ l) (fun z => τs z.1 z.2)] at e
    let z : RP := componentwiseMap hcM hcP ι₁ hι₁ (xs l) - componentwiseMap hcM hcP ι₂ hι₂ (xs l) -
      evalLiftSequences K1 himm hcP ι₁ hι₁ (χ l) (fun z => τs z.1 z.2)
    have hz : πP z = 0 := by
      simp only [z, map_sub, e]; ring
    have := hcP.lim z
    rw [hz, norm_zero] at this
    refine this.congr fun n => ?_
    congr 2
    show evalRingHom RP n z = _
    simp only [z, map_sub, evalRingHom_componentwiseMap, evalRingHom_evalLiftSequences, embeddingDifferenceError]
    rfl
  · have e := E2
    rw [← hXs] at e
    change limitFieldMap hcM hcP ι₁ hι₁ (πM Xs) = limitFieldMap hcM hcP ι₂ hι₂ (πM Xs) at e
    rw [limitFieldMap_map_eq_componentwiseMap, limitFieldMap_map_eq_componentwiseMap] at e
    let z : RP := componentwiseMap hcM hcP ι₁ hι₁ Xs - componentwiseMap hcM hcP ι₂ hι₂ Xs
    have hz : πP z = 0 := by simp only [z, map_sub, e, sub_self]
    have := hcP.lim z
    rw [hz, norm_zero] at this
    refine this.congr fun n => ?_
    rfl

end
end Desingularization.SemistableReduction.AdditivePolynomials.DescentToLimitSubring
