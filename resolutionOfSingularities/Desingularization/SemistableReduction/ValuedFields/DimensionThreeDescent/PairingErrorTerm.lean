import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.EmbeddingPair
open scoped Topology
open MvPolynomial Filter

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.DefectDescent
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.ReducedBasisExtension

section
variable {M : Type u} [NormedField M] [IsUltrametricDist M] (K1 : Subfield M)
  (himm : ∀ x : M, x ≠ 0 → ∃ c ∈ K1, ‖x - c‖ < ‖x‖) {m : ℕ}

noncomputable def errorTerm (Mx : Matrix (Fin m) (Fin m) M) (χ : MvPolynomial (Fin m × Fin m) (residue M))
    (Q : EmbeddingPair M K1) (x : M) : Q.Ω :=
  Q.ι₁ x - Q.ι₂ x - leftEvaluation K1 himm Q.ι₁ χ (entry (quotientTwist K1 Mx Q))

theorem pairing_seq_eq (p : ℕ) [Fact p.Prime] [CharP M p] (hCone : cone.{u})
    {t : ℕ → ℝ} {U : Ultrafilter ℕ} (htpos : ∀ n, 0 < t n) (ht0 : Tendsto t U (𝓝 0))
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
    (hchar : ∀ l, T.IsCharacteristic (χ l))
    (hstab : ∀ (R : Type u) [CommRing R] [Algebra (residue M) R], ∀ g ∈ T.image R,
      Stabilizer (algebraMap (residue M) R) (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree.reduction Mx I) g → aeval (entry g) c = 0)
    (hsplit : ∀ (R : Type u) [CommRing R] [Algebra (residue M) R], ∀ g ∈ T.image R,
      aeval (entry g) c = addOne p d α fun l => aeval (entry g) (χ l))
    (h : Matrix (Fin m) (Fin m) KM) (hh : ∀ a l, h a l ∈ coefficientMap K1 RM πM)
    (ha' : A.map πM * h ∈ T.image KM)
    (xs : Fin r → RM) (hxs : ∀ l, πM (xs l) = aeval (entry (A.map πM * h)) (χ l))
    (Xs : RM) (hXs : πM Xs = addOne p d α fun l => aeval (entry (A.map πM * h)) (χ l))
    (P : ℕ → EmbeddingPair M K1) :
    (∀ l, Tendsto (fun n => ‖errorTerm K1 himm Mx (χ l) (P n) ((xs l : ℕ → M) n)‖ ^ (1 / t n)) U
      (𝓝 0)) ∧
    Tendsto (fun n => ‖(P n).ι₁ ((Xs : ℕ → M) n) - (P n).ι₂ ((Xs : ℕ → M) n)‖ ^ (1 / t n)) U
      (𝓝 0) := by
  classical
  let H : ℕ → Type u := fun n => (P n).Ω
  obtain ⟨KP, nfP, umP, RP, πP, hsurj, hmem, hlim⟩ := hCone H t U htpos
  let hcP : CauchyData H t U KP RP πP := ⟨hmem, hlim, htpos, ht0, hsurj⟩
  let ι₁ : ∀ n, M →+* H n := fun n => (P n).ι₁
  let ι₂ : ∀ n, M →+* H n := fun n => (P n).ι₂
  have hι₁ : ∀ n x, ‖ι₁ n x‖ = ‖x‖ := fun n x => (P n).iso₁ x
  have hι₂ : ∀ n x, ‖ι₂ n x‖ = ‖x‖ := fun n x => (P n).iso₂ x
  have hag : ∀ n, ∀ x ∈ K1, ι₁ n x = ι₂ n x := fun n x hx => (P n).ag x hx
  have hτb : ∀ a l n, ‖quotientTwist K1 Mx (P n) a l‖ ≤ Real.exp (0 * t n) := fun a l n => by
    rw [zero_mul, Real.exp_zero]; exact automorphism_integral K1 Mx hMt hMd happ (P n) a l
  let τs : Matrix (Fin m) (Fin m) RP := fun a l =>
    toRing hcP (fun n => quotientTwist K1 Mx (P n) a l) 0 (hτb a l)
  have hτ : ∀ n, τs.map (evaluation RP n) = Mx.map (ι₁ n) * (Mx.map (ι₂ n))⁻¹ := fun n => by
    ext a l; rfl
  have hS := stabilizer_automorphism K1 himm hcP ι₁ ι₂ hι₁ hι₂ hag Mx hMt hMd hMK I hIK hIb τs hτ
  letI : Algebra (residue M) KP := (forwardMap hcP ι₁ hι₁).toAlgebra
  have hφ2 : ∀ k, forwardMap hcP ι₂ hι₂ k = forwardMap hcP ι₁ hι₁ k := fun k =>
    (liftHom_eq_of_agree hcP K1 himm ι₁ ι₂ hι₁ hι₂ hag k).symm
  let j₁ : KM →ₐ[residue M] KP :=
    { toRingHom := inclusionMap hcM hcP ι₁ hι₁
      commutes' := fun k => by
        show inclusionMap hcM hcP ι₁ hι₁ (algebraMap (residue M) KM k) = forwardMap hcP ι₁ hι₁ k
        rw [halgM, comparisonMap_liftHom_eq_id] }
  let j₂ : KM →ₐ[residue M] KP :=
    { toRingHom := inclusionMap hcM hcP ι₂ hι₂
      commutes' := fun k => by
        show inclusionMap hcM hcP ι₂ hι₂ (algebraMap (residue M) KM k) = forwardMap hcP ι₁ hι₁ k
        rw [halgM, comparisonMap_liftHom_eq_id, hφ2] }
  have hCP : CharP KP p := by
    have := charP_residueField (E := M) p
    exact charP_of_injective_ringHom (forwardMap hcP ι₁ hι₁).injective p
  have hh12 : h.map (inclusionMap hcM hcP ι₁ hι₁) = h.map (inclusionMap hcM hcP ι₂ hι₂) := by
    ext a l; exact comparisonMap_agree K1 hcM hcP ι₁ ι₂ hι₁ hι₂ hag (hh a l)
  have hmv := automorphism_ne_self K1 hcM hcP ι₁ ι₂ hι₁ hι₂ hag Mx hMt hMd Ms hMsK hMsd A hA τs hτ
  have hτa : (A.map πM * h).map j₁ = τs.map πP * (A.map πM * h).map j₂ := by
    show (A.map πM * h).map (inclusionMap hcM hcP ι₁ hι₁) =
      τs.map πP * (A.map πM * h).map (inclusionMap hcM hcP ι₂ hι₂)
    rw [Matrix.map_mul, Matrix.map_mul, hh12, ← Matrix.mul_assoc, hmv]
  obtain ⟨E1, E2⟩ := pairing_algebraMap p T (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree.reduction Mx I) c χ d α hchar (hstab KP) (hsplit KP) j₁ j₂ _ ha'
    (τs.map πP) hτa hS
  refine ⟨fun l => ?_, ?_⟩
  · have e := E1 l
    rw [← hxs l] at e
    change inclusionMap hcM hcP ι₁ hι₁ (πM (xs l)) = eval₂ (forwardMap hcP ι₁ hι₁)
      (fun z => πP (τs z.1 z.2)) (χ l) + inclusionMap hcM hcP ι₂ hι₂ (πM (xs l)) at e
    rw [comparisonMap_uniformizer, comparisonMap_uniformizer, eval₂_liftEval K1 himm hcP ι₁ hι₁ (χ l) (fun z => τs z.1 z.2)] at e
    let z : RP := backwardMap hcM hcP ι₁ hι₁ (xs l) - backwardMap hcM hcP ι₂ hι₂ (xs l) -
      twoSidedEvaluation K1 himm hcP ι₁ hι₁ (χ l) (fun z => τs z.1 z.2)
    have hz : πP z = 0 := by
      simp only [z, map_sub, e]; ring
    have := hcP.lim z
    rw [hz, norm_zero] at this
    refine this.congr fun n => ?_
    congr 2
    show evaluation RP n z = _
    simp only [z, map_sub, residueEval_psi, residueEval_liftEval, errorTerm]
    rfl
  · have e := E2
    rw [← hXs] at e
    change inclusionMap hcM hcP ι₁ hι₁ (πM Xs) = inclusionMap hcM hcP ι₂ hι₂ (πM Xs) at e
    rw [comparisonMap_uniformizer, comparisonMap_uniformizer] at e
    let z : RP := backwardMap hcM hcP ι₁ hι₁ Xs - backwardMap hcM hcP ι₂ hι₂ Xs
    have hz : πP z = 0 := by simp only [z, map_sub, e, sub_self]
    have := hcP.lim z
    rw [hz, norm_zero] at this
    refine this.congr fun n => ?_
    rfl

end
end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.DefectDescent
