import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.InitialFrames.NormBoundedSpecialization
open MvPowerSeries Filter
open scoped Topology

universe u

namespace Desingularization.SemistableReduction.AffinoidFrames.PointSpecialization
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

theorem exists_mem_separating_specializations {P Q : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
    [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q] {m s : ℕ}
    (i : P →+* Q) (K' : Subfield P) (A : Subring P) (hAc : IsClosed (A : Set P))
    (hKA : ∀ x ∈ K', x ∈ A) (hK'onto : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ K', ‖x‖ = r)
    (w : Fin m → P) (hwA : ∀ l, w l ∈ A) (hw : ∀ l, ‖w l‖ ≤ 1)
    (b : Fin s → P) (hbA : ∀ j, b j ∈ A) (hb : ∀ j, ‖b j‖ ≤ 1)
    (hspan : ∀ y ∈ A, ∃ c : Fin s → P, (∀ j, MemTateAlgebra K' w ‖y‖ (c j)) ∧ y = ∑ j, c j * b j)
    (hμ : ∀ y ∈ A, ‖y‖ ≤ 1 → ∃ (d : ℕ) (mk : ℕ → MvPowerSeries (Fin m) P),
      (∀ j, Desingularization.NonarchimedeanAnalysis.IsRestricted (mk j) ∧ ∀ I, coeff I (mk j) ∈ K' ∧ ‖coeff I (mk j)‖ ≤ 1) ∧ mk d = 1 ∧
      ∑ j ∈ Finset.range (d + 1), Desingularization.NonarchimedeanAnalysis.evalTsum w (mk j) * y ^ j = 0)
    (ω : Fin m → Q) :
    ∃ (y : P) (hy : y ∈ A), ‖y‖ ≤ 1 ∧ ∀ χ₁ χ₂ : A →+* Q,
      (∀ a, ‖χ₁ a‖ ≤ ‖(a : P)‖) → (∀ a, ‖χ₂ a‖ ≤ ‖(a : P)‖) →
      (∀ x (hx : x ∈ K'), χ₁ ⟨x, hKA x hx⟩ = i x) → (∀ x (hx : x ∈ K'), χ₂ ⟨x, hKA x hx⟩ = i x) →
      (∀ l, χ₁ ⟨w l, hwA l⟩ = ω l) → (∀ l, χ₂ ⟨w l, hwA l⟩ = ω l) →
      χ₁ ⟨y, hy⟩ = χ₂ ⟨y, hy⟩ → χ₁ = χ₂ := by
  classical
  choose d mk hmk hmk1 hrel using fun j => hμ (b j) (hbA j) (hb j)
  set V : Set (Fin s → Q) := Set.pi Set.univ (fun j => {x | (evalCoeffPolynomial i ω (d j) (mk j)).IsRoot x})
    with hV
  have hVf : V.Finite :=
    Set.Finite.pi fun j => Polynomial.finite_setOfPred_isRoot (evalCoeffPolynomial_ne_zero i ω (hmk1 j))
  let D : (Fin s → Q) → (Fin s → Q) → Polynomial Q := fun u u' =>
    ∑ j, Polynomial.C (u j - u' j) * Polynomial.X ^ (j : ℕ)
  have hD : ∀ u u', u ≠ u' → D u u' ≠ 0 := by
    intro u u' hne h0
    apply hne; funext j
    have := congrArg (fun p => Polynomial.coeff p (j : ℕ)) h0
    simp only [D, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Fin.val_inj,
      Polynomial.coeff_zero] at this
    simpa [sub_eq_zero] using this
  set B : Set Q := ⋃ u ∈ V, ⋃ u' ∈ V, {x | u ≠ u' ∧ (D u u').IsRoot x} with hB
  have hBf : B.Finite := hVf.biUnion fun u _ => hVf.biUnion fun u' _ => by
    by_cases h : u = u'
    · simp [h]
    · exact (Polynomial.finite_setOfPred_isRoot (hD u u' h)).subset fun x hx => hx.2
  have hSinf : {x : P | x ∈ K' ∧ ‖x‖ ≤ 1}.Infinite := by
    intro hS
    apply Set.Icc_infinite (zero_lt_one' ℝ)
    refine (hS.image (fun x : P => ‖x‖)).subset ?_
    rintro r ⟨h0, h1⟩
    obtain ⟨x, hx, hxr⟩ := hK'onto r h0
    exact ⟨x, ⟨hx, hxr ▸ h1⟩, hxr⟩
  have hiS := hSinf.image i.injective.injOn
  obtain ⟨_, ⟨t, ⟨htK, ht1⟩, rfl⟩, htB⟩ := (hiS.sdiff hBf).nonempty
  have htA := hKA t htK
  have hyA : ∑ j : Fin s, t ^ (j : ℕ) * b j ∈ A :=
    A.sum_mem fun j _ => A.mul_mem (A.pow_mem htA _) (hbA j)
  refine ⟨∑ j : Fin s, t ^ (j : ℕ) * b j, hyA, ?_, ?_⟩
  · apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
    intro j _
    rw [norm_mul, norm_pow]
    exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) ht1) (norm_nonneg _) (hb j)
  · intro χ₁ χ₂ a1 a2 k1 k2 w1 w2 hy
    have g1 : IsNormBoundedSpecialization i K' A hKA w hwA ω χ₁ := ⟨a1, k1, w1⟩
    have g2 : IsNormBoundedSpecialization i K' A hKA w hwA ω χ₂ := ⟨a2, k2, w2⟩
    have hv : ∀ χ, IsNormBoundedSpecialization i K' A hKA w hwA ω χ → (fun j => χ ⟨b j, hbA j⟩) ∈ V :=
      fun χ hχ j _ => isRoot_evalCoeffPolynomial_specialization hAc hw hχ (hbA j) (hmk j) (hrel j)
    have hval : ∀ χ : A →+* Q, IsNormBoundedSpecialization i K' A hKA w hwA ω χ → ∀ h,
        χ ⟨∑ j : Fin s, t ^ (j : ℕ) * b j, h⟩ = ∑ j : Fin s, i t ^ (j : ℕ) * χ ⟨b j, hbA j⟩ := by
      intro χ hχ h
      have e : (⟨∑ j : Fin s, t ^ (j : ℕ) * b j, h⟩ : A) =
          ∑ j : Fin s, (⟨t, htA⟩ : A) ^ (j : ℕ) * ⟨b j, hbA j⟩ := by
        apply Subtype.ext; simp
      rw [e, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, map_pow, hχ.2.1 t htK]
    have hvv : (fun j => χ₁ ⟨b j, hbA j⟩) = (fun j => χ₂ ⟨b j, hbA j⟩) := by
      by_contra hne
      apply htB
      refine Set.mem_biUnion (hv χ₁ g1) (Set.mem_biUnion (hv χ₂ g2) ⟨hne, ?_⟩)
      show Polynomial.eval _ _ = 0
      have := congrArg₂ (· - ·) (hval χ₁ g1 hyA) (hval χ₂ g2 hyA)
      simp only [hy, sub_self] at this
      simp only [D, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      rw [this, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    exact isNormBoundedSpecialization_ext hAc hw hbA hspan g1 g2 fun j => congrFun hvv j

end Desingularization.SemistableReduction.AffinoidFrames.PointSpecialization
