import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.InitialFrames.PointEvaluation
open MvPowerSeries Filter
open scoped Topology

universe u

namespace Desingularization.SemistableReduction.AffinoidFrames.PointSpecialization
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {P Q : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
    [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q] {m : ℕ}

def IsNormBoundedSpecialization (i : P →+* Q) (K' : Subfield P) (A : Subring P) (hKA : ∀ x ∈ K', x ∈ A)
    (w : Fin m → P) (hwA : ∀ l, w l ∈ A) (ω : Fin m → Q) (χ : A →+* Q) : Prop :=
  (∀ a, ‖χ a‖ ≤ ‖(a : P)‖) ∧ (∀ x (hx : x ∈ K'), χ ⟨x, hKA x hx⟩ = i x) ∧
    ∀ l, χ ⟨w l, hwA l⟩ = ω l

lemma specialization_evalAt_eq_evalAt_map {i : P →+* Q} {K' : Subfield P} {A : Subring P} (hAc : IsClosed (A : Set P))
    {hKA : ∀ x ∈ K', x ∈ A} {w : Fin m → P} {hwA : ∀ l, w l ∈ A} (hw : ∀ l, ‖w l‖ ≤ 1)
    {ω : Fin m → Q} {χ : A →+* Q} (hχ : IsNormBoundedSpecialization i K' A hKA w hwA ω χ)
    {c : MvPowerSeries (Fin m) P} (hc : Desingularization.NonarchimedeanAnalysis.IsRestricted c) (hcK : ∀ I, coeff I c ∈ K')
    (h : Desingularization.NonarchimedeanAnalysis.evalTsum w c ∈ A) : χ ⟨Desingularization.NonarchimedeanAnalysis.evalTsum w c, h⟩ = Desingularization.NonarchimedeanAnalysis.evalTsum ω (map i c) := by
  have key := map_evalAt_of_mem_subring hAc χ hχ.1 hw hwA hc (fun I => hKA _ (hcK I))
  rw [show (⟨Desingularization.NonarchimedeanAnalysis.evalTsum w c, h⟩ : A) = ⟨Desingularization.NonarchimedeanAnalysis.evalTsum w c, evalAt_mem_of_isClosed hAc hw hwA hc (fun I => hKA _ (hcK I))⟩
    from rfl, key]
  congr 1
  · funext l
    exact hχ.2.2 l
  · ext I
    rw [coeff_mapCoeffs, coeff_map]
    exact hχ.2.1 _ (hcK I)

lemma specialization_eq_evalAt_of_memTateAlgebra {i : P →+* Q} {K' : Subfield P} {A : Subring P} (hAc : IsClosed (A : Set P))
    {hKA : ∀ x ∈ K', x ∈ A} {w : Fin m → P} {hwA : ∀ l, w l ∈ A} (hw : ∀ l, ‖w l‖ ≤ 1)
    {ω : Fin m → Q} {χ : A →+* Q} (hχ : IsNormBoundedSpecialization i K' A hKA w hwA ω χ) {ρ : ℝ} {y : P}
    (hy : MemTateAlgebra K' w ρ y) (h : y ∈ A) :
    χ ⟨y, h⟩ = Desingularization.NonarchimedeanAnalysis.evalTsum ω (map i (Classical.choose hy)) := by
  obtain ⟨hc, hcK, he⟩ := Classical.choose_spec hy
  have h' : Desingularization.NonarchimedeanAnalysis.evalTsum w (Classical.choose hy) ∈ A := by
    rw [he]
    exact h
  rw [show (⟨y, h⟩ : A) = ⟨Desingularization.NonarchimedeanAnalysis.evalTsum w (Classical.choose hy), h'⟩ from Subtype.ext he.symm]
  exact specialization_evalAt_eq_evalAt_map hAc hw hχ hc (fun I => (hcK I).1) h'

lemma isNormBoundedSpecialization_ext {i : P →+* Q} {K' : Subfield P} {A : Subring P} (hAc : IsClosed (A : Set P))
    {hKA : ∀ x ∈ K', x ∈ A} {w : Fin m → P} {hwA : ∀ l, w l ∈ A} (hw : ∀ l, ‖w l‖ ≤ 1)
    {ω : Fin m → Q} {s : ℕ} {b : Fin s → P} (hbA : ∀ j, b j ∈ A)
    (hspan : ∀ y ∈ A, ∃ c : Fin s → P, (∀ j, MemTateAlgebra K' w ‖y‖ (c j)) ∧ y = ∑ j, c j * b j)
    {χ₁ χ₂ : A →+* Q} (h₁ : IsNormBoundedSpecialization i K' A hKA w hwA ω χ₁) (h₂ : IsNormBoundedSpecialization i K' A hKA w hwA ω χ₂)
    (hb : ∀ j, χ₁ ⟨b j, hbA j⟩ = χ₂ ⟨b j, hbA j⟩) : χ₁ = χ₂ := by
  ext ⟨a, ha⟩
  obtain ⟨c, hc, hac⟩ := hspan a ha
  have hcA : ∀ j, c j ∈ A := fun j => by
    obtain ⟨hr, hK, he⟩ := Classical.choose_spec (hc j)
    exact he ▸ evalAt_mem_of_isClosed hAc hw hwA hr (fun I => hKA _ (hK I).1)
  have e : (⟨a, ha⟩ : A) = ∑ j, (⟨c j, hcA j⟩ : A) * ⟨b j, hbA j⟩ := by
    apply Subtype.ext
    simp [hac]
  rw [e, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_mul, hb j, specialization_eq_evalAt_of_memTateAlgebra hAc hw h₁ (hc j), specialization_eq_evalAt_of_memTateAlgebra hAc hw h₂ (hc j)]

end

section
open Polynomial
variable {P Q : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
    [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q] {m : ℕ}

noncomputable def evalCoeffPolynomial (i : P →+* Q) (ω : Fin m → Q) (d : ℕ)
    (mk : ℕ → MvPowerSeries (Fin m) P) : Q[X] :=
  ∑ k ∈ Finset.range (d + 1), Polynomial.C (Desingularization.NonarchimedeanAnalysis.evalTsum ω (map i (mk k))) * Polynomial.X ^ k

lemma evalCoeffPolynomial_ne_zero (i : P →+* Q) (ω : Fin m → Q) {d : ℕ} {mk : ℕ → MvPowerSeries (Fin m) P}
    (h : mk d = 1) : evalCoeffPolynomial i ω d mk ≠ 0 := by
  intro h0
  have hc := congrArg (fun p => Polynomial.coeff p d) h0
  simp [evalCoeffPolynomial, h, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_one] at hc

lemma isRoot_evalCoeffPolynomial_specialization {i : P →+* Q} {K' : Subfield P} {A : Subring P} (hAc : IsClosed (A : Set P))
    {hKA : ∀ x ∈ K', x ∈ A} {w : Fin m → P} {hwA : ∀ l, w l ∈ A} (hw : ∀ l, ‖w l‖ ≤ 1)
    {ω : Fin m → Q} {χ : A →+* Q} (hχ : IsNormBoundedSpecialization i K' A hKA w hwA ω χ) {y : P} (hyA : y ∈ A)
    {d : ℕ} {mk : ℕ → MvPowerSeries (Fin m) P}
    (hmk : ∀ j, Desingularization.NonarchimedeanAnalysis.IsRestricted (mk j) ∧ ∀ I, coeff I (mk j) ∈ K' ∧ ‖coeff I (mk j)‖ ≤ 1)
    (hrel : ∑ j ∈ Finset.range (d + 1), Desingularization.NonarchimedeanAnalysis.evalTsum w (mk j) * y ^ j = 0) :
    (evalCoeffPolynomial i ω d mk).IsRoot (χ ⟨y, hyA⟩) := by
  have he : ∀ k, Desingularization.NonarchimedeanAnalysis.evalTsum w (mk k) ∈ A := fun k =>
    evalAt_mem_of_isClosed hAc hw hwA (hmk k).1 (fun I => hKA _ ((hmk k).2 I).1)
  have e : (∑ k ∈ Finset.range (d + 1), (⟨Desingularization.NonarchimedeanAnalysis.evalTsum w (mk k), he k⟩ : A) * ⟨y, hyA⟩ ^ k) = 0 := by
    apply Subtype.ext
    simpa using hrel
  have hs := congrArg χ e
  rw [map_sum, map_zero] at hs
  simp only [map_mul, map_pow] at hs
  show Polynomial.eval _ _ = 0
  simp only [evalCoeffPolynomial, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  rw [← hs]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [specialization_evalAt_eq_evalAt_map hAc hw hχ (hmk k).1 (fun I => ((hmk k).2 I).1)]

end
end Desingularization.SemistableReduction.AffinoidFrames.PointSpecialization
