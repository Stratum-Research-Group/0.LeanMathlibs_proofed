import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.AdditiveParametrization

open Set Polynomial

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
namespace AdditivePolynomialFamily

section
variable {κ : Type*} [Field κ] [IsAlgClosed κ] (p : ℕ) [hp : Fact p.Prime] [CharP κ p]

noncomputable def sumSkewComp {e : ℕ} (χ Q : Fin e → κ[X]) : κ[X] := ∑ l, additivePolyComp p (χ l) (Q l)

lemma evalAdditive_sumSkewComp {e : ℕ} (χ Q : Fin e → κ[X]) (t : κ) :
    evalAdditive p (sumSkewComp p χ Q) t = evalCharacter p χ (fun l => evalAdditive p (Q l) t) := by
  simp [sumSkewComp, evalCharacter, evalAdditive_sum_left, evalAdditive_additivePolyComp]

lemma additivePolyComp_sumSkewComp {e : ℕ} (χ Q : Fin e → κ[X]) (u : κ[X]) :
    additivePolyComp p (sumSkewComp p χ Q) u = sumSkewComp p χ (fun l => additivePolyComp p (Q l) u) :=
  evalAdditive_ext p fun t => by simp [evalAdditive_additivePolyComp, evalAdditive_sumSkewComp]

lemma coeff_additivePolyComp (a b : κ[X]) {D d : ℕ} (ha : a.natDegree ≤ D) (hb : b.natDegree ≤ d) :
    (additivePolyComp p a b).coeff (D + d) = a.coeff D * b.coeff d ^ p ^ D := by
  have pD : p ^ D ≠ 0 := pow_ne_zero _ hp.out.ne_zero
  by_cases a0 : a = 0
  · simp [a0]
  by_cases b0 : b = 0
  · simp [b0, zero_pow pD]
  by_cases h : a.natDegree = D ∧ b.natDegree = d
  · obtain ⟨rfl, rfl⟩ := h
    rw [← natDegree_additivePolyComp p a0 b0]
    exact leadingCoeff_additivePolyComp p a b
  · have h1 : (additivePolyComp p a b).natDegree < D + d := by
      rw [natDegree_additivePolyComp p a0 b0]; omega
    rw [coeff_eq_zero_of_natDegree_lt h1]
    rcases Nat.lt_or_ge a.natDegree D with h2 | h2
    · rw [coeff_eq_zero_of_natDegree_lt h2, zero_mul]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega : b.natDegree < d), zero_pow pD, mul_zero]

lemma natDegree_le_characterDegree {e : ℕ} (χ : Fin e → κ[X]) (l : Fin e) : (χ l).natDegree ≤ characterDegree χ :=
  Finset.le_sup (f := fun i => (χ i).natDegree) (Finset.mem_univ l)

lemma natDegree_sumSkewComp_le {e : ℕ} (χ Q : Fin e → κ[X]) {d : ℕ} (hQ : ∀ l, (Q l).natDegree ≤ d) :
    (sumSkewComp p χ Q).natDegree ≤ characterDegree χ + d :=
  natDegree_sum_le_of_forall_le _ _ fun l _ =>
    (natDegree_additivePolyComp_le p _ _).trans (add_le_add (natDegree_le_characterDegree χ l) (hQ l))

lemma coeff_sumSkewComp {e : ℕ} (χ Q : Fin e → κ[X]) {d : ℕ} (hQ : ∀ l, (Q l).natDegree ≤ d) :
    (sumSkewComp p χ Q).coeff (characterDegree χ + d) =
      ∑ l, (Q l).coeff d ^ p ^ characterDegree χ * (χ l).coeff (characterDegree χ) := by
  simp only [sumSkewComp, finsetSum_coeff]
  exact Finset.sum_congr rfl fun l _ => by
    rw [coeff_additivePolyComp p _ _ (natDegree_le_characterDegree χ l) (hQ l), mul_comm]

lemma exists_coeff_characterDegree_ne_zero {e : ℕ} {χ : Fin e → κ[X]} (hχ : χ ≠ 0) :
    ∃ l, (χ l).coeff (characterDegree χ) ≠ 0 := by
  obtain ⟨l', hl'⟩ := Function.ne_iff.1 hχ
  obtain ⟨l, -, hl⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin e))
    ⟨l', Finset.mem_univ _⟩ fun i => (χ i).natDegree
  change characterDegree χ = _ at hl
  by_cases h0 : χ l = 0
  · have : characterDegree χ = 0 := by rw [hl, h0, natDegree_zero]
    refine ⟨l', ?_⟩
    have h1 : (χ l').natDegree = 0 := by have := natDegree_le_characterDegree χ l'; omega
    rw [this, ← h1]
    exact leadingCoeff_ne_zero.2 hl'
  · exact ⟨l, by rw [hl]; exact leadingCoeff_ne_zero.2 h0⟩

lemma exists_natDegree_sumSkewComp_eq_of_det_ne_zero {e : ℕ} (d : Fin e → ℕ) (Q : Fin e → Fin e → κ[X])
    (hQ : ∀ i l, (Q i l).natDegree ≤ d i)
    (hdet : (Matrix.of fun i l => (Q i l).coeff (d i)).det ≠ 0) {χ : Fin e → κ[X]} (hχ : χ ≠ 0) :
    ∃ i, sumSkewComp p χ (Q i) ≠ 0 ∧ (sumSkewComp p χ (Q i)).natDegree = characterDegree χ + d i := by
  have : ExpChar κ p := ExpChar.prime hp.out
  set D := characterDegree χ
  let m := Matrix.of fun i l => (Q i l).coeff (d i)
  let c : Fin e → κ := fun l => (χ l).coeff D
  have c0 : c ≠ 0 := by
    obtain ⟨l, hl⟩ := exists_coeff_characterDegree_ne_zero hχ
    exact Function.ne_iff.2 ⟨l, hl⟩
  have hd' : ((iterateFrobenius κ p D).mapMatrix m).det ≠ 0 := by
    rw [← RingHom.map_det]; simp only [iterateFrobenius_def]; exact pow_ne_zero _ hdet
  have hv : Matrix.mulVec ((iterateFrobenius κ p D).mapMatrix m) c ≠ 0 := fun h =>
    hd' (Matrix.exists_mulVec_eq_zero_iff.1 ⟨c, c0, h⟩)
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
  have e1 : (sumSkewComp p χ (Q i)).coeff (D + d i) ≠ 0 := by
    rw [coeff_sumSkewComp p χ (Q i) (hQ i)]
    change _ ≠ (0 : κ) at hi
    convert hi using 1
    simp [Matrix.mulVec, dotProduct, m, c, iterateFrobenius_def, D]
  refine ⟨i, fun h => e1 (by rw [h, coeff_zero]), ?_⟩
  exact natDegree_eq_of_le_of_coeff_ne_zero (natDegree_sumSkewComp_le p χ (Q i) (hQ i)) e1

end

section
variable {κ : Type*} [Field κ] [IsAlgClosed κ] (p : ℕ) [hp : Fact p.Prime] [CharP κ p]
  {G : Type*} [Group G] {e : ℕ}

def IsAdditive {A : Type*} [Add A] (f : A → G) : Prop := ∀ s t, f (s + t) = f s * f t

lemma IsAdditive.map_zero {A : Type*} [AddGroup A] {f : A → G} (h : IsAdditive f) : f 0 = 1 := by
  have := h 0 0
  rw [add_zero] at this
  exact mul_left_cancel (a := f 0) (by rw [mul_one, ← this])

lemma IsAdditive.map_sub_eq_one_of_eq {A : Type*} [AddGroup A] {f : A → G} (h : IsAdditive f) {a b : A} (e : f a = f b) :
    f (a - b) = 1 := by
  have := h (a - b) b
  rw [sub_add_cancel, e] at this
  exact mul_right_cancel (b := f b) (by rw [one_mul, ← this])

def NoPolynomialLineInKernel (Θ : (Fin e → κ) → G) : Prop :=
  ∀ R : Fin e → κ[X], (∀ t, Θ (fun l => evalAdditive p (R l) t) = 1) → R = 0

def IsPolynomialParametrization (f : κ → G) (Θ : (Fin e → κ) → G) (P : κ[X]) (Q : Fin e → κ[X]) : Prop :=
  P ≠ 0 ∧ ∀ t, f (evalAdditive p P t) = Θ fun l => evalAdditive p (Q l) t

variable {p} {Θ : (Fin e → κ) → G}

lemma eq_of_forall_evalAdditive_eq (hΘ : IsAdditive Θ) (hN : NoPolynomialLineInKernel p Θ) {R R' : Fin e → κ[X]}
    (h : ∀ t, Θ (fun l => evalAdditive p (R l) t) = Θ (fun l => evalAdditive p (R' l) t)) : R = R' := by
  have := hN (R - R') fun t => by
    have := hΘ.map_sub_eq_one_of_eq (h t)
    convert this using 2
    funext l
    simp [evalAdditive_sub_left]
  exact sub_eq_zero.1 this

lemma mem_coe_top_subfield (x : κ) : x ∈ ((⊤ : Subfield κ) : Set κ) := Subfield.mem_top x

lemma sumSkewComp_natDegree_add_eq_of_isPolynomialParametrization (hΘ : IsAdditive Θ) (hN : NoPolynomialLineInKernel p Θ) {f : κ → G} {P P' : κ[X]} {Q Q' : Fin e → κ[X]}
    (h1 : IsPolynomialParametrization p f Θ P Q) (h2 : IsPolynomialParametrization p f Θ P' Q') (χ : Fin e → κ[X]) :
    (sumSkewComp p χ Q = 0 ↔ sumSkewComp p χ Q' = 0) ∧ (sumSkewComp p χ Q ≠ 0 →
      (sumSkewComp p χ Q).natDegree + P'.natDegree = (sumSkewComp p χ Q').natDegree + P.natDegree) := by
  obtain ⟨u, w, -, -, u0, e⟩ := right_ore_condition_finite p (⊤ : Subfield κ) (fun x _ => mem_coe_top_subfield x)
    (fun _ : Unit => P) (fun _ => P') (fun _ _ => mem_coe_top_subfield _) (fun _ _ => mem_coe_top_subfield _)
    (fun _ => h2.1)
  have e' : additivePolyComp p P u = additivePolyComp p P' (w ()) := e ()
  have w0 : w () ≠ 0 := fun h => additivePolyComp_ne_zero p h1.1 u0 (by rw [e', h, additivePolyComp_zero_right])
  have hQ : (fun l => additivePolyComp p (Q l) u) = fun l => additivePolyComp p (Q' l) (w ()) := eq_of_forall_evalAdditive_eq hΘ hN fun t => by
    simp only [evalAdditive_additivePolyComp]
    rw [← h1.2, ← h2.2, ← evalAdditive_additivePolyComp, ← evalAdditive_additivePolyComp, e']
  have hv : additivePolyComp p (sumSkewComp p χ Q) u = additivePolyComp p (sumSkewComp p χ Q') (w ()) := by rw [additivePolyComp_sumSkewComp, additivePolyComp_sumSkewComp, hQ]
  have dP := congrArg natDegree e'
  rw [natDegree_additivePolyComp p h1.1 u0, natDegree_additivePolyComp p h2.1 w0] at dP
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun h => ?_⟩
  · by_contra h'
    exact additivePolyComp_ne_zero p h' w0 (by rw [← hv, h, additivePolyComp_zero_left])
  · by_contra h'
    exact additivePolyComp_ne_zero p h' u0 (by rw [hv, h, additivePolyComp_zero_left])
  · have h' : sumSkewComp p χ Q' ≠ 0 := fun h' => additivePolyComp_ne_zero p h u0 (by rw [hv, h', additivePolyComp_zero_left])
    have := congrArg natDegree hv
    rw [natDegree_additivePolyComp p h u0, natDegree_additivePolyComp p h' w0] at this
    omega

lemma sumSkewComp_single (l : Fin e) (R : Fin e → κ[X]) : sumSkewComp p (Pi.single l 1) R = R l := by
  classical
  rw [sumSkewComp, Finset.sum_eq_single l (fun b _ hb => by rw [Pi.single_eq_of_ne hb, additivePolyComp_zero_left])
    (fun h => (h (Finset.mem_univ _)).elim), Pi.single_eq_same, additivePolyComp_one_left]

lemma natDegree_le_of_isPolynomialParametrization_swap (hΘ : IsAdditive Θ) (hN : NoPolynomialLineInKernel p Θ) {f : κ → G} {P P₂ : κ[X]} {Q Q₂ : Fin e → κ[X]}
    (h1 : IsPolynomialParametrization p f Θ P Q) (h2 : IsPolynomialParametrization p f Θ P₂ Q₂) (l : Fin e)
    (d1 : P₂.natDegree = (Q l).natDegree) (d2 : (Q₂ l).natDegree = P.natDegree) :
    (Q l).natDegree ≤ P.natDegree := by
  by_cases hq : Q l = 0
  · rw [hq, natDegree_zero]; exact Nat.zero_le _
  obtain ⟨-, h4⟩ := sumSkewComp_natDegree_add_eq_of_isPolynomialParametrization hΘ hN h1 h2 (Pi.single l 1)
  rw [sumSkewComp_single, sumSkewComp_single] at h4
  have := h4 hq
  omega

lemma isAdditive_ext {F F' : (Fin e → κ) → G} (hF : IsAdditive F) (hF' : IsAdditive F')
    (h : ∀ i s, F (Pi.single i s) = F' (Pi.single i s)) (z : Fin e → κ) : F z = F' z := by
  classical
  have key : ∀ s : Finset (Fin e),
      F (∑ i ∈ s, Pi.single i (z i)) = F' (∑ i ∈ s, Pi.single i (z i)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [hF.map_zero, hF'.map_zero]
    | insert a s ha ih => rw [Finset.sum_insert ha, hF, hF', ih, h]
  have := key Finset.univ
  rwa [Finset.univ_sum_single] at this

end

end AdditivePolynomialFamily
end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
