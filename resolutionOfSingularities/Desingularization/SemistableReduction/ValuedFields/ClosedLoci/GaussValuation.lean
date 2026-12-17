import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.FractionValuation
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.GaussValuation

section
variable {j : ℕ} {S : Type u} [NormedField S] [IsUltrametricDist S] (l : ℝ≥0)

noncomputable def gaussianWeight (F : MvPolynomial (Fin j) S) (I : Fin j →₀ ℕ) : ℝ≥0 :=
  ‖F.coeff I‖₊ * l ^ I.degree

noncomputable def gaussianNorm (F : MvPolynomial (Fin j) S) : ℝ≥0 := F.support.sup (gaussianWeight l F)

lemma coeff_le_gaussNorm (F : MvPolynomial (Fin j) S) (I : Fin j →₀ ℕ) : gaussianWeight l F I ≤ gaussianNorm l F := by
  by_cases h : I ∈ F.support
  · exact Finset.le_sup (f := gaussianWeight l F) h
  · rw [MvPolynomial.notMem_support_iff] at h
    simp [gaussianWeight, h]

lemma gaussNorm_le (F : MvPolynomial (Fin j) S) (C : ℝ≥0) (h : ∀ I, gaussianWeight l F I ≤ C) : gaussianNorm l F ≤ C :=
  Finset.sup_le fun I _ => h I

lemma gaussNorm_zero : gaussianNorm l (0 : MvPolynomial (Fin j) S) = 0 := by simp [gaussianNorm]

lemma gaussNorm_one : gaussianNorm l (1 : MvPolynomial (Fin j) S) = 1 := by
  apply le_antisymm
  · apply gaussNorm_le
    intro I
    rw [gaussianWeight, MvPolynomial.coeff_one]
    split_ifs with h
    · subst h; simp
    · simp
  · have := coeff_le_gaussNorm l (1 : MvPolynomial (Fin j) S) 0
    simpa [gaussianWeight] using this

lemma generatorNorm_add (F G : MvPolynomial (Fin j) S) : gaussianNorm l (F + G) ≤ max (gaussianNorm l F) (gaussianNorm l G) := by
  apply gaussNorm_le
  intro I
  rw [gaussianWeight, MvPolynomial.coeff_add_apply]
  calc ‖F.coeff I + G.coeff I‖₊ * l ^ I.degree
      ≤ max ‖F.coeff I‖₊ ‖G.coeff I‖₊ * l ^ I.degree :=
        mul_le_mul_left (IsUltrametricDist.nnnorm_add_le_max _ _) _
    _ = max (gaussianWeight l F I) (gaussianWeight l G I) := by rw [gaussianWeight, gaussianWeight]; exact max_mul_of_nonneg _ _ (by positivity)
    _ ≤ max (gaussianNorm l F) (gaussianNorm l G) := max_le_max (coeff_le_gaussNorm l F I) (coeff_le_gaussNorm l G I)

lemma gaussNorm_mul_le (F G : MvPolynomial (Fin j) S) : gaussianNorm l (F * G) ≤ gaussianNorm l F * gaussianNorm l G := by
  apply gaussNorm_le
  intro n
  rw [gaussianWeight, MvPolynomial.coeff_mul]
  have hne : (Finset.HasAntidiagonal.antidiagonal n).Nonempty := ⟨(n, 0), by simp⟩
  obtain ⟨x, hx, hxe⟩ := Finset.exists_mem_eq_sup (Finset.HasAntidiagonal.antidiagonal n) hne
    (fun x => ‖F.coeff x.1 * G.coeff x.2‖₊)
  have h1 := Finset.nnnorm_sum_le_sup_nnnorm (Finset.HasAntidiagonal.antidiagonal n)
    (fun x => F.coeff x.1 * G.coeff x.2)
  rw [hxe] at h1
  replace hx := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
  calc ‖∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, F.coeff x.1 * G.coeff x.2‖₊ * l ^ n.degree
      ≤ ‖F.coeff x.1 * G.coeff x.2‖₊ * l ^ n.degree := mul_le_mul_left h1 _
    _ = gaussianWeight l F x.1 * gaussianWeight l G x.2 := by
        rw [gaussianWeight, gaussianWeight, ← hx, map_add, pow_add, nnnorm_mul]; ring
    _ ≤ gaussianNorm l F * gaussianNorm l G := mul_le_mul' (coeff_le_gaussNorm l F _) (coeff_le_gaussNorm l G _)

lemma gaussNorm_pos {F : MvPolynomial (Fin j) S} (hl : 0 < l) (hF : F ≠ 0) : 0 < gaussianNorm l F := by
  obtain ⟨I, hI⟩ := (MvPolynomial.support_nonempty).2 hF
  refine lt_of_lt_of_le ?_ (coeff_le_gaussNorm l F I)
  rw [MvPolynomial.mem_support_iff] at hI
  exact mul_pos (nnnorm_pos.2 hI) (pow_pos hl _)

lemma mem_support_of_coeff_pos {F : MvPolynomial (Fin j) S} {I : Fin j →₀ ℕ} (h : 0 < gaussianWeight l F I) : I ∈ F.support := by
  rw [MvPolynomial.mem_support_iff]
  intro h0
  simp [gaussianWeight, h0] at h

lemma exists_dominating (hl : 0 < l) {F : MvPolynomial (Fin j) S} (hF : F ≠ 0) :
    ∃ I₀, gaussianWeight l F I₀ = gaussianNorm l F ∧ ∀ I, gaussianWeight l F I = gaussianNorm l F →
      (MonomialOrder.lex : MonomialOrder (Fin j)).toSyn I ≤
        (MonomialOrder.lex : MonomialOrder (Fin j)).toSyn I₀ := by
  classical
  have hne : (F.support.filter (fun I => gaussianWeight l F I = gaussianNorm l F)).Nonempty := by
    obtain ⟨I, hI, he⟩ := Finset.exists_mem_eq_sup F.support ((MvPolynomial.support_nonempty).2 hF) (gaussianWeight l F)
    exact ⟨I, Finset.mem_filter.2 ⟨hI, he.symm⟩⟩
  obtain ⟨I₀, h0, hmax⟩ := Finset.exists_max_image _
    (fun I => (MonomialOrder.lex : MonomialOrder (Fin j)).toSyn I) hne
  refine ⟨I₀, (Finset.mem_filter.1 h0).2, fun I hI => hmax I (Finset.mem_filter.2 ⟨mem_support_of_coeff_pos l ?_, hI⟩)⟩
  rw [hI]; exact gaussNorm_pos l hl hF

lemma le_gaussNorm_mul (hl : 0 < l) (F G : MvPolynomial (Fin j) S) : gaussianNorm l F * gaussianNorm l G ≤ gaussianNorm l (F * G) := by
  classical
  by_cases hF : F = 0
  · simp [hF, gaussNorm_zero]
  by_cases hG : G = 0
  · simp [hG, gaussNorm_zero]
  obtain ⟨I₀, hI₀, hImax⟩ := exists_dominating l hl hF
  obtain ⟨J₀, hJ₀, hJmax⟩ := exists_dominating l hl hG
  set m : MonomialOrder (Fin j) := MonomialOrder.lex
  have pF := gaussNorm_pos l hl hF
  have pG := gaussNorm_pos l hl hG
  set n := I₀ + J₀ with hn
  set f := fun x : (Fin j →₀ ℕ) × (Fin j →₀ ℕ) => F.coeff x.1 * G.coeff x.2 with hf
  have hmem : (I₀, J₀) ∈ Finset.HasAntidiagonal.antidiagonal n :=
    Finset.HasAntidiagonal.mem_antidiagonal.2 rfl
  have hGaussianWeightMul : gaussianWeight l F I₀ * gaussianWeight l G J₀ = ‖f (I₀, J₀)‖₊ * l ^ n.degree := by
    simp only [hf, gaussianWeight, hn, map_add, pow_add, nnnorm_mul]; ring
  have hlt : ∀ x ∈ (Finset.HasAntidiagonal.antidiagonal n).erase (I₀, J₀),
      ‖f x‖₊ < ‖f (I₀, J₀)‖₊ := by
    intro x hx
    obtain ⟨hne, hx⟩ := Finset.mem_erase.1 hx
    replace hx := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
    have e : ‖f x‖₊ * l ^ n.degree = gaussianWeight l F x.1 * gaussianWeight l G x.2 := by
      simp only [hf, gaussianWeight, ← hx, map_add, pow_add, nnnorm_mul]; ring
    refine lt_of_mul_lt_mul_right (a := l ^ n.degree) ?_ bot_le
    rw [e, ← hGaussianWeightMul, hI₀, hJ₀]
    by_contra hge
    rw [not_lt] at hge
    have h1 : gaussianWeight l F x.1 = gaussianNorm l F := by
      by_contra h1
      have h1' : gaussianWeight l F x.1 < gaussianNorm l F := lt_of_le_of_ne (coeff_le_gaussNorm l F _) h1
      have : gaussianWeight l F x.1 * gaussianWeight l G x.2 < gaussianNorm l F * gaussianNorm l G :=
        calc gaussianWeight l F x.1 * gaussianWeight l G x.2 ≤ gaussianWeight l F x.1 * gaussianNorm l G := by gcongr; exact coeff_le_gaussNorm l G _
          _ < gaussianNorm l F * gaussianNorm l G := mul_lt_mul_of_pos_right h1' pG
      exact absurd hge (not_le.2 this)
    have h2 : gaussianWeight l G x.2 = gaussianNorm l G := by
      by_contra h2
      have h2' : gaussianWeight l G x.2 < gaussianNorm l G := lt_of_le_of_ne (coeff_le_gaussNorm l G _) h2
      have : gaussianWeight l F x.1 * gaussianWeight l G x.2 < gaussianNorm l F * gaussianNorm l G :=
        calc gaussianWeight l F x.1 * gaussianWeight l G x.2 ≤ gaussianNorm l F * gaussianWeight l G x.2 := by gcongr; exact coeff_le_gaussNorm l F _
          _ < gaussianNorm l F * gaussianNorm l G := mul_lt_mul_of_pos_left h2' pF
      exact absurd hge (not_le.2 this)
    have a1 := hImax x.1 h1
    have a2 := hJmax x.2 h2
    have hs : m.toSyn x.1 + m.toSyn x.2 = m.toSyn I₀ + m.toSyn J₀ := by
      rw [← map_add, ← map_add, hx]
    have e1 : m.toSyn x.1 = m.toSyn I₀ := by
      by_contra h
      have := add_lt_add_of_lt_of_le (lt_of_le_of_ne a1 h) a2
      rw [hs] at this
      exact lt_irrefl _ this
    have e1' : x.1 = I₀ := m.toSyn.injective e1
    have e2' : x.2 = J₀ := by
      have h3 := hx
      rw [hn, e1'] at h3
      exact add_left_cancel h3
    exact hne (Prod.ext e1' e2')
  have hpos : (⊥ : ℝ≥0) < ‖f (I₀, J₀)‖₊ := by
    rw [bot_eq_zero]
    apply nnnorm_pos.2
    apply mul_ne_zero
    · exact MvPolynomial.mem_support_iff.1 (mem_support_of_coeff_pos l (by rw [hI₀]; exact pF))
    · exact MvPolynomial.mem_support_iff.1 (mem_support_of_coeff_pos l (by rw [hJ₀]; exact pG))
  have hrest : ‖∑ x ∈ (Finset.HasAntidiagonal.antidiagonal n).erase (I₀, J₀), f x‖₊ <
      ‖f (I₀, J₀)‖₊ :=
    lt_of_le_of_lt (Finset.nnnorm_sum_le_sup_nnnorm _ _) ((Finset.sup_lt_iff hpos).2 hlt)
  have hc : ‖(F * G).coeff n‖₊ = ‖f (I₀, J₀)‖₊ := by
    rw [MvPolynomial.coeff_mul]
    change ‖∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, f x‖₊ = _
    rw [← Finset.add_sum_erase _ _ hmem,
      IsUltrametricDist.nnnorm_add_eq_max_of_nnnorm_ne_nnnorm (ne_of_gt hrest), max_eq_left hrest.le]
  calc gaussianNorm l F * gaussianNorm l G = gaussianWeight l (F * G) n := by rw [← hI₀, ← hJ₀, hGaussianWeightMul, gaussianWeight, hc]
    _ ≤ gaussianNorm l (F * G) := coeff_le_gaussNorm l _ n

noncomputable def gaussValuation (hl : 0 < l) : Valuation (MvPolynomial (Fin j) S) ℝ≥0 where
  toFun := gaussianNorm l
  map_zero' := gaussNorm_zero l
  map_one' := gaussNorm_one l
  map_mul' F G := le_antisymm (gaussNorm_mul_le l F G) (le_gaussNorm_mul l hl F G)
  map_add_le_max' := generatorNorm_add l

lemma gaussValuation_apply (hl : 0 < l) (F : MvPolynomial (Fin j) S) : gaussValuation l hl F = gaussianNorm l F := rfl

end
end Desingularization.SemistableReduction.RegularModels.HullDynamics.GaussValuation
