import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.BaseChangePoint
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.BareResidueField
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.SpecialFiberForm
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals.MaximalIdealSpan
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem algebraMap_mem_nonunitsIn_of_valuation_lt_one (R : Subalgebra g.vE.integer K) {c : g.Eb} (hc0 : c ≠ 0) (hc : algebraMap g.Eb K c ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R)
    {c' : g.Eb} (hc' : g.vE c' < 1) : algebraMap g.Eb K c' ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R := by
  refine ⟨R.algebraMap_mem (⟨c', hc'.le⟩ : g.vE.integer), fun hu => hc.2 ⟨hc.1, ?_, ?_⟩⟩
  · exact fun e => hc0 ((algebraMap g.Eb K).injective (by rw [e, map_zero]))
  · have hv : 0 < g.vE c := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hc0)
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hv hc'
    have hle : g.vE (c' ^ m * c⁻¹) ≤ 1 := by
      rw [map_mul, map_pow, map_inv₀]
      exact (mul_inv_le_iff₀ hv).2 (by rw [one_mul]; exact hm.le)
    have h1 : algebraMap g.Eb K (c' ^ m * c⁻¹) ∈ R := R.algebraMap_mem (⟨_, hle⟩ : g.vE.integer)
    have h2 : ((algebraMap g.Eb K c')⁻¹) ^ m ∈ R := R.pow_mem hu.2.2 m
    have h3 := R.mul_mem h2 h1
    have hne : algebraMap g.Eb K c' ≠ 0 := hu.2.1
    have e : ((algebraMap g.Eb K c')⁻¹) ^ m * algebraMap g.Eb K (c' ^ m * c⁻¹) = (algebraMap g.Eb K c)⁻¹ := by
      rw [map_mul, map_pow, map_inv₀, ← mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero m hne), one_mul]
    rwa [e] at h3

noncomputable def maximalIdealSpan (R : Subalgebra g.vE.integer K) : Ideal R :=
  Ideal.span {x : R | ∃ c : g.Eb, g.vE c < 1 ∧ (x : K) = algebraMap g.Eb K c}

theorem maximalIdealSpan_le_maximalIdeal (R : Subalgebra g.vE.integer K) [IsLocalRing R]
    (hV : ∀ c : g.Eb, g.vE c < 1 → algebraMap g.Eb K c ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R) : maximalIdealSpan R ≤ IsLocalRing.maximalIdeal R := by
  refine Ideal.span_le.2 ?_
  rintro x ⟨c, hc, e⟩
  refine (IsLocalRing.mem_maximalIdeal _).2 fun hu => ?_
  have h := (subalgebra_isUnit_iff R x).1 hu
  exact (hV c hc).2 ⟨e ▸ x.2, e ▸ h.1, e ▸ h.2⟩

theorem mem_maximalIdealSpan_of_eq_mul (R : Subalgebra g.vE.integer K) {c : g.Eb} (hc : g.vE c < 1) (w x : R)
    (e : (x : K) = algebraMap g.Eb K c * w) : x ∈ maximalIdealSpan R := by
  have h : x = (⟨algebraMap g.Eb K c, R.algebraMap_mem (⟨c, hc.le⟩ : g.vE.integer)⟩ : R) * w := Subtype.ext e
  rw [h]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨c, hc, rfl⟩)

theorem mem_maximalIdealSpan_of_eq_sum (R : Subalgebra g.vE.integer K) {ι : Type*} (s : Finset ι) (c : ι → g.Eb) (hc : ∀ i ∈ s, g.vE (c i) < 1) (w : ι → K)
    (hw : ∀ i ∈ s, w i ∈ R) (x : R) (e : (x : K) = ∑ i ∈ s, algebraMap g.Eb K (c i) * w i) : x ∈ maximalIdealSpan R := by
  classical
  have h : x = ∑ i ∈ s.attach, (⟨algebraMap g.Eb K (c i) * w i,
      R.mul_mem (R.algebraMap_mem (⟨c i, (hc i i.2).le⟩ : g.vE.integer)) (hw i i.2)⟩ : R) := by
    apply Subtype.ext
    rw [e, AddSubmonoidClass.coe_finsetSum, ← Finset.sum_attach]
  rw [h]
  exact Ideal.sum_mem _ fun i _ => mem_maximalIdealSpan_of_eq_mul R (hc i i.2) ⟨w i, hw i i.2⟩ _ rfl

theorem inclusion_aeval (L : FunctionFieldForm g K) {σ : Type} (w : σ → L.FormField) (Q : MvPolynomial σ L.E) :
    L.incl (MvPolynomial.aeval w Q) = MvPolynomial.aeval (fun i => L.incl (w i)) (MvPolynomial.map L.E.subtype Q) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.hom_eval₂, MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
  congr 1
  ext c
  exact L.compat c

theorem mem_maximalIdealSpan_of_aeval_sub_of_sub_mem (R : Subalgebra g.vE.integer K) {σ : Type} (w w' : σ → R) (h : ∀ i, w i - w' i ∈ maximalIdealSpan R)
    (Q : MvPolynomial σ g.Eb) (hQ : ∀ m, g.vE (Q.coeff m) ≤ 1) (x : R)
    (e : (x : K) = MvPolynomial.aeval (fun i => (w i : K)) Q - MvPolynomial.aeval (fun i => (w' i : K)) Q) : x ∈ maximalIdealSpan R := by
  classical
  have hx : x = ∑ m ∈ Q.support, algebraMap g.vE.integer R ⟨Q.coeff m, hQ m⟩ *
      (∏ i ∈ m.support, w i ^ m i - ∏ i ∈ m.support, w' i ^ m i) := by
    apply Subtype.ext
    rw [e, MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, MvPolynomial.eval₂_eq,
      ← Finset.sum_sub_distrib]
    push_cast
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [mul_sub]
    rfl
  rw [hx]
  refine Ideal.sum_mem _ fun m _ => Ideal.mul_mem_left _ _ ?_
  rw [← Ideal.Quotient.eq, map_prod, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_pow, map_pow, Ideal.Quotient.eq.2 (h i)]

theorem exists_isPrimitive_sub_valuation_coeff_lt_one (L : FunctionFieldForm g K) {σ : Type} (P : MvPolynomial σ g.Eb) (hP : Desingularization.SemistableReduction.TerminalPresentations.IsPrimitive g.vE P) :
    ∃ Q : MvPolynomial σ L.E, Desingularization.SemistableReduction.TerminalPresentations.IsPrimitive L.valuation Q ∧ ∀ m, g.vE ((P - MvPolynomial.map L.E.subtype Q).coeff m) < 1 := by
  classical
  choose r hr using fun m => g.exists_zero_or_valuation_one_mem_discreteSubfield_sub_lt_one (P.coeff m) (hP.1 m)
  let r' : (σ →₀ ℕ) → L.E := fun m => ⟨r m, L.le (hr m).1⟩
  let Q : MvPolynomial σ L.E := ∑ m ∈ P.support, MvPolynomial.monomial m (r' m)
  have hQ : ∀ m, Q.coeff m = if m ∈ P.support then r' m else 0 := fun m => by
    show MvPolynomial.coeff m (∑ m ∈ P.support, MvPolynomial.monomial m (r' m)) = _
    rw [MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
  have hsmall : ∀ m, g.vE ((P - MvPolynomial.map L.E.subtype Q).coeff m) < 1 := fun m => by
    rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_map, hQ]
    by_cases hms : m ∈ P.support
    · rw [if_pos hms]; exact (hr m).2.2
    · rw [if_neg hms, map_zero, sub_zero, MvPolynomial.notMem_support_iff.1 hms, map_zero]; exact zero_lt_one
  refine ⟨Q, ⟨fun m => ?_, ?_⟩, hsmall⟩
  · change g.vE (L.E.subtype (Q.coeff m)) ≤ 1
    rw [hQ]
    split_ifs
    · change g.vE (r m) ≤ 1
      rcases (hr m).2.1 with h | h
      · rw [h, map_zero]; exact zero_le_one
      · exact h.le
    · simp
  · obtain ⟨m, hm⟩ := hP.2
    refine ⟨m, ?_⟩
    change g.vE (L.E.subtype (Q.coeff m)) = 1
    have h1 := hsmall m
    rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_map] at h1
    have e : L.E.subtype (Q.coeff m) = P.coeff m + -(P.coeff m - L.E.subtype (Q.coeff m)) := by ring
    rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [Valuation.map_neg, hm]; exact h1), hm]

theorem isPrimitive_map_subtype (L : FunctionFieldForm g K) {σ : Type} (Q : MvPolynomial σ L.E) (hQ : Desingularization.SemistableReduction.TerminalPresentations.IsPrimitive L.valuation Q) :
    Desingularization.SemistableReduction.TerminalPresentations.IsPrimitive g.vE (MvPolynomial.map L.E.subtype Q) := by
  refine ⟨fun m => ?_, ?_⟩
  · rw [MvPolynomial.coeff_map]; exact hQ.1 m
  · obtain ⟨m, hm⟩ := hQ.2
    exact ⟨m, by rw [MvPolynomial.coeff_map]; exact hm⟩

theorem mem_maximalIdealSpan_of_eq_aeval (R : Subalgebra g.vE.integer K) {σ : Type} (P : MvPolynomial σ g.Eb) (hP : ∀ m, g.vE (P.coeff m) < 1)
    (w : σ → K) (hw : ∀ i, w i ∈ R) (x : R) (e : (x : K) = MvPolynomial.aeval w P) : x ∈ maximalIdealSpan R := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq] at e
  exact mem_maximalIdealSpan_of_eq_sum R P.support (fun m => P.coeff m) (fun m _ => hP m) _
    (fun m _ => R.prod_mem fun i _ => R.pow_mem (hw i) _) x e

end Desingularization.SemistableReduction.LevelIdeals.MaximalIdealSpan
