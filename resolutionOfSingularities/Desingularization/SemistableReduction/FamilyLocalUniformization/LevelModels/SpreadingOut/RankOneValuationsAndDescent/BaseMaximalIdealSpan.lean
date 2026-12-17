import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.BaseChangeLocalization
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.BareResidueField
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.SpecialFiberDescent
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.DimensionFormula
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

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

noncomputable def baseMaximalIdealSpan (R : Subalgebra g.vE.integer K) : Ideal R :=
  Ideal.span {x : R | ∃ c : g.Eb, g.vE c < 1 ∧ (x : K) = algebraMap g.Eb K c}

theorem baseMaximalIdealSpan_le_maximalIdeal (R : Subalgebra g.vE.integer K) [IsLocalRing R]
    (hV : ∀ c : g.Eb, g.vE c < 1 → algebraMap g.Eb K c ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.DimensionFormula.baseMaximalIdealSpan R ≤ IsLocalRing.maximalIdeal R := by
  refine Ideal.span_le.2 ?_
  rintro x ⟨c, hc, e⟩
  refine (IsLocalRing.mem_maximalIdeal _).2 fun hu => ?_
  have h := (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isUnit_iff_ne_zero_and_inv_mem R x).1 hu
  exact (hV c hc).2 ⟨e ▸ x.2, e ▸ h.1, e ▸ h.2⟩

theorem mem_baseMaximalIdealSpan_of_eq_mul (R : Subalgebra g.vE.integer K) {c : g.Eb} (hc : g.vE c < 1) (w x : R)
    (e : (x : K) = algebraMap g.Eb K c * w) : x ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.DimensionFormula.baseMaximalIdealSpan R := by
  have h : x = (⟨algebraMap g.Eb K c, R.algebraMap_mem (⟨c, hc.le⟩ : g.vE.integer)⟩ : R) * w := Subtype.ext e
  rw [h]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨c, hc, rfl⟩)

theorem mem_baseMaximalIdealSpan_of_eq_sum (R : Subalgebra g.vE.integer K) {ι : Type*} (s : Finset ι) (c : ι → g.Eb) (hc : ∀ i ∈ s, g.vE (c i) < 1) (w : ι → K)
    (hw : ∀ i ∈ s, w i ∈ R) (x : R) (e : (x : K) = ∑ i ∈ s, algebraMap g.Eb K (c i) * w i) : x ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.DimensionFormula.baseMaximalIdealSpan R := by
  classical
  have h : x = ∑ i ∈ s.attach, (⟨algebraMap g.Eb K (c i) * w i,
      R.mul_mem (R.algebraMap_mem (⟨c i, (hc i i.2).le⟩ : g.vE.integer)) (hw i i.2)⟩ : R) := by
    apply Subtype.ext
    rw [e, AddSubmonoidClass.coe_finsetSum, ← Finset.sum_attach]
  rw [h]
  exact Ideal.sum_mem _ fun i _ => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.DimensionFormula.mem_baseMaximalIdealSpan_of_eq_mul R (hc i i.2) ⟨w i, hw i i.2⟩ _ rfl

noncomputable def baseFieldHom (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) : kk →+* R := (L.comapSubalgebraHom R).comp (algebraMap kk (L.comapSubalgebra R))

theorem coe_eval₂_baseFieldHom (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) {σ : Type} (w : σ → R) (Q : MvPolynomial σ kk) :
    ((MvPolynomial.eval₂ (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.DimensionFormula.baseFieldHom L R) w Q : R) : K) =
      MvPolynomial.aeval (fun i => (w i : K)) (MvPolynomial.map (algebraMap kk g.Eb) Q) := by
  have h1 := MvPolynomial.hom_eval₂ Q (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.DimensionFormula.baseFieldHom L R) R.val.toRingHom w
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
  refine Eq.trans h1 ?_
  congr 1
  ext c
  exact L.compat c

theorem eval₂_comapSubalgebraHom_eq (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) {σ : Type} (w : σ → L.comapSubalgebra R) (Q : MvPolynomial σ kk) :
    MvPolynomial.eval₂ (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.DimensionFormula.baseFieldHom L R) (fun i => L.comapSubalgebraHom R (w i)) Q = L.comapSubalgebraHom R (MvPolynomial.aeval w Q) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.hom_eval₂]
  rfl

theorem eval₂_sub_eval₂_mem_baseMaximalIdealSpan (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) {σ : Type} (w w' : σ → R) (h : ∀ i, w i - w' i ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.DimensionFormula.baseMaximalIdealSpan R)
    (Q : MvPolynomial σ kk) : MvPolynomial.eval₂ (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.DimensionFormula.baseFieldHom L R) w Q - MvPolynomial.eval₂ (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.DimensionFormula.baseFieldHom L R) w' Q ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.DimensionFormula.baseMaximalIdealSpan R := by
  rw [← Ideal.Quotient.eq, MvPolynomial.hom_eval₂, MvPolynomial.hom_eval₂]
  congr 1
  funext i
  exact Ideal.Quotient.eq.2 (h i)

theorem exists_sub_map_valuation_coeff_lt_one_of_isPrimitive {σ : Type} (P : MvPolynomial σ g.Eb) (hP : Desingularization.SemistableReduction.TerminalPresentations.IsPrimitive g.vE P) :
    ∃ Q : MvPolynomial σ kk, Q ≠ 0 ∧ ∀ m, g.vE ((P - MvPolynomial.map (algebraMap kk g.Eb) Q).coeff m) < 1 := by
  classical
  choose r hr using fun m => g.res (P.coeff m) (hP.1 m)
  let Q : MvPolynomial σ kk := ∑ m ∈ P.support, MvPolynomial.monomial m (r m)
  have hQ : ∀ m, Q.coeff m = if m ∈ P.support then r m else 0 := fun m => by
    show MvPolynomial.coeff m (∑ m ∈ P.support, MvPolynomial.monomial m (r m)) = _
    rw [MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
  refine ⟨Q, fun e => ?_, fun m => ?_⟩
  · obtain ⟨m, hm⟩ := hP.2
    have hms : m ∈ P.support := MvPolynomial.mem_support_iff.2 fun e0 => by rw [e0, map_zero] at hm; exact zero_ne_one hm
    have h0 : r m = 0 := by
      have := hQ m
      rw [e, if_pos hms, MvPolynomial.coeff_zero_apply] at this
      exact this.symm
    have := hr m
    rw [h0, map_zero, sub_zero, hm] at this
    exact lt_irrefl _ this
  · rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_map, hQ]
    by_cases hms : m ∈ P.support
    · rw [if_pos hms]; exact hr m
    · rw [if_neg hms, map_zero, sub_zero, MvPolynomial.notMem_support_iff.1 hms, map_zero]; exact zero_lt_one

theorem isPrimitive_map {σ : Type} (Q : MvPolynomial σ kk) (hQ : Q ≠ 0) : Desingularization.SemistableReduction.TerminalPresentations.IsPrimitive g.vE (MvPolynomial.map (algebraMap kk g.Eb) Q) := by
  refine ⟨fun m => by rw [MvPolynomial.coeff_map]; exact g.valuation_algebraMap_le_one _, ?_⟩
  obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.1 hQ
  exact ⟨m, by rw [MvPolynomial.coeff_map]; exact g.triv _ hm⟩

theorem mem_baseMaximalIdealSpan_of_eq_aeval (R : Subalgebra g.vE.integer K) {σ : Type} (P : MvPolynomial σ g.Eb) (hP : ∀ m, g.vE (P.coeff m) < 1)
    (w : σ → K) (hw : ∀ i, w i ∈ R) (x : R) (e : (x : K) = MvPolynomial.aeval w P) : x ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.DimensionFormula.baseMaximalIdealSpan R := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq] at e
  exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.DimensionFormula.mem_baseMaximalIdealSpan_of_eq_sum R P.support (fun m => P.coeff m) (fun m _ => hP m) _
    (fun m _ => R.prod_mem fun i _ => R.pow_mem (hw i) _) x e

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.DimensionFormula
