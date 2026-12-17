import Desingularization.SemistableReduction.TaylorPolydiscs.FrobeniusClosure
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.AlgebraicIndependenceOfJacobian

lemma exists_isSeparable_pow_char_pow {K L : Type*} [Field K] [Field L] [Algebra K L] {p : ℕ} [Fact p.Prime] [CharP K p]
    (x : L) (hx : IsIntegral K x) : ∃ n, IsSeparable K (x ^ p ^ n) := by
  obtain ⟨n, g, hg, hexp⟩ := Polynomial.exists_separable_of_irreducible p (minpoly.irreducible hx)
    (Fact.out : p.Prime).ne_zero
  refine ⟨n, ?_⟩
  have h0 : Polynomial.aeval (x ^ p ^ n) g = 0 := by
    rw [← Polynomial.expand_aeval, hexp, minpoly.aeval]
  exact hg.of_dvd (minpoly.dvd K _ h0)

lemma isAlgebraic_toSubfield_of_isAlgebraic {F E : Type*} [Field F] [Field E] [Algebra F E] (F0 : IntermediateField F E)
    {x : E} (hx : IsAlgebraic F0 x) : IsAlgebraic F0.toSubfield x := by
  obtain ⟨f, hf0, hfx⟩ := hx
  let φ : F0 →+* F0.toSubfield :=
    { toFun := fun z => ⟨z.1, z.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  refine ⟨f.map φ, (Polynomial.map_ne_zero_iff φ.injective).mpr hf0, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  have : (algebraMap F0.toSubfield E).comp φ = algebraMap F0 E := RingHom.ext fun z => rfl
  rw [this, ← Polynomial.aeval_def, hfx]

section
variable {P E : Type u} [NormedField P] [NormedField E] [NormedAlgebra P E] {m : ℕ} (y : Fin m → E)

lemma toSubfield_adjoin_range_eq_sup_closure :
    (IntermediateField.adjoin P (Set.range y)).toSubfield =
      (algebraMap P E).fieldRange ⊔ Subfield.closure (Set.range y) := by
  rw [IntermediateField.adjoin_toSubfield, Subfield.closure_union, ← RingHom.coe_fieldRange,
    Subfield.closure_eq]

lemma mem_adjoin_range_of_mem_fieldRange :
    ∀ c ∈ (algebraMap P E).fieldRange, c ∈ IntermediateField.adjoin P (Set.range y) := by
  rintro c ⟨c', rfl⟩
  exact IntermediateField.algebraMap_mem _ _

lemma aeval_mem_adjoin_range (A : MvPolynomial (Fin m) (algebraMap P E).fieldRange) :
    MvPolynomial.aeval y A ∈ IntermediateField.adjoin P (Set.range y) := by
  rw [MvPolynomial.aeval_def]
  exact MvPolynomial.eval₂_mem (fun i _ => mem_adjoin_range_of_mem_fieldRange y _ (A.coeff i).2)
    fun i => IntermediateField.subset_adjoin P _ ⟨i, rfl⟩

lemma aeval_map_rangeRestrictField (A : MvPolynomial (Fin m) P) :
    MvPolynomial.aeval y (MvPolynomial.map (algebraMap P E).rangeRestrictField A) =
      MvPolynomial.aeval y A := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, MvPolynomial.aeval_def]
  rfl

lemma coeff_map_rangeRestrictField (A : MvPolynomial (Fin m) P) (I : Fin m →₀ ℕ) :
    (((MvPolynomial.map (algebraMap P E).rangeRestrictField A).coeff I : (algebraMap P E).fieldRange) : E) =
      algebraMap P E (A.coeff I) := by
  rw [MvPolynomial.coeff_map]; rfl

lemma norm_coeff_le_norm_eval_of_coeff_mem_fieldRange (hG : ∀ (G : MvPolynomial (Fin m) P) I, ‖G.coeff I‖ ≤ ‖MvPolynomial.aeval y G‖) :
    ∀ G : MvPolynomial (Fin m) E, (∀ I, G.coeff I ∈ (algebraMap P E).fieldRange) →
      ∀ I, ‖G.coeff I‖ ≤ ‖MvPolynomial.eval y G‖ := by
  classical
  intro G hc I
  choose c hc' using fun J => (RingHom.mem_fieldRange).mp (hc J)
  let G' : MvPolynomial (Fin m) P := ∑ J ∈ G.support, MvPolynomial.monomial J (c J)
  have hmap : MvPolynomial.map (algebraMap P E) G' = G := by
    ext J
    rw [MvPolynomial.coeff_map]
    simp only [G', MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq']
    split_ifs with h
    · exact hc' J
    · rw [map_zero, MvPolynomial.notMem_support_iff.mp h]
  rw [← hmap, MvPolynomial.eval_map, MvPolynomial.coeff_map, norm_algebraMap', ← MvPolynomial.aeval_def]
  exact hG G' I

lemma sphericallyComplete_fieldRange [IsUltrametricDist E] (hP : Desingularization.AbsorbingWords.SphericallyComplete P) :
    Desingularization.AbsorbingWords.SphericallyComplete (algebraMap P E).fieldRange := by
  refine sphericallyComplete_of_isometry_surjective (fun x => (⟨algebraMap P E x, x, rfl⟩ : (algebraMap P E).fieldRange))
    (fun a b => ?_) (fun z => ?_) hP
  · rw [dist_eq_norm, dist_eq_norm]
    show ‖algebraMap P E a - algebraMap P E b‖ = ‖a - b‖
    rw [← map_sub, norm_algebraMap']
  · obtain ⟨x, hx⟩ := z.2
    exact ⟨x, Subtype.ext hx⟩

lemma isOrthonormalPBasis_empty [IsAlgClosed P] {p : ℕ} [Fact p.Prime] :
    Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis (E := (algebraMap P E).fieldRange) p (Fin.elim0 : Fin 0 → (algebraMap P E).fieldRange) := by
  refine ⟨fun x => ?_, fun a J => ⟨?_, fun m => m.elim0⟩⟩
  · obtain ⟨c, hc⟩ := x.2
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq c (Fact.out : p.Prime).pos
    refine ⟨fun _ => ⟨algebraMap P E r, r, rfl⟩, ?_⟩
    simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul, Fintype.sum_unique]
    apply Subtype.ext
    simp only [SubmonoidClass.coe_pow]
    rw [← map_pow, hr, hc]
  · simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul, Fintype.sum_unique, norm_pow]
    exact le_of_eq (congrArg (fun t => ‖a t‖ ^ p) (Subsingleton.elim _ _))
end

end Desingularization.SemistableReduction.UniversalPolydiscs.AlgebraicIndependenceOfJacobian
