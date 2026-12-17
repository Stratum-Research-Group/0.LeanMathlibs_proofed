import Desingularization.SemistableReduction.SeriesFamilies.CubeChartSubmonoids
open scoped BigOperators
namespace Desingularization.SemistableReduction.BallFamilies.CubeGoodOfGood
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BirationalAlgebra.LogCharts
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

def adjoinVars (i : K →ₐ[k] K') (S : Subalgebra k K) {m : ℕ} (v : Fin m → K') : Subalgebra k K' :=
  Algebra.adjoin k ((S.map i : Set K') ∪ Set.range v)

noncomputable def evalVars (i : K →ₐ[k] K') (S : Subalgebra k K) {m : ℕ} (v : Fin m → K') :
    MvPolynomial (Fin m) S →+* K' :=
  MvPolynomial.eval₂Hom ((i : K →+* K').comp S.val.toRingHom) v

@[simp] theorem evalVars_C (i : K →ₐ[k] K') (S : Subalgebra k K) {m : ℕ} (v : Fin m → K') (s : S) :
    evalVars i S v (MvPolynomial.C s) = i s := by simp [evalVars]

@[simp] theorem evalVars_X (i : K →ₐ[k] K') (S : Subalgebra k K) {m : ℕ} (v : Fin m → K') (b : Fin m) :
    evalVars i S v (MvPolynomial.X b) = v b := by simp [evalVars]

def subalgebraToFieldRange (i : K →ₐ[k] K') (S : Subalgebra k K) : S →+* i.fieldRange where
  toFun s := ⟨i s, AlgHom.mem_fieldRange.2 ⟨s, rfl⟩⟩
  map_one' := by ext; simp
  map_mul' x y := by ext; simp
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

theorem subalgebraToFieldRange_injective (i : K →ₐ[k] K') (S : Subalgebra k K) : Function.Injective (subalgebraToFieldRange i S) := by
  intro x y h
  have : i x = i y := congrArg Subtype.val h
  exact Subtype.ext (i.toRingHom.injective this)

theorem evalVars_eq_aeval_comp_map (i : K →ₐ[k] K') (S : Subalgebra k K) {m : ℕ} (v : Fin m → K') :
    evalVars i S v = (MvPolynomial.aeval (R := i.fieldRange) v).toRingHom.comp (MvPolynomial.map (subalgebraToFieldRange i S)) := by
  apply MvPolynomial.ringHom_ext
  · intro s; simp [subalgebraToFieldRange]
  · intro b; simp

theorem evalVars_injective (i : K →ₐ[k] K') (S : Subalgebra k K) {m : ℕ} (v : Fin m → K')
    (hv : AlgebraicIndependent i.fieldRange v) : Function.Injective (evalVars i S v) := by
  rw [evalVars_eq_aeval_comp_map]
  exact ((algebraicIndependent_iff_injective_aeval).1 hv).comp
    (MvPolynomial.map_injective _ (subalgebraToFieldRange_injective i S))

theorem range_evalVars (i : K →ₐ[k] K') (S : Subalgebra k K) {m : ℕ} (v : Fin m → K') :
    Set.range (evalVars i S v) = (adjoinVars i S v : Set K') := by
  apply Set.Subset.antisymm
  · rintro _ ⟨p, rfl⟩
    induction p using MvPolynomial.induction_on with
    | C s => rw [evalVars_C]; exact Algebra.subset_adjoin (Or.inl ⟨s, s.2, rfl⟩)
    | add p q hp hq => rw [map_add]; exact (adjoinVars i S v).add_mem hp hq
    | mul_X p b hp =>
      rw [map_mul, evalVars_X]
      exact (adjoinVars i S v).mul_mem hp (Algebra.subset_adjoin (Or.inr ⟨b, rfl⟩))
  · intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with ⟨s, hs, rfl⟩ | ⟨b, rfl⟩
      · exact ⟨MvPolynomial.C ⟨s, hs⟩, by rw [evalVars_C]; rfl⟩
      · exact ⟨MvPolynomial.X b, by rw [evalVars_X]⟩
    | algebraMap c =>
      exact ⟨MvPolynomial.C (algebraMap k S c), by rw [evalVars_C]; simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨p, rfl⟩ := hx
      obtain ⟨q, rfl⟩ := hy
      exact ⟨p + q, map_add _ _ _⟩
    | mul x y _ _ hx hy =>
      obtain ⟨p, rfl⟩ := hx
      obtain ⟨q, rfl⟩ := hy
      exact ⟨p * q, map_mul _ _ _⟩

noncomputable def mvPolynomialEquivAdjoinVars (i : K →ₐ[k] K') (S : Subalgebra k K) {m : ℕ} (v : Fin m → K')
    (hv : AlgebraicIndependent i.fieldRange v) : MvPolynomial (Fin m) S ≃+* adjoinVars i S v :=
  RingEquiv.ofBijective ((evalVars i S v).codRestrict (adjoinVars i S v) (fun p => by
      have : evalVars i S v p ∈ Set.range (evalVars i S v) := ⟨p, rfl⟩
      rw [range_evalVars] at this; exact this))
    ⟨fun p q h => evalVars_injective i S v hv (congrArg Subtype.val h), fun x => by
      have : (x : K') ∈ Set.range (evalVars i S v) := by rw [range_evalVars]; exact x.2
      obtain ⟨p, hp⟩ := this
      exact ⟨p, Subtype.ext hp⟩⟩

@[simp] theorem coe_mvPolynomialEquivAdjoinVars_apply (i : K →ₐ[k] K') (S : Subalgebra k K) {m : ℕ} (v : Fin m → K')
    (hv : AlgebraicIndependent i.fieldRange v) (p : MvPolynomial (Fin m) S) :
    ((mvPolynomialEquivAdjoinVars i S v hv p : adjoinVars i S v) : K') = evalVars i S v p := rfl

theorem isIntegrallyClosed_mvPolynomial_fin (A : Type u) [CommRing A] [IsDomain A] [IsIntegrallyClosed A] :
    ∀ m : ℕ, IsIntegrallyClosed (MvPolynomial (Fin m) A)
  | 0 => IsIntegrallyClosed.of_equiv (MvPolynomial.isEmptyAlgEquiv A (Fin 0)).toRingEquiv.symm
  | m + 1 => by
    haveI := isIntegrallyClosed_mvPolynomial_fin A m
    exact IsIntegrallyClosed.of_equiv (MvPolynomial.finSuccEquiv A m).toRingEquiv.symm

theorem isFractionRing_of_spansFractionField {A : Subalgebra k K} (h : SpansFractionField A) : IsFractionRing A K :=
  IsFractionRing.of_field (R := A) (K := K) fun z => by
    obtain ⟨a, ha, b, hb, -, rfl⟩ := h z
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, rfl⟩

theorem isIntegrallyClosed_of_isNormal {A : Subalgebra k K} (hF : IsFractionRing A K) (hN : IsNormal A) :
    IsIntegrallyClosed A :=
  (isIntegrallyClosed_iff K).2 fun {x} hx => ⟨⟨x, hN x hx⟩, rfl⟩

theorem fg_adjoinVars (i : K →ₐ[k] K') {S : Subalgebra k K} (hS : S.FG) {m : ℕ} (v : Fin m → K') :
    (adjoinVars i S v).FG := by
  classical
  obtain ⟨s, hs⟩ := hS
  refine ⟨s.image i ∪ Finset.univ.image v, le_antisymm ?_ ?_⟩
  · apply Algebra.adjoin_le
    rintro x hx
    rcases Finset.mem_union.1 (Finset.mem_coe.1 hx) with h | h
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 h
      exact Algebra.subset_adjoin (Or.inl ⟨y, hs ▸ Algebra.subset_adjoin hy, rfl⟩)
    · obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 h
      exact Algebra.subset_adjoin (Or.inr ⟨b, rfl⟩)
  · apply Algebra.adjoin_le
    rintro x (hx | ⟨b, rfl⟩)
    · have hmap : S.map i ≤
          Algebra.adjoin k ((↑(s.image i ∪ Finset.univ.image v) : Set K')) := by
        rw [← hs, AlgHom.map_adjoin]
        apply Algebra.adjoin_mono
        rintro _ ⟨y, hy, rfl⟩
        exact Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_image.2 ⟨y, hy, rfl⟩))
      exact hmap hx
    · exact Algebra.subset_adjoin (Finset.mem_coe.2
        (Finset.mem_union_right _ (Finset.mem_image.2 ⟨b, Finset.mem_univ _, rfl⟩)))

theorem spansFractionField_adjoinVars (i : K →ₐ[k] K') {S : Subalgebra k K} (hS : SpansFractionField S) {m : ℕ} (v : Fin m → K')
    (hgen : IntermediateField.adjoin k (Set.range i ∪ Set.range v) = ⊤) :
    SpansFractionField (adjoinVars i S v) := by
  intro x
  have htop : IntermediateField.adjoin k ((adjoinVars i S v : Subalgebra k K') : Set K') = ⊤ := by
    rw [eq_top_iff, ← hgen, IntermediateField.adjoin_le_iff]
    rintro _ (⟨y, rfl⟩ | ⟨b, rfl⟩)
    · obtain ⟨a, ha, c, hc, -, rfl⟩ := hS y
      rw [map_div₀]
      exact div_mem
        (IntermediateField.subset_adjoin _ _ (Algebra.subset_adjoin (Or.inl ⟨a, ha, rfl⟩)))
        (IntermediateField.subset_adjoin _ _ (Algebra.subset_adjoin (Or.inl ⟨c, hc, rfl⟩)))
    · exact IntermediateField.subset_adjoin _ _ (Algebra.subset_adjoin (Or.inr ⟨b, rfl⟩))
  have hx : x ∈ IntermediateField.adjoin k ((adjoinVars i S v : Subalgebra k K') : Set K') := by
    rw [htop]; trivial
  obtain ⟨p, hp, q, hq, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hx
  rw [Algebra.adjoin_eq] at hp hq
  by_cases hq0 : q = 0
  · exact ⟨0, (adjoinVars i S v).zero_mem, 1, (adjoinVars i S v).one_mem, one_ne_zero,
      by rw [hq0, div_zero, zero_div]⟩
  · exact ⟨p, hp, q, hq, hq0, rfl⟩

theorem isChart_adjoinVars (i : K →ₐ[k] K') {S : Subalgebra k K} (hS : Desingularization.LogRegularModels.IsAffineChart S) {m : ℕ}
    (v : Fin m → K')
    (hv : AlgebraicIndependent i.fieldRange v)
    (hgen : IntermediateField.adjoin k (Set.range i ∪ Set.range v) = ⊤) :
    Desingularization.LogRegularModels.IsAffineChart (adjoinVars i S v) := by
  obtain ⟨hfg, hfr, hn⟩ := hS
  have hfr' := spansFractionField_adjoinVars i hfr v hgen
  refine ⟨fg_adjoinVars i hfg v, hfr', ?_⟩
  haveI := isIntegrallyClosed_of_isNormal (isFractionRing_of_spansFractionField hfr) hn
  haveI := isIntegrallyClosed_mvPolynomial_fin S m
  haveI : IsIntegrallyClosed (adjoinVars i S v) := IsIntegrallyClosed.of_equiv (mvPolynomialEquivAdjoinVars i S v hv)
  haveI := isFractionRing_of_spansFractionField hfr'
  intro x hx
  obtain ⟨y, rfl⟩ := (isIntegrallyClosed_iff K').1 inferInstance hx
  exact y.2

end
end Desingularization.SemistableReduction.BallFamilies.CubeGoodOfGood
