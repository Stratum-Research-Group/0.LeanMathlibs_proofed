import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CubeChartMonoid
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubePointGoodOfGood
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

def adjoinMapVars (i : K →ₐ[k] K') (S : Subalgebra k K) {m : ℕ} (v : Fin m → K') : Subalgebra k K' :=
  Algebra.adjoin k ((S.map i : Set K') ∪ Set.range v)

noncomputable def evalHom (i : K →ₐ[k] K') (S : Subalgebra k K) {m : ℕ} (v : Fin m → K') :
    MvPolynomial (Fin m) S →+* K' :=
  MvPolynomial.eval₂Hom ((i : K →+* K').comp S.val.toRingHom) v

@[simp] theorem evalHom_C (i : K →ₐ[k] K') (S : Subalgebra k K) {m : ℕ} (v : Fin m → K') (s : S) :
    evalHom i S v (MvPolynomial.C s) = i s := by simp [evalHom]

@[simp] theorem evalHom_X (i : K →ₐ[k] K') (S : Subalgebra k K) {m : ℕ} (v : Fin m → K') (b : Fin m) :
    evalHom i S v (MvPolynomial.X b) = v b := by simp [evalHom]

def toFieldRange (i : K →ₐ[k] K') (S : Subalgebra k K) : S →+* i.fieldRange where
  toFun s := ⟨i s, AlgHom.mem_fieldRange.2 ⟨s, rfl⟩⟩
  map_one' := by ext; simp
  map_mul' x y := by ext; simp
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

theorem toFieldRange_injective (i : K →ₐ[k] K') (S : Subalgebra k K) : Function.Injective (toFieldRange i S) := by
  intro x y h
  have hxy : i x = i y := congrArg Subtype.val h
  exact Subtype.ext (i.toRingHom.injective hxy)

theorem evalHom_eq (i : K →ₐ[k] K') (S : Subalgebra k K) {m : ℕ} (v : Fin m → K') :
    evalHom i S v = (MvPolynomial.aeval (R := i.fieldRange) v).toRingHom.comp (MvPolynomial.map (toFieldRange i S)) := by
  apply MvPolynomial.ringHom_ext
  · intro s; simp [toFieldRange]
  · intro b; simp

theorem evalHom_injective (i : K →ₐ[k] K') (S : Subalgebra k K) {m : ℕ} (v : Fin m → K')
    (hv : AlgebraicIndependent i.fieldRange v) : Function.Injective (evalHom i S v) := by
  rw [evalHom_eq]
  exact ((algebraicIndependent_iff_injective_aeval).1 hv).comp
    (MvPolynomial.map_injective _ (toFieldRange_injective i S))

theorem range_evalHom (i : K →ₐ[k] K') (S : Subalgebra k K) {m : ℕ} (v : Fin m → K') :
    Set.range (evalHom i S v) = (adjoinMapVars i S v : Set K') := by
  apply Set.Subset.antisymm
  · rintro _ ⟨p, rfl⟩
    induction p using MvPolynomial.induction_on with
    | C s => rw [evalHom_C]; exact Algebra.subset_adjoin (Or.inl ⟨s, s.2, rfl⟩)
    | add p q hp hq => rw [map_add]; exact (adjoinMapVars i S v).add_mem hp hq
    | mul_X p b hp =>
      rw [map_mul, evalHom_X]
      exact (adjoinMapVars i S v).mul_mem hp (Algebra.subset_adjoin (Or.inr ⟨b, rfl⟩))
  · intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with ⟨s, hs, rfl⟩ | ⟨b, rfl⟩
      · exact ⟨MvPolynomial.C ⟨s, hs⟩, by rw [evalHom_C]; rfl⟩
      · exact ⟨MvPolynomial.X b, by rw [evalHom_X]⟩
    | algebraMap c =>
      exact ⟨MvPolynomial.C (algebraMap k S c), by rw [evalHom_C]; simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨p, rfl⟩ := hx; obtain ⟨q, rfl⟩ := hy; exact ⟨p + q, map_add _ _ _⟩
    | mul x y _ _ hx hy =>
      obtain ⟨p, rfl⟩ := hx; obtain ⟨q, rfl⟩ := hy; exact ⟨p * q, map_mul _ _ _⟩

noncomputable def mvPolynomialEquivAdjoin (i : K →ₐ[k] K') (S : Subalgebra k K) {m : ℕ} (v : Fin m → K')
    (hv : AlgebraicIndependent i.fieldRange v) : MvPolynomial (Fin m) S ≃+* adjoinMapVars i S v :=
  RingEquiv.ofBijective ((evalHom i S v).codRestrict (adjoinMapVars i S v) (fun p => by
      have : evalHom i S v p ∈ Set.range (evalHom i S v) := ⟨p, rfl⟩
      rw [range_evalHom] at this; exact this))
    ⟨fun p q h => evalHom_injective i S v hv (congrArg Subtype.val h), fun x => by
      have : (x : K') ∈ Set.range (evalHom i S v) := by rw [range_evalHom]; exact x.2
      obtain ⟨p, hp⟩ := this
      exact ⟨p, Subtype.ext hp⟩⟩

@[simp] theorem mvPolynomialEquivAdjoin_apply (i : K →ₐ[k] K') (S : Subalgebra k K) {m : ℕ} (v : Fin m → K')
    (hv : AlgebraicIndependent i.fieldRange v) (p : MvPolynomial (Fin m) S) :
    ((mvPolynomialEquivAdjoin i S v hv p : adjoinMapVars i S v) : K') = evalHom i S v p := rfl

theorem isIntegrallyClosed_mvPolynomial (A : Type u) [CommRing A] [IsDomain A] [IsIntegrallyClosed A] :
    ∀ m : ℕ, IsIntegrallyClosed (MvPolynomial (Fin m) A)
  | 0 => IsIntegrallyClosed.of_equiv (MvPolynomial.isEmptyAlgEquiv A (Fin 0)).toRingEquiv.symm
  | m + 1 => by
    haveI := isIntegrallyClosed_mvPolynomial A m
    exact IsIntegrallyClosed.of_equiv (MvPolynomial.finSuccEquiv A m).toRingEquiv.symm

theorem isFractionRing_of_isFractionSubalgebra {A : Subalgebra k K} (h : IsFractionSubalgebra A) : IsFractionRing A K :=
  IsFractionRing.of_field (R := A) (K := K) fun z => by
    obtain ⟨a, ha, b, hb, -, rfl⟩ := h z
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, rfl⟩

theorem isIntegrallyClosed_of_isNormal {A : Subalgebra k K} (hF : IsFractionRing A K) (hN : IsNormal A) :
    IsIntegrallyClosed A :=
  (isIntegrallyClosed_iff K).2 fun {x} hx => ⟨⟨x, hN x hx⟩, rfl⟩

theorem adjoinMapVars_fg (i : K →ₐ[k] K') {S : Subalgebra k K} (hS : S.FG) {m : ℕ} (v : Fin m → K') :
    (adjoinMapVars i S v).FG := by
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
    · have hmap : S.map i ≤ Algebra.adjoin k ((↑(s.image i ∪ Finset.univ.image v) : Set K')) := by
        rw [← hs, AlgHom.map_adjoin]
        apply Algebra.adjoin_mono
        rintro _ ⟨y, hy, rfl⟩
        exact Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_image.2 ⟨y, hy, rfl⟩))
      exact hmap hx
    · exact Algebra.subset_adjoin (Finset.mem_coe.2
        (Finset.mem_union_right _ (Finset.mem_image.2 ⟨b, Finset.mem_univ _, rfl⟩)))

theorem isFractionSubalgebra_adjoinMapVars (i : K →ₐ[k] K') {S : Subalgebra k K} (hS : IsFractionSubalgebra S) {m : ℕ} (v : Fin m → K')
    (hgen : IntermediateField.adjoin k (Set.range i ∪ Set.range v) = ⊤) : IsFractionSubalgebra (adjoinMapVars i S v) := by
  intro x
  have htop : IntermediateField.adjoin k ((adjoinMapVars i S v : Subalgebra k K') : Set K') = ⊤ := by
    rw [eq_top_iff, ← hgen, IntermediateField.adjoin_le_iff]
    rintro _ (⟨y, rfl⟩ | ⟨b, rfl⟩)
    · obtain ⟨a, ha, c, hc, -, rfl⟩ := hS y
      rw [map_div₀]
      exact div_mem (IntermediateField.subset_adjoin _ _ (Algebra.subset_adjoin (Or.inl ⟨a, ha, rfl⟩)))
        (IntermediateField.subset_adjoin _ _ (Algebra.subset_adjoin (Or.inl ⟨c, hc, rfl⟩)))
    · exact IntermediateField.subset_adjoin _ _ (Algebra.subset_adjoin (Or.inr ⟨b, rfl⟩))
  have hx : x ∈ IntermediateField.adjoin k ((adjoinMapVars i S v : Subalgebra k K') : Set K') := by
    rw [htop]; trivial
  obtain ⟨p, hp, q, hq, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hx
  rw [Algebra.adjoin_eq] at hp hq
  by_cases hq0 : q = 0
  · exact ⟨0, (adjoinMapVars i S v).zero_mem, 1, (adjoinMapVars i S v).one_mem, one_ne_zero,
      by rw [hq0, div_zero, zero_div]⟩
  · exact ⟨p, hp, q, hq, hq0, rfl⟩

theorem isAffineChart_adjoinMapVars (i : K →ₐ[k] K') {S : Subalgebra k K} (hS : GlobalPresentations.IsAffineChart S) {m : ℕ} (v : Fin m → K')
    (hv : AlgebraicIndependent i.fieldRange v)
    (hgen : IntermediateField.adjoin k (Set.range i ∪ Set.range v) = ⊤) :
    GlobalPresentations.IsAffineChart (adjoinMapVars i S v) := by
  obtain ⟨hfg, hfr, hn⟩ := hS
  have hfr' := isFractionSubalgebra_adjoinMapVars i hfr v hgen
  refine ⟨adjoinMapVars_fg i hfg v, hfr', ?_⟩
  haveI := isIntegrallyClosed_of_isNormal (isFractionRing_of_isFractionSubalgebra hfr) hn
  haveI := isIntegrallyClosed_mvPolynomial S m
  haveI : IsIntegrallyClosed (adjoinMapVars i S v) := IsIntegrallyClosed.of_equiv (mvPolynomialEquivAdjoin i S v hv)
  haveI := isFractionRing_of_isFractionSubalgebra hfr'
  intro x hx
  obtain ⟨y, rfl⟩ := (isIntegrallyClosed_iff K').1 inferInstance hx
  exact y.2

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubePointGoodOfGood
