import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.CubeMonoid
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
universe u

section
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

def adjoinVars (i : K →ₐ[k] K') (S : Subalgebra vk.integer K) {m : ℕ} (v : Fin m → K') : Subalgebra vk.integer K' :=
  Algebra.adjoin vk.integer ((S.map (i.restrictScalars vk.integer) : Set K') ∪ Set.range v)

noncomputable def evalVars (i : K →ₐ[k] K') (S : Subalgebra vk.integer K) {m : ℕ} (v : Fin m → K') :
    MvPolynomial (Fin m) S →+* K' :=
  MvPolynomial.eval₂Hom ((i : K →+* K').comp S.val.toRingHom) v

@[simp] theorem evalVars_C (i : K →ₐ[k] K') (S : Subalgebra vk.integer K) {m : ℕ} (v : Fin m → K') (s : S) :
    evalVars i S v (MvPolynomial.C s) = i s := by simp [evalVars]

@[simp] theorem evalVars_X (i : K →ₐ[k] K') (S : Subalgebra vk.integer K) {m : ℕ} (v : Fin m → K') (b : Fin m) :
    evalVars i S v (MvPolynomial.X b) = v b := by simp [evalVars]

def toFieldRange (i : K →ₐ[k] K') (S : Subalgebra vk.integer K) : S →+* i.fieldRange where
  toFun s := ⟨i s, AlgHom.mem_fieldRange.2 ⟨s, rfl⟩⟩
  map_one' := by ext; simp
  map_mul' x y := by ext; simp
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

theorem toFieldRange_injective (i : K →ₐ[k] K') (S : Subalgebra vk.integer K) : Function.Injective (toFieldRange i S) := by
  intro x y h
  have h' : i x = i y := congrArg Subtype.val h
  exact Subtype.ext (i.toRingHom.injective h')

theorem evalVars_eq_aeval_comp_map (i : K →ₐ[k] K') (S : Subalgebra vk.integer K) {m : ℕ} (v : Fin m → K') :
    evalVars i S v = (MvPolynomial.aeval (R := i.fieldRange) v).toRingHom.comp (MvPolynomial.map (toFieldRange i S)) := by
  apply MvPolynomial.ringHom_ext
  · intro s; simp [toFieldRange]
  · intro b; simp

theorem evalVars_injective (i : K →ₐ[k] K') (S : Subalgebra vk.integer K) {m : ℕ} (v : Fin m → K')
    (hv : AlgebraicIndependent i.fieldRange v) : Function.Injective (evalVars i S v) := by
  rw [evalVars_eq_aeval_comp_map]
  exact ((algebraicIndependent_iff_injective_aeval).1 hv).comp (MvPolynomial.map_injective _ (toFieldRange_injective i S))

theorem range_evalVars (i : K →ₐ[k] K') (S : Subalgebra vk.integer K) {m : ℕ} (v : Fin m → K') :
    Set.range (evalVars i S v) = (adjoinVars i S v : Set K') := by
  apply Set.Subset.antisymm
  · rintro _ ⟨p, rfl⟩
    induction p using MvPolynomial.induction_on with
    | C s => rw [evalVars_C]; exact Algebra.subset_adjoin (Or.inl ⟨s, s.2, rfl⟩)
    | add p q hp hq => rw [RingHom.map_add]; exact (adjoinVars i S v).add_mem hp hq
    | mul_X p b hp => rw [map_mul, evalVars_X]; exact (adjoinVars i S v).mul_mem hp (Algebra.subset_adjoin (Or.inr ⟨b, rfl⟩))
  · intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with ⟨s, hs, rfl⟩ | ⟨b, rfl⟩
      · exact ⟨MvPolynomial.C ⟨s, hs⟩, by rw [evalVars_C]; rfl⟩
      · exact ⟨MvPolynomial.X b, by rw [evalVars_X]⟩
    | algebraMap c =>
      exact ⟨MvPolynomial.C (algebraMap vk.integer S c), by rw [evalVars_C]; exact i.commutes (c : k)⟩
    | add x y _ _ hx hy =>
      obtain ⟨p, rfl⟩ := hx; obtain ⟨q, rfl⟩ := hy; exact ⟨p + q, RingHom.map_add _ _ _⟩
    | mul x y _ _ hx hy =>
      obtain ⟨p, rfl⟩ := hx; obtain ⟨q, rfl⟩ := hy; exact ⟨p * q, map_mul _ _ _⟩

noncomputable def evalVarsEquiv (i : K →ₐ[k] K') (S : Subalgebra vk.integer K) {m : ℕ} (v : Fin m → K')
    (hv : AlgebraicIndependent i.fieldRange v) : MvPolynomial (Fin m) S ≃+* adjoinVars i S v :=
  RingEquiv.ofBijective ((evalVars i S v).codRestrict (adjoinVars i S v) (fun p => by
      have : evalVars i S v p ∈ Set.range (evalVars i S v) := ⟨p, rfl⟩
      rw [range_evalVars] at this; exact this))
    ⟨fun p q h => evalVars_injective i S v hv (congrArg Subtype.val h), fun x => by
      have : (x : K') ∈ Set.range (evalVars i S v) := by rw [range_evalVars]; exact x.2
      obtain ⟨p, hp⟩ := this
      exact ⟨p, Subtype.ext hp⟩⟩

@[simp] theorem evalVarsEquiv_apply (i : K →ₐ[k] K') (S : Subalgebra vk.integer K) {m : ℕ} (v : Fin m → K')
    (hv : AlgebraicIndependent i.fieldRange v) (p : MvPolynomial (Fin m) S) :
    ((evalVarsEquiv i S v hv p : adjoinVars i S v) : K') = evalVars i S v p := rfl

theorem isIntegrallyClosed_mvPolynomial (A : Type u) [CommRing A] [IsDomain A] [IsIntegrallyClosed A] :
    ∀ m : ℕ, IsIntegrallyClosed (MvPolynomial (Fin m) A)
  | 0 => IsIntegrallyClosed.of_equiv (MvPolynomial.isEmptyAlgEquiv A (Fin 0)).toRingEquiv.symm
  | m + 1 => by
    haveI := isIntegrallyClosed_mvPolynomial A m
    exact IsIntegrallyClosed.of_equiv (MvPolynomial.finSuccEquiv A m).toRingEquiv.symm

theorem isFractionRing_of_isFractionSubalgebra {A : Subalgebra vk.integer K} (h : IsFractionSubalgebra A) : IsFractionRing A K :=
  IsFractionRing.of_field (R := A) (K := K) fun z => by
    obtain ⟨a, ha, b, hb, -, rfl⟩ := h z
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, rfl⟩

theorem isIntegrallyClosed_of_isNormal {A : Subalgebra vk.integer K} (hF : IsFractionRing A K) (hN : IsNormal A) : IsIntegrallyClosed A :=
  (isIntegrallyClosed_iff K).2 fun {x} hx => ⟨⟨x, hN x hx⟩, rfl⟩

theorem adjoinVars_fg (i : K →ₐ[k] K') {S : Subalgebra vk.integer K} (hS : S.FG) {m : ℕ} (v : Fin m → K') : (adjoinVars i S v).FG := by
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
    · have hmap : S.map (i.restrictScalars vk.integer) ≤ Algebra.adjoin vk.integer ((↑(s.image i ∪ Finset.univ.image v) : Set K')) := by
        rw [← hs, AlgHom.map_adjoin]
        apply Algebra.adjoin_mono
        rintro _ ⟨y, hy, rfl⟩
        exact Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_image.2 ⟨y, hy, rfl⟩))
      exact hmap hx
    · exact Algebra.subset_adjoin (Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_image.2 ⟨b, Finset.mem_univ _, rfl⟩)))

theorem exists_integral_mul_mem_of_mem_adjoin {A : Subalgebra vk.integer K'} {r : K'} (hr : r ∈ Algebra.adjoin k (A : Set K')) :
    ∃ c : k, c ≠ 0 ∧ vk c ≤ 1 ∧ algebraMap k K' c * r ∈ A := by
  have hmem : ∀ {c : k}, vk c ≤ 1 → algebraMap k K' c ∈ A := fun {c} h =>
    A.algebraMap_mem (⟨c, (Valuation.mem_integer_iff _ _).2 h⟩ : vk.integer)
  induction hr using Algebra.adjoin_induction with
  | mem x hx => exact ⟨1, one_ne_zero, by simp, by simpa using hx⟩
  | algebraMap x =>
    rcases le_total (vk x) 1 with hx | hx
    · exact ⟨1, one_ne_zero, by simp, by rw [map_one, one_mul]; exact hmem hx⟩
    · by_cases hx0 : x = 0
      · exact ⟨1, one_ne_zero, by simp, by rw [hx0, map_zero, mul_zero]; exact A.zero_mem⟩
      refine ⟨x⁻¹, inv_ne_zero hx0, by rw [map_inv₀]; exact inv_le_one_of_one_le₀ hx, ?_⟩
      rw [← map_mul, inv_mul_cancel₀ hx0, map_one]; exact A.one_mem
  | add x y _ _ hx hy =>
    obtain ⟨c, hc0, hc1, hc⟩ := hx
    obtain ⟨d, hd0, hd1, hd⟩ := hy
    refine ⟨c * d, mul_ne_zero hc0 hd0, by rw [map_mul]; exact mul_le_one' hc1 hd1, ?_⟩
    have e : algebraMap k K' (c * d) * (x + y) =
        algebraMap k K' d * (algebraMap k K' c * x) + algebraMap k K' c * (algebraMap k K' d * y) := by
      rw [map_mul]; ring
    rw [e]; exact A.add_mem (A.mul_mem (hmem hd1) hc) (A.mul_mem (hmem hc1) hd)
  | mul x y _ _ hx hy =>
    obtain ⟨c, hc0, hc1, hc⟩ := hx
    obtain ⟨d, hd0, hd1, hd⟩ := hy
    refine ⟨c * d, mul_ne_zero hc0 hd0, by rw [map_mul]; exact mul_le_one' hc1 hd1, ?_⟩
    have e : algebraMap k K' (c * d) * (x * y) = (algebraMap k K' c * x) * (algebraMap k K' d * y) := by
      rw [map_mul]; ring
    rw [e]; exact A.mul_mem hc hd

theorem isFractionSubalgebra_adjoinVars (i : K →ₐ[k] K') {S : Subalgebra vk.integer K} (hS : IsFractionSubalgebra S) {m : ℕ} (v : Fin m → K')
    (hgen : IntermediateField.adjoin k (Set.range i ∪ Set.range v) = ⊤) : IsFractionSubalgebra (adjoinVars i S v) := by
  intro x
  have htop : IntermediateField.adjoin k ((adjoinVars i S v : Subalgebra vk.integer K') : Set K') = ⊤ := by
    rw [eq_top_iff, ← hgen, IntermediateField.adjoin_le_iff]
    rintro _ (⟨y, rfl⟩ | ⟨b, rfl⟩)
    · obtain ⟨a, ha, c, hc, -, rfl⟩ := hS y
      rw [map_div₀]
      exact div_mem (IntermediateField.subset_adjoin _ _ (Algebra.subset_adjoin (Or.inl ⟨a, ha, rfl⟩)))
        (IntermediateField.subset_adjoin _ _ (Algebra.subset_adjoin (Or.inl ⟨c, hc, rfl⟩)))
    · exact IntermediateField.subset_adjoin _ _ (Algebra.subset_adjoin (Or.inr ⟨b, rfl⟩))
  have hx : x ∈ IntermediateField.adjoin k ((adjoinVars i S v : Subalgebra vk.integer K') : Set K') := by
    rw [htop]; trivial
  obtain ⟨p, hp, q, hq, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hx
  obtain ⟨c, hc0, hc1, hc⟩ := exists_integral_mul_mem_of_mem_adjoin hp
  obtain ⟨d, hd0, hd1, hd⟩ := exists_integral_mul_mem_of_mem_adjoin hq
  have hmem : ∀ {c : k}, vk c ≤ 1 → algebraMap k K' c ∈ adjoinVars i S v := fun {c} h =>
    (adjoinVars i S v).algebraMap_mem (⟨c, (Valuation.mem_integer_iff _ _).2 h⟩ : vk.integer)
  have hcK : algebraMap k K' c ≠ 0 := (map_ne_zero _).2 hc0
  have hdK : algebraMap k K' d ≠ 0 := (map_ne_zero _).2 hd0
  by_cases hq0 : q = 0
  · exact ⟨0, (adjoinVars i S v).zero_mem, 1, (adjoinVars i S v).one_mem, one_ne_zero, by rw [hq0, div_zero, zero_div]⟩
  · refine ⟨_, (adjoinVars i S v).mul_mem (hmem hd1) hc, _, (adjoinVars i S v).mul_mem (hmem hc1) hd,
      mul_ne_zero hcK (mul_ne_zero hdK hq0), ?_⟩
    rw [mul_left_comm (algebraMap k K' c), mul_div_mul_left _ _ hdK, mul_div_mul_left _ _ hcK]

theorem isAffineChart_adjoinVars (i : K →ₐ[k] K') {S : Subalgebra vk.integer K} (hS : GlobalPrincipalization.IsAffineChart S) {m : ℕ} (v : Fin m → K')
    (hv : AlgebraicIndependent i.fieldRange v)
    (hgen : IntermediateField.adjoin k (Set.range i ∪ Set.range v) = ⊤) : GlobalPrincipalization.IsAffineChart (adjoinVars i S v) := by
  obtain ⟨hfg, hfr, hn⟩ := hS
  have hfr' := isFractionSubalgebra_adjoinVars i hfr v hgen
  refine ⟨adjoinVars_fg i hfg v, hfr', ?_⟩
  haveI := isIntegrallyClosed_of_isNormal (isFractionRing_of_isFractionSubalgebra hfr) hn
  haveI := isIntegrallyClosed_mvPolynomial S m
  haveI : IsIntegrallyClosed (adjoinVars i S v) := IsIntegrallyClosed.of_equiv (evalVarsEquiv i S v hv)
  haveI := isFractionRing_of_isFractionSubalgebra hfr'
  intro x hx
  obtain ⟨y, rfl⟩ := (isIntegrallyClosed_iff K').1 inferInstance hx
  exact y.2

end
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood
