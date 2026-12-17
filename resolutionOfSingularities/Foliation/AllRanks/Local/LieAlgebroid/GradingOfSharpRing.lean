import Foliation.AllRanks.Local.TerminalCase.HomogeneousDecompositionOfNormalisation
import Foliation.AllRanks.Local.TerminalCase.NewBoundaryCompletion
import Foliation.AllRanks.Local.LieAlgebroid.NonzeroDegreeInMaximalIdeal
import Foliation.AllRanks.Local.LieAlgebroid.NormalModules

universe u

namespace Foliation.AllRanks.Local.LieAlgebroid

set_option linter.style.haveILetI false

open IsLocalRing Statement.RationalCharts Slicing LieAlgebroid TerminalCase

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
variable {D : UniformizationData k Ω E} {n ρ : ℕ}

theorem gradingDegree_eq_iff (hV : D.IsValidWithoutGoodOrDensity n ρ) (a b : Fin D.numBoundary → ℤ) :
    gradingDegree D a = gradingDegree D b ↔ laurentMonomial D.n (a - b) ∈ D.K := by
  refine ⟨fun h => laurentMonomial_sub_mem_K_of_gradingDegree_eq (n_ne_zero_of_isValidWithoutGoodOrDensity hV) h, fun h => ?_⟩
  unfold gradingDegree
  rw [QuotientAddGroup.eq]
  have : -a + b = -(a - b) := by abel
  rw [this]
  exact neg_mem (AddSubgroup.subset_closure h)

theorem isHomogeneousOfDegree_mul_of_isValid (hV : D.IsValidWithoutGoodOrDensity n ρ) {a b : Fin D.numBoundary → ℤ} {x y : E} (hx : IsHomogeneousOfDegree D a x)
    (hy : IsHomogeneousOfDegree D b y) : IsHomogeneousOfDegree D (a + b) (x * y) := by
  obtain ⟨c, hc, rfl⟩ := hx
  obtain ⟨d, hd, rfl⟩ := hy
  refine ⟨c * d, D.K.mul_mem hc hd, ?_⟩
  rw [laurentMonomial_add_eq_mul (n_ne_zero_of_isValidWithoutGoodOrDensity hV)]; ring

theorem isHomogeneousOfDegree_neg {a : Fin D.numBoundary → ℤ} {x : E} (hx : IsHomogeneousOfDegree D a x) : IsHomogeneousOfDegree D a (-x) := by
  obtain ⟨c, hc, rfl⟩ := hx
  exact ⟨-c, D.K.neg_mem hc, by ring⟩

theorem isHomogeneousOfDegree_mul_left_of_mem_K {a : Fin D.numBoundary → ℤ} {x c : E} (hc : c ∈ D.K) (hx : IsHomogeneousOfDegree D a x) : IsHomogeneousOfDegree D a (c * x) := by
  obtain ⟨d, hd, rfl⟩ := hx
  exact ⟨c * d, D.K.mul_mem hc hd, by ring⟩

theorem isHomogeneousOfDegree_zero_elem (a : Fin D.numBoundary → ℤ) : IsHomogeneousOfDegree D a 0 := ⟨0, D.K.zero_mem, by ring⟩

theorem isHomogeneousOfDegree_add_same {a : Fin D.numBoundary → ℤ} {x y : E} (hx : IsHomogeneousOfDegree D a x) (hy : IsHomogeneousOfDegree D a y) : IsHomogeneousOfDegree D a (x + y) := by
  obtain ⟨c, hc, rfl⟩ := hx
  obtain ⟨d, hd, rfl⟩ := hy
  exact ⟨c + d, D.K.add_mem hc hd, by ring⟩

theorem isHomogeneousOfDegree_finsetSum {ι : Type*} (s : Finset ι) {a : Fin D.numBoundary → ℤ} (f : ι → E) (h : ∀ i ∈ s, IsHomogeneousOfDegree D a (f i)) :
    IsHomogeneousOfDegree D a (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isHomogeneousOfDegree_zero_elem (D := D) a
  | insert x s hx ih =>
    rw [Finset.sum_insert hx]
    exact isHomogeneousOfDegree_add_same (h x (Finset.mem_insert_self x s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem isHomogeneousOfDegree_of_gradingDegree_eq (hV : D.IsValidWithoutGoodOrDensity n ρ) {a b : Fin D.numBoundary → ℤ} {x : E} (hx : IsHomogeneousOfDegree D a x)
    (hab : gradingDegree D a = gradingDegree D b) : IsHomogeneousOfDegree D b x := by
  obtain ⟨c, hc, rfl⟩ := hx
  refine ⟨c * laurentMonomial D.n (a - b), D.K.mul_mem hc ((gradingDegree_eq_iff hV a b).1 hab), ?_⟩
  rw [TerminalCase.laurentMonomial_sub_eq_div (n_ne_zero_of_isValidWithoutGoodOrDensity hV), mul_assoc, div_mul_cancel₀ _ (TerminalCase.laurentMonomial_ne_zero (n_ne_zero_of_isValidWithoutGoodOrDensity hV) b)]

theorem isHomogeneousOfDegree_boundaryRoot (i : Fin D.numBoundary) : IsHomogeneousOfDegree D (Pi.single i 1) (D.n i) := by
  refine ⟨1, D.K.one_mem, ?_⟩
  unfold laurentMonomial
  rw [one_mul, Finset.prod_eq_single i]
  · simp
  · intro b _ hb; simp [hb]
  · simp

section Proj

variable (hV : D.IsValidWithoutGoodOrDensity n ρ) {ζ : E} (hζ : IsPrimitiveRoot ζ D.rootOrder)
include hV hζ

open Classical in

theorem averagingProjector_indexed_sum [CharZero k] {ι : Type*} (s : Finset ι) (e : ι → Fin D.numBoundary → ℤ) (c : ι → E)
    (hc : ∀ i ∈ s, c i ∈ D.K) (a0 : Fin D.numBoundary → ℤ) :
    ((multiplierVectors D ζ).card : E)⁻¹ * ∑ v ∈ multiplierVectors D ζ, (monomialChar a0 v)⁻¹ * realizingAlgEquiv D ζ v (∑ i ∈ s, c i * laurentMonomial D.n (e i)) =
      ∑ i ∈ s.filter (fun i => laurentMonomial D.n (e i - a0) ∈ D.K), c i * laurentMonomial D.n (e i) := by
  classical
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  have hcard : ((multiplierVectors D ζ).card : E) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 ⟨1, one_mem_multiplierVectors hV hζ⟩)
  have step : ∀ v ∈ multiplierVectors D ζ, (monomialChar a0 v)⁻¹ * realizingAlgEquiv D ζ v (∑ i ∈ s, c i * laurentMonomial D.n (e i)) =
      ∑ i ∈ s, c i * laurentMonomial D.n (e i) * monomialChar (e i - a0) v := by
    intro v hv
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [map_mul, algEquiv_apply_eq_self_of_mem_fixed _ (mem_adjoinOverBase_of_mem_base ζ (hc i hi)), algEquiv_laurentMonomial_eq_monomialChar_mul hV hζ, multiplierVector_realizingAlgEquiv hV hζ hv, monomialChar_sub hV hζ hv]
    field_simp [monomialChar_ne_zero hV hζ hv a0]
  rw [Finset.sum_congr rfl step, Finset.sum_comm, Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum, sum_monomialChar_orthogonality hV hζ]
  split_ifs
  · field_simp
  · simp

end Proj

open Classical in

theorem classSum_eq_zero_of_sum_eq_zero [CharZero k] (hV : D.IsValidWithoutGoodOrDensity n ρ) {ι : Type*} [Fintype ι] (e : ι → Fin D.numBoundary → ℤ)
    (h : ι → E) (hh : ∀ i, IsHomogeneousOfDegree D (e i) (h i)) (h0 : ∑ i, h i = 0) (χ : KummerGradingGroup D) :
    ∑ i, (if gradingDegree D (e i) = χ then h i else 0) = 0 := by
  classical
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  have hm : 0 < D.rootOrder := hV.isWeakKummerData.1
  haveI := hV.isAlgClosed
  haveI : NeZero (D.rootOrder : E) := ⟨Nat.cast_ne_zero.2 hm.ne'⟩
  obtain ⟨ζ, hζr⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic D.rootOrder E)
    (ne_of_gt (Polynomial.degree_cyclotomic_pos D.rootOrder E hm))
  have hζ : IsPrimitiveRoot ζ D.rootOrder := (Polynomial.isRoot_cyclotomic_iff).1 hζr
  obtain ⟨a0, rfl⟩ := QuotientAddGroup.mk_surjective χ
  choose c hc hce using hh
  have hsum : ∑ i, h i = ∑ i ∈ Finset.univ, c i * laurentMonomial D.n (e i) :=
    Finset.sum_congr rfl fun i _ => hce i
  have hp := averagingProjector_indexed_sum hV hζ Finset.univ e c (fun i _ => hc i) a0
  rw [← hsum, h0] at hp
  simp only [map_zero, mul_zero, Finset.sum_const_zero] at hp
  rw [← Finset.sum_filter]
  have e1 : Finset.univ.filter (fun i => gradingDegree D (e i) = (QuotientAddGroup.mk a0 : KummerGradingGroup D)) =
      Finset.univ.filter (fun i => laurentMonomial D.n (e i - a0) ∈ D.K) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact gradingDegree_eq_iff hV (e i) a0
  rw [e1, Finset.sum_congr rfl fun i _ => hce i]
  exact hp.symm

def HasHomogeneousDecomposition (D : UniformizationData k Ω E) (P : E → Prop) (x : E) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (e : ι → Fin D.numBoundary → ℤ) (f : ι → E),
    (∀ i, f i ∈ D.boundaryNormalization ∧ IsHomogeneousOfDegree D (e i) (f i) ∧ P (f i)) ∧ x = ∑ i, f i

theorem hasHomogeneousDecomposition_of_mem [CharZero k] (hV : D.IsValidWithoutGoodOrDensity n ρ) {x : E} (hx : x ∈ D.boundaryNormalization) : HasHomogeneousDecomposition D (fun _ => True) x := by
  obtain ⟨s, f, hf, rfl⟩ := exists_homogeneous_decomposition_boundaryNormalization hV x hx
  refine ⟨s, inferInstance, fun i => (i : Fin D.numBoundary → ℤ), fun i => f i, fun i => ⟨(hf i i.2).1, (hf i i.2).2, trivial⟩,
    ?_⟩
  exact (Finset.sum_coe_sort s f).symm

theorem inv_natCast_mem_boundaryNormalization (N : ℕ) [CharZero k] : ((N : E))⁻¹ ∈ D.boundaryNormalization := by
  have : ((N : E))⁻¹ = algebraMap k E ((N : k))⁻¹ := by simp
  rw [this]; exact D.boundaryNormalization.algebraMap_mem _

theorem hasHomogeneousDecomposition_isInMaximalIdeal [CharZero k] (hV : D.IsValidWithoutGoodOrDensity n ρ) {x : E} (hx : IsInMaximalIdeal D.boundaryNormalization x) :
    HasHomogeneousDecomposition D (IsInMaximalIdeal D.boundaryNormalization) x := by
  classical
  haveI := isLocalRing_boundaryNormalization hV
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  obtain ⟨ι, hι, e, f, hf, rfl⟩ := hasHomogeneousDecomposition_of_mem hV hx.1
  let R : ι → ι → Prop := fun i j => gradingDegree D (e i) = gradingDegree D (e j)
  let cls : ι → Finset ι := fun j => Finset.univ.filter (fun i => R i j)
  let g : ι → E := fun j => ((cls j).card : E)⁻¹ * ∑ i ∈ cls j, f i
  have hgO : ∀ j, g j ∈ D.boundaryNormalization := fun j =>
    D.boundaryNormalization.mul_mem (inv_natCast_mem_boundaryNormalization _) (D.boundaryNormalization.sum_mem fun i _ => (hf i).1)
  have hgH : ∀ j, IsHomogeneousOfDegree D (e j) (g j) := fun j =>
    isHomogeneousOfDegree_mul_left_of_mem_K (D.K.inv_mem (D.K.natCast_mem _))
      (isHomogeneousOfDegree_finsetSum _ _ fun i hi => isHomogeneousOfDegree_of_gradingDegree_eq hV (hf i).2.1 (Finset.mem_filter.1 hi).2)
  refine ⟨ι, hι, e, g, fun j => ⟨hgO j, hgH j, ?_⟩, ?_⟩
  · by_cases h0 : gradingDegree D (e j) = 0
    · have hsplit : ∑ i ∈ cls j, f i = ∑ i, f i - ∑ i ∈ Finset.univ.filter (fun i => ¬ R i j), f i := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => R i j)]; ring
      refine isInMaximalIdeal_mul_left (inv_natCast_mem_boundaryNormalization _) ?_
      rw [hsplit]
      refine isInMaximalIdeal_sub hx (isInMaximalIdeal_sum _ _ fun i hi => ?_)
      have hi' : gradingDegree D (e i) ≠ 0 := by
        intro h; exact (Finset.mem_filter.1 hi).2 (h.trans h0.symm)
      exact isInMaximalIdeal_of_isHomogeneousOfDegree_gradingDegree_ne_zero hV (hf i).1 (hf i).2.1 hi'
    · exact isInMaximalIdeal_of_isHomogeneousOfDegree_gradingDegree_ne_zero hV (hgO j) (hgH j) h0
  · exact (sum_inv_card_equivClass_mul_sum_eq_sum (β := E) Finset.univ R (fun _ => rfl) (fun _ _ h => h.symm)
      (fun _ _ _ h h' => h.trans h') f).symm

def homogeneouslyDecomposableIdeal [CharZero k] (hV : D.IsValidWithoutGoodOrDensity n ρ) : Ideal D.boundaryNormalization where
  carrier := {a | HasHomogeneousDecomposition D (MemMaxSqAddBoundary D) (a : E)}
  zero_mem' := ⟨Empty, inferInstance, fun i => i.elim, fun i => i.elim, fun i => i.elim, by simp⟩
  add_mem' := by
    rintro a b ⟨ι, hι, e, f, hf, ha⟩ ⟨κ, hκ, d, g, hg, hb⟩
    refine ⟨ι ⊕ κ, inferInstance, Sum.elim e d, Sum.elim f g, ?_, ?_⟩
    · rintro (i | i)
      · exact hf i
      · exact hg i
    · rw [Fintype.sum_sum_type]; simp only [Sum.elim_inl, Sum.elim_inr]
      rw [← ha, ← hb]; rfl
  smul_mem' := by
    rintro c a ⟨ι, hι, e, f, hf, ha⟩
    obtain ⟨κ, hκ, d, g, hg, hc⟩ := hasHomogeneousDecomposition_of_mem hV c.2
    refine ⟨κ × ι, inferInstance, fun p => d p.1 + e p.2, fun p => g p.1 * f p.2, fun p =>
      ⟨D.boundaryNormalization.mul_mem (hg p.1).1 (hf p.2).1, isHomogeneousOfDegree_mul_of_isValid hV (hg p.1).2.1 (hf p.2).2.1,
        memMaxSqAddBoundary_mul_left (hg p.1).1 (hf p.2).2.2⟩, ?_⟩
    show ((c * a : D.boundaryNormalization) : E) = _
    rw [Subalgebra.coe_mul, ha, hc, Finset.sum_mul_sum, ← Finset.univ_product_univ, Finset.sum_product]

theorem hasHomogeneousDecomposition_maxSqAddBoundary [CharZero k] (hV : D.IsValidWithoutGoodOrDensity n ρ) {w : E} (hw : MemMaxSqAddBoundary D w) : HasHomogeneousDecomposition D (MemMaxSqAddBoundary D) w := by
  classical
  haveI := isLocalRing_boundaryNormalization hV
  obtain ⟨w', hw', rfl⟩ := hw
  have hle : maxSqAddBoundaryIdeal D ≤ homogeneouslyDecomposableIdeal hV := by
    refine sup_le ?_ ?_
    · rw [pow_two, nonunitSpan_eq_maximalIdeal]
      refine Ideal.mul_le.2 fun r hr s hs => ?_
      obtain ⟨ι, hι, e, f, hf, hre⟩ := hasHomogeneousDecomposition_isInMaximalIdeal hV ((isInMaximalIdeal_iff r.2).2 hr)
      obtain ⟨κ, hκ, d, g, hg, hse⟩ := hasHomogeneousDecomposition_isInMaximalIdeal hV ((isInMaximalIdeal_iff s.2).2 hs)
      refine ⟨ι × κ, inferInstance, fun p => e p.1 + d p.2, fun p => f p.1 * g p.2, fun p =>
        ⟨D.boundaryNormalization.mul_mem (hf p.1).1 (hg p.2).1, isHomogeneousOfDegree_mul_of_isValid hV (hf p.1).2.1 (hg p.2).2.1,
          memMaxSqAddBoundary_mul_of_isInMaximalIdeal (hf p.1).2.2 (hg p.2).2.2⟩, ?_⟩
      rw [Subalgebra.coe_mul, hre, hse, Finset.sum_mul_sum, ← Finset.univ_product_univ, Finset.sum_product]
    · refine Ideal.span_le.2 fun a ha => ?_
      obtain ⟨i, hi⟩ := ha
      refine ⟨Unit, inferInstance, fun _ => Pi.single i 1, fun _ => (a : E), fun _ => ⟨a.2, hi ▸ isHomogeneousOfDegree_boundaryRoot i, ?_⟩,
        by simp⟩
      have := memMaxSqAddBoundary_boundary_mul (D := D) (c := 1) D.boundaryNormalization.one_mem (i := i) (by rw [hi]; exact a.2)
      rwa [mul_one, hi] at this
  exact hle hw'

end Foliation.AllRanks.Local.LieAlgebroid
