import Foliation.AllRanks.Local.LieAlgebroid.FoliationBasisDegreeZero

universe u

namespace Foliation.AllRanks.Local.LieAlgebroid

open IsLocalRing Statement.RationalCharts Slicing LieAlgebroid TerminalCase

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
variable {D : UniformizationData k Ω E}

theorem finite_kummerGradingGroup_of_isValidWithoutGoodOrDensity {n ρ : ℕ} (hv : D.IsValidWithoutGoodOrDensity n ρ) : Finite (KummerGradingGroup D) := by
  obtain ⟨hm, hGO, hnG, -⟩ := hv.isWeakKummerData
  have hOK : D.localRing ≤ D.K.toSubalgebra := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨a, b, -, rfl⟩
    exact (div_mem (hv.A_subset_K a.2) (hv.A_subset_K b.2) : (a : E) / (b : E) ∈ D.K)
  have hsing : ∀ i : Fin D.numBoundary, ((Pi.single i (D.rootOrder : ℤ) : Fin D.numBoundary → ℤ)) ∈ rationalExponents D := by
    intro i
    apply AddSubgroup.subset_closure
    show laurentMonomial D.n (Pi.single i (D.rootOrder : ℤ)) ∈ D.K
    have : laurentMonomial D.n (Pi.single i (D.rootOrder : ℤ)) = D.G i := by
      unfold laurentMonomial
      rw [Finset.prod_eq_single i (fun b _ hb => by simp [hb]) (fun h => absurd (Finset.mem_univ i) h)]
      simp [hnG i]
    rw [this]; exact hOK (hGO i)
  let f : (Fin D.numBoundary → Fin D.rootOrder) → KummerGradingGroup D := fun c => QuotientAddGroup.mk (fun i => ((c i : ℕ) : ℤ))
  haveI : NeZero D.rootOrder := ⟨hm.ne'⟩
  refine Finite.of_surjective f ?_
  intro q
  induction q using QuotientAddGroup.induction_on with
  | H β =>
    refine ⟨fun i => ⟨(β i % (D.rootOrder : ℤ)).toNat, ?_⟩, ?_⟩
    · have h0 := Int.emod_nonneg (β i) (by exact_mod_cast hm.ne' : (D.rootOrder : ℤ) ≠ 0)
      have h1 := Int.emod_lt_of_pos (β i) (by exact_mod_cast hm : (0 : ℤ) < D.rootOrder)
      omega
    · apply (QuotientAddGroup.eq).mpr
      have key : -(fun i => (((⟨(β i % (D.rootOrder : ℤ)).toNat, by
          have h1 := Int.emod_lt_of_pos (β i) (by exact_mod_cast hm : (0 : ℤ) < D.rootOrder)
          have h0 := Int.emod_nonneg (β i) (by exact_mod_cast hm.ne' : (D.rootOrder : ℤ) ≠ 0)
          omega⟩ : Fin D.rootOrder) : ℕ) : ℤ)) + β =
          ∑ i, (β i / (D.rootOrder : ℤ)) • (Pi.single i (D.rootOrder : ℤ) : Fin D.numBoundary → ℤ) := by
        funext j
        simp only [Pi.add_apply, Pi.neg_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single j (fun b _ hb => by simp [Ne.symm hb])
          (fun h => absurd (Finset.mem_univ j) h)]
        simp only [Pi.single_eq_same]
        have h0 := Int.emod_nonneg (β j) (by exact_mod_cast hm.ne' : (D.rootOrder : ℤ) ≠ 0)
        have e1 := Int.emod_def (β j) (D.rootOrder : ℤ)
        rw [Int.toNat_of_nonneg h0]
        linarith
      rw [key]
      exact AddSubgroup.sum_mem _ (fun i _ => AddSubgroup.zsmul_mem _ (hsing i) _)

theorem exists_isPrimitiveRoot_of_isValidWithoutGoodOrDensity [CharZero k] {n ρ : ℕ} (hv : D.IsValidWithoutGoodOrDensity n ρ) : ∃ ζ : E, IsPrimitiveRoot ζ D.rootOrder := by
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  have hm : 0 < D.rootOrder := hv.isWeakKummerData.1
  have := hv.isAlgClosed
  haveI : NeZero (D.rootOrder : E) := ⟨Nat.cast_ne_zero.2 hm.ne'⟩
  obtain ⟨ζ, hζr⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic D.rootOrder E)
    (ne_of_gt (Polynomial.degree_cyclotomic_pos D.rootOrder E hm))
  exact ⟨ζ, (Polynomial.isRoot_cyclotomic_iff).1 hζr⟩

noncomputable def degreeProjection (D : UniformizationData k Ω E) (ζ : E) (a0 : Fin D.numBoundary → ℤ) (z : E) : E :=
  ((multiplierVectors D ζ).card : E)⁻¹ * ∑ v ∈ multiplierVectors D ζ, (monomialChar a0 v)⁻¹ * realizingAlgEquiv D ζ v z

noncomputable def kummerGradingRep (χ : KummerGradingGroup D) : Fin D.numBoundary → ℤ := Quotient.out χ

theorem gradingDegree_kummerGradingRep (χ : KummerGradingGroup D) : gradingDegree D (kummerGradingRep χ) = χ := Quotient.out_eq χ

section Comp

variable [CharZero k] {n ρ : ℕ} (hv : D.IsValidWithoutGoodOrDensity n ρ) {ζ : E} (hζ : IsPrimitiveRoot ζ D.rootOrder)

theorem degreeProjection_add (a0 : Fin D.numBoundary → ℤ) (z w : E) : degreeProjection D ζ a0 (z + w) = degreeProjection D ζ a0 z + degreeProjection D ζ a0 w := by
  unfold degreeProjection
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun v _ => by rw [map_add, mul_add]

theorem degreeProjection_zero (a0 : Fin D.numBoundary → ℤ) : degreeProjection D ζ a0 0 = 0 := by
  unfold degreeProjection; simp

theorem degreeProjection_sum (a0 : Fin D.numBoundary → ℤ) {ι : Type*} (s : Finset ι) (f : ι → E) :
    degreeProjection D ζ a0 (∑ i ∈ s, f i) = ∑ i ∈ s, degreeProjection D ζ a0 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [degreeProjection_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, degreeProjection_add, ih]

theorem degreeProjection_mul_of_mem_K (a0 : Fin D.numBoundary → ℤ) {c : E} (hc : c ∈ D.K) (z : E) :
    degreeProjection D ζ a0 (c * z) = c * degreeProjection D ζ a0 z := by
  unfold degreeProjection
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [map_mul, algEquiv_apply_eq_self_of_mem_fixed _ (mem_adjoinOverBase_of_mem_base ζ hc)]; ring

theorem degreeProjection_sum_mul_of_mem_K (a0 : Fin D.numBoundary → ℤ) {N : ℕ} (c κ : Fin N → E) (hκ : ∀ j, κ j ∈ D.K) :
    degreeProjection D ζ a0 (∑ j, c j * κ j) = ∑ j, degreeProjection D ζ a0 (c j) * κ j := by
  rw [degreeProjection_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm, degreeProjection_mul_of_mem_K a0 (hκ j), mul_comm]

include hv hζ

open Classical in
theorem degreeProjection_mul_laurentMonomial (a0 a : Fin D.numBoundary → ℤ) {c : E} (hc : c ∈ D.K) :
    degreeProjection D ζ a0 (c * laurentMonomial D.n a) = if laurentMonomial D.n (a - a0) ∈ D.K then c * laurentMonomial D.n a else 0 := by
  have h := average_monomialChar_eq_sum_class hv hζ {a} (fun _ => c) (fun _ _ => hc) a0
  simp only [Finset.sum_singleton] at h
  unfold degreeProjection
  rw [h, Finset.filter_singleton]
  split_ifs <;> simp

theorem psi_add_of_mem_gam {v : Fin D.numBoundary → E} (hvm : v ∈ multiplierVectors D ζ) (a b : Fin D.numBoundary → ℤ) :
    monomialChar (a + b) v = monomialChar a v * monomialChar b v := by
  have h := monomialChar_sub hv hζ hvm (a + b) b
  rw [add_sub_cancel_right] at h
  rw [h, div_mul_cancel₀ _ (monomialChar_ne_zero hv hζ hvm b)]

theorem degreeProjection_mul_laurentMonomial_eq_shift (a0 b : Fin D.numBoundary → ℤ) (z : E) :
    degreeProjection D ζ a0 z * laurentMonomial D.n b = degreeProjection D ζ (a0 + b) (z * laurentMonomial D.n b) := by
  unfold degreeProjection
  rw [mul_assoc, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun v hvm => ?_
  rw [map_mul, algEquiv_laurentMonomial_eq_monomialChar_mul hv hζ, multiplierVector_realizingAlgEquiv hv hζ hvm, psi_add_of_mem_gam hv hζ hvm]
  have h1 := monomialChar_ne_zero hv hζ hvm a0
  have h2 := monomialChar_ne_zero hv hζ hvm b
  field_simp

theorem psi_eq_of_gradingDegree_eq {a b : Fin D.numBoundary → ℤ} (h : gradingDegree D a = gradingDegree D b) {v : Fin D.numBoundary → E}
    (hvm : v ∈ multiplierVectors D ζ) : monomialChar a v = monomialChar b v := by
  have hK := laurentMonomial_sub_mem_K_of_gradingDegree_eq (n_ne_zero_of_isValidWithoutGoodOrDensity hv) h
  have h1 : monomialChar (a - b) v = 1 := by
    have e := algEquiv_laurentMonomial_eq_monomialChar_mul hv hζ (realizingAlgEquiv D ζ v) (a - b)
    rw [algEquiv_apply_eq_self_of_mem_fixed _ (mem_adjoinOverBase_of_mem_base ζ hK), multiplierVector_realizingAlgEquiv hv hζ hvm] at e
    have h0 := TerminalCase.laurentMonomial_ne_zero (n_ne_zero_of_isValidWithoutGoodOrDensity hv) (a - b)
    have : (monomialChar (a - b) v - 1) * laurentMonomial D.n (a - b) = 0 := by rw [sub_mul, ← e]; ring
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right h0)
  rw [monomialChar_sub hv hζ hvm] at h1
  exact (div_eq_one_iff_eq (monomialChar_ne_zero hv hζ hvm b)).1 h1

theorem degreeProjection_congr_of_gradingDegree_eq {a b : Fin D.numBoundary → ℤ} (h : gradingDegree D a = gradingDegree D b) : degreeProjection D ζ a = degreeProjection D ζ b := by
  funext z
  unfold degreeProjection
  congr 1
  exact Finset.sum_congr rfl fun v hvm => by rw [psi_eq_of_gradingDegree_eq hv hζ h hvm]

theorem laurentMonomial_sub_mem_K_iff_gradingDegree_eq (a b : Fin D.numBoundary → ℤ) : laurentMonomial D.n (a - b) ∈ D.K ↔ gradingDegree D a = gradingDegree D b := by
  constructor
  · intro h
    have h1 : a - b ∈ rationalExponents D := AddSubgroup.subset_closure h
    unfold gradingDegree
    rw [QuotientAddGroup.eq]
    have : -a + b = -(a - b) := by abel
    rw [this]; exact neg_mem h1
  · intro h; exact laurentMonomial_sub_mem_K_of_gradingDegree_eq (n_ne_zero_of_isValidWithoutGoodOrDensity hv) h

theorem degreeProjection_mem_boundaryNormalization_isHomogeneousOfDegree (a0 : Fin D.numBoundary → ℤ) {z : E} (hz : z ∈ D.boundaryNormalization) :
    degreeProjection D ζ a0 z ∈ D.boundaryNormalization ∧ IsHomogeneousOfDegree D a0 (degreeProjection D ζ a0 z) := by
  classical
  obtain ⟨s, f, hf, rfl⟩ := exists_homogeneous_decomposition_boundaryNormalization hv z hz
  rw [degreeProjection_sum]
  have e : ∀ a ∈ s, degreeProjection D ζ a0 (f a) = if laurentMonomial D.n (a - a0) ∈ D.K then f a else 0 := by
    intro a ha
    obtain ⟨c, hc, hce⟩ := (hf a ha).2
    rw [hce, degreeProjection_mul_laurentMonomial hv hζ a0 a hc]
  rw [Finset.sum_congr rfl e, ← Finset.sum_filter]
  refine ⟨Subalgebra.sum_mem _ fun a ha => (hf a (Finset.mem_filter.1 ha).1).1, isHomogElem_sum _ _ fun a ha => ?_⟩
  obtain ⟨ha, haK⟩ := Finset.mem_filter.1 ha
  exact isHomogElem_of_gradingDegree_eq hv ((laurentMonomial_sub_mem_K_iff_gradingDegree_eq hv hζ a a0).1 haK) (hf a ha).2

theorem sum_degreeProjection_kummerGradingRep_eq_self [Fintype (KummerGradingGroup D)] {z : E} (hz : z ∈ D.boundaryNormalization) :
    ∑ χ : KummerGradingGroup D, degreeProjection D ζ (kummerGradingRep χ) z = z := by
  classical
  obtain ⟨s, f, hf, rfl⟩ := exists_homogeneous_decomposition_boundaryNormalization hv z hz
  have e : ∀ χ : KummerGradingGroup D, degreeProjection D ζ (kummerGradingRep χ) (∑ a ∈ s, f a) =
      ∑ a ∈ s, if gradingDegree D a = χ then f a else 0 := by
    intro χ
    rw [degreeProjection_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    obtain ⟨c, hc, hce⟩ := (hf a ha).2
    rw [hce, degreeProjection_mul_laurentMonomial hv hζ _ a hc, laurentMonomial_sub_mem_K_iff_gradingDegree_eq hv hζ, gradingDegree_kummerGradingRep]
    split_ifs <;> rfl
  rw [Finset.sum_congr rfl fun χ _ => e χ, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_ite_eq]
  simp

end Comp

end Foliation.AllRanks.Local.LieAlgebroid
