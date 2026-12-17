import Desingularization.SemistableReduction.AbhyankarInequality.ValuationExtensionProperties

open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.ImmediateExtensions.ValuationSubalgebraRanks

theorem exists_algebraicIndependent_of_isAlgebraic_adjoin {k κ : Type*} [Field k] [CommRing κ] [IsDomain κ] [Algebra k κ]
    [FaithfulSMul k κ] (S : Set κ) {m : ℕ} (T : Fin m → κ) (hT : AlgebraicIndependent k T)
    (halg : ∀ i, IsAlgebraic (Algebra.adjoin k S) (T i)) :
    ∃ f : Fin m → κ, (∀ i, f i ∈ S) ∧ AlgebraicIndependent k f := by
  classical
  obtain ⟨B, hB⟩ := (AlgebraicIndependent.matroid k κ).exists_isBasis S (by simp)
  have hB' := AlgebraicIndependent.matroid_isBasis_iff.mp hB
  have hcl : Set.range T ⊆ (AlgebraicIndependent.matroid k κ).closure B := by
    rintro _ ⟨i, rfl⟩
    rw [AlgebraicIndependent.matroid_closure_eq]
    exact (AlgebraicIndependent.isAlgebraic_adjoin_iff_of_matroid_isBasis hB).mpr (halg i)
  have hind : (AlgebraicIndependent.matroid k κ).Indep (Set.range T) := by
    rw [AlgebraicIndependent.matroid_indep_iff]
    exact hT.to_subtype_range
  have hle : (Set.range T).encard ≤ B.encard := by
    calc (Set.range T).encard ≤ _ := hind.encard_le_eRk_of_subset hcl
      _ = _ := Matroid.eRk_closure_eq _ _
      _ = B.encard := hB.indep.eRk_eq_encard
  have hm : (Set.range T).encard = m := by
    rw [← Set.image_univ, hT.injective.injOn.encard_image, Set.encard_univ,
      ENat.card_eq_coe_fintype_card, Fintype.card_fin]
  rw [hm] at hle
  obtain ⟨t, htB, htm⟩ := Set.exists_subset_encard_eq hle
  have htf : t.Finite := Set.finite_of_encard_eq_coe htm
  have : Fintype t := htf.fintype
  have hcard : Fintype.card t = m := by
    have h1 := Set.encard_eq_coe_toFinset_card t
    rw [Set.toFinset_card, htm] at h1
    exact_mod_cast h1.symm
  let e : Fin m ≃ t := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨fun i => (e i : κ), fun i => hB'.2.1 (htB (e i).2), ?_⟩
  have ht : AlgebraicIndependent k (fun x : t => (x : κ)) :=
    (AlgebraicIndependent.matroid_indep_iff.mp (hB.indep.subset htB))
  exact ht.comp e e.injective

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

def valuationSubalgebra (hw : IsTrivialOnBase k Ω w) : Subalgebra k Ω where
  carrier := {x | w x ≤ 1}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, map_mul] at *; exact mul_le_one' ha hb
  add_mem' {a b} ha hb := (w.map_add a b).trans (max_le ha hb)
  algebraMap_mem' c := by
    by_cases hc : c = 0
    · simp [hc]
    · exact (hw c hc).le

theorem mem_valuationSubalgebra_iff (hw : IsTrivialOnBase k Ω w) (x : Ω) : x ∈ valuationSubalgebra hw ↔ w x ≤ 1 := Iff.rfl

def maximalIdeal (hw : IsTrivialOnBase k Ω w) : Ideal (valuationSubalgebra hw) where
  carrier := {x | w (x : Ω) < 1}
  add_mem' {a b} ha hb := by
    show w ((a : Ω) + b) < 1
    exact lt_of_le_of_lt (w.map_add _ _) (max_lt ha hb)
  zero_mem' := by show w ((0 : valuationSubalgebra hw) : Ω) < 1; simp
  smul_mem' c x hx := by
    show w ((c : Ω) * x) < 1
    rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left (by positivity) c.2) hx

instance instIsMaximalMaximalIdeal (hw : IsTrivialOnBase k Ω w) : (maximalIdeal hw).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨fun h => ?_, fun J x hJ hx hxJ => ?_⟩
  · have : w ((1 : valuationSubalgebra hw) : Ω) < 1 := h
    simp at this
  · have h1 : w (x : Ω) ≤ 1 := x.2
    have h2 : ¬ w (x : Ω) < 1 := hx
    have hx1 : w (x : Ω) = 1 := le_antisymm h1 (not_lt.mp h2)
    have hx0 : (x : Ω) ≠ 0 := fun h => by simp [h] at hx1
    let y : valuationSubalgebra hw := ⟨(x : Ω)⁻¹, by show w _ ≤ 1; rw [map_inv₀, hx1, inv_one]⟩
    have hy : y * x = 1 := Subtype.ext (by simp [y, hx0])
    rw [← hy]; exact J.mul_mem_left y hxJ

abbrev ResidueField (hw : IsTrivialOnBase k Ω w) := valuationSubalgebra hw ⧸ maximalIdeal hw

instance instIsDomainResidueField (hw : IsTrivialOnBase k Ω w) : IsDomain (ResidueField hw) :=
  Ideal.Quotient.isDomain _

instance instNontrivialResidueField (hw : IsTrivialOnBase k Ω w) : Nontrivial (ResidueField hw) := IsDomain.toNontrivial

instance instFaithfulSMulResidueField (hw : IsTrivialOnBase k Ω w) : FaithfulSMul k (ResidueField hw) :=
  (faithfulSMul_iff_algebraMap_injective k _).mpr (algebraMap k (ResidueField hw)).injective

def residue (hw : IsTrivialOnBase k Ω w) : valuationSubalgebra hw →ₐ[k] ResidueField hw := Ideal.Quotient.mkₐ k (maximalIdeal hw)

theorem residue_eq_zero_iff (hw : IsTrivialOnBase k Ω w) (x : valuationSubalgebra hw) : residue hw x = 0 ↔ w (x : Ω) < 1 :=
  Ideal.Quotient.eq_zero_iff_mem

theorem residue_eq_residue_of_valuation_sub_lt_one (hw : IsTrivialOnBase k Ω w) (x y : valuationSubalgebra hw) (h : w ((x : Ω) - y) < 1) :
    residue hw x = residue hw y := by
  rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff]; exact h

theorem coe_aeval_valuationSubalgebra (hw : IsTrivialOnBase k Ω w) {m : ℕ} (W : Fin m → valuationSubalgebra hw) (P : MvPolynomial (Fin m) k) :
    ((MvPolynomial.aeval W P : valuationSubalgebra hw) : Ω) = MvPolynomial.aeval (fun i => (W i : Ω)) P :=
  DFunLike.congr_fun (MvPolynomial.comp_aeval W (valuationSubalgebra hw).val) P

theorem residue_aeval (hw : IsTrivialOnBase k Ω w) {m : ℕ} (W : Fin m → valuationSubalgebra hw) (P : MvPolynomial (Fin m) k) :
    residue hw (MvPolynomial.aeval W P) = MvPolynomial.aeval (fun i => residue hw (W i)) P :=
  DFunLike.congr_fun (MvPolynomial.comp_aeval W (residue hw)) P

theorem algebraicIndependentResidues_iff (hw : IsTrivialOnBase k Ω w) {m : ℕ} (W : Fin m → valuationSubalgebra hw) :
    Desingularization.AlgebraicIndependentResidues k w (fun i => (W i : Ω)) ↔ AlgebraicIndependent k (fun i => residue hw (W i)) := by
  rw [algebraicIndependent_iff]
  constructor
  · intro h P hP
    by_contra hne
    have h1 := h P hne
    rw [← residue_aeval, residue_eq_zero_iff, coe_aeval_valuationSubalgebra] at hP
    rw [h1] at hP; exact lt_irrefl _ hP
  · intro h P hne
    have h1 : ¬ residue hw (MvPolynomial.aeval W P) = 0 :=
      fun h0 => hne (h P (by rw [← residue_aeval]; exact h0))
    rw [residue_eq_zero_iff, coe_aeval_valuationSubalgebra] at h1
    have h2 := (MvPolynomial.aeval W P).2
    rw [mem_valuationSubalgebra_iff, coe_aeval_valuationSubalgebra] at h2
    exact le_antisymm h2 (not_lt.mp h1)

end Desingularization.SemistableReduction.ImmediateExtensions.ValuationSubalgebraRanks
