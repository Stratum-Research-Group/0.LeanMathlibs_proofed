import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierExtensions.ValuationProperties
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.AbhyankarInequality.AbhyankarInequality
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.IntegralValuationBounds.ValuationLeOne
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.RankResidueTranscendence

theorem algebraicIndependent_residue_lift {k κ : Type*} [Field k] [CommRing κ] [IsDomain κ] [Algebra k κ]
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

noncomputable def valuationRing (_hw : trivialValuation k Ω w) : Subalgebra (Desingularization.SemistableReduction.RegularModels.LocalUniformization.valuationRing k w) Ω where
  carrier := {x | w x ≤ 1}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, map_mul] at *; exact mul_le_one' ha hb
  add_mem' {a b} ha hb := (w.map_add a b).trans (max_le ha hb)
  algebraMap_mem' c := Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.IntegerAdjoin.valuation_le_one c

theorem mem_integers (hw : trivialValuation k Ω w) (x : Ω) : x ∈ valuationRing hw ↔ w x ≤ 1 := Iff.rfl

def maximalIdeal (hw : trivialValuation k Ω w) : Ideal (valuationRing hw) where
  carrier := {x | w (x : Ω) < 1}
  add_mem' {a b} ha hb := by
    show w ((a : Ω) + b) < 1
    exact lt_of_le_of_lt (w.map_add _ _) (max_lt ha hb)
  zero_mem' := by show w ((0 : valuationRing hw) : Ω) < 1; simp
  smul_mem' c x hx := by
    show w ((c : Ω) * x) < 1
    rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left (by positivity) c.2) hx

instance instIsMaximalMaximalIdeal (hw : trivialValuation k Ω w) : (maximalIdeal hw).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨fun h => ?_, fun J x hJ hx hxJ => ?_⟩
  · have : w ((1 : valuationRing hw) : Ω) < 1 := h
    simp at this
  · have h1 : w (x : Ω) ≤ 1 := x.2
    have h2 : ¬ w (x : Ω) < 1 := hx
    have hx1 : w (x : Ω) = 1 := le_antisymm h1 (not_lt.mp h2)
    have hx0 : (x : Ω) ≠ 0 := fun h => by simp [h] at hx1
    let y : valuationRing hw := ⟨(x : Ω)⁻¹, by show w _ ≤ 1; rw [map_inv₀, hx1, inv_one]⟩
    have hy : y * x = 1 := Subtype.ext (by simp [y, hx0])
    rw [← hy]; exact J.mul_mem_left y hxJ

abbrev ResidueField (hw : trivialValuation k Ω w) := valuationRing hw ⧸ maximalIdeal hw

noncomputable instance instFieldResidueField (hw : trivialValuation k Ω w) : Field (ResidueField hw) := Ideal.Quotient.field _

instance instIsDomainResidueField (hw : trivialValuation k Ω w) : IsDomain (ResidueField hw) :=
  Ideal.Quotient.isDomain _

instance instNontrivialResidueField (hw : trivialValuation k Ω w) : Nontrivial (ResidueField hw) := IsDomain.toNontrivial

noncomputable def residue (hw : trivialValuation k Ω w) : valuationRing hw →ₐ[LocalUniformization.valuationRing k w] ResidueField hw := Ideal.Quotient.mkₐ (LocalUniformization.valuationRing k w) (maximalIdeal hw)

theorem residue_eq_zero (hw : trivialValuation k Ω w) (x : valuationRing hw) : residue hw x = 0 ↔ w (x : Ω) < 1 :=
  Ideal.Quotient.eq_zero_iff_mem

theorem residue_eq_residue (hw : trivialValuation k Ω w) (x y : valuationRing hw) (h : w ((x : Ω) - y) < 1) :
    residue hw x = residue hw y := by
  rw [← sub_eq_zero, ← map_sub, residue_eq_zero]; exact h

theorem residue_algebraMap (hw : trivialValuation k Ω w) (c : LocalUniformization.valuationRing k w) :
    algebraMap (LocalUniformization.valuationRing k w) (ResidueField hw) c = residue hw (algebraMap (LocalUniformization.valuationRing k w) (valuationRing hw) c) :=
  ((residue hw).commutes c).symm

theorem algebraMap_eq_zero (hw : trivialValuation k Ω w) (c : LocalUniformization.valuationRing k w) :
    algebraMap (LocalUniformization.valuationRing k w) (ResidueField hw) c = 0 ↔ w (algebraMap k Ω (c : k)) < 1 := by
  rw [residue_algebraMap, residue_eq_zero]; rfl

noncomputable def baseResidueField (hw : trivialValuation k Ω w) : Subfield (ResidueField hw) :=
  (algebraMap (LocalUniformization.valuationRing k w) (ResidueField hw)).range.toSubfield (by
    rintro _ ⟨c, rfl⟩
    by_cases h0 : algebraMap (LocalUniformization.valuationRing k w) (ResidueField hw) c = 0
    · rw [h0, inv_zero]; exact zero_mem _
    have hc1 : w (algebraMap k Ω (c : k)) = 1 :=
      le_antisymm (Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.IntegerAdjoin.valuation_le_one c) (not_lt.mp fun h => h0 ((algebraMap_eq_zero hw c).2 h))
    have hc0 : (c : k) ≠ 0 := fun h => by rw [h, map_zero, map_zero] at hc1; exact zero_ne_one hc1
    let c' : LocalUniformization.valuationRing k w := ⟨(c : k)⁻¹, by
      show w (algebraMap k Ω (c : k)⁻¹) ≤ 1; rw [map_inv₀, map_inv₀, hc1, inv_one]⟩
    have hcc : c' * c = 1 := Subtype.ext (inv_mul_cancel₀ hc0)
    refine ⟨c', ?_⟩
    exact eq_inv_of_mul_eq_one_left (by rw [← map_mul, hcc, map_one]))

theorem algebraMap_mem_integers (hw : trivialValuation k Ω w) (c : LocalUniformization.valuationRing k w) :
    algebraMap (LocalUniformization.valuationRing k w) (ResidueField hw) c ∈ baseResidueField hw := ⟨c, rfl⟩

instance instFaithfulSMulResidueField (hw : trivialValuation k Ω w) : FaithfulSMul (baseResidueField hw) (ResidueField hw) :=
  (faithfulSMul_iff_algebraMap_injective _ _).mpr (algebraMap (baseResidueField hw) (ResidueField hw)).injective

noncomputable def residueHom (hw : trivialValuation k Ω w) : LocalUniformization.valuationRing k w →+* baseResidueField hw :=
  (algebraMap (LocalUniformization.valuationRing k w) (ResidueField hw)).codRestrict (baseResidueField hw) (algebraMap_mem_integers hw)

theorem residueMap_surjective (hw : trivialValuation k Ω w) : Function.Surjective (residueHom hw) := by
  rintro ⟨_, c, rfl⟩; exact ⟨c, rfl⟩

theorem residueMap_comp (hw : trivialValuation k Ω w) :
    (algebraMap (baseResidueField hw) (ResidueField hw)).comp (residueHom hw) = algebraMap (LocalUniformization.valuationRing k w) (ResidueField hw) :=
  RingHom.ext fun _ => rfl

theorem coe_aeval_integers (hw : trivialValuation k Ω w) {m : ℕ} (W : Fin m → valuationRing hw)
    (P : MvPolynomial (Fin m) (LocalUniformization.valuationRing k w)) :
    ((MvPolynomial.aeval W P : valuationRing hw) : Ω) =
      MvPolynomial.aeval (fun i => (W i : Ω)) (MvPolynomial.map (algebraMap (LocalUniformization.valuationRing k w) k) P) := by
  rw [MvPolynomial.aeval_map_algebraMap]
  exact DFunLike.congr_fun (MvPolynomial.comp_aeval W (valuationRing hw).val) P

theorem residue_aeval (hw : trivialValuation k Ω w) {m : ℕ} (W : Fin m → valuationRing hw) (P : MvPolynomial (Fin m) (LocalUniformization.valuationRing k w)) :
    residue hw (MvPolynomial.aeval W P) =
      MvPolynomial.aeval (fun i => residue hw (W i)) (MvPolynomial.map (residueHom hw) P) := by
  have h := DFunLike.congr_fun (MvPolynomial.comp_aeval W (residue hw)) P
  rw [AlgHom.comp_apply] at h
  rw [h, MvPolynomial.aeval_def,
    MvPolynomial.aeval_def, MvPolynomial.eval₂_map, residueMap_comp]

theorem lift_residue {m : ℕ} (P : MvPolynomial (Fin m) k) (hP : ∀ d, w (algebraMap k Ω (P.coeff d)) ≤ 1) :
    ∃ P' : MvPolynomial (Fin m) (LocalUniformization.valuationRing k w), MvPolynomial.map (algebraMap (LocalUniformization.valuationRing k w) k) P' = P := by
  have : P ∈ Set.range (MvPolynomial.map (algebraMap (LocalUniformization.valuationRing k w) k)) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro c hc
    obtain ⟨d, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 hc
    exact ⟨⟨P.coeff d, hP d⟩, rfl⟩
  exact this

theorem residueIndependent_iff (hw : trivialValuation k Ω w) {m : ℕ} (W : Fin m → valuationRing hw) :
    IsResidueAlgIndependent k w (fun i => (W i : Ω)) ↔ AlgebraicIndependent (baseResidueField hw) (fun i => residue hw (W i)) := by
  rw [algebraicIndependent_iff]
  constructor
  · intro h Q hQ
    by_contra hne
    obtain ⟨P', rfl⟩ := MvPolynomial.map_surjective _ (residueMap_surjective hw) Q
    obtain ⟨d, hd⟩ := MvPolynomial.support_nonempty.2 hne
    have hd' : residueHom hw (P'.coeff d) ≠ 0 := by
      rw [← MvPolynomial.coeff_map]; exact MvPolynomial.mem_support_iff.1 hd
    have hc1 : w (algebraMap k Ω ((P'.coeff d : LocalUniformization.valuationRing k w) : k)) = 1 :=
      le_antisymm (Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.IntegerAdjoin.valuation_le_one _) (not_lt.mp fun hl => hd' (Subtype.ext
        ((algebraMap_eq_zero hw _).2 hl)))
    have h1 := h (MvPolynomial.map (algebraMap (LocalUniformization.valuationRing k w) k) P')
      (fun e => by rw [MvPolynomial.coeff_map]; exact Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.IntegerAdjoin.valuation_le_one _)
      ⟨d, by rw [MvPolynomial.coeff_map]; exact hc1⟩
    rw [← coe_aeval_integers] at h1
    have h2 := (residue_eq_zero hw _).1 (by rw [residue_aeval]; exact hQ)
    rw [h1] at h2; exact lt_irrefl _ h2
  · intro h P hP ⟨d, hd⟩
    obtain ⟨P', rfl⟩ := lift_residue (w := w) P hP
    have hne : MvPolynomial.map (residueHom hw) P' ≠ 0 := by
      intro h0
      have := congrArg (MvPolynomial.coeff d) h0
      rw [MvPolynomial.coeff_map, MvPolynomial.coeff_zero_apply] at this
      have h3 := (algebraMap_eq_zero hw (P'.coeff d)).1 (congrArg Subtype.val this)
      rw [MvPolynomial.coeff_map] at hd
      have hd1 : w (algebraMap k Ω ((P'.coeff d : LocalUniformization.valuationRing k w) : k)) = 1 := hd
      rw [hd1] at h3
      exact lt_irrefl _ h3
    have h1 : ¬ residue hw (MvPolynomial.aeval W P') = 0 := fun h0 => hne (h _ (by rw [← residue_aeval]; exact h0))
    rw [residue_eq_zero, coe_aeval_integers] at h1
    have h2 := (MvPolynomial.aeval W P').2
    rw [mem_integers, coe_aeval_integers] at h2
    exact le_antisymm h2 (not_lt.mp h1)

end Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.RankResidueTranscendence
