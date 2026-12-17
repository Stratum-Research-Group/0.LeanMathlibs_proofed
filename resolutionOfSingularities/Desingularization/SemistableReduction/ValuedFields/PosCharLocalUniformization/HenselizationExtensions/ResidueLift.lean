import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.HenselizationExtensions.PrimitiveElement
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.HenselianCriteria.HenselianValuationRing
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.HenselizationPrimitiveElement
open Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.SemistableNormalForm Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarValuation Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.ResidueLifting Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.HenselizationRoot

lemma eval_mem {Ω : Type u} [Field Ω] (C : Subfield Ω) {r s : ℕ} (x : Fin r → Ω) (W : Fin s → Ω)
    (θ : Ω) (q : MvPolynomial (Fin s) C) : evalWeight C W q ∈ grothendieckGroup C x W θ := by
  have h1 : MvPolynomial.aeval W q ∈ Algebra.adjoin C (Set.range W) := by
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨q, rfl⟩
  have h2 : Algebra.adjoin C (Set.range W) ≤ (grothendieckGroup C x W θ).toSubalgebra :=
    Algebra.adjoin_le (by
      rintro _ ⟨l, rfl⟩
      exact generator_mem_baseField C x W θ l)
  exact h2 h1

lemma div_mem {Ω : Type u} [Field Ω] (C : Subfield Ω) {r s : ℕ} (x : Fin r → Ω) (W : Fin s → Ω)
    (θ : Ω) (Q : Polynomial (MvPolynomial (Fin s) C)) (D : MvPolynomial (Fin s) C) :
    (Q.map (evalWeight C W)).eval θ / evalWeight C W D ∈ grothendieckGroup C x W θ := by
  refine _root_.div_mem ?_ (eval_mem C x W θ D)
  rw [eval_eq_sum_range]
  refine _root_.sum_mem fun i _ => mul_mem ?_ (_root_.pow_mem (root_mem_baseField C x W θ) _)
  rw [coeff_map]
  exact eval_mem C x W θ _

theorem residue_lift_eq (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) :
    liftToHenselization p w C := by
  classical
  intro hp hS r s x W θ0 hsh F2 hF2 T hT
  have hW1 : ∀ l, w (W l) = 1 := fun l => valuation_eq_one w hsh l
  obtain ⟨α, hαs, hgen⟩ := exists_primitive_element hsh F2 hF2 T hT
  obtain ⟨P, hPc, hPl, hPθ⟩ := exists_lift (henselizationFractionField w C W θ0 T) W (fun l => (hW1 l).le) (henselizationValuationRing w C W θ0 T)
    (fun l => rfl) (linearIndependent hsh T) α hαs hgen
  obtain ⟨a, ha⟩ := IsLocalRing.residue_surjective ((α : henselizationFractionField w C W θ0 T) : residueFieldKaehler w)
  have ha1 : w (a : Ω) ≤ 1 := (Valuation.mem_valuationSubring_iff w _).1 a.2
  have har : Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarValuation.rationalRank w (a : Ω) = (α : residueFieldKaehler w) := by
    simp only [Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarValuation.rationalRank, dif_pos ha1]
    exact ha
  obtain ⟨hP0, hP1, -⟩ := hPθ (a : Ω) ha1 har
  obtain ⟨θ, -, hθa, hθ0⟩ := exists_unique_root_lift p w C hp hS s W (a : Ω) P
    (adjoin C (Set.range W ∪ {(a : Ω)})) (fun l => subset_adjoin _ _ (Or.inl ⟨l, rfl⟩))
    (subset_adjoin _ _ (Or.inr rfl)) hW1 ha1 hPc hP0 hP1
  have hθ1 : w θ ≤ 1 := by
    have e : θ = (a : Ω) + (θ - a) := by ring
    rw [e]
    exact w.map_add_le ha1 hθa.le
  have hθr : Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarValuation.rationalRank w θ = (α : residueFieldKaehler w) := (residue_eq_of_valuation_sub_lt hθ1 ha1 hθa).trans har
  obtain ⟨-, hPd, happ⟩ := hPθ θ hθ1 hθr
  refine ⟨θ, P, ⟨hθ1, hPc, hPl, hθ0, hPd⟩, ?_, ?_, ?_, ?_, ?_⟩
  · have e : TameExtensionCompatibility.ResidueReduction.residueMap w θ = (α : residueFieldKaehler w) := hθr
    show TameExtensionCompatibility.ResidueReduction.residueMap w θ ∈ henselizationFractionField w C W θ0 T
    rw [e]
    exact α.2
  · intro a ha ha1
    exact residueSubfield_le T (residueMap_mem_baseResidueField_of_henselization hsh F2 hF2 ha ha1)
  · intro u hu huE
    exact happ u hu huE
  · obtain ⟨Q, D, -, -, -, hlt⟩ := happ θ0 hsh.2.2.1.1
      (subset_adjoin _ _ (Or.inr (Set.mem_insert _ _)))
    exact ⟨_, div_mem C x W θ Q D, hlt⟩
  · intro t ht
    obtain ⟨Q, D, -, -, -, hlt⟩ := happ t (le_one_of_simple_root (hT t ht))
      (subset_adjoin _ _ (Or.inr (Set.mem_insert_of_mem _ ⟨t, ht, rfl⟩)))
    exact ⟨_, div_mem C x W θ Q D, hlt⟩

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.HenselizationPrimitiveElement
