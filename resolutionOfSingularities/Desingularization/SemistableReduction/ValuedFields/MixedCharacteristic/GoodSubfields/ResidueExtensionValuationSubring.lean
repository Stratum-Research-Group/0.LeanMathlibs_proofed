import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.GoodSubfields.GoodBridge
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.TaylorDerivations.AdmissibleAlgebra
open IntermediateField KaehlerDifferential
open scoped NNReal

namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ReductionImplications

section
variable {C L O V : Type*} [Field C] [Field L] [Algebra C L] [CommRing O] [CommRing V]
  [Algebra O C] [Algebra V L] {vC : Valuation C ℝ≥0} {v : Valuation L ℝ≥0}
  {n : ℕ} {t : Fin n → L} {E : ℝ≥0} {d : Fin n → Derivation C L L}
  [CharZero L] [Algebra O L] [IsScalarTower O C L] [Algebra O V] [IsScalarTower O V L]

theorem mem_valuationSubring (G : TaylorAlgebra.AdmissibleAlgebraData v t E d) (hO : vC.Integers O) (hV : v.Integers V)
    (hext : ∀ a : C, v (algebraMap C L a) = vC a) (τ : Fin n → V) (hτ : ∀ i, algebraMap V L (τ i) = t i)
    (hTf : Submodule.torsion V Ω[V⁄O] = ⊥) (π : O) (hπ : vC (algebraMap O C π) ≠ 0) (a : V)
    (hda : ∀ i, v (d i (algebraMap V L a)) ≤ vC (algebraMap O C π) * v (t i)) :
    ∃ ω : Ω[V⁄O], D O V a = algebraMap O V π • ω := by
  have hfr : IsFractionRing V L := TaylorAlgebra.isFractionRing_of_integers hV
  have hvπ : v (algebraMap O L π) = vC (algebraMap O C π) := by
    rw [IsScalarTower.algebraMap_apply O C L, hext]
  have hπL : algebraMap O L π ≠ 0 := by
    intro h
    rw [h, map_zero] at hvπ
    exact hπ hvπ.symm
  have hc : ∀ i, ∃ c : V, algebraMap V L c = d i (algebraMap V L a) / (algebraMap O L π * t i) := fun i => by
    refine hV.exists_of_le_one ?_
    have h2 : 0 < v (algebraMap O L π * t i) :=
      pos_iff_ne_zero.2 ((Valuation.ne_zero_iff v).2 (mul_ne_zero hπL (G.ne_zero i)))
    rw [map_div₀, div_le_one h2, map_mul, hvπ]
    exact hda i
  choose c hc using hc
  refine ⟨∑ i, c i • D O V (τ i), ?_⟩
  have hmap : KaehlerDifferential.map O O V L (D O V a - algebraMap O V π • ∑ i, c i • D O V (τ i)) = 0 := by
    rw [map_sub, KaehlerDifferential.map_D, G.derivation_eq hO, map_smul, map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero (fun i _ => ?_)
    rw [map_smul, KaehlerDifferential.map_D, hτ, ← algebraMap_smul L (c i), hc,
      ← algebraMap_smul L (algebraMap O V π), ← IsScalarTower.algebraMap_apply, smul_smul, sub_eq_zero]
    congr 1
    have := G.ne_zero i
    field_simp
  obtain ⟨s, hs⟩ := (IsLocalizedModule.eq_zero_iff (nonZeroDivisors V) (KaehlerDifferential.map O O V L)).1 hmap
  have h3 : D O V a - algebraMap O V π • ∑ i, c i • D O V (τ i) ∈ Submodule.torsion V Ω[V⁄O] :=
    (Submodule.mem_torsion_iff _).2 ⟨s, hs⟩
  rw [hTf, Submodule.mem_bot] at h3
  exact sub_eq_zero.1 h3

end

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ReductionImplications
