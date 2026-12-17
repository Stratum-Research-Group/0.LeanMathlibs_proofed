import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.ValuationRingExtensions.ResidueExtension
open IntermediateField
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.TameExtensionCompatibility.ResidueReduction
open Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.SemistableNormalForm

section
variable {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0} {C : Subfield Ω} {r s : ℕ} {x : Fin r → Ω}
  {W : Fin s → Ω} {θ : Ω}

set_option synthInstance.maxHeartbeats 150000 in
theorem adjoin_residuePrimitiveElement_eq_top : (adjoin (ResidueExtension w C W θ) {uniformizerImage w C W θ}) = ⊤ := by
  have hF : (adjoin (specialFiberResidueField (w := w) C) (Set.range (weightFunction w C W θ) ∪ {uniformizerImage w C W θ}) :
      IntermediateField (specialFiberResidueField (w := w) C) (baseResidueField w C W θ)) = ⊤ := by
    have hle : baseResidueField w C W θ ≤ lift (adjoin (specialFiberResidueField (w := w) C) (Set.range (weightFunction w C W θ) ∪ {uniformizerImage w C W θ})) := by
      show adjoin _ _ ≤ _
      rw [adjoin_le_iff]
      rintro z (⟨l, rfl⟩ | hz)
      · exact (mem_lift (weightFunction w C W θ l)).2 (subset_adjoin _ _ (Or.inl ⟨l, rfl⟩))
      · rw [Set.mem_singleton_iff.1 hz]
        exact (mem_lift (uniformizerImage w C W θ)).2 (subset_adjoin _ _ (Or.inr rfl))
    rw [eq_top_iff]
    intro z _
    exact (mem_lift z).1 (hle z.2)
  have hle2 : (adjoin (specialFiberResidueField (w := w) C) (Set.range (weightFunction w C W θ) ∪ {uniformizerImage w C W θ}) :
      IntermediateField (specialFiberResidueField (w := w) C) (baseResidueField w C W θ)) ≤
        (adjoin (ResidueExtension w C W θ) {uniformizerImage w C W θ}).restrictScalars (specialFiberResidueField (w := w) C) := by
    rw [adjoin_le_iff]
    rintro z (⟨l, rfl⟩ | hz)
    · exact (mem_restrictScalars (specialFiberResidueField (w := w) C)).2
        ((adjoin (ResidueExtension w C W θ) _).algebraMap_mem ⟨weightFunction w C W θ l, subset_adjoin _ _ ⟨l, rfl⟩⟩)
    · rw [Set.mem_singleton_iff.1 hz]
      exact (mem_restrictScalars (specialFiberResidueField (w := w) C)).2 (mem_adjoin_simple_self _ _)
  rw [hF, top_le_iff, restrictScalars_eq_top_iff] at hle2
  exact hle2

theorem isSeparable_residueField (hsh : IsSemistableShape w C x W θ) (g : baseResidueField w C W θ) : IsSeparable (ResidueExtension w C W θ) g := by
  have htop : (adjoin (ResidueExtension w C W θ) {uniformizerImage w C W θ}) = ⊤ := adjoin_residuePrimitiveElement_eq_top (w := w) (C := C) (W := W) (θ := θ)
  have e : (adjoin (ResidueExtension w C W θ) {uniformizerImage w C W θ}) ≃ₐ[ResidueExtension w C W θ] baseResidueField w C W θ :=
    (equivOfEq htop).trans topEquiv
  have : Algebra.IsSeparable (ResidueExtension w C W θ) (adjoin (ResidueExtension w C W θ) {uniformizerImage w C W θ}) :=
    (isSeparable_adjoin_simple_iff_isSeparable _ _).2 (isSeparable_residuePrimitiveElement hsh)
  have : Algebra.IsSeparable (ResidueExtension w C W θ) (baseResidueField w C W θ) := AlgEquiv.Algebra.isSeparable e
  exact Algebra.IsSeparable.isSeparable _ g

theorem residue_mem_baseResidueField (hsh : IsSemistableShape w C x W θ) (z : Ω) (hz : z ∈ grothendieckGroup C x W θ) (hz1 : w z ≤ 1) :
    residueMap w z ∈ baseResidueField w C W θ := by
  have hW := fun l => (valuation_eq_one w hsh l).le
  have hθ1 := hsh.2.2.1.1
  by_cases hlt : w z < 1
  · rw [(residue_eq_zero_iff hz1).2 hlt]; exact zero_mem _
  have h1 : w z = 1 := le_antisymm hz1 (not_lt.1 hlt)
  obtain ⟨Q, D, hQ, hD, hD1, happ⟩ := hsh.2.2.2.2 z hz h1
  set N := Q.natDegree + 1
  have hN : (Q.map (evalWeight C W)).natDegree < N :=
    lt_of_le_of_lt Polynomial.natDegree_map_le (Nat.lt_succ_self _)
  have hwa : ∀ i, w (evalWeight C W (Q.coeff i)) ≤ 1 := fun i => (residue_aeval_generators hW (Q.coeff i) (hQ i)).1
  have hq : (Q.map (evalWeight C W)).eval θ = ∑ i ∈ Finset.range N, evalWeight C W (Q.coeff i) * θ ^ i := by
    rw [Polynomial.eval_eq_sum_range' hN]
    simp only [Polynomial.coeff_map]
  have hterm : ∀ i ∈ Finset.range N, w (evalWeight C W (Q.coeff i) * θ ^ i) ≤ 1 :=
    fun i _ => le_mul (hwa i) (le_pow hθ1 _)
  have hq1 : w ((Q.map (evalWeight C W)).eval θ) ≤ 1 := hq ▸ le_sum _ _ hterm
  have hqm : residueMap w ((Q.map (evalWeight C W)).eval θ) ∈ baseResidueField w C W θ := by
    rw [hq, residue_sum _ _ hterm]
    refine sum_mem fun i _ => ?_
    rw [residue_mul (hwa i) (le_pow hθ1 _), residue_pow hθ1]
    exact mul_mem (residue_aeval_generators_mem hW _ (hQ i)) (pow_mem residuePrimitiveElement_mem _)
  have hDi : w (evalWeight C W D)⁻¹ = 1 := by rw [map_inv₀, hD1, inv_one]
  set y := (Q.map (evalWeight C W)).eval θ / evalWeight C W D with hy
  have hy1 : w y ≤ 1 := by rw [hy, div_eq_mul_inv]; exact le_mul hq1 hDi.le
  have hres : residueMap w z = residueMap w y := by
    have e : z = y + (z - y) := by ring
    rw [e, residue_add hy1 happ.le, (residue_eq_zero_iff happ.le).2 happ, add_zero]
  rw [hres, hy, div_eq_mul_inv, residue_mul hq1 hDi.le, residue_inv hD1]
  exact mul_mem hqm (inv_mem (residue_aeval_generators_mem hW D hD))

end

theorem extension_of_residueBaseField (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) :
    linkOfEdgeIntersectionClass p w C := by
  intro hp hS r s x W θ hsh u hu hu1 hsum
  have : Fact p.Prime := ⟨hp⟩
  have : CharP Ω p := hS.1
  have hW := fun l => (valuation_eq_one w hsh l).le
  have hκ : CharP (residueField w) p := (CharP.charP_iff_prime_eq_zero hp).2 (by
    rw [← residue_natCast, CharP.cast_eq_zero, residue_zero])
  have : CharP (baseResidueField w C W θ) p := (RingHom.charP_iff_charP (baseResidueField w C W θ).val.toRingHom p).2 hκ
  have hind : AlgebraicIndependent (specialFiberResidueField (w := w) C) (weightFunction w C W θ) :=
    AlgebraicIndependent.of_comp (baseResidueField w C W θ).val (algebraicIndependent_residue hsh)
  obtain ⟨T, hT0, hT1⟩ := Desingularization.SemistableReduction.RegularModels.AdditiveCurves.PowerSeriesBounds.exists_variable (weightFunction w C W θ) hind (isSeparable_residueField hsh)
  set a : (Fin s → Fin p) → baseResidueField w C W θ := fun J => ⟨residueMap w (u J), residue_mem_baseResidueField hsh _ (hu J) (hu1 J)⟩
  have hWJ : ∀ J : Fin s → Fin p, w (uniformizerMonomial W J) ≤ 1 := fun J => le_prod _ _ fun l _ => le_pow (hW l) _
  have hterm : ∀ J ∈ (Finset.univ : Finset (Fin s → Fin p)), w (uniformizerMonomial W J * u J ^ p) ≤ 1 :=
    fun J _ => le_mul (hWJ J) (le_pow (hu1 J) _)
  have hz : ∑ I, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.monomial (weightFunction w C W θ) I * a I ^ p = 0 := by
    apply Subtype.ext
    have h0 := (residue_eq_zero_iff (le_sum _ _ hterm)).2 hsum
    rw [residue_sum _ _ hterm] at h0
    refine Eq.trans ?_ h0
    show (baseResidueField w C W θ).val _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [residue_mul (hWJ J) (le_pow (hu1 J) _), residue_pow (hu1 J), uniformizerMonomial,
      residue_prod _ _ fun l _ => le_pow (hW l) _, map_mul, map_pow, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.monomial, map_prod]
    congr 1
    exact Finset.prod_congr rfl fun l _ => by rw [map_pow, residue_pow (hW l)]; rfl
  have ha := Desingularization.SemistableReduction.RegularModels.AdditiveCurves.PowerSeriesBounds.linearIndependent_pow_char (p := p) (weightFunction w C W θ) T hT0 hT1 a hz
  intro J
  have hJ : residueMap w (u J) = 0 := congrArg Subtype.val (congrFun ha J)
  exact (residue_eq_zero_iff (hu1 J)).1 hJ

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.TameExtensionCompatibility.ResidueReduction
