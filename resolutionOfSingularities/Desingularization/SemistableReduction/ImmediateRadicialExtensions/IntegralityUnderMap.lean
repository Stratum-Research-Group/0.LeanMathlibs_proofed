import Desingularization.SemistableReduction.ImmediateRadicialExtensions.IntegralSubfieldOfInfDistZero
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.BoundedDerivations
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.ImmediateExtensions

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

section
variable (K : IntermediateField k Ω) (A : IntermediateField k K)

theorem coe_aeval_eq_aeval_map (a : K) (m : Polynomial A) :
    ((aeval a m : K) : Ω) = aeval (a : Ω) (m.map (equivMap A K.val).toAlgHom.toRingHom) := by
  have e1 : ((aeval a m : K) : Ω) = eval₂ ((algebraMap K Ω).comp (algebraMap A K)) (a : Ω) m := by
    rw [aeval_def]; exact hom_eval₂ m (algebraMap A K) (algebraMap K Ω) a
  rw [e1, aeval_def, eval₂_map]
  rfl

theorem isSeparable_map_of_isSeparable {a : K} (ha : IsSeparable A a) : IsSeparable (A.map K.val) (a : Ω) := by
  have h0 : aeval (a : Ω) ((minpoly A a).map (equivMap A K.val).toAlgHom.toRingHom) = 0 := by
    rw [← coe_aeval_eq_aeval_map, minpoly.aeval]; rfl
  exact (Polynomial.Separable.map ha).of_dvd (minpoly.dvd _ _ h0)

theorem isIntegral_of_isIntegral_map {a : K} (ha : IsIntegral (A.map K.val) (a : Ω)) : IsIntegral A a := by
  set φ := equivMap A K.val
  set m' := minpoly (A.map K.val) (a : Ω)
  refine ⟨m'.map φ.symm.toAlgHom.toRingHom, (minpoly.monic ha).map _, ?_⟩
  have hq : (m'.map φ.symm.toAlgHom.toRingHom).map φ.toAlgHom.toRingHom = m' := by
    ext i; simp [coeff_map]
  have h := coe_aeval_eq_aeval_map K A a (m'.map φ.symm.toAlgHom.toRingHom)
  rw [hq, minpoly.aeval] at h
  rw [← aeval_def]
  exact Subtype.ext h

end

theorem cardinal_mk_eq_trdeg_of_algebraicIndependent {ι : Type u} (K : IntermediateField k Ω) (g : ι → Ω) (hgK : ∀ i, g i ∈ K)
    (hg : AlgebraicIndependent k g) (hint : ∀ a ∈ K, IsIntegral (adjoin k (Set.range g)) a) :
    Cardinal.mk ι = Algebra.trdeg k K := by
  set g' : ι → K := fun i => ⟨g i, hgK i⟩
  have hind : AlgebraicIndependent k g' := AlgebraicIndependent.of_comp K.val (by exact hg)
  have hA : (adjoin k (Set.range g')).map K.val = adjoin k (Set.range g) := by
    rw [adjoin_map, ← Set.range_comp]; rfl
  have hb : IsTranscendenceBasis k g' := by
    refine hind.isTranscendenceBasis_iff_isAlgebraic.2 ⟨fun a => ?_⟩
    have h1 : IsIntegral ((adjoin k (Set.range g')).map K.val) (a : Ω) := by
      rw [hA]; exact hint a a.2
    have h2 := (isIntegral_of_isIntegral_map K _ h1).isAlgebraic
    exact (isAlgebraic_adjoin_iff).1 h2
  exact hb.cardinalMk_eq_trdeg

end Desingularization.SemistableReduction.AlgClosedValuedFields.BoundedDerivations
