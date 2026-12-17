import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.SemistableReductionMixedChar.ValuationsOnLines.Defs
open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.MixedCharacteristic.AffineLine

theorem firstCohomology_eq_zero_of_bijective (B B' : Type u) [CommRing B] [CommRing B'] [Algebra B B'] (h : Function.Bijective (algebraMap B B')) :
    Subsingleton (Algebra.H1Cotangent B B') := by
  have : Algebra.FormallySmooth B B' :=
    Algebra.FormallySmooth.of_equiv (AlgEquiv.ofBijective (Algebra.ofId B B') h)
  infer_instance

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0)

theorem isAlgClosed_of_isAlgClosed_residueField [IsAlgClosed Ω] {E : IntermediateField k Ω} (hE : AlgClosedReduction.IsAlgClosedValued E) : IsAlgClosed E := by
  apply IsAlgClosed.of_exists_root
  intro q hq hirr
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_aeval_eq_zero Ω q hirr.degree_pos.ne'
  have hxE : x ∈ E := hE (mem_closure.2 ⟨q, hq.ne_zero, hx⟩)
  refine ⟨⟨x, hxE⟩, ?_⟩
  apply (algebraMap E Ω).injective
  rw [map_zero, ← aeval_algebraMap_apply_eq_algebraMap_eval]
  exact hx

theorem firstCohomology_eq_zero_of_line (hL : firstCohomology.{u}) [IsAlgClosed Ω] (hϖ : ∃ c : k, c ≠ 0 ∧ w (algebraMap k Ω c) < 1) :
    AlgClosedReduction.LineCondition (k := k) w := by
  intro E hE t
  have hle := AlgClosedReduction.le_line E t
  by_cases ht : t ∈ E
  · let _ := valuationRingAlgebra w hle
    apply firstCohomology_eq_zero_of_bijective
    refine ⟨integersHom_injective w hle, fun y => ?_⟩
    have hy : ((y : AlgClosedReduction.line E t) : Ω) ∈ E := by
      have : AlgClosedReduction.line E t ≤ E := sup_le le_rfl (adjoin_simple_le_iff.2 ht)
      exact this y.1.2
    exact ⟨⟨⟨_, hy⟩, y.2⟩, rfl⟩
  · have := isAlgClosed_of_isAlgClosed_residueField hE
    let _ : Algebra E (AlgClosedReduction.line E t) := (inclusion hle).toRingHom.toAlgebra
    have tow : IsScalarTower E (AlgClosedReduction.line E t) Ω := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    have htm : t ∈ AlgClosedReduction.line E t := (le_sup_right : k⟮t⟯ ≤ E ⊔ k⟮t⟯) (mem_adjoin_simple_self k t)
    have hcoe : ∀ q : E[X], ((aeval (⟨t, htm⟩ : AlgClosedReduction.line E t) q : AlgClosedReduction.line E t) : Ω) = aeval t q :=
      fun q => (aeval_algebraMap_apply Ω (⟨t, htm⟩ : AlgClosedReduction.line E t) q).symm
    obtain ⟨c, hc0, hc⟩ := hϖ
    refine hL E (AlgClosedReduction.line E t) (restrict w E) (restrict w (AlgClosedReduction.line E t)) (fun a => rfl) ⟨t, htm⟩
      ⟨algebraMap k E c, by simpa using hc0, hc⟩ ?_ ?_
    · rintro ⟨q, hq0, hq⟩
      refine ht (hE (mem_closure.2 ⟨q, hq0, ?_⟩))
      rw [← hcoe, hq]; rfl
    · intro y
      have hy : (y : Ω) ∈ E⟮t⟯ := by
        have h1 : (y : Ω) ∈ E ⊔ adjoin k {t} := y.2
        rw [← restrictScalars_adjoin_eq_sup] at h1
        exact h1
      obtain ⟨r, s, hrs⟩ := (mem_adjoin_simple_iff E _).1 hy
      by_cases hs : aeval t s = 0
      · refine ⟨0, 1, by simp, Subtype.ext ?_⟩
        rw [hrs, hs]; simp
      · refine ⟨r, s, fun h0 => hs ?_, Subtype.ext ?_⟩
        · rw [← hcoe, h0]; rfl
        · rw [hrs, ← hcoe, ← hcoe]; rfl

theorem valuation_line_classification_of (hL : firstCohomology.{u}) : AlgClosedReduction.ReductionHypotheses.{u} := fun p hp k _ _ Ω _ _ _ w _ _ hw =>
  firstCohomology_eq_zero_of_line w hL ⟨(p : k), Nat.cast_ne_zero.2 hp.out.ne_zero, by simpa using hw⟩

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.MixedCharacteristic.AffineLine
