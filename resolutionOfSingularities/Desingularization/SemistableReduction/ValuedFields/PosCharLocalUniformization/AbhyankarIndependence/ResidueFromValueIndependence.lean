import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.AbhyankarIndependence.MonomialSubfield
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarValuation

theorem isResidueAlgIndependent_of_isValueIndependent (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) :
    SemistableNormalForm.linkOfEdgeSource p w C := by
  intro hp hS r s x W θ K hsh hK a ha
  haveI := Fact.mk hp
  haveI : CharP Ω p := hS.1
  haveI : IsAlgClosed C := hS.2.2.2.1
  classical
  have hKmem : ∀ {b : Ω}, b ∈ K ↔ b ∈ henselization w (SemistableNormalForm.grothendieckGroup C x W θ) := by
    intro b; rw [← SetLike.mem_coe, hK]
  have h0K : ∀ {b : Ω}, b ∈ SemistableNormalForm.grothendieckGroup C x W θ → b ∈ K := fun hb =>
    hKmem.2 (SemistableNormalForm.mem_henselization_of_mem w _ hb)
  have ht : ∀ i, Sum.elim x W i ∈ K := by
    intro i; cases i <;> (apply h0K; apply subset_adjoin; simp)
  let T := baseField (p := p) K ht
  have hTK : ∀ i, Sum.elim x W i ∈ T := fun i => by
    have := single_mem (p := p) K (Sum.elim x W) (Pi.single i ⟨1, hp.one_lt⟩) (one_mem K)
    rwa [isMonomial_single, one_pow, mul_one] at this
  have hAdjoinLE : adjoin C (Set.range W) ≤ T :=
    adjoin_le_iff.2 (by rintro _ ⟨l, rfl⟩; exact hTK (Sum.inr l))
  obtain ⟨-, P, -, -, hroot, hder⟩ := hsh.2.2.1
  have hθT : θ ∈ T := by
    let E := adjoin C (Set.range W)
    have hev : ∀ Q, SemistableNormalForm.evalWeight C W Q ∈ E := by
      intro Q
      induction Q using MvPolynomial.induction_on with
      | C a => simpa [SemistableNormalForm.evalWeight] using E.algebraMap_mem a
      | add f g hf hg => simpa [SemistableNormalForm.evalWeight] using AddMemClass.add_mem hf hg
      | mul_X f i hf => simpa [SemistableNormalForm.evalWeight] using MulMemClass.mul_mem hf (subset_adjoin C _ ⟨i, rfl⟩)
    have hlift : P.map (SemistableNormalForm.evalWeight C W) ∈ Polynomial.lifts (algebraMap E Ω) :=
      (lifts_iff_coeff_lifts _).2 fun n => by rw [coeff_map]; exact ⟨⟨_, hev _⟩, rfl⟩
    obtain ⟨g, hg⟩ := (mem_lifts _).1 hlift
    have hsE : IsSeparable E θ := by
      refine isSeparable_of_isRoot E g θ ?_ ?_
      · rw [aeval_def, eval₂_eq_eval_map, hg, hroot]
      · rw [aeval_def, eval₂_eq_eval_map, ← derivative_map, hg]
        intro h
        rw [h, map_zero] at hder
        exact zero_ne_one hder
    exact mem_of_pow_mem_of_isSeparable T θ (isSeparable_of_le hAdjoinLE hsE)
      (pow_expChar_pow_mem K (h0K (subset_adjoin _ _ (by simp))))
  have hK0T : SemistableNormalForm.grothendieckGroup C x W θ ≤ T := by
    refine adjoin_le_iff.2 ?_
    rintro _ ((⟨i, rfl⟩ | ⟨l, rfl⟩) | h)
    · exact hTK (Sum.inl i)
    · exact hTK (Sum.inr l)
    · rw [Set.mem_singleton_iff.1 h]; exact hθT
  have hsa : IsSeparable (SemistableNormalForm.grothendieckGroup C x W θ) a := (hKmem.1 ha).1
  exact mem_of_pow_mem_of_isSeparable T a (isSeparable_of_le hK0T hsa) (pow_expChar_pow_mem K ha)

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarValuation
