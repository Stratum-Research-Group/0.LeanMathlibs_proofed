import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.ProductChartData
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions

theorem existsPurelyTranscendentExtension : ExistsPurelyTranscendentExtension.{u} := by
  intro kb Kb _ _ _ N1
  let KY := FractionRing (MvPolynomial (Fin N1) Kb)
  let ib : Kb →ₐ[kb] KY := IsScalarTower.toAlgHom kb Kb KY
  let β : Fin N1 → KY := fun i => algebraMap (MvPolynomial (Fin N1) Kb) KY (MvPolynomial.X i)
  have hind : AlgebraicIndependent Kb β := by
    have h := (MvPolynomial.algebraicIndependent_X (Fin N1) Kb).map'
      (f := IsScalarTower.toAlgHom Kb (MvPolynomial (Fin N1) Kb) KY) (IsFractionRing.injective _ _)
    exact h
  refine ⟨KY, inferInstance, inferInstance, ib, β, ?_, ?_⟩
  · let e : Kb ≃+* ib.fieldRange := (AlgEquiv.ofInjectiveField ib).toRingEquiv
    refine AlgebraicIndependent.of_ringHom_of_comp_eq (e.symm : ib.fieldRange →+* Kb) (RingHom.id KY)
      (by simpa using hind) e.symm.injective ?_
    ext x
    obtain ⟨y, rfl⟩ := e.surjective x
    simp only [RingHom.comp_apply, RingHom.id_apply, RingHom.coe_coe, RingEquiv.symm_apply_apply]
    rfl
  · rw [eq_top_iff]
    intro z _
    set L := IntermediateField.adjoin kb (Set.range ib ∪ Set.range β) with hL
    have hp : ∀ P : MvPolynomial (Fin N1) Kb, algebraMap (MvPolynomial (Fin N1) Kb) KY P ∈ L := by
      intro P
      induction P using MvPolynomial.induction_on with
      | C a => exact IntermediateField.subset_adjoin _ _ (Or.inl ⟨a, rfl⟩)
      | add P Q hP hQ => rw [map_add]; exact L.add_mem hP hQ
      | mul_X P i hP =>
        rw [map_mul]
        exact L.mul_mem hP (IntermediateField.subset_adjoin _ _ (Or.inr ⟨i, rfl⟩))
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin N1) Kb) z
    exact L.div_mem (hp a) (hp b)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions
