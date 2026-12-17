import Mathlib
universe u
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ProductChartLift
section
variable {kb Kb K : Type u} [Field kb] [Field Kb] [Algebra kb Kb] [Field K] [Algebra kb K] {N : ℕ}

noncomputable def evalVars (ib : Kb →ₐ[kb] K) (β : Fin N → K) : MvPolynomial (Fin N) Kb →+* K :=
  MvPolynomial.eval₂Hom ib.toRingHom β

theorem evalVars_injective (ib : Kb →ₐ[kb] K) (β : Fin N → K) (indep : AlgebraicIndependent ib.fieldRange β) :
    Function.Injective (evalVars ib β) := by
  let g : Kb →+* ib.fieldRange := (ib.toRingHom).codRestrict ib.fieldRange.toSubfield (fun x => ⟨x, rfl⟩)
  have hg : Function.Injective g := fun x y h => ib.toRingHom.injective (congrArg Subtype.val h)
  have he : evalVars ib β = (MvPolynomial.aeval β : MvPolynomial (Fin N) ib.fieldRange →ₐ[ib.fieldRange] K).toRingHom.comp
      (MvPolynomial.map g) := by
    apply MvPolynomial.ringHom_ext
    · intro x
      simp only [evalVars, RingHom.comp_apply, MvPolynomial.map_C, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C,
        AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, MvPolynomial.aeval_C]
      rfl
    · intro b; simp [evalVars]
  rw [he]
  exact (algebraicIndependent_iff_injective_aeval.1 indep).comp (MvPolynomial.map_injective g hg)

end
section
variable {kb Kb K : Type u} [Field kb] [Field Kb] [Algebra kb Kb] [Field K] [Algebra kb K] {N : ℕ}

noncomputable def evalVarsAlgHom (ib : Kb →ₐ[kb] K) (β : Fin N → K) (Rb : Subalgebra kb Kb) :
    MvPolynomial (Fin N) Rb →ₐ[kb] K where
  toRingHom := (evalVars ib β).comp (MvPolynomial.map Rb.val.toRingHom)
  commutes' c := by
    show MvPolynomial.eval₂ ib.toRingHom β (MvPolynomial.map Rb.val.toRingHom (algebraMap kb _ c)) = _
    rw [MvPolynomial.algebraMap_apply, MvPolynomial.map_C, MvPolynomial.eval₂_C]
    exact ib.commutes c

theorem evalVarsAlgHom_apply (ib : Kb →ₐ[kb] K) (β : Fin N → K) (Rb : Subalgebra kb Kb) (Q : MvPolynomial (Fin N) Rb) :
    evalVarsAlgHom ib β Rb Q = evalVars ib β (MvPolynomial.map Rb.val.toRingHom Q) := rfl

theorem evalVarsAlgHom_injective (ib : Kb →ₐ[kb] K) (β : Fin N → K) (indep : AlgebraicIndependent ib.fieldRange β)
    (Rb : Subalgebra kb Kb) : Function.Injective (evalVarsAlgHom ib β Rb) :=
  (evalVars_injective ib β indep).comp (MvPolynomial.map_injective _ Subtype.val_injective)

theorem evalVarsAlgHom_C (ib : Kb →ₐ[kb] K) (β : Fin N → K) (Rb : Subalgebra kb Kb) (y : Rb) :
    evalVarsAlgHom ib β Rb (MvPolynomial.C y) = ib y := by
  rw [evalVarsAlgHom_apply, MvPolynomial.map_C]; simp [evalVars]

theorem evalVarsAlgHom_X (ib : Kb →ₐ[kb] K) (β : Fin N → K) (Rb : Subalgebra kb Kb) (b : Fin N) :
    evalVarsAlgHom ib β Rb (MvPolynomial.X b) = β b := by
  rw [evalVarsAlgHom_apply, MvPolynomial.map_X]; simp [evalVars]

theorem aeval_map_eq_evalVars (ib : Kb →ₐ[kb] K) (β : Fin N → K) (P : MvPolynomial (Fin N) Kb) :
    MvPolynomial.aeval β (MvPolynomial.map ib.toRingHom P) = evalVars ib β P := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
  rfl

open MvPowerSeries in
theorem exists_translation_to_mvPowerSeries (ib : Kb →ₐ[kb] K) (β : Fin N → K) (indep : AlgebraicIndependent ib.fieldRange β)
    (gen : IntermediateField.adjoin kb (Set.range ib ∪ Set.range β) = ⊤) {σ : Type} (Y : Fin N → MvPowerSeries σ K)
    (hY : ∀ b, constantCoeff (Y b) = 0) : ∃ ψ : K →+* MvPowerSeries σ K, (∀ f, constantCoeff (ψ f) = f) ∧
      (∀ x, ψ (ib x) = C (ib x)) ∧ ∀ b, ψ (β b) = C (β b) + Y b := by
  letI : Algebra (MvPolynomial (Fin N) Kb) K := (evalVars ib β).toAlgebra
  haveI : FaithfulSMul (MvPolynomial (Fin N) Kb) K := (faithfulSMul_iff_algebraMap_injective _ _).2 (evalVars_injective ib β indep)
  have hsub : Algebra.adjoin kb (Set.range ib ∪ Set.range β) ≤
      { (evalVars ib β).range with algebraMap_mem' := fun c => ⟨MvPolynomial.C (algebraMap kb Kb c), by simp [evalVars]⟩ } :=
    Algebra.adjoin_le (by
      rintro _ (⟨x, rfl⟩ | ⟨b, rfl⟩)
      exacts [⟨MvPolynomial.C x, by simp [evalVars]⟩, ⟨MvPolynomial.X b, by simp [evalVars]⟩])
  haveI : IsFractionRing (MvPolynomial (Fin N) Kb) K := IsFractionRing.of_field _ _ fun z => by
    obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 (gen ▸ IntermediateField.mem_top (x := z))
    obtain ⟨P, rfl⟩ := hsub hr
    obtain ⟨Q, rfl⟩ := hsub hs
    exact ⟨P, Q, rfl⟩
  let g : MvPolynomial (Fin N) Kb →+* MvPowerSeries σ K :=
    MvPolynomial.eval₂Hom (C.comp ib.toRingHom) fun b => C (β b) + Y b
  have hg : (constantCoeff (σ := σ) (R := K)).comp g = evalVars ib β := MvPolynomial.ringHom_ext
    (fun x => by simp [g, evalVars]) fun b => by simp [g, evalVars, hY]
  have hu : ∀ y : nonZeroDivisors (MvPolynomial (Fin N) Kb), IsUnit (g y) := fun y => by
    rw [isUnit_iff_constantCoeff, ← RingHom.comp_apply, hg]
    exact (IsLocalization.map_units K y)
  have hl := IsLocalization.lift_eq (S := K) hu
  refine ⟨IsLocalization.lift hu, fun f => ?_, fun x => ?_, fun b => ?_⟩
  · refine RingHom.congr_fun (IsLocalization.ringHom_ext (nonZeroDivisors (MvPolynomial (Fin N) Kb))
      (j := constantCoeff.comp (IsLocalization.lift hu)) (k := RingHom.id K) ?_) f
    rw [RingHom.comp_assoc, IsLocalization.lift_comp, hg]; rfl
  · have := hl (MvPolynomial.C x)
    rwa [show algebraMap _ K (MvPolynomial.C x : MvPolynomial (Fin N) Kb) = ib x by simp [RingHom.algebraMap_toAlgebra, evalVars],
      show g (MvPolynomial.C x) = C (ib x) by simp [g]] at this
  · have := hl (MvPolynomial.X b)
    rwa [show algebraMap _ K (MvPolynomial.X b : MvPolynomial (Fin N) Kb) = β b by simp [RingHom.algebraMap_toAlgebra, evalVars],
      show g (MvPolynomial.X b) = C (β b) + Y b by simp [g]] at this
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ProductChartLift
