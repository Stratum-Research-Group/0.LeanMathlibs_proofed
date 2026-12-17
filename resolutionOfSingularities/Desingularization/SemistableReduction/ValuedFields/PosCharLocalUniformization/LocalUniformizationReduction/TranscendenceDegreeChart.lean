import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.LocalUniformizationReduction.RationalRankUniformization
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.AbhyankarInequality.AbhyankarInequality
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.LocalUniformizationReduction
open Desingularization.SemistableReduction.RegularModels Desingularization.SemistableReduction.RegularModels.LocalUniformization Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.SemistableNormalForm

section
variable {Ω : Type u} [Field Ω] {C : Subfield Ω} {r s : ℕ}

theorem coordinate_mem_baseSubfield (x : Fin r → Ω) (W : Fin s → Ω) (θ : Ω) (i : Fin r) : x i ∈ grothendieckGroup C x W θ :=
  subset_adjoin C _ (Or.inl (Or.inl ⟨i, rfl⟩))

theorem lift_mem_baseSubfield (x : Fin r → Ω) (W : Fin s → Ω) (θ : Ω) (l : Fin s) : W l ∈ grothendieckGroup C x W θ :=
  subset_adjoin C _ (Or.inl (Or.inr ⟨l, rfl⟩))

theorem generator_mem_baseSubfield (x : Fin r → Ω) (W : Fin s → Ω) (θ : Ω) : θ ∈ grothendieckGroup C x W θ :=
  subset_adjoin C _ (Or.inr rfl)

noncomputable def baseField (C : Subfield Ω) (x : Fin r → Ω) (W : Fin s → Ω) (θ : Ω) : Fin r ⊕ Fin s → grothendieckGroup C x W θ :=
  Sum.elim (fun i => ⟨x i, coordinate_mem_baseSubfield x W θ i⟩) (fun l => ⟨W l, lift_mem_baseSubfield x W θ l⟩)

variable {w : Valuation Ω ℝ≥0} {x : Fin r → Ω} {W : Fin s → Ω} {θ : Ω}

theorem isValueIndependent_coordinates_baseField (hsh : IsSemistableShape w C x W θ) :
    Desingularization.SemistableReduction.PositiveCharUniformization.IsValueIndependent ((restrict w (grothendieckGroup C x W θ)).comap (algebraMap C (grothendieckGroup C x W θ))) (restrict w (grothendieckGroup C x W θ))
      (fun i => (⟨x i, coordinate_mem_baseSubfield x W θ i⟩ : grothendieckGroup C x W θ)) :=
  ⟨fun i h => hsh.1.1 i (congrArg Subtype.val h), fun a γ hγ h => hsh.1.2 a γ hγ h⟩

theorem isResidueAlgIndependent_baseField (hsh : IsSemistableShape w C x W θ) :
    Desingularization.SemistableReduction.PositiveCharUniformization.IsResidueAlgIndependent ((restrict w (grothendieckGroup C x W θ)).comap (algebraMap C (grothendieckGroup C x W θ))) (restrict w (grothendieckGroup C x W θ))
      (fun l => (⟨W l, lift_mem_baseSubfield x W θ l⟩ : grothendieckGroup C x W θ)) := by
  intro P h1 h2
  have e : ((grothendieckGroup C x W θ).val (MvPolynomial.aeval (fun l => (⟨W l, lift_mem_baseSubfield x W θ l⟩ : grothendieckGroup C x W θ)) P)) =
      evalWeight C W P := by
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    rfl
  have h3 := hsh.2.1 P h1 h2
  rw [← e] at h3
  exact h3

theorem algebraicIndependent_baseField (hsh : IsSemistableShape w C x W θ) : AlgebraicIndependent C (baseField C x W θ) :=
  AbhyankarInequality.algebraicIndependent_union (vC := (restrict w (grothendieckGroup C x W θ)).comap (algebraMap C (grothendieckGroup C x W θ))) (v := restrict w (grothendieckGroup C x W θ))
    (fun _ => rfl) (isValueIndependent_coordinates_baseField hsh) (isResidueAlgIndependent_baseField hsh)

set_option maxHeartbeats 600000 in
theorem isAlgebraic_top (hsh : IsSemistableShape w C x W θ) :
    Algebra.IsAlgebraic (IntermediateField.adjoin C (Set.range (baseField C x W θ))) (grothendieckGroup C x W θ) := by
  set K := grothendieckGroup C x W θ with hK
  set F' := IntermediateField.adjoin C (Set.range (baseField C x W θ)) with hF'
  obtain ⟨-, P, -, hLC, hroot, -⟩ := hsh.2.2.1
  have hLiftMemAdjoin : ∀ l, (⟨W l, lift_mem_baseSubfield x W θ l⟩ : K) ∈ F' := fun l => subset_adjoin C _ ⟨Sum.inr l, rfl⟩
  let Wt : Fin s → F' := fun l => ⟨_, hLiftMemAdjoin l⟩
  let φ : MvPolynomial (Fin s) C →+* F' := (MvPolynomial.aeval Wt).toRingHom
  let ψ : F' →+* Ω := (K.val.toRingHom).comp (algebraMap F' K)
  have hψφ : ψ.comp φ = evalWeight C W := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [φ, ψ, evalWeight]
      rfl
    · intro l
      simp [φ, ψ, evalWeight, Wt]
      rfl
  have hθ : IsAlgebraic F' (⟨θ, generator_mem_baseSubfield x W θ⟩ : K) := by
    refine ⟨P.map φ, fun h0 => ?_, ?_⟩
    · have h1 : (P.map φ).map ψ = P.map (evalWeight C W) := by rw [Polynomial.map_map, hψφ]
      rw [h0, Polynomial.map_zero] at h1
      have h2 := congrArg (fun q => q.coeff P.natDegree) h1
      simp only [Polynomial.coeff_zero, Polynomial.coeff_map] at h2
      have h3 : w (evalWeight C W P.leadingCoeff) = 0 := by rw [Polynomial.leadingCoeff, ← h2, map_zero]
      rw [hLC] at h3
      exact one_ne_zero h3
    · apply Subtype.val_injective
      have e : ((Polynomial.aeval (⟨θ, generator_mem_baseSubfield x W θ⟩ : K) (P.map φ) : K) : Ω) = (P.map (evalWeight C W)).eval θ := by
        rw [Polynomial.aeval_def, ← hψφ, ← Polynomial.map_map, Polynomial.eval_map]
        exact Polynomial.hom_eval₂ (P.map φ) (algebraMap F' K) K.val.toRingHom _
      rw [e, hroot]
      rfl
  have hle : grothendieckGroup C x W θ ≤ ((algebraicClosure F' K).restrictScalars C).map K.val := by
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro z ((⟨i, rfl⟩ | ⟨l, rfl⟩) | hz)
    · refine (IntermediateField.mem_map _).2 ⟨⟨x i, coordinate_mem_baseSubfield x W θ i⟩, ?_, rfl⟩
      rw [IntermediateField.mem_restrictScalars]
      exact mem_algebraicClosure_iff.2
        (isAlgebraic_algebraMap (⟨_, subset_adjoin C _ ⟨Sum.inl i, rfl⟩⟩ : F'))
    · refine (IntermediateField.mem_map _).2 ⟨⟨W l, lift_mem_baseSubfield x W θ l⟩, ?_, rfl⟩
      rw [IntermediateField.mem_restrictScalars]
      exact mem_algebraicClosure_iff.2 (isAlgebraic_algebraMap (Wt l))
    · rw [Set.mem_singleton_iff] at hz
      subst hz
      refine (IntermediateField.mem_map _).2 ⟨⟨z, generator_mem_baseSubfield x W z⟩, ?_, rfl⟩
      rw [IntermediateField.mem_restrictScalars]
      exact mem_algebraicClosure_iff.2 hθ
  refine ⟨fun y => ?_⟩
  obtain ⟨z, hz, e⟩ := (IntermediateField.mem_map _).1 (hle y.2)
  have hzy : z = y := Subtype.val_injective e
  rw [← hzy]
  exact mem_algebraicClosure_iff.1 ((IntermediateField.mem_restrictScalars _).1 hz)

end

theorem trdeg_baseSubfield {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0} {C : Subfield Ω} {r s : ℕ} {x : Fin r → Ω}
    {W : Fin s → Ω} {θ : Ω} (hsh : IsSemistableShape w C x W θ) :
    ((r + 0 + s : ℕ) : Cardinal.{u}) = Algebra.trdeg C (grothendieckGroup C x W θ) := by
  have hB : IsTranscendenceBasis C (baseField C x W θ) :=
    (algebraicIndependent_baseField hsh).isTranscendenceBasis_iff_isAlgebraic.2
      ((IntermediateField.isAlgebraic_adjoin_iff_top).1 (isAlgebraic_top hsh))
  have h := hB.lift_cardinalMk_eq_trdeg
  simp at h
  rw [← h]
  push_cast
  simp

theorem residue_trdeg_baseSubfield {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0} {C : Subfield Ω} {r s : ℕ} {x : Fin r → Ω}
    {W : Fin s → Ω} {θ : Ω} (hsh : IsSemistableShape w C x W θ) : s = residueTranscendenceDegree C (restrict w (grothendieckGroup C x W θ)) := by
  have hle : ∀ m (W' : Fin m → grothendieckGroup C x W θ), Desingularization.SemistableReduction.RegularModels.IsResidueAlgIndependent C (restrict w (grothendieckGroup C x W θ)) W' → m ≤ s := by
    intro m W' hW'
    have := AbhyankarInequality.card_le (vC := (restrict w (grothendieckGroup C x W θ)).comap (algebraMap C (grothendieckGroup C x W θ)))
      (v := restrict w (grothendieckGroup C x W θ)) (fun _ => rfl) (trdeg_baseSubfield hsh).symm (isValueIndependent_coordinates_baseField hsh) hW'
    omega
  have hbdd : BddAbove {m | ∃ W' : Fin m → grothendieckGroup C x W θ, Desingularization.SemistableReduction.RegularModels.IsResidueAlgIndependent C (restrict w (grothendieckGroup C x W θ)) W'} :=
    ⟨s, fun m ⟨W', hW'⟩ => hle m W' hW'⟩
  show s = sSup {m | ∃ W' : Fin m → grothendieckGroup C x W θ, Desingularization.SemistableReduction.RegularModels.IsResidueAlgIndependent C (restrict w (grothendieckGroup C x W θ)) W'}
  exact le_antisymm (le_csSup hbdd ⟨_, isResidueAlgIndependent_baseField hsh⟩)
    (csSup_le ⟨s, _, isResidueAlgIndependent_baseField hsh⟩ fun m ⟨W', hW'⟩ => hle m W' hW')

theorem exists_chart_trdeg (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) : LocalUniformizationOfTranscendenceDegree p w C :=
  fun _ _ _ _ _ _ _ hsh _ => trdeg_baseSubfield hsh

theorem exists_chart_residue_trdeg (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) :
    LocalUniformizationOfResidueTranscendenceDegree p w C :=
  fun _ _ _ _ _ _ _ hsh _ => residue_trdeg_baseSubfield hsh

theorem exists_chart_isUnit (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) : LocalUniformizationOfInvariantEquality p w C :=
  exists_inverse_of (exists_chart_residue_trdeg p w C) (exists_chart_trdeg p w C)

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.LocalUniformizationReduction
