import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.SimplexMonoid
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.RationalCones.TranscendenceDegreeLevel
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.LogMonomialIndependence
open scoped NNReal BigOperators
open Cardinal
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
universe u

theorem complementCard_add_one {ρ : ℕ} (i₁ : Fin ρ) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.complementCard i₁ + 1 = ρ := by
  have := Fintype.card_congr (Equiv.optionSubtypeNe i₁)
  rw [Fintype.card_option, Fintype.card_fin] at this
  exact this

section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem formUniformizer_eq_baseRingHom_uniformizer (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) : L.formUniformizer = L.baseRingHom ⟨L.ϖ, L.mem⟩ :=
  L.embedding_injective (by rw [L.embedding_formUniformizer_eq_uniformizer, L.embedding_baseRingHom])

theorem algebraicIndependent_subfield_of_isLevelChart [IsAlgClosed kk] {L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K} {X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K} {S A' : Subalgebra kk L.formField} {ρ c d : ℕ}
    {x : Fin ρ → L.formFieldˣ} {Q₀ : AddSubmonoid (Fin ρ → ℤ)} {y : Fin c → L.formField} {W : Fin d → L.formField} {a : Fin ρ → ℕ}
    (h : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsLevelChart L X S A' x Q₀ y W a) (i₁ : Fin ρ) (ha : a i₁ = 1) :
    letI := L.baseAlgebra; AlgebraicIndependent L.E (Sum.elim (fun j : Fin (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.complementCard i₁) => (x (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.complementIndex i₁ j) : L.formField)) (Sum.elim y W)) := by
  letI := L.baseAlgebra
  haveI := L.isScalarTower
  set x' := Sum.elim (fun j : Fin (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.complementCard i₁) => (x (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.complementIndex i₁ j) : L.formField)) (Sum.elim y W) with hx'
  set xyz := Sum.elim (fun i => (x i : L.formField)) (Sum.elim y W) with hxyz
  have htb : IsTranscendenceBasis kk xyz :=
    h.tb.isTranscendenceBasis_of_lift_trdeg_le_of_finite (by rw [h.dim]; simp [add_assoc])
  have halg0 := htb.isAlgebraic
  set F2 := IntermediateField.adjoin L.E (Set.range x') with hF2
  have hσ : ∀ j, (x (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.complementIndex i₁ j) : L.formField) ∈ F2 := fun j => IntermediateField.subset_adjoin _ _ ⟨Sum.inl j, rfl⟩
  have hall : ∀ t, xyz t ∈ F2 := by
    rintro (i | i | i)
    · show (x i : L.formField) ∈ F2
      by_cases hi : i = i₁
      · subst hi
        have h1 := h.pi
        rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.prod_eq_mul_prod_ne i, ha, pow_one] at h1
        have h0 : (∏ j, (x (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.complementIndex i j) : L.formField) ^ a (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.complementIndex i j)) ≠ 0 :=
          Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (x _).ne_zero
        have h2 : (x i : L.formField) = L.formUniformizer * (∏ j, (x (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.complementIndex i j) : L.formField) ^ a (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.complementIndex i j))⁻¹ := by
          rw [h1, mul_assoc, mul_inv_cancel₀ h0, mul_one]
        rw [h2]
        refine F2.mul_mem ?_ (F2.inv_mem (prod_mem fun j _ => pow_mem (hσ j) _))
        rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.formUniformizer_eq_baseRingHom_uniformizer]
        exact F2.algebraMap_mem _
      · obtain ⟨j, rfl⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_skipIndex_eq_of_ne i₁ hi
        exact hσ j
    · exact IntermediateField.subset_adjoin _ _ ⟨Sum.inr (Sum.inl i), rfl⟩
    · exact IntermediateField.subset_adjoin _ _ ⟨Sum.inr (Sum.inr i), rfl⟩
  have hsub : ∀ z ∈ Algebra.adjoin kk (Set.range xyz), z ∈ F2 := by
    intro z hz
    induction hz using Algebra.adjoin_induction with
    | mem z hz => obtain ⟨t, rfl⟩ := hz; exact hall t
    | algebraMap r => rw [IsScalarTower.algebraMap_apply kk L.E L.formField]; exact F2.algebraMap_mem _
    | add z w _ _ hz hw => exact F2.add_mem hz hw
    | mul z w _ _ hz hw => exact F2.mul_mem hz hw
  let φ : Algebra.adjoin kk (Set.range xyz) →+* F2 :=
    { toFun := fun z => ⟨z, hsub z z.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hφi : Function.Injective φ := fun z w hh => Subtype.ext (congrArg (fun t : F2 => (t : L.formField)) hh)
  have hal2 : Algebra.IsAlgebraic F2 L.formField := ⟨fun z => by
    obtain ⟨p, hp0, hpz⟩ := halg0.isAlgebraic z
    refine ⟨p.map φ, (Polynomial.map_ne_zero_iff hφi).mpr hp0, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    exact hpz⟩
  have hal3 : Algebra.IsAlgebraic (Algebra.adjoin L.E (Set.range x')) L.formField :=
    IntermediateField.isAlgebraic_adjoin_iff_top.1 hal2
  have htr : Algebra.trdeg L.E L.formField = ((Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.complementCard i₁ + c + d : ℕ) : Cardinal.{u}) := by
    have h1 := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.trdeg_formField_eq_trdeg_add_one L
    rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.trdeg_subfield_eq_one_of_trdeg_carrier_eq_one (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.trdegBaseEqOne kk g) L.toDiscretelyValuedSubfield, h.dim] at h1
    have hlt : Algebra.trdeg L.E L.formField < ℵ₀ :=
      lt_of_le_of_lt (self_le_add_left _ _) (h1 ▸ Cardinal.natCast_lt_aleph0)
    obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.1 hlt
    rw [hn] at h1 ⊢
    have h2 : 1 + n = ρ + c + d := by exact_mod_cast h1
    have h3 := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.complementCard_add_one i₁
    congr 1
    omega
  have : FaithfulSMul L.E L.formField := (faithfulSMul_iff_algebraMap_injective _ _).mpr (RingHom.injective _)
  exact (Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite L.E x' (by rw [htr]; simp [add_assoc])).1

theorem logMonomialsLinearIndependent_complementCoordinates [IsAlgClosed kk] {L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K} {X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K} {S A' : Subalgebra kk L.formField} {ρ c d : ℕ}
    {x : Fin ρ → L.formFieldˣ} {Q₀ : AddSubmonoid (Fin ρ → ℤ)} {y : Fin c → L.formField} {W : Fin d → L.formField} {a : Fin ρ → ℕ}
    (h : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsLevelChart L X S A' x Q₀ y W a) (i₁ : Fin ρ) (ha : a i₁ = 1) (Q : Set (g.Eb × (Fin (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.complementCard i₁) → ℤ))) :
    Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogMonomialsLinearIndependent (k := g.Eb) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.complementCoordinates L x i₁) Q (L.incl ∘ y) (L.incl ∘ W) := by
  refine Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartsNearGoodPoints.logMonomialsLinearIndependent_of_algebraicIndependent _ _ _ _ ?_
  have h1 := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.algebraicIndependent_embedding_comp L _ (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.algebraicIndependent_subfield_of_isLevelChart h i₁ ha)
  convert h1 using 1
  funext t
  rcases t with j | j | j <;> rfl
end

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
