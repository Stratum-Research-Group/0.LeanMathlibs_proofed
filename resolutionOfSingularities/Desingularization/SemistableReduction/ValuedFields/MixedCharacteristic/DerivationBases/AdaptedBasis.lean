import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.DerivationBases.DualBasisIndependence
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.GoodBasis

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω]

theorem isAlgebraic_mono {A B : IntermediateField k Ω} (hAB : A ≤ B) {x : Ω} (hx : IsAlgebraic A x) :
    IsAlgebraic B x := by
  obtain ⟨P, hP0, hP⟩ := hx
  refine ⟨P.map (IntermediateField.inclusion hAB).toRingHom, ?_, ?_⟩
  · exact (Polynomial.map_ne_zero_iff (IntermediateField.inclusion hAB).toRingHom.injective).2 hP0
  · rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    exact hP

theorem derivation_eq_zero_of_eq_zero_on_basis [CharZero k] {L : IntermediateField k Ω} {n : ℕ} {τ : Fin n → Ω}
    (hmem : ∀ i, τ i ∈ L) (halg : ∀ h ∈ L, IsAlgebraic (IntermediateField.adjoin k (Set.range τ)) h)
    (δ : Derivation k L L) (hδ : ∀ i, δ ⟨τ i, hmem i⟩ = 0) (h : L) : δ h = 0 := by
  have hle : IntermediateField.adjoin k (Set.range τ) ≤ L := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact hmem i
  let _ : Algebra (IntermediateField.adjoin k (Set.range τ)) L :=
    (IntermediateField.inclusion hle).toRingHom.toAlgebra
  have : IsScalarTower k (IntermediateField.adjoin k (Set.range τ)) L :=
    IsScalarTower.of_algebraMap_eq fun x => rfl
  have : IsScalarTower (IntermediateField.adjoin k (Set.range τ)) L Ω :=
    IsScalarTower.of_algebraMap_eq fun x => rfl
  have : CharZero (IntermediateField.adjoin k (Set.range τ)) :=
    charZero_of_injective_algebraMap (algebraMap k _).injective
  have : Algebra.IsAlgebraic (IntermediateField.adjoin k (Set.range τ)) L := ⟨fun z => by
    rw [← isAlgebraic_algebraMap_iff (algebraMap L Ω).injective]
    exact halg z z.2⟩
  refine derivation_eq_zero_of_isAlgebraic_tower (A := IntermediateField.adjoin k (Set.range τ)) δ ?_ h
  have key : ∀ x ∈ IntermediateField.adjoin k (Set.range τ), ∀ hx : x ∈ L, δ ⟨x, hx⟩ = 0 := by
    intro x hx
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      intro _
      exact hδ i
    | algebraMap x =>
      intro _
      exact δ.map_algebraMap x
    | add x y hx hy ihx ihy =>
      intro _
      have : (⟨x + y, ‹_›⟩ : L) = ⟨x, hle hx⟩ + ⟨y, hle hy⟩ := rfl
      rw [this, map_add, ihx, ihy, add_zero]
    | inv x hx ih =>
      intro _
      have : (⟨x⁻¹, ‹_›⟩ : L) = (⟨x, hle hx⟩ : L)⁻¹ := rfl
      rw [this, Derivation.leibniz_inv, ih, smul_zero]
    | mul x y hx hy ihx ihy =>
      intro _
      have : (⟨x * y, ‹_›⟩ : L) = ⟨x, hle hx⟩ * ⟨y, hle hy⟩ := rfl
      rw [this, Derivation.leibniz, ihx, ihy, smul_zero, smul_zero, add_zero]
  intro c
  exact key c c.2 (hle c.2)

theorem exists_adapted_basis : ExistsFrameOfBasis.{u} := by
  intro k Ω _ _ _ _ w L n τ E d B
  refine ⟨B.one_le, B.mem, B.le_one, B.ge, B.dual, B.bound, fun i j h => ?_⟩
  have dual' : ∀ a b : Fin n, d a ⟨τ b, B.mem b⟩ = if a = b then ⟨τ b, B.mem b⟩ else 0 := by
    intro a b
    apply Subtype.ext
    rw [B.dual a b _ rfl]
    split_ifs <;> rfl
  have := derivation_eq_zero_of_eq_zero_on_basis B.mem B.alg ⁅d i, d j⁆ (fun l => by
    rw [Derivation.commutator_apply, dual', dual']
    split_ifs <;> simp [*]) h
  rw [Derivation.commutator_apply, sub_eq_zero] at this
  exact this

theorem exists_basis_extension : ExistsBasisLift.{u} := by
  intro k Ω _ _ _ _ w p hp L n τ τ₁ E E₁ d d₁ B hτ G
  refine ⟨G.one_le, G.mem, ?_, fun h hh => ?_, G.le_one, G.ge, G.dual, G.bound⟩
  · have h1 : AlgebraicIndependent k G.parameter := algebraicIndependent_of_dualBasis G.exists_coordinateSystem.dual G.exists_coordinateSystem.parameter_ne_zero
    exact h1.map' (f := (sumNorm L τ₁).val) Subtype.val_injective
  · have hA : IntermediateField.adjoin k (Set.range τ) ≤ IntermediateField.adjoin k (Set.range τ₁) := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      rw [← hτ]
      show τ₁ i ^ p ∈ IntermediateField.adjoin k (Set.range τ₁)
      exact pow_mem (IntermediateField.subset_adjoin k (Set.range τ₁) (Set.mem_range_self i)) p
    have hle : sumNorm L τ₁ ≤ (algebraicClosure (IntermediateField.adjoin k (Set.range τ₁)) Ω).restrictScalars k := by
      unfold sumNorm
      rw [sup_le_iff, IntermediateField.adjoin_le_iff]
      refine ⟨fun x hx => ?_, ?_⟩
      · rw [IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff]
        exact isAlgebraic_mono hA (B.alg x hx)
      · rintro _ ⟨i, rfl⟩
        show τ₁ i ∈ (algebraicClosure (IntermediateField.adjoin k (Set.range τ₁)) Ω).restrictScalars k
        rw [IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff]
        exact isAlgebraic_algebraMap (R := IntermediateField.adjoin k (Set.range τ₁))
          (⟨τ₁ i, IntermediateField.subset_adjoin k _ ⟨i, rfl⟩⟩ :
            IntermediateField.adjoin k (Set.range τ₁))
    have := hle hh
    rwa [IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff] at this

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.GoodBasis
