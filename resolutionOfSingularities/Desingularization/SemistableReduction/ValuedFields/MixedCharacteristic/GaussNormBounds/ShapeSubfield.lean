import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.GaussNormBounds.HenselianInvariance
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ShapeInvariance
open Desingularization.SemistableReduction.RegularModels.LocalUniformization Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ThinThickDichotomy Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ReductionImplications

section
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω]

noncomputable def shapeResidue {K F : IntermediateField k Ω} (h : K ≤ F) (D : Derivation k F Ω) : Derivation k K Ω :=
  Derivation.mk'
    { toFun := fun a => D ⟨a, h a.2⟩
      map_add' := fun a b => D.map_add ⟨a, h a.2⟩ ⟨b, h b.2⟩
      map_smul' := fun r a => D.map_smul r ⟨a, h a.2⟩ }
    (fun a b => D.leibniz ⟨a, h a.2⟩ ⟨b, h b.2⟩)

@[simp] theorem invFun_apply {K F : IntermediateField k Ω} (h : K ≤ F) (D : Derivation k F Ω) (a : K) :
    shapeResidue h D a = D ⟨a, h a.2⟩ := rfl

noncomputable def shapeInvariant {K : IntermediateField k Ω} (D : Derivation k K Ω) (hD : ∀ a, D a ∈ K) : Derivation k K K :=
  Derivation.mk'
    { toFun := fun a => ⟨D a, hD a⟩
      map_add' := fun a b => Subtype.ext (D.map_add a b)
      map_smul' := fun r a => Subtype.ext (D.map_smul r a) }
    (fun a b => Subtype.ext (D.leibniz a b))

@[simp] theorem toFun_apply {K : IntermediateField k Ω} (D : Derivation k K Ω) (hD : ∀ a, D a ∈ K) (a : K) :
    ((shapeInvariant D hD a : K) : Ω) = D a := rfl

def shapeSubdatum {K : IntermediateField k Ω} (D : Derivation k K Ω) : IntermediateField k Ω where
  carrier := {b | ∃ hb : b ∈ K, D ⟨b, hb⟩ ∈ K}
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨K.mul_mem ha hb, ?_⟩
    have := D.leibniz ⟨a, ha⟩ ⟨b, hb⟩
    rw [show (⟨a * b, K.mul_mem ha hb⟩ : K) = ⟨a, ha⟩ * ⟨b, hb⟩ from rfl, this]
    exact K.add_mem (K.mul_mem ha hb') (K.mul_mem hb ha')
  one_mem' := ⟨K.one_mem, by
    rw [show (⟨1, K.one_mem⟩ : K) = 1 from rfl, D.map_one_eq_zero]; exact K.zero_mem⟩
  add_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨K.add_mem ha hb, ?_⟩
    rw [show (⟨a + b, K.add_mem ha hb⟩ : K) = ⟨a, ha⟩ + ⟨b, hb⟩ from rfl, D.map_add]
    exact K.add_mem ha' hb'
  zero_mem' := ⟨K.zero_mem, by
    rw [show (⟨0, K.zero_mem⟩ : K) = 0 from rfl, D.map_zero]; exact K.zero_mem⟩
  algebraMap_mem' := fun c => ⟨K.algebraMap_mem c, by
    rw [show (⟨algebraMap k Ω c, K.algebraMap_mem c⟩ : K) = algebraMap k K c from rfl, D.map_algebraMap]
    exact K.zero_mem⟩
  inv_mem' := by
    rintro a ⟨ha, ha'⟩
    refine ⟨K.inv_mem ha, ?_⟩
    rw [show (⟨a⁻¹, K.inv_mem ha⟩ : K) = (⟨a, ha⟩ : K)⁻¹ from rfl, D.leibniz_inv]
    exact K.mul_mem (-(⟨a, ha⟩ : K)⁻¹ ^ 2).2 ha'

end

variable {k : Type u} [Field k] [CharZero k] {Ω : Type u} [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
  {w : Valuation Ω ℝ≥0}

theorem exists_subfield (hw : trivialValuation k Ω w) {K K₂ : IntermediateField k Ω} {n : ℕ} {E : ℝ≥0} {τ : Fin n → Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ReductionImplications.valuationRing w K}
    {τ' : Fin n → Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ReductionImplications.valuationRing w K₂} (hG : IsGoodBasis w E K τ) (hsub : (K₂ : Set Ω) ⊆ henselization w K)
    (hτ : ∀ i, (τ' i : Ω) = τ i) : IsGoodBasis w E K₂ τ' := by
  have : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k := InfinitePerfectField.of_perfectField k
  obtain ⟨hIsTrBasis, hge, d, hdual, hbd⟩ := hG
  obtain ⟨F, hF⟩ := (AlgebraicallyClosedValuedField.isHenselian_iff_exists_root hw K).1
  have hKF : K ≤ F := fun a ha => by rw [← SetLike.mem_coe, hF]; exact (AlgebraicallyClosedValuedField.isHenselian_iff_exists_root hw K).2.1 ha
  have hK₂F : K₂ ≤ F := fun a ha => by rw [← SetLike.mem_coe, hF]; exact hsub ha
  have hFsep : ∀ a ∈ F, IsSeparable K a := fun a ha => by
    have h : a ∈ henselization w K := by rw [← hF]; exact ha
    exact h.1
  have htrK : Algebra.trdeg k K = n := by
    have := hIsTrBasis.lift_cardinalMk_eq_trdeg
    simpa using this.symm
  have hindΩ : AlgebraicIndependent k (fun i => (τ i : Ω)) := hIsTrBasis.1.map' (f := K.val) Subtype.val_injective
  have hind₂ : AlgebraicIndependent k (fun i => Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ReductionImplications.toField (τ' i)) := by
    rw [← AlgHom.algebraicIndependent_iff K₂.val Subtype.val_injective]
    have e : (K₂.val ∘ fun i => Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ReductionImplications.toField (τ' i)) = fun i => (τ i : Ω) := funext fun i => hτ i
    rw [e]; exact hindΩ
  have htr₂ : Algebra.trdeg k K₂ ≤ n := by
    rw [← htrK, (of_invariant hw hF).1]
    exact trdeg_le_of_injective (inclusion hK₂F) (inclusion_injective hK₂F)
  have hTB₂ : IsTranscendenceBasis k (fun i => Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ReductionImplications.toField (τ' i)) :=
    hind₂.isTranscendenceBasis_of_lift_trdeg_le (lt_of_le_of_lt htr₂ Cardinal.natCast_lt_aleph0)
      (by simpa using htr₂)
  have hmem₂ : ∀ j, (τ j : Ω) ∈ K₂ := fun j => (hτ j) ▸ (τ' j).2.1
  set K0 : IntermediateField k Ω := adjoin k (Set.range fun i => (τ i : Ω)) with hK0
  have hK0K₂ : K0 ≤ K₂ := adjoin_le_iff.2 (by rintro _ ⟨i, rfl⟩; exact hmem₂ i)
  have hsep₂ : ∀ a : K₂, IsSeparable K0 (a : Ω) := fun a => by
    have h1 := hTB₂.isAlgebraic_field
    have : CharZero (adjoin k (Set.range fun i => Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ReductionImplications.toField (τ' i))) :=
      charZero_of_injective_algebraMap (algebraMap k _).injective
    have h2 : IsSeparable (adjoin k (Set.range fun i => Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ReductionImplications.toField (τ' i))) a :=
      (minpoly.irreducible (h1.isAlgebraic a).isIntegral).separable
    have h3 := AdditiveCurves.SeparableValuationBounds.isSeparable_transfer K₂ _ h2
    have e : (adjoin k (Set.range fun i => Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ReductionImplications.toField (τ' i))).map K₂.val = K0 := by
      rw [adjoin_map, ← Set.range_comp, hK0]
      congr 2
      exact funext fun i => hτ i
    rwa [e] at h3
  have hex : ∀ i, ∃ D : Derivation k K₂ Ω, (∀ a, D a ∈ K₂) ∧ (∀ j, D (Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ReductionImplications.toField (τ' j)) = if i = j then (τ j : Ω) else 0) ∧
      ∀ a : K₂, w (D a) ≤ E * w (a : Ω) := fun i => by
    obtain ⟨h1, -, h3⟩ := exists_derivation_extension hw K F hKF hFsep
    obtain ⟨D', hD'⟩ := h1 ((Algebra.linearMap K Ω).compDer (d i))
    have hD'K : ∀ a : K, D' ⟨a, hKF a.2⟩ = ((d i a : K) : Ω) := fun a => hD' a
    have hb := h3 (le_of_eq hF) D' E (fun a => by rw [hD'K]; exact hbd i a)
    have hτD : ∀ j, shapeResidue hK₂F D' (Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ReductionImplications.toField (τ' j)) = if i = j then (τ j : Ω) else 0 := fun j => by
      have e : (⟨((Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ReductionImplications.toField (τ' j) : K₂) : Ω), hK₂F (Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ReductionImplications.toField (τ' j)).2⟩ : F) = ⟨((Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ReductionImplications.toField (τ j) : K) : Ω), hKF (Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ReductionImplications.toField (τ j)).2⟩ :=
        Subtype.ext (hτ j)
      rw [invFun_apply, e, hD'K, hdual]
      split_ifs <;> rfl
    refine ⟨shapeResidue hK₂F D', fun a => ?_, hτD, fun a => hb ⟨a, hK₂F a.2⟩⟩
    have hle : K0 ≤ shapeSubdatum (shapeResidue hK₂F D') := adjoin_le_iff.2 (by
      rintro _ ⟨j, rfl⟩
      refine ⟨hmem₂ j, ?_⟩
      have e : (⟨(τ j : Ω), hmem₂ j⟩ : K₂) = Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ReductionImplications.toField (τ' j) := Subtype.ext (hτ j).symm
      rw [e, hτD]
      split_ifs
      · exact hmem₂ j
      · exact K₂.zero_mem)
    exact DerivationBounds.derivation_mem hK0K₂ (shapeResidue hK₂F D') a (hsep₂ a) K₂ le_rfl (fun b => (hle b.2).2)
  choose D hD1 hD2 hD3 using hex
  refine ⟨hTB₂, fun i => by rw [hτ i]; exact hge i, fun i => shapeInvariant (D i) (hD1 i), fun i j => ?_, fun i g => hD3 i g⟩
  apply Subtype.ext
  rw [toFun_apply, hD2]
  split_ifs
  · exact (hτ j).symm
  · rfl

theorem forall_exists_subfield : ReductionImplications.AllHaveGoodSubfield.{u} :=
  fun _ _ _ _ _ _ _ _ _ _ _ hG _ _ _ _ _ _ _ h _ hsub hτ => exists_subfield (Or.inr hG) h hsub hτ

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ShapeInvariance
