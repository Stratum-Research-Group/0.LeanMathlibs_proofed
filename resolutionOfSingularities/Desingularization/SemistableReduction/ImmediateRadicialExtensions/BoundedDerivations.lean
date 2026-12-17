import Desingularization.SemistableReduction.ImmediateRadicialExtensions.SeparableOfDerivationVanishing
open IntermediateField
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.CoefficientFields

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω]

def derivationRestrict (L M : IntermediateField k Ω) (hLM : L ≤ M) (ML : IntermediateField L Ω)
    (hMLM : ∀ a, a ∈ ML ↔ a ∈ M) (D : Derivation k M Ω) (hDM : ∀ a : M, D a ∈ M) :
    Derivation k L ML where
  toFun a := ⟨D ⟨a, hLM a.2⟩, (hMLM _).2 (hDM _)⟩
  map_add' a b := by
    apply Subtype.ext
    have : (⟨((a + b : L) : Ω), hLM (a + b).2⟩ : M) = ⟨a, hLM a.2⟩ + ⟨b, hLM b.2⟩ := rfl
    simp only [this, map_add]
    rfl
  map_smul' c a := by
    apply Subtype.ext
    have : (⟨((c • a : L) : Ω), hLM (c • a).2⟩ : M) = c • (⟨a, hLM a.2⟩ : M) := rfl
    change D _ = _
    rw [this, Derivation.map_smul]
    rfl
  map_one_eq_zero' := by
    apply Subtype.ext
    have : (⟨((1 : L) : Ω), hLM (1 : L).2⟩ : M) = 1 := rfl
    change D _ = _
    rw [this, Derivation.map_one_eq_zero]
    rfl
  leibniz' a b := by
    apply Subtype.ext
    have : (⟨((a * b : L) : Ω), hLM (a * b).2⟩ : M) = ⟨a, hLM a.2⟩ * ⟨b, hLM b.2⟩ := rfl
    change D _ = _
    rw [this, Derivation.leibniz]
    rfl

omit [Field k] [Algebra k Ω] in
theorem restr_apply_of_base {K : Type u} [Field K] [Algebra K Ω] (w : Valuation Ω ℝ≥0)
    (F : IntermediateField K Ω) (a : F) : Desingularization.restrict w F a = w (a : Ω) := rfl

theorem exists_derivation_bound_of_hasBoundedDerivations (w : Valuation Ω ℝ≥0) (L M : IntermediateField k Ω) (hLM : L ≤ M)
    (ML : IntermediateField L Ω) (hMLM : ∀ a, a ∈ ML ↔ a ∈ M) [FiniteDimensional L ML]
    (hT : HasBoundedDerivations k (Desingularization.restrict w L)) (D : Derivation k M Ω) (hDM : ∀ a : M, D a ∈ M) :
    ∃ C : ℝ≥0, ∀ a : L, w (D ⟨a, hLM a.2⟩) ≤ C * w (a : Ω) := by
  classical
  have : Module.Free L ML := Module.Free.of_divisionRing L ML
  let b := Module.finBasis L ML
  let G := derivationRestrict L M hLM ML hMLM D hDM
  choose C hC using fun j => hT ((b.coord j).compDer G)
  refine ⟨∑ j, C j * w ((b j : ML) : Ω), fun a => ?_⟩
  have h1 : D ⟨a, hLM a.2⟩ = ((G a : ML) : Ω) := rfl
  have h2 : ((G a : ML) : Ω) = ∑ j, ((b.coord j (G a) : L) : Ω) * ((b j : ML) : Ω) := by
    conv_lhs => rw [← b.sum_repr (G a)]
    rw [IntermediateField.coe_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rfl
  rw [h1, h2]
  refine Valuation.map_sum_le w fun j _ => ?_
  rw [map_mul]
  have hj := hC j a
  simp only [restr_apply_of_base] at hj
  calc w ((b.coord j (G a) : L) : Ω) * w ((b j : ML) : Ω)
      ≤ C j * w (a : Ω) * w ((b j : ML) : Ω) := mul_le_mul_of_nonneg_right hj (zero_le)
    _ = C j * w ((b j : ML) : Ω) * w (a : Ω) := by ring
    _ ≤ (∑ j, C j * w ((b j : ML) : Ω)) * w (a : Ω) :=
        mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun j => C j * w ((b j : ML) : Ω))
          (fun _ _ => zero_le) (Finset.mem_univ j)) (zero_le)

theorem derivation_eq_zero_of_dense (w : Valuation Ω ℝ≥0) (hDE : ImmediateExtensions.DerivationExtendsToSeparable k Ω w) (L M : IntermediateField k Ω)
    (hLM : L ≤ M) (ML : IntermediateField L Ω) (hMLM : ∀ a, a ∈ ML ↔ a ∈ M)
    [FiniteDimensional L ML] (hT : HasBoundedDerivations k (Desingularization.restrict w L)) (hMsep : ∀ a ∈ M, IsSeparable L a)
    (hMh : (M : Set Ω) ⊆ Desingularization.henselization w L) (F0 : IntermediateField k Ω) (hF0M : F0 ≤ M)
    (hd : ∀ x ∈ L, ∀ ε : ℝ≥0, 0 < ε → ∃ f ∈ F0, w (x - f) < ε)
    (D : Derivation k M Ω) (hDM : ∀ a : M, D a ∈ M) (hD0 : ∀ f : M, (f : Ω) ∈ F0 → D f = 0) :
    D = 0 := by
  obtain ⟨C, hC⟩ := exists_derivation_bound_of_hasBoundedDerivations w L M hLM ML hMLM hT D hDM
  have hDE' := hDE L M hLM hMsep
  have hCM := hDE'.2.2 hMh D C hC
  have hL0 : ∀ a : L, D ⟨a, hLM a.2⟩ = 0 := by
    intro a
    by_contra hne
    have ht : 0 < w (D ⟨a, hLM a.2⟩) := by
      rw [pos_iff_ne_zero]
      exact fun h => hne ((Valuation.zero_iff w).mp h)
    have hC1 : (0 : ℝ≥0) < C + 1 := by positivity
    obtain ⟨f, hf, hwf⟩ := hd a a.2 (w (D ⟨a, hLM a.2⟩) / (C + 1)) (div_pos ht hC1)
    have hfM := hF0M hf
    have e : (⟨(a : Ω), hLM a.2⟩ : M) = ⟨(a : Ω) - f, M.sub_mem (hLM a.2) hfM⟩ + ⟨f, hfM⟩ :=
      Subtype.ext (by simp)
    have hDa : D ⟨a, hLM a.2⟩ = D ⟨(a : Ω) - f, M.sub_mem (hLM a.2) hfM⟩ := by
      rw [e, map_add, hD0 ⟨f, hfM⟩ hf, add_zero]
    have hb := hCM ⟨(a : Ω) - f, M.sub_mem (hLM a.2) hfM⟩
    have hlt : w (D ⟨a, hLM a.2⟩) < w (D ⟨a, hLM a.2⟩) := by
      calc w (D ⟨a, hLM a.2⟩) = w (D ⟨(a : Ω) - f, M.sub_mem (hLM a.2) hfM⟩) := by rw [← hDa]
        _ ≤ C * w ((a : Ω) - f) := hb
        _ ≤ (C + 1) * w ((a : Ω) - f) :=
            mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le) zero_le
        _ < (C + 1) * (w (D ⟨a, hLM a.2⟩) / (C + 1)) := mul_lt_mul_of_pos_left hwf hC1
        _ = w (D ⟨a, hLM a.2⟩) := by field_simp
    exact lt_irrefl _ hlt
  exact hDE'.2.1 D 0 (fun a => by rw [hL0 a, Derivation.zero_apply])

end Desingularization.SemistableReduction.AlgClosedValuedFields.CoefficientFields
