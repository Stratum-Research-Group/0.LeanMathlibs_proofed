import Foliation.Curves.GlobalStep.VeryGoodAtOneMaximalIdealStatement

namespace Foliation.Curves.LocalToGlobal
open Desingularization.LogRegularModels Compat.Torification Statement.CompleteModels GlobalStep

universe u

section Sup
variable {K Ω E1 E2 : Type u} [Field K] [Field Ω] [Algebra K Ω] [Field E1] [Algebra K E1] [Field E2] [Algebra K E2]

noncomputable def toFieldRangeSupLeft (f1 : E1 →ₐ[K] Ω) (f2 : E2 →ₐ[K] Ω) : E1 →ₐ[K] ↥(f1.fieldRange ⊔ f2.fieldRange) :=
  (IntermediateField.inclusion (le_sup_left (a := f1.fieldRange))).comp (AlgEquiv.ofInjectiveField f1).toAlgHom

noncomputable def toFieldRangeSupRight (f1 : E1 →ₐ[K] Ω) (f2 : E2 →ₐ[K] Ω) : E2 →ₐ[K] ↥(f1.fieldRange ⊔ f2.fieldRange) :=
  (IntermediateField.inclusion (le_sup_right (a := f1.fieldRange))).comp (AlgEquiv.ofInjectiveField f2).toAlgHom

theorem coe_toFieldRangeSupLeft (f1 : E1 →ₐ[K] Ω) (f2 : E2 →ₐ[K] Ω) (x : E1) : ((toFieldRangeSupLeft f1 f2 x : _) : Ω) = f1 x := rfl

theorem coe_toFieldRangeSupRight (f1 : E1 →ₐ[K] Ω) (f2 : E2 →ₐ[K] Ω) (x : E2) : ((toFieldRangeSupRight f1 f2 x : _) : Ω) = f2 x := rfl

theorem eq_top_of_contains_fieldRanges (f1 : E1 →ₐ[K] Ω) (f2 : E2 →ₐ[K] Ω) (X : IntermediateField K ↥(f1.fieldRange ⊔ f2.fieldRange))
    (h1 : ∀ x, toFieldRangeSupLeft f1 f2 x ∈ X) (h2 : ∀ x, toFieldRangeSupRight f1 f2 x ∈ X) : X = ⊤ := by
  apply IntermediateField.lift_injective
  rw [IntermediateField.lift_top]
  refine le_antisymm (IntermediateField.lift_le X) (sup_le ?_ ?_)
  · intro z hz
    obtain ⟨x, rfl⟩ := AlgHom.mem_fieldRange.1 hz
    exact (IntermediateField.mem_lift (toFieldRangeSupLeft f1 f2 x)).2 (h1 x)
  · intro z hz
    obtain ⟨x, rfl⟩ := AlgHom.mem_fieldRange.1 hz
    exact (IntermediateField.mem_lift (toFieldRangeSupRight f1 f2 x)).2 (h2 x)

end Sup

theorem fieldRange_sup_adjoin_kummerRatios_eq_top {K T E1 E2 : Type u} [Field K] [Field T] [Algebra K T] [Field E1] [Algebra K E1] [Field E2]
    [Algebra K E2] (σ1 : E1 →ₐ[K] T) (σ2 : E2 →ₐ[K] T)
    (htop : ∀ X : IntermediateField K T, (∀ x, σ1 x ∈ X) → (∀ x, σ2 x ∈ X) → X = ⊤)
    {r m : ℕ} (hm : 0 < m) (n : Fin r → E1) (n' : Fin r → E2) (ζ : E1) (ζ' : E2) (hζ : IsPrimitiveRoot ζ m)
    (hζ' : IsPrimitiveRoot ζ' m) (hadj' : IntermediateField.adjoin K (insert ζ' (Set.range n')) = ⊤)
    (hn0 : ∀ i, σ1 (n i) ≠ 0) :
    σ1.fieldRange ⊔ IntermediateField.adjoin K (Set.range fun i => σ2 (n' i) / σ1 (n i)) = ⊤ := by
  have : NeZero m := ⟨hm.ne'⟩
  have hζ1 : IsPrimitiveRoot (σ1 ζ) m := hζ.map_of_injective σ1.injective
  have hζ2 : IsPrimitiveRoot (σ2 ζ') m := hζ'.map_of_injective σ2.injective
  set X := σ1.fieldRange ⊔ IntermediateField.adjoin K (Set.range fun i => σ2 (n' i) / σ1 (n i)) with hX
  have h1 : ∀ x, σ1 x ∈ X := fun x => le_sup_left (a := σ1.fieldRange) (AlgHom.mem_fieldRange.2 ⟨x, rfl⟩)
  refine htop X h1 ?_
  have hle : σ2.fieldRange ≤ X := by
    rw [AlgHom.fieldRange_eq_map, ← hadj', IntermediateField.adjoin_map, IntermediateField.adjoin_le_iff]
    rintro _ ⟨z, hz, rfl⟩
    rcases hz with rfl | ⟨i, rfl⟩
    · obtain ⟨j, -, hj⟩ := hζ1.eq_pow_of_pow_eq_one hζ2.pow_eq_one
      rw [← hj, ← map_pow]; exact h1 _
    · have e : σ2 (n' i) = σ2 (n' i) / σ1 (n i) * σ1 (n i) := (div_mul_cancel₀ _ (hn0 i)).symm
      show σ2 (n' i) ∈ X
      rw [e]
      exact X.mul_mem (le_sup_right (a := σ1.fieldRange) (IntermediateField.subset_adjoin K _ ⟨i, rfl⟩)) (h1 _)
  exact fun x => hle (AlgHom.mem_fieldRange.2 ⟨x, rfl⟩)

theorem vgDataAt_root_ne_zero {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra K L] [Algebra k L]
    (D : Derivation k K K) (l fπ : K) {r : ℕ} (n : Fin r → L) (a : Fin r → ℕ) (c0 : Fin r → ℤ)
    (Ot : Subalgebra k L) (M0 : Ideal Ot) (h : KummerVeryGoodDataAt D l fπ n a c0 Ot M0) (i : Fin r) : n i ≠ 0 := by
  classical
  obtain ⟨-, -, -, -, hv2b, -⟩ := h
  intro h0
  have hsq : (∑ j, (fun j => if j = i then (1 : L) else 0) j * n j) ∈ maximalIdealSqSet (Desingularization.LogRegularModels.localizationAt Ot M0) := by
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, h0]
    exact ⟨0, Ideal.zero_mem _, by simp⟩
  have := hv2b (fun j => if j = i then (1 : L) else 0)
    (fun j => by split_ifs; exacts [(Desingularization.LogRegularModels.localizationAt Ot M0).one_mem, (Desingularization.LogRegularModels.localizationAt Ot M0).zero_mem]) hsq i
  have h1 : IsNonunitIn ((Desingularization.LogRegularModels.localizationAt Ot M0 : Subalgebra k L) : Set L) (1 : L) := by simpa using this
  rcases h1 with h | h
  · exact one_ne_zero h
  · exact h (by rw [inv_one]; exact (Desingularization.LogRegularModels.localizationAt Ot M0).one_mem)

end Foliation.Curves.LocalToGlobal
