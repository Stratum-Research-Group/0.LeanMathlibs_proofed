import Foliation.AllRanks.Local.Slicing.EnlargementBookkeeping

universe u

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing Statement.RationalCharts Curves.LocalToGlobal

section Kap

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

noncomputable abbrev coeffFieldAdjoin (κ : IntermediateField k E) (T : Finset E) : IntermediateField k E :=
  (IntermediateField.adjoin κ (T : Set E)).restrictScalars k

variable {κ : IntermediateField k E} {T : Finset E}

theorem le_coeffFieldAdjoin : κ ≤ coeffFieldAdjoin κ T := fun c hc =>
  (IntermediateField.adjoin κ (T : Set E)).algebraMap_mem (⟨c, hc⟩ : κ)

theorem mem_coeffFieldAdjoin_of_mem {t : E} (ht : t ∈ T) : t ∈ coeffFieldAdjoin κ T :=
  IntermediateField.subset_adjoin κ (T : Set E) ht

theorem extendScalars_coeffFieldAdjoin :
    IntermediateField.extendScalars (le_coeffFieldAdjoin (κ := κ) (T := T)) = IntermediateField.adjoin κ (T : Set E) :=
  IntermediateField.ext fun _ => Iff.rfl

variable (hT : ∀ t ∈ T, ∃ N : ℕ, 0 < N ∧ t ^ N ∈ κ)
include hT

theorem isIntegral_of_mem_adjoinedSet {t : E} (ht : t ∈ T) : IsIntegral κ t := by
  obtain ⟨N, hN, hN'⟩ := hT t ht
  refine IsIntegral.of_pow hN ?_
  have : IsIntegral κ (algebraMap κ E ⟨_, hN'⟩) := isIntegral_algebraMap
  exact this

theorem finiteDimensional_adjoin_adjoinedSet : FiniteDimensional κ (IntermediateField.adjoin κ (T : Set E)) :=
  IntermediateField.finiteDimensional_adjoin fun _ ht => isIntegral_of_mem_adjoinedSet hT ht

theorem finiteDimensional_extendScalars_coeffFieldAdjoin :
    FiniteDimensional κ (IntermediateField.extendScalars (le_coeffFieldAdjoin (κ := κ) (T := T))) :=
  extendScalars_coeffFieldAdjoin (κ := κ) (T := T) ▸ finiteDimensional_adjoin_adjoinedSet hT

theorem isIntegral_of_mem_coeffFieldAdjoin {c : E} (hc : c ∈ coeffFieldAdjoin κ T) : IsIntegral κ c := by
  haveI := finiteDimensional_adjoin_adjoinedSet hT
  have := IsIntegral.of_finite κ (⟨c, (IntermediateField.mem_restrictScalars k).1 hc⟩ : IntermediateField.adjoin κ (T : Set E))
  exact this.map (IsScalarTower.toAlgHom κ (IntermediateField.adjoin κ (T : Set E)) E)

theorem finiteDimensional_base_coeffFieldAdjoin {F : IntermediateField k E} (h1 : F ≤ κ)
    (hF : FiniteDimensional F (IntermediateField.extendScalars h1)) :
    ∃ h2 : F ≤ coeffFieldAdjoin κ T, FiniteDimensional F (IntermediateField.extendScalars h2) := by
  have h2 : F ≤ coeffFieldAdjoin κ T := h1.trans le_coeffFieldAdjoin
  refine ⟨h2, ?_⟩
  let A := IntermediateField.extendScalars h1
  let G := IntermediateField.adjoin F (T : Set E)
  have hintF : ∀ c ∈ κ, IsIntegral F c := by
    intro c hc
    have := IsIntegral.of_finite F (⟨c, hc⟩ : A)
    exact this.map (IsScalarTower.toAlgHom F A E)
  have hG : FiniteDimensional F G := by
    refine IntermediateField.finiteDimensional_adjoin fun t ht => ?_
    obtain ⟨N, hN, hN'⟩ := hT t ht
    exact IsIntegral.of_pow hN (hintF _ hN')
  haveI := hF
  haveI := hG
  have hA : A ≤ A ⊔ G := le_sup_left
  have hGs : G ≤ A ⊔ G := le_sup_right
  have heq : IntermediateField.extendScalars h2 = A ⊔ G := by
    apply le_antisymm
    · intro x hx
      have hκM : κ ≤ (A ⊔ G).restrictScalars k := fun c hc =>
        (IntermediateField.mem_restrictScalars k).2 (hA ((IntermediateField.mem_extendScalars _).2 hc))
      have hL : IntermediateField.adjoin κ (T : Set E) ≤ IntermediateField.extendScalars hκM := by
        rw [IntermediateField.adjoin_le_iff]
        intro t ht
        exact (IntermediateField.mem_extendScalars _).2 ((IntermediateField.mem_restrictScalars k).2
          (hGs (IntermediateField.subset_adjoin F (T : Set E) ht)))
      have hx1 : x ∈ IntermediateField.adjoin κ (T : Set E) :=
        (IntermediateField.mem_restrictScalars k).1 ((IntermediateField.mem_extendScalars _).1 hx)
      exact (IntermediateField.mem_restrictScalars k).1 ((IntermediateField.mem_extendScalars _).1 (hL hx1))
    · refine sup_le (fun c hc => ?_) ?_
      · exact (IntermediateField.mem_extendScalars _).2 (le_coeffFieldAdjoin ((IntermediateField.mem_extendScalars _).1 hc))
      · rw [IntermediateField.adjoin_le_iff]
        intro t ht
        exact (IntermediateField.mem_extendScalars _).2 (mem_coeffFieldAdjoin_of_mem ht)
  rw [heq]
  infer_instance

end Kap

section AlgInd

variable {k E : Type u} [Field k] [Field E] [Algebra k E] {κ : IntermediateField k E} {T : Finset E}
  {W : Type} {x : W → E}

theorem algebraicIndependent_coeffFieldAdjoin (hT : ∀ t ∈ T, ∃ N : ℕ, 0 < N ∧ t ^ N ∈ κ) (hx : AlgebraicIndependent κ x) :
    AlgebraicIndependent (coeffFieldAdjoin κ T) x := by
  haveI := finiteDimensional_adjoin_adjoinedSet hT
  haveI : Algebra.IsAlgebraic κ (IntermediateField.adjoin κ (T : Set E)) := Algebra.IsAlgebraic.of_finite _ _
  exact hx.extendScalars (IntermediateField.adjoin κ (T : Set E))

end AlgInd

section Val

variable {k E : Type u} [Field k] [Field E] [Algebra k E] {κ : IntermediateField k E} {T : Finset E}
  (V : ValuationSubring E)

theorem mem_valuationSubring_of_isIntegral (hκV : ∀ c ∈ κ, c ∈ V) {c : E} (hc : IsIntegral κ c) : c ∈ V := by
  refine Foliation.Curves.LocalToGlobal.mem_of_isRoot_of_monic_of_coeff_mem V ((minpoly κ c).map (algebraMap κ E)) ((minpoly.monic hc).map _) (fun i => ?_) ?_
  · rw [Polynomial.coeff_map]; exact hκV _ ((minpoly κ c).coeff i).2
  · rw [Polynomial.IsRoot, Polynomial.eval_map_algebraMap]; exact minpoly.aeval κ c

theorem valuation_eq_one_of_mem_coeffFieldAdjoin (hT : ∀ t ∈ T, ∃ N : ℕ, 0 < N ∧ t ^ N ∈ κ) (hκV : ∀ c ∈ κ, c ∈ V) :
    ∀ c ∈ coeffFieldAdjoin κ T, c ≠ 0 → V.valuation c = 1 := by
  intro c hc hc0
  have h1 := mem_valuationSubring_of_isIntegral V hκV (isIntegral_of_mem_coeffFieldAdjoin hT hc)
  have hc' : c⁻¹ ∈ coeffFieldAdjoin κ T := (coeffFieldAdjoin κ T).inv_mem hc
  have h2 := mem_valuationSubring_of_isIntegral V hκV (isIntegral_of_mem_coeffFieldAdjoin hT hc')
  refine Foliation.Curves.LocalToGlobal.valueGroup_eq_one_of_mul_eq_one V ((V.valuation_le_one_iff _).2 h1) ((V.valuation_le_one_iff _).2 h2) ?_
  rw [← map_mul, mul_inv_cancel₀ hc0, map_one]

end Val

end Foliation.AllRanks.Local.Slicing
