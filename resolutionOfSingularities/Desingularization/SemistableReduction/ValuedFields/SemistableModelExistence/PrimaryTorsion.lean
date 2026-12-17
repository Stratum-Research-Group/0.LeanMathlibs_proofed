import Desingularization.SemistableReduction.ValuedFields.SemistableModelExistence.RootAdjunctionCenter
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.ChartExpansion.ChartReduction
open Desingularization.SemistableReduction.RegularModels.LocalUniformization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem isIntegral_adjoin (F : IntermediateField k Ω) (T : Set Ω) (hT : ∀ t ∈ T, IsIntegral F t) :
    ∀ a ∈ IntermediateField.adjoin k T, IsIntegral F a := by
  intro a ha
  have hle : IntermediateField.adjoin k T ≤ (algebraicClosure F Ω).restrictScalars k :=
    IntermediateField.adjoin_le_iff.2 fun t ht => (mem_algebraicClosure_iff' (F := F)).2 (hT t ht)
  exact (mem_algebraicClosure_iff' (F := F)).1 (hle ha)

theorem coeff_specialization_mem {ι : Type} (G : (MvPolynomial (Option ι) (valuationRing k w))[X]) (t : Option ι → Ω) (i : ℕ) :
    (specialization G t).coeff i ∈ Algebra.adjoin (valuationRing k w) (Set.range t) := by
  rw [specialization, coeff_map, Algebra.adjoin_range_eq_range_aeval]
  exact ⟨_, rfl⟩

theorem isIntegral_root (F : IntermediateField k Ω) {ι : Type} (G : (MvPolynomial (Option ι) (valuationRing k w))[X])
    (t : Option ι → Ω) (hG : G.Monic) (ht : ∀ i, t i ∈ F) {θ : Ω}
    (hθ : (specialization G t).eval θ = 0) : IsIntegral F θ := by
  have hm : (specialization G t).Monic := hG.map _
  have hle : Algebra.adjoin (valuationRing k w) (Set.range t) ≤ F.toSubalgebra.restrictScalars (valuationRing k w) :=
    Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact ht i)
  exact Desingularization.SemistableReduction.RegularModels.ChartExpansion.PotentialDecrease.isIntegral_root hm.ne_zero (fun i => hle (coeff_specialization_mem G t i))
    ((mem_roots hm.ne_zero).2 hθ)

theorem exists_monic_lift {ι : Type} (t : Option ι → Ω) (G : Polynomial Ω) (hG : G.Monic)
    (hc : ∀ i, G.coeff i ∈ Algebra.adjoin (valuationRing k w) (Set.range t)) :
    ∃ Gt : (MvPolynomial (Option ι) (valuationRing k w))[X], Gt.Monic ∧ specialization Gt t = G := by
  classical
  have hc' : ∀ i, ∃ P : MvPolynomial (Option ι) (valuationRing k w), MvPolynomial.aeval t P = G.coeff i := by
    intro i
    have h := hc i
    rw [Algebra.adjoin_range_eq_range_aeval] at h
    obtain ⟨P, hP⟩ := h
    exact ⟨P, hP⟩
  choose P hP using hc'
  refine ⟨X ^ G.natDegree + ∑ i ∈ Finset.range G.natDegree, Polynomial.C (P i) * X ^ i, ?_, ?_⟩
  · apply monic_X_pow_add
    refine (degree_sum_le _ _).trans_lt ?_
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
    intro i hi
    exact (degree_C_mul_X_pow_le i _).trans_lt (WithBot.coe_lt_coe.2 (Finset.mem_range.1 hi))
  · simp only [specialization, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum,
      Polynomial.map_mul, Polynomial.map_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hP]
    exact hG.as_sum.symm

theorem zpow_sub_mem {R : Subalgebra (valuationRing k w) Ω} {f : Ω} (hf : f ∈ R) (hf' : f⁻¹ ∈ R) (n : ℤ) : f ^ n ∈ R := by
  rcases n with n | n
  · rw [Int.ofNat_eq_natCast, zpow_natCast]; exact pow_mem hf n
  · rw [zpow_negSucc, ← inv_pow]; exact pow_mem hf' _

theorem torsion_le_one {r : ℕ} {ζ x0' : Ω} {x' : Fin r → Ω} (hζ : w ζ = 1) (hx0 : w x0' ≤ 1)
    (hx : ∀ i, w (x' i) < 1) : ∀ f ∈ ZeroTypeCondition (k := k) w x0' x' ζ, w f ≤ 1 := by
  refine ValuationSubringAdjoin.adjoin_le_one ?_
  rintro z (rfl | rfl | rfl | ⟨i, rfl⟩)
  · exact hζ.le
  · rw [map_inv₀, hζ, inv_one]
  · exact hx0
  · exact (hx i).le

theorem rootOfUnity_mem {r : ℕ} (ζ x0' : Ω) (x' : Fin r → Ω) : ζ ∈ ZeroTypeCondition (k := k) w x0' x' ζ :=
  Algebra.subset_adjoin (Set.mem_insert _ _)

theorem rootOfUnity_inv_mem {r : ℕ} (ζ x0' : Ω) (x' : Fin r → Ω) : ζ⁻¹ ∈ ZeroTypeCondition (k := k) w x0' x' ζ :=
  Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert _ _))

theorem pPrimaryPart_le_torsion {r : ℕ} (ζ x0' : Ω) (x' : Fin r → Ω) : PositiveTypeCondition (k := k) w x0' x' ≤ ZeroTypeCondition (k := k) w x0' x' ζ :=
  Algebra.adjoin_mono ((Set.subset_insert _ _).trans (Set.subset_insert _ _))

theorem pPrimaryPart_factor {r : ℕ} {ζ x0' z : Ω} {x' : Fin r → Ω} {ϖ γ : k} {α : Fin r → ℤ} {β : ℤ}
    (hz : z = algebraMap k Ω γ * Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial x' α * ζ ^ β)
    (hg : ∃ g ∈ PositiveTypeCondition (k := k) w x0' x', algebraMap k Ω γ * Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial x' α = algebraMap k Ω ϖ * g) :
    ∃ g ∈ ZeroTypeCondition (k := k) w x0' x' ζ, z = algebraMap k Ω ϖ * g := by
  obtain ⟨g, hg, hgeq⟩ := hg
  refine ⟨g * ζ ^ β, mul_mem (pPrimaryPart_le_torsion ζ x0' x' hg)
    (zpow_sub_mem (rootOfUnity_mem ζ x0' x') (rootOfUnity_inv_mem ζ x0' x') β), ?_⟩
  rw [hz, hgeq, mul_assoc]

end Desingularization.SemistableReduction.RegularModels.ChartExpansion.ChartReduction
