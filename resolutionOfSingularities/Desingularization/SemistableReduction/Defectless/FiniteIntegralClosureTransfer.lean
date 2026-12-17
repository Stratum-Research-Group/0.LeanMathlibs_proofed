import Desingularization.SemistableReduction.Defectless.GaussRingGalois

open scoped NNReal

universe u

namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero.NoDefectGalois

open Desingularization.SemistableReduction.LevelIdeals.GaussRingFiniteness Desingularization.SemistableReduction.LevelIdeals.GaussRingFiniteness.GaussValuation

def HasFiniteIntegralClosure {C : Type u} [Field C] (vC : Valuation C ℝ≥0) {K : Type u} [Field K] [Algebra C K] {n : ℕ}
    (t : Fin n → K) : Prop :=
  ∃ b : Finset K, ∀ x : K, IsIntegral (gaussRing vC t) x ↔ x ∈ Submodule.span (gaussRing vC t) (b : Set K)

section

variable {C : Type u} [Field C] (vC : Valuation C ℝ≥0) {K : Type u} [Field K] [Algebra C K] {M : Type u} [Field M]
  [Algebra C M] [Algebra K M] [IsScalarTower C K M] {n : ℕ} (t : Fin n → K)

theorem gaussRing_algebraMap_comp :
    gaussRing vC (algebraMap K M ∘ t) = (gaussRing vC t).map ((IsScalarTower.toAlgHom C K M).restrictScalars vC.integer) := by
  unfold gaussRing
  rw [AlgHom.map_adjoin, Set.image_union]
  congr 1
  congr 1
  · rw [← Set.range_comp]
    rfl
  · ext x
    constructor
    · rintro ⟨Q, hQ, rfl⟩
      refine ⟨(MvPolynomial.aeval t Q)⁻¹, ⟨Q, hQ, rfl⟩, ?_⟩
      show (IsScalarTower.toAlgHom C K M) (MvPolynomial.aeval t Q)⁻¹ = _
      rw [map_inv₀, MvPolynomial.comp_aeval_apply]
      rfl
    · rintro ⟨_, ⟨Q, hQ, rfl⟩, rfl⟩
      refine ⟨Q, hQ, ?_⟩
      show (IsScalarTower.toAlgHom C K M) (MvPolynomial.aeval t Q)⁻¹ = _
      rw [map_inv₀, MvPolynomial.comp_aeval_apply]
      rfl

variable {vC t}

theorem finiteIntegralClosure_of_algebraMap_comp (hn : ∀ m : ℕ, 0 < m → vC (m : C) = 1) [FiniteDimensional K M] (hM : HasFiniteIntegralClosure vC (algebraMap K M ∘ t)) : HasFiniteIntegralClosure vC t := by
  classical
  obtain ⟨bM, hbM⟩ := hM
  have hG := gaussRing_algebraMap_comp vC (M := M) t
  have hmem : ∀ a ∈ gaussRing vC t, algebraMap K M a ∈ gaussRing vC (algebraMap K M ∘ t) := fun a ha => by
    rw [hG]
    exact ⟨a, ha, rfl⟩
  have hlift : ∀ a ∈ gaussRing vC (algebraMap K M ∘ t), ∃ a' ∈ gaussRing vC t, algebraMap K M a' = a := fun a ha => by
    rw [hG] at ha
    obtain ⟨a', ha', rfl⟩ := ha
    exact ⟨a', ha', rfl⟩
  let ψ : gaussRing vC t →+* gaussRing vC (algebraMap K M ∘ t) :=
    RingHom.codRestrict ((algebraMap K M).comp (algebraMap (gaussRing vC t) K)) (gaussRing vC (algebraMap K M ∘ t))
      (fun a => hmem a a.2)
  have hd : 0 < Module.finrank K M := Module.finrank_pos
  have hd1 := hn _ hd
  have hdC : ((Module.finrank K M : ℕ) : C) ≠ 0 := fun h => by rw [h, map_zero] at hd1; exact zero_ne_one hd1
  have hdK : ((Module.finrank K M : ℕ) : K) ≠ 0 := by
    rw [← map_natCast (algebraMap C K)]
    exact (map_ne_zero _).2 hdC
  have hdinv : ((Module.finrank K M : ℕ) : K)⁻¹ ∈ gaussRing vC t := by
    rw [← map_natCast (algebraMap C K), ← map_inv₀]
    exact algebraMap_mem_gaussRing_of_valuation_le_one vC _ (by rw [map_inv₀, hd1, inv_one])
  have htr : ∀ x : K, ((Module.finrank K M : ℕ) : K)⁻¹ * Algebra.trace K M (algebraMap K M x) = x := by
    intro x
    rw [Algebra.trace_algebraMap, nsmul_eq_mul]
    field_simp
  let _ : Algebra (gaussRing vC t) (gaussRing vC (algebraMap K M ∘ t)) := ψ.toAlgebra
  have _ : IsScalarTower (gaussRing vC t) (gaussRing vC (algebraMap K M ∘ t)) M :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have _ : Algebra.IsIntegral (gaussRing vC t) (gaussRing vC (algebraMap K M ∘ t)) := by
    refine ⟨fun b => ?_⟩
    obtain ⟨a', ha', h⟩ := hlift b b.2
    have h1 : b = algebraMap (gaussRing vC t) (gaussRing vC (algebraMap K M ∘ t)) ⟨a', ha'⟩ := Subtype.ext h.symm
    rw [h1]
    exact isIntegral_algebraMap
  have hgen : ∀ y : M, IsIntegral (gaussRing vC (algebraMap K M ∘ t)) y →
      IsIntegral (gaussRing vC t) (((Module.finrank K M : ℕ) : K)⁻¹ * Algebra.trace K M y) := by
    intro y hy
    have h1 : IsIntegral (gaussRing vC t) y := isIntegral_trans y hy
    have h2 : IsIntegral (gaussRing vC t) (Algebra.trace K M y) := Algebra.isIntegral_trace h1
    have h3 : IsIntegral (gaussRing vC t) (((Module.finrank K M : ℕ) : K)⁻¹) :=
      isIntegral_algebraMap (R := gaussRing vC t) (A := K) (x := ⟨_, hdinv⟩)
    exact h3.mul h2
  refine ⟨bM.image (fun y => ((Module.finrank K M : ℕ) : K)⁻¹ * Algebra.trace K M y), fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · have h1 : IsIntegral (gaussRing vC (algebraMap K M ∘ t)) (algebraMap K M x) :=
      IsIntegral.map_of_comp_eq ψ (algebraMap K M) rfl hx
    obtain ⟨c, -, hc⟩ := Submodule.mem_span_finset.1 ((hbM _).1 h1)
    choose c' hc'O hc' using fun y => hlift (c y) (c y).2
    have h2 : x = ∑ y ∈ bM, (⟨c' y, hc'O y⟩ : gaussRing vC t) •
        (((Module.finrank K M : ℕ) : K)⁻¹ * Algebra.trace K M y) := by
      rw [← htr x, ← hc, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      have h3 : (c y • y : M) = c' y • y := by
        rw [Subalgebra.smul_def, Algebra.smul_def, Algebra.smul_def, ← hc' y]
        rfl
      rw [h3, map_smul, Subalgebra.smul_def, smul_eq_mul, smul_eq_mul]
      ring
    rw [h2]
    refine Submodule.sum_mem _ fun y hy => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    rw [Finset.coe_image]
    exact Set.mem_image_of_mem _ hy
  · have hle : Submodule.span (gaussRing vC t)
        (↑(bM.image (fun y => ((Module.finrank K M : ℕ) : K)⁻¹ * Algebra.trace K M y)) : Set K) ≤
        (_root_.integralClosure (gaussRing vC t) K).toSubmodule := by
      rw [Submodule.span_le, Finset.coe_image]
      rintro _ ⟨y, hy, rfl⟩
      exact hgen y ((hbM y).2 (Submodule.subset_span hy))
    exact hle hx

end

theorem exists_finiteDimensional_galois_extension {C : Type u} [Field C] {K : Type u} [Field K] [Algebra C K] {n : ℕ} (t : Fin n → K)
    [CharZero C] (ht : IsTranscendenceBasis C t) (hK : Algebra.EssFiniteType C K) :
    ∃ (M : Type u) (_ : Field M) (_ : Algebra C M) (_ : Algebra K M) (_ : IsScalarTower C K M)
      (_ : FiniteDimensional K M) (_ : FiniteDimensional (adjoinRange C (algebraMap K M ∘ t)) M),
      ∀ z : M, (∀ σ : M ≃ₐ[adjoinRange C (algebraMap K M ∘ t)] M, σ z = z) → z ∈ adjoinRange C (algebraMap K M ∘ t) := by
  classical
  have i1 : Algebra.IsAlgebraic (adjoinRange C t) K := ht.isAlgebraic_field
  have i2 : Algebra.EssFiniteType (adjoinRange C t) K := Algebra.EssFiniteType.of_comp C (adjoinRange C t) K
  have i3 : FiniteDimensional (adjoinRange C t) K := Algebra.finite_of_essFiniteType_of_isAlgebraic
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap C K).injective
  have : Algebra.IsAlgebraic (adjoinRange C t) (AlgebraicClosure K) := by
    set_option synthInstance.maxHeartbeats 400000 in
    exact Algebra.IsAlgebraic.trans (adjoinRange C t) K (AlgebraicClosure K)
  have : IsAlgClosure (adjoinRange C t) (AlgebraicClosure K) := ⟨inferInstance, inferInstance⟩
  have : Normal (adjoinRange C t) (AlgebraicClosure K) := IsAlgClosure.normal _ _
  let E := IntermediateField.normalClosure (adjoinRange C t) K (AlgebraicClosure K)
  have : IsGalois (adjoinRange C t) E := IsGalois.mk
  let _ : Algebra C E := ((algebraMap K E).comp (algebraMap C K)).toAlgebra
  have _ : IsScalarTower C K E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have _ : FiniteDimensional K E := Module.Finite.of_restrictScalars_finite (adjoinRange C t) K E
  have hAdjoinRangeMap : adjoinRange C (algebraMap K E ∘ t) = (adjoinRange C t).map (IsScalarTower.toAlgHom C K E) := by
    rw [IntermediateField.adjoin_map, ← Set.range_comp]
    rfl
  have hmap : ∀ x ∈ adjoinRange C t, algebraMap K E x ∈ adjoinRange C (algebraMap K E ∘ t) := fun x hx => by
    rw [hAdjoinRangeMap]
    exact ⟨x, hx, rfl⟩
  let e : adjoinRange C t →+* adjoinRange C (algebraMap K E ∘ t) :=
    RingHom.codRestrict ((algebraMap K E).comp (algebraMap (adjoinRange C t) K)) (adjoinRange C (algebraMap K E ∘ t))
      (fun x => hmap x x.2)
  let _ : Algebra (adjoinRange C t) (adjoinRange C (algebraMap K E ∘ t)) := e.toAlgebra
  have _ : IsScalarTower (adjoinRange C t) (adjoinRange C (algebraMap K E ∘ t)) E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have _ : FiniteDimensional (adjoinRange C (algebraMap K E ∘ t)) E :=
    Module.Finite.of_restrictScalars_finite (adjoinRange C t) (adjoinRange C (algebraMap K E ∘ t)) E
  refine ⟨E, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
  intro z hz
  have hz' : ∀ τ : E ≃ₐ[adjoinRange C t] E, τ z = z := by
    intro τ
    have hτ : ∀ w ∈ adjoinRange C (algebraMap K E ∘ t), τ w = w := by
      intro w hw
      rw [hAdjoinRangeMap] at hw
      obtain ⟨x, hx, rfl⟩ := hw
      exact τ.commutes ⟨x, hx⟩
    exact hz { τ with commutes' := fun r => hτ r r.2 }
  rw [← IsGalois.mem_bot_iff_fixed, IntermediateField.mem_bot] at hz'
  obtain ⟨w, rfl⟩ := hz'
  exact hmap w w.2

theorem noDefect_of_natCast {C : Type u} [Field C] (vC : Valuation C ℝ≥0) (hC : IsAlgClosed C)
    (hn : ∀ m : ℕ, 0 < m → vC (m : C) = 1) : GaussRingIntegralClosureFinite vC := by
  intro K _ _ n t ht hK
  have : CharZero C := charZero_of_inj_zero fun m hm => by
    by_contra h0
    have h1 := hn m (Nat.pos_of_ne_zero h0)
    rw [hm, map_zero] at h1
    exact zero_ne_one h1
  obtain ⟨M, _, _, _, _, _, _, hfix⟩ := exists_finiteDimensional_galois_extension t ht hK
  have ht' : AlgebraicIndependent C (algebraMap K M ∘ t) :=
    ht.1.map' (f := IsScalarTower.toAlgHom C K M) (algebraMap K M).injective
  exact finiteIntegralClosure_of_algebraMap_comp hn (exists_finset_isIntegral_iff_mem_span_of_galois vC hC hn ht' hfix)

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero.NoDefectGalois
