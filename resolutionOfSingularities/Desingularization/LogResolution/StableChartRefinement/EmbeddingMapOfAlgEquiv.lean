import Desingularization.LogResolution.StableChartRefinement.HenselizationOverGaussTuple
open Set MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.PushedFamilies
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {κg : Subfield Ω} [Desingularization.LogResolution.IsPerfectPrimeField k] [CompleteSpace Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

theorem map_embedding_eq_of_toAlgEquiv_apply (Y : PushedValuation X) (hY : PushedHasSmallerCorank Y) (hg1 : IsGaussTuple (normValuation Ω) Y.Q.fieldRange.val (Fin.append a Y.c) 1)
    (hga : IsGaussTuple (normValuation Ω) K.val a 1) (t : Fin n) (S : Subalgebra k Ω)
    (hS : (S : Set Ω) = localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin X.C₂ a)) (hSinv : ∀ f ∈ S, normValuation Ω f = 1 → f⁻¹ ∈ S)
    (π : S →ₐ[k] Ω) (hπ : IsPointOfImage Y S π) (Qa : adjoinTuple K a →ₐ[k] Ω)
    (hQK : ∀ f : K, Qa (IntermediateField.inclusion le_sup_left f) = imageOnBase Y f) (hQa_a : ∀ i, Qa ⟨a i, apply_mem_adjoinTuple i⟩ = a i)
    (hQa : ∀ q : MvPolynomial (Fin N) K, Qa (evalTupleHom le_sup_left apply_mem_adjoinTuple q) = eval₂ (imageOnBase Y : K →+* Ω) a q)
    (σ₁ : adjoinTuple K a →ₐ[k] Ω) (hσR : ∀ z : firstChartRingAdjoin X, σ₁ ⟨z, mem_adjoinTuple_of_mem_firstChartRingAdjoin X z z.2⟩ = pointCompAutomorphism X t S hS π z)
    (g₁ : Ω ≃ₐ[k] Ω) (hg₁ : ∀ x, g₁ (Qa x) = σ₁ x) :
    ∀ (Qa' : adjoinTuple (adjoinTuple K ![Y.u]) a →ₐ[k] Ω),
      (∀ (f : adjoinTuple K ![Y.u]) (f' : adjoinTuple (adjoinTuple K ![Y.u]) a), (f : Ω) = f' → Qa' f' = Y.Q f) →
      (∀ i (f' : adjoinTuple (adjoinTuple K ![Y.u]) a), (f' : Ω) = a i → Qa' f' = a i) →
      ∀ (f : adjoinTuple K ![Y.u]) (h : adjoinTuple (adjoinTuple K ![Y.u]) a), (f : Ω) ∈ K → (FF t).g f = h → g₁ (Y.Q f) = Qa' h := by
  intro Qa' hQ1 hQ2 f h hfK hfh
  have hle : adjoinTuple K a ≤ adjoinTuple (adjoinTuple K ![Y.u]) a := sup_le (le_sup_left.trans le_sup_left) le_sup_right
  have hQQ : Qa'.comp (IntermediateField.inclusion hle) = Qa := by
    refine algHom_ext_of_eq_on_tuple (le_sup_left : K ≤ adjoinTuple K a) apply_mem_adjoinTuple le_rfl (fun x => ?_) (fun i => ?_)
    · rw [AlgHom.comp_apply, hQK]
      exact hQ1 (IntermediateField.inclusion le_sup_left x) _ rfl
    · rw [AlgHom.comp_apply, hQa_a]
      exact hQ2 i _ rfl
  have hu : IsGaussTuple (normValuation Ω) (adjoinTuple K a).val ![Y.u] ![Y.ru] := by
    have := Desingularization.LogResolution.AdditiveWords.GaussTupleAppend.isGaussTuple_comp_of_injective Y.gauss (Fin.castAdd_injective 1 (X.e + X.e))
    simp only [Function.comp_def, Fin.append_left] at this
    exact this
  have hh : (h : Ω) ∈ Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg (normValuation Ω) (adjoinTuple K a) := by
    rw [← hfh, ← (FF t).hens_eq]
    exact ⟨f, RelativeHenselization.mem_henselizationOver_of_mem ((le_sup_left : K ≤ adjoinTuple K a) hfK), rfl⟩
  have hz : (h : Ω) ∈ adjoinTuple K a ⊔ adjoin k (range ![Y.u]) :=
    (sup_le (sup_le (le_sup_left.trans le_sup_left) le_sup_right) (le_sup_right.trans le_sup_left) :
      adjoinTuple (adjoinTuple K ![Y.u]) a ≤ adjoinTuple K a ⊔ adjoin k (range ![Y.u])) h.2
  have hKa : (h : Ω) ∈ adjoinTuple K a := mem_of_mem_henselizationOver_of_isGaussTuple Y.ru_pos hu hz hh
  have e2 : Qa' h = Qa ⟨h, hKa⟩ := by rw [← hQQ]; rfl
  have e1 : Y.Q f = Qa (IntermediateField.inclusion le_sup_left (⟨f, hfK⟩ : K)) := by
    rw [hQK]; exact congrArg Y.Q (Subtype.ext rfl)
  rw [e1, hg₁, e2]
  have hfa : (f : Ω) ∈ adjoinTuple K a := (le_sup_left : K ≤ adjoinTuple K a) hfK
  obtain ⟨y, hy, z, hzR, hz0, hfyz⟩ := exists_eq_div_of_mem_firstChartRingAdjoin X f hfa
  have ex0 : IntermediateField.inclusion le_sup_left (⟨f, hfK⟩ : K) = (⟨f, hfa⟩ : adjoinTuple K a) := rfl
  have ex1 : (⟨f, hfa⟩ : adjoinTuple K a) * ⟨z, mem_adjoinTuple_of_mem_firstChartRingAdjoin X z hzR⟩ = ⟨y, mem_adjoinTuple_of_mem_firstChartRingAdjoin X y hy⟩ := Subtype.ext (by
    rw [IntermediateField.coe_mul]; show (f : Ω) * z = y; rw [hfyz, div_mul_cancel₀ _ hz0])
  rw [ex0]
  have hσy : σ₁ ⟨y, mem_adjoinTuple_of_mem_firstChartRingAdjoin X y hy⟩ = π ⟨(FF t).g y, toAlgEquiv_mem_of_mem_firstChartRingAdjoin X t S hS y hy⟩ := hσR ⟨y, hy⟩
  have hσz : σ₁ ⟨z, mem_adjoinTuple_of_mem_firstChartRingAdjoin X z hzR⟩ = π ⟨(FF t).g z, toAlgEquiv_mem_of_mem_firstChartRingAdjoin X t S hS z hzR⟩ := hσR ⟨z, hzR⟩
  have E1 : σ₁ ⟨f, hfa⟩ * π ⟨(FF t).g z, toAlgEquiv_mem_of_mem_firstChartRingAdjoin X t S hS z hzR⟩ = π ⟨(FF t).g y, toAlgEquiv_mem_of_mem_firstChartRingAdjoin X t S hS y hy⟩ := by
    rw [← hσz, ← hσy, ← map_mul, ex1]
  obtain ⟨P, hP, Q', hQ', hQ0, hPQ⟩ := exists_eq_div_of_mem_adjoinTuple a X.C₂ (h : Ω) hKa
  have hRS : ∀ z ∈ centerSubalgebraSupAdjoin X.C₂ a, z ∈ S := fun z hz => by
    rw [← SetLike.mem_coe, hS]; exact mem_localHenselization_of_mem_centerSubalgebraAdjoin X hz
  have hPRa : P ∈ centerSubalgebraSupAdjoin X.C₂ a := ⟨P, hP, 1, one_mem _, by simp, by simp⟩
  have hQRa : Q' ∈ centerSubalgebraSupAdjoin X.C₂ a := ⟨Q', hQ', 1, one_mem _, by simp, by simp⟩
  have agP := apply_eq_of_isPointOfImage Y hY hg1 hga Qa hQK hQa_a hQa S hRS π hπ P hPRa
  have agQ := apply_eq_of_isPointOfImage Y hY hg1 hga Qa hQK hQa_a hQa S hRS π hπ Q' hQRa
  have eh1 : (⟨h, hKa⟩ : adjoinTuple K a) * ⟨Q', centerSubalgebraAdjoin_le_adjoinTuple X hQRa⟩ = ⟨P, centerSubalgebraAdjoin_le_adjoinTuple X hPRa⟩ := Subtype.ext (by
    rw [IntermediateField.coe_mul]; show (h : Ω) * Q' = P; rw [hPQ, div_mul_cancel₀ _ hQ0])
  have E2 : Qa ⟨h, hKa⟩ * π ⟨Q', hRS Q' hQRa⟩ = π ⟨P, hRS P hPRa⟩ := by
    rw [agQ, agP, ← map_mul, eh1]
  have hgz0 : (FF t).g z ≠ 0 := fun h0 => hz0 ((map_eq_zero_iff _ (FF t).g.injective).1 h0)
  have hhz : (h : Ω) * (FF t).g z = (FF t).g y := by
    rw [← hfh, hfyz, map_div₀, div_mul_cancel₀ _ hgz0]
  have heq : Q' * (FF t).g y = P * (FF t).g z := by
    rw [← hhz, hPQ]; field_simp
  have hS' : (⟨Q', hRS Q' hQRa⟩ : S) * ⟨(FF t).g y, toAlgEquiv_mem_of_mem_firstChartRingAdjoin X t S hS y hy⟩ =
      ⟨P, hRS P hPRa⟩ * ⟨(FF t).g z, toAlgEquiv_mem_of_mem_firstChartRingAdjoin X t S hS z hzR⟩ :=
    Subtype.ext (by rw [Subalgebra.coe_mul, Subalgebra.coe_mul]; exact heq)
  have E3 := congrArg π hS'
  rw [map_mul, map_mul] at E3
  have hπz : π ⟨(FF t).g z, toAlgEquiv_mem_of_mem_firstChartRingAdjoin X t S hS z hzR⟩ ≠ 0 := by
    rw [← hσz]; intro h0
    exact hz0 (congrArg Subtype.val ((map_eq_zero_iff σ₁ (RingHom.injective (σ₁ : adjoinTuple K a →+* Ω))).1 h0))
  have hπQ : π ⟨Q', hRS Q' hQRa⟩ ≠ 0 := by
    rw [agQ]; intro h0
    exact hQ0 (congrArg Subtype.val ((map_eq_zero_iff Qa (RingHom.injective (Qa : adjoinTuple K a →+* Ω))).1 h0))
  have key : (σ₁ ⟨f, hfa⟩ - Qa ⟨h, hKa⟩) * (π ⟨(FF t).g z, toAlgEquiv_mem_of_mem_firstChartRingAdjoin X t S hS z hzR⟩ * π ⟨Q', hRS Q' hQRa⟩) = 0 := by
    linear_combination π ⟨Q', hRS Q' hQRa⟩ * E1 - π ⟨(FF t).g z, toAlgEquiv_mem_of_mem_firstChartRingAdjoin X t S hS z hzR⟩ * E2 + E3
  rcases mul_eq_zero.1 key with h0 | h0
  · exact sub_eq_zero.1 h0
  · exact absurd h0 (mul_ne_zero hπz hπQ)

end
end Desingularization.LogResolution.PushedBall.PushedFamilies
