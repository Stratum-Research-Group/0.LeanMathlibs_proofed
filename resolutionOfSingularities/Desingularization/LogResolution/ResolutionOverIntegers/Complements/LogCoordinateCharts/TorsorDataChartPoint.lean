import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.PolynomialFractionRing
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.PolynomialFractionRing
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RadiusTorsor Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.GaussNorm Polynomial
universe u

section
variable {k L' : Type u} [CommRing k] [Field L'] [Algebra k L']

theorem not_isUnitIn_add {W : Subalgebra k L'} (hW : IsLocalSubalgebra W) {a b : L'} (ha : a ∈ W) (hb : b ∈ W)
    (hna : ¬ IsUnitIn W a) (hnb : ¬ IsUnitIn W b) : ¬ IsUnitIn W (a + b) := by
  intro hu
  have hx : a * (a + b)⁻¹ ∈ W := mul_mem ha hu.2.2
  rcases hW _ hx with h | h
  · apply hna
    have e : a = a * (a + b)⁻¹ * (a + b) := by field_simp [hu.2.1]
    rw [e]; exact isUnitIn_mul h hu
  · apply hnb
    have e : b = (1 - a * (a + b)⁻¹) * (a + b) := by field_simp [hu.2.1]; ring
    rw [e]; exact isUnitIn_mul h hu

theorem not_isUnitIn_mul {W : Subalgebra k L'} {a b : L'} (ha : a ∈ W) (hb : b ∈ W) (hna : ¬ IsUnitIn W a) :
    ¬ IsUnitIn W (a * b) := by
  intro h
  apply hna
  have hb0 : b ≠ 0 := right_ne_zero_of_mul h.2.1
  have ha0 : a ≠ 0 := left_ne_zero_of_mul h.2.1
  refine ⟨ha, ha0, ?_⟩
  have e : a⁻¹ = b * (a * b)⁻¹ := by field_simp
  rw [e]; exact mul_mem hb h.2.2

theorem not_isUnitIn_zero (W : Subalgebra k L') : ¬ IsUnitIn W 0 := fun h => h.2.1 rfl
end

variable {k K K' L' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra K K'] [Algebra k K']
  [IsScalarTower k K K'] [Field L'] [Algebra k L']

section
variable {w : LocalSeminorm k K} {T : K'} {ψ : (w.R)[X] →+* L'} {W : Subalgebra k L'}

theorem exists_isUnitIn_coeff_of_isUnitIn (hψ : ∀ P, ψ P ∈ W) (hW : IsLocalSubalgebra W) (hnon : ∀ a : w.R, ¬ IsUnitIn w.R (a : K) → ¬ IsUnitIn W (ψ (C a)))
    {Q : (w.R)[X]} (hQ : IsUnitIn W (ψ Q)) : ∃ i, IsUnitIn w.R (Q.coeff i : K) := by
  by_contra hn
  push Not at hn
  have e : ψ Q = ∑ i ∈ Finset.range (Q.natDegree + 1), ψ (C (Q.coeff i) * X ^ i) := by
    conv_lhs => rw [Q.as_sum_range_C_mul_X_pow]
    rw [map_sum]
  have key : ∀ s : Finset ℕ, ¬ IsUnitIn W (∑ i ∈ s, ψ (C (Q.coeff i) * X ^ i)) ∧ (∑ i ∈ s, ψ (C (Q.coeff i) * X ^ i)) ∈ W := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact ⟨not_isUnitIn_zero W, zero_mem _⟩
    | insert a s has ih =>
      rw [Finset.sum_insert has]
      have h1 : ψ (C (Q.coeff a) * X ^ a) ∈ W := hψ _
      have h2 : ¬ IsUnitIn W (ψ (C (Q.coeff a) * X ^ a)) := by
        rw [map_mul]; exact not_isUnitIn_mul (hψ _) (hψ _) (hnon _ (hn a))
      exact ⟨not_isUnitIn_add hW h1 ih.2 h2 ih.1, add_mem h1 ih.2⟩
  rw [e] at hQ
  exact (key _).1 hQ

theorem algebraMap_mem_polynomialFractionRing_iff {hT : Transcendental K T} (hψ : ∀ P, ψ P ∈ W) (hW : IsLocalSubalgebra W)
    (hnon : ∀ a : w.R, ¬ IsUnitIn w.R (a : K) → ¬ IsUnitIn W (ψ (C a))) (a : K) :
    algebraMap K K' a ∈ polynomialFractionRing w T ψ W hT ↔ a ∈ w.R := by
  constructor
  · rintro ⟨P, Q, hQ, he⟩
    rw [eq_div_iff (evalAtT_ne_zero hT hQ), eval_eq_aeval, eval_eq_aeval] at he
    have he' : aeval T (C a * Q.map (algebraMap w.R K)) = aeval T (P.map (algebraMap w.R K)) := by
      rw [map_mul, aeval_C]; exact he
    have h := (transcendental_iff_injective.1 hT) he'
    obtain ⟨i, hU⟩ := exists_isUnitIn_coeff_of_isUnitIn hψ hW hnon hQ
    have hc := congrArg (fun p => Polynomial.coeff p i) h
    simp only [coeff_C_mul, coeff_map] at hc
    obtain ⟨-, hq0, hqinv⟩ := hU
    have : a = (P.coeff i : K) * (Q.coeff i : K)⁻¹ := by
      have hc' : a * (Q.coeff i : K) = (P.coeff i : K) := hc
      rw [← hc']; field_simp
    rw [this]; exact mul_mem (P.coeff i).2 hqinv
  · intro ha; exact algebraMap_mem_polynomialFractionRing ha

theorem polynomialFractionRing_mem_spec_radiusTorsorChart (hb : ChartAxioms k) [FaithfulSMul k K] [FaithfulSMul k K'] {hT : Transcendental K T} [IsLocalRing w.R]
    [IsIntegrallyClosed w.R] [IsFractionRing w.R K] (hTK : IntermediateField.adjoin K {T} = ⊤)
    (hψ : ∀ P, ψ P ∈ W) (hW : IsLocalSubalgebra W) (hTX : IsUnitIn W (ψ X)) {A : Subalgebra k K} {m₁ m₂ : K} {r : ℕ}
    (hr : 0 < r) (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0) (hAw : A ≤ w.R)
    (hAO : ∀ x ∈ w.R, ∃ a ∈ A, ∃ b ∈ A, IsUnitIn w.R b ∧ x = a / b) (h12 : m₁ / m₂ ∈ A) (h21 : m₂ / m₁ ∈ w.R) :
    polynomialFractionRing w T ψ W hT ∈ spec (radiusTorsorChart A m₁ m₂ r T) := by
  have hTA' : T ∈ radiusTorsorChart A m₁ m₂ r T := by
    rw [← normalization_laurentAdjoinWithVariable hm₁ hm₂ hr h12]
    exact le_normalization _ (Algebra.subset_adjoin (Or.inr (Or.inr (Or.inr rfl))))
  have hAA' : ∀ a ∈ A, algebraMap K K' a ∈ radiusTorsorChart A m₁ m₂ r T :=
    fun a ha => mapToExtensionField_le_radiusTorsorChart A m₁ m₂ r T ⟨a, ha, rfl⟩
  have hle : radiusTorsorChart A m₁ m₂ r T ≤ polynomialFractionRing w T ψ W hT := by
    apply normalization_le_of_le _ (mem_polynomialFractionRing_of_isIntegral hTK)
    apply Algebra.adjoin_le
    intro x hx
    rcases hx with hx | hx
    · obtain ⟨a, ha, rfl⟩ := hx
      exact algebraMap_mem_polynomialFractionRing (hAw ha)
    · rcases hx with rfl | hx
      · exact mul_mem (algebraMap_mem_polynomialFractionRing h21) (pow_mem T_mem_polynomialFractionRing r)
      · rw [Set.mem_singleton_iff.1 hx, mul_inv, ← map_inv₀, inv_div, ← inv_pow]
        exact mul_mem (algebraMap_mem_polynomialFractionRing (hAw h12)) (pow_mem (T_inv_mem_polynomialFractionRing hTX) r)
  refine hb.spec_iff.2 ⟨isLocalSubalgebra_polynomialFractionRing hψ hW, hle, ?_⟩
  rintro x ⟨P, Q, hQ, rfl⟩
  obtain ⟨sP, hsP, huP, hP⟩ := exists_isUnitIn_mul_evalAtT_mem (w := w) (T := T) hAO hAA' hTA' P
  obtain ⟨sQ, hsQ, huQ, hQ'⟩ := exists_isUnitIn_mul_evalAtT_mem (w := w) (T := T) hAO hAA' hTA' Q
  have hU : ∀ s, IsUnitIn w.R s → IsUnitIn (polynomialFractionRing w T ψ W hT) (algebraMap K K' s) := fun s hs =>
    ⟨algebraMap_mem_polynomialFractionRing hs.1, (_root_.map_ne_zero _).2 hs.2.1, by rw [← map_inv₀]; exact algebraMap_mem_polynomialFractionRing hs.2.2⟩
  have hUQ : IsUnitIn (polynomialFractionRing w T ψ W hT) (evalAtT w T Q) := isUnitIn_evalAtT hQ
  refine ⟨algebraMap K K' sQ * (algebraMap K K' sP * evalAtT w T P), mul_mem (hAA' _ hsQ) hP,
    algebraMap K K' sP * (algebraMap K K' sQ * evalAtT w T Q), mul_mem (hAA' _ hsP) hQ',
    isUnitIn_mul (hU sP huP) (isUnitIn_mul (hU sQ huQ) hUQ), ?_⟩
  have h1 : algebraMap K K' sP ≠ 0 := (hU sP huP).2.1
  have h2 : algebraMap K K' sQ ≠ 0 := (hU sQ huQ).2.1
  have h3 : evalAtT w T Q ≠ 0 := hUQ.2.1
  field_simp

end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem exists_torsorData_mem_spec (hb : ChartAxioms k) (hgr : GradingProperties k) {j : ℕ} {F : EquivariantBoundaryVariety k K j} {V' : PointSpace k K} {Nn Dd : IdealSheaf k K}
    (hInv : F.G.IsCoveredByHomogeneousCharts V') (hTH : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.RadiusTorsorHypotheses F V' Nn Dd) {R : Subalgebra k K} (hRV : R ∈ V') :
    ∃ A m₁ m₂, IsRadiusTorsorChartData F.G V' Nn Dd A m₁ m₂ ∧ R ∈ spec A := by
  obtain ⟨-, -, hNinv, hDinv, hND, hMono⟩ := hTH
  obtain ⟨A₀, hA₀, hA₀i, hRA₀, hA₀V⟩ := hInv R hRV
  obtain ⟨⟨m, hm, hN⟩, ⟨m', hm', hD'⟩⟩ := hMono R hRV
  obtain ⟨s₁, f₁, hs₁A, hs₁h, hf₁A, hf₁h, hf₁U, hgen₁⟩ := exists_homogeneous_generator_of_spanIn_eq hb hgr hNinv hA₀ hA₀i hA₀V hRA₀ hm.2.1 hN
  have hc₁ := hb.away_chart hA₀ hf₁A hf₁U.2.1
  set A₁ := away A₀ f₁
  have hA₁V : spec A₁ ⊆ V' := fun R'' h => hA₀V (by rw [hc₁.2] at h; exact h.1)
  have hRA₁ : R ∈ spec A₁ := by rw [hc₁.2]; exact ⟨hRA₀, hf₁U⟩
  have hA₁i : F.G.IsHomogeneous A₁ := isHomogeneous_away hgr hA₀i hf₁h
  obtain ⟨s₂, f₂, hs₂A, hs₂h, hf₂A, hf₂h, hf₂U, hgen₂⟩ := exists_homogeneous_generator_of_spanIn_eq hb hgr hDinv hc₁.1 hA₁i hA₁V hRA₁ hm'.2.1 hD'
  have hc₂ := hb.away_chart hc₁.1 hf₂A hf₂U.2.1
  set A₂ := away A₁ f₂
  have hsub : ∀ R'' ∈ spec A₂, R'' ∈ spec A₁ := fun R'' h => by rw [hc₂.2] at h; exact h.1
  have hRA₂ : R ∈ spec A₂ := by rw [hc₂.2]; exact ⟨hRA₁, hf₂U⟩
  have hA₂i : F.G.IsHomogeneous A₂ := isHomogeneous_away hgr hA₁i hf₂h
  have hs₁A₂ : s₁ ∈ A₂ := le_away _ _ (le_away _ _ hs₁A)
  have hs₂A₂ : s₂ ∈ A₂ := le_away _ _ hs₂A
  exact ⟨A₂, s₁, s₂, ⟨hc₂.1, hA₂i, fun R'' h => hA₁V (hsub R'' h), hs₁A₂, hs₂A₂, hs₁h, hs₂h,
    fun R'' h => ⟨hgen₁ R'' (hsub R'' h), hgen₂ R'' h⟩⟩, hRA₂⟩

end
end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.PolynomialFractionRing
