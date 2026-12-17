import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorLocalization
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LaurentAdjoin
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
theorem div_mem_and_div_mem_of_spanIn_eq {R : Subalgebra k K} {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) (h : spanIn R {a} = spanIn R {b}) :
    a / b ∈ R ∧ b / a ∈ R := by
  constructor
  · apply RadiusTorsor.div_mem_of_mem_spanIn hb
    rw [← h]
    exact RadiusTorsor.mem_spanIn_self R a
  · apply RadiusTorsor.div_mem_of_mem_spanIn ha
    rw [h]
    exact RadiusTorsor.mem_spanIn_self R b
end

section
variable {k : Type u} [CommRing k]

theorem mem_spec_radiusTorsorChart_of_comapBase_mem_spec (hb : ChartAxioms k) (hk : KrullDomainProperty k) (hnf : NormalizationFinite k) {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K]
    {j : ℕ} {F : EquivariantBoundaryVariety k K j} {W V' : PointSpace k K} {N D : IdealSheaf k K} {r : ℕ} (hH : RadiusTorsorHypotheses F W V' N D r)
    {K' : Type u} [Field K'] [Algebra K K'] [Algebra k K'] [IsScalarTower k K K'] {T : K'}
    (hT : Transcendental K T) (hTK : IntermediateField.adjoin K {T} = ⊤)
    {A otherChart : Subalgebra k K} {m₁ m₂ n₁ n₂ : K} (hD : IsRadiusTorsorChartData F.G V' N D A m₁ m₂) (hD0 : IsRadiusTorsorChartData F.G V' N D otherChart n₁ n₂)
    {R' : Subalgebra k K'} (hR' : R' ∈ spec (radiusTorsorChart A m₁ m₂ r T)) (hR0 : comapBase R' ∈ spec otherChart) :
    R' ∈ spec (radiusTorsorChart otherChart n₁ n₂ r T) := by
  have : FaithfulSMul k K' := RadiusTorsor.faithfulSMul_of_faithfulSMul (k := k) (K := K) (K' := K')
  obtain ⟨-, -, -, -, hr, -, -, -, -, hND, hMono⟩ := id hH
  obtain ⟨h₁, h₂, -, -⟩ := RadiusTorsor.ne_zero_and_div_mem_of_isRadiusTorsorChartData hMono hND hD (hb.top hD.1.2.1)
  obtain ⟨g₁, g₂, -, -⟩ := RadiusTorsor.ne_zero_and_div_mem_of_isRadiusTorsorChartData hMono hND hD0 (hb.top hD0.1.2.1)
  have hq : m₁ / m₂ ∈ A := hb.mem_local.2 (fun R hR => (RadiusTorsor.ne_zero_and_div_mem_of_isRadiusTorsorChartData hMono hND hD hR).2.2.1)
  have hq0 : n₁ / n₂ ∈ otherChart := hb.mem_local.2 (fun R hR => (RadiusTorsor.ne_zero_and_div_mem_of_isRadiusTorsorChartData hMono hND hD0 hR).2.2.1)
  have hBc := RadiusTorsor.isNormalAffineChart_radiusTorsorChart hnf hD.1 h₁ h₂ hr hq hTK (T := T)
  have hB0c := RadiusTorsor.isNormalAffineChart_radiusTorsorChart hnf hD0.1 g₁ g₂ hr hq0 hTK (T := T)
  have hRA : comapBase R' ∈ spec A :=
    comapBase_mem_spec_of_mem_spec_normalization hb hk hD.1 (u := radiusTorsorUnit m₁ m₂ r T) (RadiusTorsor.transcendental_radiusTorsorUnit h₁ h₂ hr hT) hR'
  obtain ⟨hN, hDd⟩ := hD.2.2.2.2.2.2.2 _ hRA
  obtain ⟨hN0, hD0d⟩ := hD0.2.2.2.2.2.2.2 _ hR0
  obtain ⟨e1, e1'⟩ := div_mem_and_div_mem_of_spanIn_eq h₁ g₁ (hN.symm.trans hN0)
  obtain ⟨e2, e2'⟩ := div_mem_and_div_mem_of_spanIn_eq h₂ g₂ (hDd.symm.trans hD0d)
  obtain ⟨SA, hSA⟩ := hD.1.1
  have hAR : A ≤ comapBase R' := RadiusTorsor.le_of_mem_spec hRA
  have hT0f : ({m₁ / n₁, n₁ / m₁, m₂ / n₂, n₂ / m₂} ∪ (SA : Set K)).Finite :=
    (Set.toFinite _).union SA.finite_toSet
  have hT0R : ({m₁ / n₁, n₁ / m₁, m₂ / n₂, n₂ / m₂} ∪ (SA : Set K)) ⊆ (comapBase R' : Subalgebra k K) := by
    rintro x (hx | hx)
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    · exact hAR (hSA ▸ Algebra.subset_adjoin hx)
  obtain ⟨f, hfA0, hfU, hT0a⟩ := hb.spread hR0 hT0f hT0R
  have hf0 : f ≠ 0 := hfU.2.1
  have hιf : algebraMap K K' f ∈ radiusTorsorChart otherChart n₁ n₂ r T :=
    RadiusTorsor.mapToExtensionField_le_radiusTorsorChart otherChart n₁ n₂ r T ⟨f, hfA0, rfl⟩
  have hιf0 : algebraMap K K' f ≠ 0 := (_root_.map_ne_zero _).2 hf0
  obtain ⟨hCc, hCspec⟩ := hb.away_chart hB0c hιf hιf0
  have hup : ∀ y ∈ away otherChart f, algebraMap K K' y ∈ away (radiusTorsorChart otherChart n₁ n₂ r T) (algebraMap K K' f) := by
    intro y hy
    obtain ⟨n, hn⟩ := (hb.mem_away hfA0 hf0).1 hy
    refine (hb.mem_away hιf hιf0).2 ⟨n, ?_⟩
    rw [← map_pow, ← map_mul]
    exact RadiusTorsor.mapToExtensionField_le_radiusTorsorChart otherChart n₁ n₂ r T ⟨_, hn, rfl⟩
  have hB0C : radiusTorsorChart otherChart n₁ n₂ r T ≤ away (radiusTorsorChart otherChart n₁ n₂ r T) (algebraMap K K' f) :=
    fun _ hx => Algebra.subset_adjoin (Or.inl hx)
  have hin : ∀ y ∈ ({m₁ / n₁, n₁ / m₁, m₂ / n₂, n₂ / m₂} : Set K), y ∈ away otherChart f :=
    fun y hy => hT0a (Or.inl hy)
  have hu : radiusTorsorUnit m₁ m₂ r T ∈ away (radiusTorsorChart otherChart n₁ n₂ r T) (algebraMap K K' f) := by
    rw [RadiusTorsor.radiusTorsorUnit_eq_mul_algebraMap g₁ g₂ h₁]
    exact mul_mem (hB0C (RadiusTorsor.radiusTorsorUnit_mem_and_inv_mem_chart otherChart n₁ n₂ r T).1)
      (hup _ (mul_mem (hin _ (by simp)) (hin _ (by simp))))
  have hui : (radiusTorsorUnit m₁ m₂ r T)⁻¹ ∈ away (radiusTorsorChart otherChart n₁ n₂ r T) (algebraMap K K' f) := by
    rw [RadiusTorsor.radiusTorsorUnit_eq_mul_algebraMap g₁ g₂ h₁, mul_inv, ← map_inv₀, mul_inv, inv_div, inv_div]
    exact mul_mem (hB0C (RadiusTorsor.radiusTorsorUnit_mem_and_inv_mem_chart otherChart n₁ n₂ r T).2)
      (hup _ (mul_mem (hin _ (by simp)) (hin _ (by simp))))
  have hAaway : A ≤ away otherChart f := by
    rw [← hSA]
    exact Algebra.adjoin_le (fun x hx => hT0a (Or.inr hx))
  have hlauC : laurentAdjoin A (radiusTorsorUnit m₁ m₂ r T) ≤ away (radiusTorsorChart otherChart n₁ n₂ r T) (algebraMap K K' f) := by
    refine Algebra.adjoin_le (Set.union_subset ?_ ?_)
    · rintro _ ⟨a, ha, rfl⟩
      exact hup a (hAaway ha)
    · rintro x (rfl | hx)
      · exact hu
      · rw [Set.mem_singleton_iff.1 hx]
        exact hui
  have hBC : radiusTorsorChart A m₁ m₂ r T ≤ away (radiusTorsorChart otherChart n₁ n₂ r T) (algebraMap K K' f) :=
    RadiusTorsor.normalization_le_of_le hlauC hCc.2.2
  have hR'n : ∀ x : K', IsIntegral R' x → x ∈ R' := (hb.pt ⟨_, hBc, hR'⟩).2.1
  have hBR' := RadiusTorsor.le_of_mem_spec hR'
  have hA0R' : mapToExtensionField (K' := K') otherChart ≤ R' := RadiusTorsor.mapToExtensionField_le_of_le_comapBase (RadiusTorsor.le_of_mem_spec hR0)
  have hu0 : radiusTorsorUnit n₁ n₂ r T ∈ R' := by
    rw [RadiusTorsor.radiusTorsorUnit_eq_mul_algebraMap h₁ h₂ g₁]
    exact mul_mem (hBR' (RadiusTorsor.radiusTorsorUnit_mem_and_inv_mem_chart A m₁ m₂ r T).1)
      (show _ ∈ comapBase R' from mul_mem e2' e1)
  have hu0i : (radiusTorsorUnit n₁ n₂ r T)⁻¹ ∈ R' := by
    rw [RadiusTorsor.radiusTorsorUnit_eq_mul_algebraMap h₁ h₂ g₁, mul_inv, ← map_inv₀, mul_inv, inv_div, inv_div]
    exact mul_mem (hBR' (RadiusTorsor.radiusTorsorUnit_mem_and_inv_mem_chart A m₁ m₂ r T).2)
      (show _ ∈ comapBase R' from mul_mem e2 e1')
  have hlau0 : laurentAdjoin otherChart (radiusTorsorUnit n₁ n₂ r T) ≤ R' := by
    refine Algebra.adjoin_le (Set.union_subset hA0R' ?_)
    rintro x (rfl | hx)
    · exact hu0
    · rw [Set.mem_singleton_iff.1 hx]
      exact hu0i
  have hB0R' : radiusTorsorChart otherChart n₁ n₂ r T ≤ R' := RadiusTorsor.normalization_le_of_le hlau0 hR'n
  have hCR' : away (radiusTorsorChart otherChart n₁ n₂ r T) (algebraMap K K' f) ≤ R' := by
    refine Algebra.adjoin_le (Set.union_subset hB0R' ?_)
    rintro x hx
    rw [Set.mem_singleton_iff.1 hx, ← map_inv₀]
    exact hfU.2.2
  have hmid := hb.mid hR' hBC hCR'
  rw [hCspec] at hmid
  exact hmid.1

end
end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LaurentAdjoin
