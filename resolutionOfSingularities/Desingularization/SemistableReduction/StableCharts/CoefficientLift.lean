import Desingularization.SemistableReduction.StableCharts.LiftedLowerTerms
open MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.TowerOverChart
open Desingularization.SemistableReduction.FormalFlows.HenselianExtensionMap Desingularization.SemistableReduction.LocalMonomialization

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} {n : ℕ} {FF : Fin n → IsometricFamily K a}
  {nA : ℕ} {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {e : ℕ} {Θ Θi : HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω e} {p : ℕ}

namespace ChartTowerData
variable {S : ProductChartAtlas K a} {TH : ThetaPushAxioms k Ω p K a FF Θ Θi} {Lt : ExtendedLetters K a FF ℓA Θ Θi} (D : ChartTowerData S TH Lt)

theorem coeffLift_eq_zero_of_coeff_eq_zero {t : Fin n} {l : Fin e} {jj : Fin e ⊕ Fin e} {i : ℕ} (h : (TH.ψ t l jj).coeff i = 0) :
    D.coeffLift t l jj i = 0 :=
  Subtype.ext (Subtype.ext (by rw [D.coe_coeffInChartRing, h]; rfl))

theorem coeffLift_eq_one_of_coeff_eq_one {t : Fin n} {l : Fin e} {jj : Fin e ⊕ Fin e} {i : ℕ} (h : (TH.ψ t l jj).coeff i = 1) :
    D.coeffLift t l jj i = 1 :=
  Subtype.ext (Subtype.ext (by rw [D.coe_coeffInChartRing, h]; rfl))

theorem sum_coeff_mul_pow_eq_sum_coeffLift (t : Fin n) (l : Fin e) (jj : Fin e ⊕ Fin e) (π5 : S.𝒜.R (D.j 5) →+* Ω) (c : Ω → Ω)
    (hc : ∀ i ≤ TH.D, c ((TH.ψ t l jj).coeff i) = π5 (D.coeffLift t l jj i)) (x : Ω) :
    (TH.ψ t l jj).sum (fun i z => c z * x ^ p ^ i) =
      ∑ i ∈ Finset.range (TH.D + 1), π5 (D.coeffLift t l jj i) * x ^ p ^ i := by
  rw [Polynomial.sum_def]
  have hsub : (TH.ψ t l jj).support ⊆ Finset.range (TH.D + 1) := by
    intro i hi
    have := Polynomial.le_natDegree_of_mem_supp i hi
    have h2 := TH.ψ_deg t l jj
    rw [Finset.mem_range]; omega
  rw [Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [hc i (by rw [Finset.mem_range] at hi; omega)]
  · intro i hi hns
    rw [Polynomial.notMem_support_iff] at hns
    have hi' : i ≤ TH.D := by rw [Finset.mem_range] at hi; omega
    rw [hns]
    have := hc i hi'
    rw [hns] at this
    rw [this, D.coeffLift_eq_zero_of_coeff_eq_zero hns, map_zero, zero_mul]

theorem pow_add_eval₂_liftedFamilyLowerTerms_eq (t : Fin n) (l : Fin e) (π5 : S.𝒜.R (D.j 5) →+* Ω) (c : Ω → Ω)
    (hc : ∀ jj, ∀ i ≤ TH.D, c ((TH.ψ t l jj).coeff i) = π5 (D.coeffLift t l jj i))
    (z : Fin (e + e) → Ω) (s s' : Fin e → Ω) (hz : ∀ j, z (Fin.castAdd e j) = s j) :
    s' l ^ (p ^ TH.D) + eval₂ (Desingularization.HenselianFunctions.evalPoint π5 z) s' (D.liftedFamilyLowerTerms t l) = evalAdditiveSystem p (TH.ψ t l) c s s' := by
  have hL : eval₂ (Desingularization.HenselianFunctions.evalPoint π5 z) s' (D.liftedFamilyLowerTerms t l) = ∑ j : Fin e, ∑ i ∈ Finset.range (TH.D + 1),
      (π5 (D.coeffLift t l (Sum.inl j) i) * s j ^ p ^ i +
        if j = l ∧ i = TH.D then 0 else π5 (D.coeffLift t l (Sum.inr j) i) * s' j ^ p ^ i) := by
    rw [liftedFamilyLowerTerms, eval₂_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [eval₂_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [eval₂_add]
    congr 1
    · simp [Desingularization.HenselianFunctions.evalPoint, hz]
    · split_ifs <;> simp [Desingularization.HenselianFunctions.evalPoint]
  have hR : evalAdditiveSystem p (TH.ψ t l) c s s' = ∑ j : Fin e, ∑ i ∈ Finset.range (TH.D + 1),
      π5 (D.coeffLift t l (Sum.inl j) i) * s j ^ p ^ i + ∑ j : Fin e, ∑ i ∈ Finset.range (TH.D + 1),
      π5 (D.coeffLift t l (Sum.inr j) i) * s' j ^ p ^ i := by
    rw [evalAdditiveSystem, Fintype.sum_sum_type]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      exact D.sum_coeff_mul_pow_eq_sum_coeffLift t l (Sum.inl j) π5 c (hc _) (s j)
    · refine Finset.sum_congr rfl fun j _ => ?_
      exact D.sum_coeff_mul_pow_eq_sum_coeffLift t l (Sum.inr j) π5 c (hc _) (s' j)
  have h1 : D.coeffLift t l (Sum.inr l) TH.D = 1 := D.coeffLift_eq_one_of_coeff_eq_one (by rw [(TH.ψ_lead t).1 l l]; simp)
  have hsp := ChartTowerData.sum_sum_range_eq_add_sum_ite (fun j i => π5 (D.coeffLift t l (Sum.inr j) i) * s' j ^ p ^ i) l TH.D
  simp only [h1, map_one, one_mul] at hsp
  rw [hL, hR, hsp]
  have e2 : ∀ j : Fin e, ∑ i ∈ Finset.range (TH.D + 1), (π5 (D.coeffLift t l (Sum.inl j) i) * s j ^ p ^ i +
        if j = l ∧ i = TH.D then 0 else π5 (D.coeffLift t l (Sum.inr j) i) * s' j ^ p ^ i) =
      ∑ i ∈ Finset.range (TH.D + 1), π5 (D.coeffLift t l (Sum.inl j) i) * s j ^ p ^ i +
        ∑ i ∈ Finset.range (TH.D + 1), (if j = l ∧ i = TH.D then 0 else π5 (D.coeffLift t l (Sum.inr j) i) * s' j ^ p ^ i) :=
    fun j => Finset.sum_add_distrib
  rw [Finset.sum_congr rfl fun j _ => e2 j, Finset.sum_add_distrib]
  abel

end ChartTowerData
end Desingularization.SemistableReduction.FormalFlows.TowerOverChart
