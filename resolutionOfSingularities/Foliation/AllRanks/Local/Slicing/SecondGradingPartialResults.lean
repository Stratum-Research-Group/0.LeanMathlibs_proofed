import Foliation.AllRanks.Local.Slicing.SliceEquation

universe u

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing Statement.RationalCharts Slicing

section

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
variable {D : UniformizationData k Ω E} (C : RationalChart D)

theorem laurentMonomial_boundaryExponent (hA : C.MonomialCondition) (ep : Fin C.r ⊕ Fin D.numBoundary → E) (i : Fin D.numBoundary) :
    laurentMonomial (scaledBoundary C ep) (boundaryExponent C i) = (ep (.inr i) * ∏ j, ep (.inl j) ^ C.boundaryExponent i j) * D.n i := by
  classical
  rw [hA.2.2.2.2.2.2.2.2.2 i]
  simp only [laurentMonomial, Fintype.prod_sum_type, boundaryExponent, Sum.elim_inl, Sum.elim_inr, scaledBoundary, chartBoundary, mul_zpow,
    Finset.prod_mul_distrib, RationalChart.laurentMonomial]
  have h1 : ∀ f : Fin D.numBoundary → E, ∏ i', f i' ^ (Pi.single i (1 : ℤ) : Fin D.numBoundary → ℤ) i' = f i := by
    intro f
    rw [Finset.prod_eq_single i (fun b _ hb => by rw [Pi.single_eq_of_ne hb, zpow_zero]) (by simp)]
    simp
  rw [h1, h1]
  simp only [RationalChart.boundary]
  ring

theorem secondGradingComparison_of_secondGradingData (hA : C.MonomialCondition) (hn : ∀ i, D.n i ≠ 0) {ep : Fin C.r ⊕ Fin D.numBoundary → E}
    {M1 : AddSubgroup (Fin C.r ⊕ Fin D.numBoundary → ℤ)} {N1 : ℕ} (h1 : SecondGradingData C ep M1 N1) (hR : ∀ b, ep b ∈ C.R) :
    SecondGradingComparison C ep := by
  classical
  have hep : ∀ b, IsUnitIn C.R (ep b) := isUnitIn_ep C hA h1 hR
  have hep0 : ∀ b, ep b ≠ 0 := fun b => (hep b).2.1
  have hzs : ∀ b, scaledBoundary C ep b ≠ 0 := zs_ne_zero C hA hn hep0

  have hw : ∀ i, ∃ w : E, IsUnitIn C.R w ∧ (∃ N : ℕ, 0 < N ∧ IsUnitIn (chartIntersectBase C) (w ^ N)) ∧
      D.n i = w * laurentMonomial (scaledBoundary C ep) (boundaryExponent C i) := by
    intro i
    set v := ep (.inr i) * ∏ j, ep (.inl j) ^ C.boundaryExponent i j with hv
    have hvU : IsUnitIn C.R v := isUnitIn_mul (hep _) (isUnitIn_prod _ _ fun j _ => isUnitIn_zpow (hep _) _)
    refine ⟨v⁻¹, isUnitIn_inv hvU, ⟨C.chartRootOrder, hA.2.1, ?_⟩, ?_⟩
    · have hvN : v ^ C.chartRootOrder = ep (.inr i) ^ C.chartRootOrder * ∏ j, (ep (.inl j) ^ C.chartRootOrder) ^ C.boundaryExponent i j := by
        rw [hv, mul_pow, ← Finset.prod_pow]
        congr 1
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]
      rw [inv_pow, hvN]
      exact isUnitIn_inv (isUnitIn_mul (h1.2.2.2.1 _) (isUnitIn_prod _ _ fun j _ => isUnitIn_zpow (h1.2.2.2.1 _) _))
    · rw [laurentMonomial_boundaryExponent C hA ep i, ← hv, ← mul_assoc, inv_mul_cancel₀ hvU.2.1, one_mul]
  refine ⟨hw, fun al => ?_⟩
  choose w hwU _ hweq using hw
  refine ⟨∏ i, w i ^ al i, isUnitIn_prod _ _ fun i _ => isUnitIn_zpow (hwU i) _, ?_⟩
  rw [boundaryExponentSum, laurentMonomial_sum hzs, Finset.prod_congr rfl fun i _ => laurentMonomial_zsmul (scaledBoundary C ep) (al i) (boundaryExponent C i)]
  show ∏ i, D.n i ^ al i = _
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [hweq i, mul_zpow]

end

section

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
variable {D : UniformizationData k Ω E} (C : RationalChart D)

theorem mem_fractions_of_mem_closure {S : Subalgebra k E} {z : E} (hz : z ∈ Subfield.closure (S : Set E)) : IsInFractionField S z := by
  rw [Subfield.mem_closure_iff] at hz
  obtain ⟨a, ha, b, hb, rfl⟩ := hz
  have ha' : a ∈ S := by
    have := (Subring.closure_le (t := S.toSubring)).2 (fun x hx => hx) ha; exact this
  have hb' : b ∈ S := by
    have := (Subring.closure_le (t := S.toSubring)).2 (fun x hx => hx) hb; exact this
  by_cases hb0 : b = 0
  · refine ⟨0, S.zero_mem, 1, S.one_mem, one_ne_zero, ?_⟩
    simp [hb0]
  · exact ⟨a, ha', b, hb', hb0, rfl⟩

theorem mem_fractions_of_mem_scaledBoundaryField {n ρ : ℕ} (hD : D.IsValidWithoutGoodOrDensity n ρ) (hc : C.IsChart) {ep : Fin C.r ⊕ Fin D.numBoundary → E}
    (hR : ∀ b, ep b ∈ C.R) : ∀ z ∈ scaledBoundaryField C ep, IsInFractionField C.R z := by
  let L : Subfield E := Subfield.closure (C.R : Set E)
  have hK : ∀ x : D.K, algebraMap D.K E x ∈ L := by
    intro x
    obtain ⟨a, ha, b, hb, hb0, hx⟩ := hD.K_eq_fractions x x.2
    show (x : E) ∈ L
    rw [hx]
    refine div_mem (Subfield.subset_closure ?_) (Subfield.subset_closure ?_)
    · exact hc.A_subset_R ⟨a, ha⟩
    · exact hc.A_subset_R ⟨b, hb⟩
  let LI : IntermediateField D.K E := L.toIntermediateField hK
  have hle : IntermediateField.adjoin D.K (Set.range (scaledBoundary C ep)) ≤ LI := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨b, rfl⟩
    exact Subfield.subset_closure (C.R.mul_mem (hR b) (C.boundary b).2)
  intro z hz
  exact mem_fractions_of_mem_closure (hle hz)

end

end Foliation.AllRanks.Local.Slicing
