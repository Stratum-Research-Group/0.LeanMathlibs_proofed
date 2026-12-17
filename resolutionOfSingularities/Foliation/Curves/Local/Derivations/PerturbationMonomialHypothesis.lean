import Foliation.Curves.Local.Derivations.PerturbationInvariance
import Foliation.Curves.Local.Derivations.IteratedLevelEvaluation

universe u

namespace Foliation.Curves.Local.Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K}

open TowerChart in
theorem monomialsOfMaxIdealInCoordIdeal (hs : IsStandardFramedSetup K F) (hL5 : BlockRingHenselisationOverHenselianBase K F) (hL7 : ChartRingsRegularHenselisation K F) (hD5 : BaseMonomialMembership K F) :
    MonomialsOfMaxIdealInCoordIdeal K F := by
  classical
  intro T hT c hc γ hγ hmax
  have H : c.EvaluationHypotheses := ⟨hs, hL5, hL7, hT, hc⟩
  have hF := hs.2
  have hb := hc.isBaseChart
  have P := H.evalFromProperties 0 (Nat.zero_le _)
  obtain ⟨e, he⟩ := BaseChart.xpow_eq_prod_xp_zpow_of_mem_Lat hF hb hγ
  have hxpne : ∀ i, c.monomial i ≠ 0 := c.xp_ne_zero hF hb
  set Pm : Ω := ∏ i, c.monomial i ^ (-e i).toNat
  set Qm : Ω := ∏ i, c.monomial i ^ (e i).toNat
  have hPm : ∀ j, Pm ∈ c.stageRing j := fun j => Subalgebra.prod_mem _ fun i _ =>
    Subalgebra.pow_mem _ (c.xp_mem_R i j) _
  have hQm : ∀ j, Qm ∈ c.stageRing j := fun j => Subalgebra.prod_mem _ fun i _ =>
    Subalgebra.pow_mem _ (c.xp_mem_R i j) _
  have hPQ : Pm * F.valuePow γ = Qm := by
    rw [he, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (hxpne i)]
    congr 1; omega
  have hPne : Pm ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hxpne i)
  have hx0 : F.valuePow γ ∈ c.stageRing 0 := by
    have h1 := P.map_mul Pm (hPm _) (F.valuePow γ) hmax.1
    rw [hPQ, P.fixes Qm (hQm 0), P.fixes Pm (hPm 0)] at h1
    have h2 : c.evalFrom 0 (F.valuePow γ) = F.valuePow γ := by
      apply mul_left_cancel₀ hPne; rw [← h1, hPQ]
    rw [← h2]; exact P.map_mem _ hmax.1
  have hγQ : γ ∈ divisibleValueGroup K := BaseChart.lat_le_divisibleValueGroup hb hγ
  obtain ⟨hcl, hne0⟩ := ((hD5 c.toBaseChart hb γ hγQ).2).1 ⟨hx0, hmax.2⟩
  obtain ⟨n, hn⟩ := AddSubmonoid.mem_closure_range_iff.1 hcl
  have hγn : γ = ∑ i, (n i : ℝ) * c.exponent i := by
    rw [hn, Finsupp.sum_fintype _ _ (fun i => by simp)]
    simp [nsmul_eq_mul]
  have hxγ : F.valuePow γ = ∏ i, c.monomial i ^ n i := by
    rw [hγn, ← BaseChart.prod_xp_pow hF hb]
  obtain ⟨i0, hi0⟩ : ∃ i0, n i0 ≠ 0 := by
    by_contra hall; push Not at hall
    apply hne0; rw [hγn]; simp [hall]
  refine ⟨fun i => if i = i0 then c.monomial i0 ^ (n i0 - 1) * ∏ i ∈ Finset.univ.erase i0, c.monomial i ^ n i
    else 0, fun i => ?_, ?_⟩
  · dsimp only
    split_ifs
    · exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (c.xp_mem_R _ _) _)
        (Subalgebra.prod_mem _ fun i _ => Subalgebra.pow_mem _ (c.xp_mem_R _ _) _)
    · exact Subalgebra.zero_mem _
  · dsimp only
    rw [Finset.sum_eq_single i0 (fun i _ hi => by rw [if_neg hi, mul_zero]) (by simp), if_pos rfl,
      hxγ, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i0), ← mul_assoc, ← pow_succ',
      Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hi0)]

theorem chartGoodPerturbationInvariance (hs : IsStandardFramedSetup K F) (hL5 : BlockRingHenselisationOverHenselianBase K F) (hL7 : ChartRingsRegularHenselisation K F) (hD5 : BaseMonomialMembership K F) :
    ChartGoodPerturbationInvariance K F :=
  chartGoodPerturbationInvariance_of_monomialsOfMaxIdealInCoordIdeal hs hL7 (monomialsOfMaxIdealInCoordIdeal hs hL5 hL7 hD5)

end Foliation.Curves.Local.Derivations
