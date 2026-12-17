import Desingularization.SemistableReduction.ResidueCharP.WittHahnSeries.NormAndOrder

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
namespace TeichmullerSeries

theorem C_zero (h : ZeroAndOneEqSingle.{u}) (p : ℕ) [Fact p.Prime] (e : ℝ) (he : 0 < e) (R : Type u) [CommRing R] [CharP R p] [PerfectRing R p]
    [RingModel p e R] : (teichmuller 0 : TeichmullerSeries p e R) = 0 := by
  rw [(h p e he R).1]
  exact congrArg TeichmullerSeries.ofH (map_zero (HahnSeries.single (0 : ℝ)))

theorem exists_norm_eq_of_zeroAndOneEqSingle (h : ZeroAndOneEqSingle.{u}) : TeichmullerNormProperties.ExistsNormEq.{u} :=
  fun p _ e he κ _ _ _ _ r hr => ⟨single (-Real.log r) 1, by
    rw [normSingle_of_zeroAndOneEqSingle h p e he κ _ 1 one_ne_zero, neg_neg, Real.exp_log hr]⟩

theorem norm_C_of_zeroAndOneEqSingle (h : ZeroAndOneEqSingle.{u}) : TeichmullerNormProperties.NormTeichmullerEqOne.{u} :=
  fun p _ e he κ _ _ _ _ a ha => by
    have h1 := normSingle_of_zeroAndOneEqSingle h p e he κ 0 a ha
    rw [neg_zero, Real.exp_zero] at h1
    exact h1

theorem norm_C_le_of_zeroAndOneEqSingle (h : ZeroAndOneEqSingle.{u}) : TeichmullerNormProperties.NormTeichmullerLeOne.{u} :=
  fun p _ e he κ _ _ _ _ a => by
    by_cases ha : a = 0
    · have h0 : (teichmuller 0 : TeichmullerSeries p e κ) = 0 := C_zero h p e he κ
      rw [ha, h0, norm_zero]
      exact zero_le_one
    · exact (norm_C_of_zeroAndOneEqSingle h p e he κ a ha).le

theorem norm_natCast_p_of_singleMulSingle (h : ZeroAndOneEqSingle.{u}) (hs : SingleMulSingle.{u}) : TeichmullerNormProperties.NormPrimeEqExpNeg.{u} :=
  fun p _ e he κ _ _ _ _ => by
    have hp : (single e 1 : TeichmullerSeries p e κ) = (p : TeichmullerSeries p e κ) := (hs p e he κ).2
    rw [← hp]
    exact normSingle_of_zeroAndOneEqSingle h p e he κ e 1 one_ne_zero

theorem completeSpace_of_sphericallyComplete : TeichmullerNormProperties.CompleteSpaceOfSphericallyComplete.{u} :=
  fun F _ hS => by
    refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
    obtain ⟨b, hb0, hb, hbt⟩ := cauchySeq_iff_le_tendsto_0.1 hu
    obtain ⟨x, hx⟩ := hS (Set.range fun N => (u N, b N)) ⟨_, ⟨0, rfl⟩⟩ (by
      rintro _ ⟨N, rfl⟩ _ ⟨M, rfl⟩
      rcases le_total N M with hOrder | hOrder
      · exact ⟨u M, Metric.mem_closedBall.2 (hb M N N hOrder le_rfl),
          Metric.mem_closedBall.2 (by rw [dist_self]; exact hb0 M)⟩
      · exact ⟨u N, Metric.mem_closedBall.2 (by rw [dist_self]; exact hb0 N),
          Metric.mem_closedBall.2 (hb N M M hOrder le_rfl)⟩)
    refine ⟨x, ?_⟩
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun N => ?_) hbt
    have h1 := Set.mem_iInter₂.1 hx (u N, b N) ⟨N, rfl⟩
    rw [dist_comm]
    exact Metric.mem_closedBall.1 h1

theorem C_mul_of_singleMulSingle (h : ZeroAndOneEqSingle.{u}) (hs : SingleMulSingle.{u}) : TeichmullerNormProperties.TeichmullerMonoidWithZeroHom.{u} :=
  fun p _ e he R _ _ _ _ => ⟨fun a b => by
      have h1 := (hs p e he R).1 0 0 a b
      rw [add_zero] at h1
      exact h1.symm, (h p e he R).2.symm, C_zero h p e he R⟩

theorem C_injective : TeichmullerNormProperties.TeichmullerInjective.{u} :=
  fun p e R _ a b hab => by
    have h1 := congrArg (fun z => TeichmullerSeries.coeff z 0) hab
    simpa using h1

theorem wittVector_C : TeichmullerNormProperties.ReductionOfConstantTeichmuller.{u} :=
  fun p _ e _ R _ _ _ _ a => by
    have h1 : teichmullerSeries (teichmuller a : TeichmullerSeries p e R) = (HahnSeries.C (WittVector.teichmuller p a) : WittHahnSeries p R) := by
      apply HahnSeries.ext
      funext g
      show WittVector.teichmuller p ((HahnSeries.single (0 : ℝ) a).coeff g)
        = (HahnSeries.single (0 : ℝ) (WittVector.teichmuller p a)).coeff g
      by_cases hg : g = 0
      · subst hg
        rw [HahnSeries.coeff_single_same, HahnSeries.coeff_single_same]
      · rw [HahnSeries.coeff_single_of_ne hg, HahnSeries.coeff_single_of_ne hg,
          WittVector.teichmuller_zero]
    rw [← h1]
    exact RingModel.red_teichmullerSeries _

theorem map_C : TeichmullerNormProperties.MapTeichmuller.{u} :=
  fun p e R R' _ _ f a => ext fun g => by
    rw [coeff_map]
    by_cases hg : g = 0
    · subst hg
      rw [coeff_teichmuller_zero, coeff_teichmuller_zero]
    · rw [coeff_teichmuller_of_ne hg, coeff_teichmuller_of_ne hg, map_zero]

theorem norm_sub_C_coeff_zero_of_coeffSubOfCoeffEqBelow (h : ZeroAndOneEqSingle.{u}) (hd : CoeffSubOfCoeffEqBelow.{u}) : TeichmullerNormProperties.NormSubCCoeffZeroLtOne.{u} :=
  fun p _ e he κ _ _ _ _ x hx => by
    rw [normLtOneIff_of_zeroAndOneEqSingle h p e he κ]
    have hx0 := (normLeOneIff_of_zeroAndOneEqSingle h p e he κ x).1 hx
    have B : (∀ k < 0, (x - teichmuller (x.coeff 0)).coeff k = 0) ∧
        (x - teichmuller (x.coeff 0)).coeff 0 = x.coeff 0 - (teichmuller (x.coeff 0) : TeichmullerSeries p e κ).coeff 0 :=
      hd p e he κ x (teichmuller (x.coeff 0)) 0 (fun k hk => by rw [hx0 k hk, coeff_teichmuller_of_ne hk.ne])
    intro k hk
    rcases lt_or_eq_of_le hk with hlt | rfl
    · exact B.1 k hlt
    · rw [B.2, coeff_teichmuller_zero, sub_self]

theorem isClosed_sub_of_coeffSubOfCoeffEqBelow (h : ZeroAndOneEqSingle.{u}) (hd : CoeffSubOfCoeffEqBelow.{u}) (hd' : CoeffEqBelowOfCoeffSubZeroBelow.{u}) : TeichmullerNormProperties.IsClosedSubOfAddSubgroupSubring.{u} :=
  fun p _ e he κ _ _ _ _ G A => by
    refine isClosed_of_closure_subset fun x hx g => ?_
    obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.1 hx (Real.exp (-g)) (Real.exp_pos _)
    rw [dist_eq_norm] at hxy
    have h1 := (norm_sub_lt_exp_neg_iff_coeff_eq h hd hd' p e he κ x y g).1 hxy g le_rfl
    rw [h1]
    exact hy g

end TeichmullerSeries
end Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
