import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.NearnessViaTeichmullerSpan
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltNormEstimates

open NNReal MvPowerSeries Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance

universe u w

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {n : ℕ} {S : Type w} [CommRing S]

theorem exists_lt_one_le_valuation (V : PerfectCompleteValuation p O) (r : ℝ≥0) (hr : r < 1) : ∃ c : O, V.v c < 1 ∧ r ≤ V.v c := by
  obtain ⟨c, hc⟩ := V.exists_val (max r (1 / 2)) (lt_of_lt_of_le (by norm_num) (le_max_right _ _))
    (max_le hr.le (by norm_num))
  refine ⟨c, ?_, ?_⟩
  · rw [hc]
    exact max_lt hr (by norm_num)
  · rw [hc]
    exact le_max_left _ _

theorem teichmuller_mem_span_of_le (V : PerfectCompleteValuation p O) {a c : O} (h : V.v a ≤ V.v c) (ξ : WittVector p O) :
    WittVector.teichmuller p a ∈ Ideal.span ({WittVector.teichmuller p c, ξ} : Set (WittVector p O)) := by
  obtain ⟨d, hd⟩ := V.dvd_of_le a c h
  rw [hd, map_mul]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))

theorem span_teichmuller_le_span_teichmuller (V : PerfectCompleteValuation p O) {ξ ξ' : WittVector p O} (a a' : O) (w w' : WittVector p O)
    (hw : IsUnit w) (hξ : ξ = WittVector.teichmuller p a + (p : WittVector p O) * w)
    (hξ' : ξ' = WittVector.teichmuller p a' + (p : WittVector p O) * w') (c : O) (hac : V.v a ≤ V.v c)
    (hac' : V.v a' ≤ V.v c) :
    Ideal.span ({WittVector.teichmuller p c, ξ'} : Set (WittVector p O)) ≤
      Ideal.span ({WittVector.teichmuller p c, ξ} : Set (WittVector p O)) := by
  rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
  refine ⟨Ideal.subset_span (by simp), ?_⟩
  show ξ' ∈ _
  rw [hξ']
  exact Ideal.add_mem _ (teichmuller_mem_span_of_le V hac' ξ) (Ideal.mul_mem_right _ _ (natCast_mem_span_teichmuller_of_le V a w hw hξ c hac))

theorem isNear_symm {V : PerfectCompleteValuation p O} {C : StrictLogChart p n S} {j j' : S →+* WittVector p O}
    (hy : IsDistinguished V (j (C.definingEquation p))) (hy' : IsDistinguished V (j' (C.definingEquation p))) (h : IsNear V C j j') : IsNear V C j' j := by
  obtain ⟨ϖ, hϖ, hs⟩ := exists_sub_mem_span_of_isNear h
  obtain ⟨a, w, ha, hw, he⟩ := hy
  obtain ⟨a', w', ha', hw', he'⟩ := hy'
  obtain ⟨c, hc, hle⟩ := exists_lt_one_le_valuation V (max (V.v ϖ) (max (V.v a) (V.v a'))) (max_lt hϖ (max_lt ha ha'))
  refine isNear_of_sub_mem_span c hc fun s => ?_
  have h1 : j' s - j s ∈ Ideal.span ({WittVector.teichmuller p c, j' (C.definingEquation p)} : Set (WittVector p O)) := by
    refine Ideal.span_le.2 ?_ (hs s)
    rw [Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨teichmuller_mem_span_of_le V ((le_max_left _ _).trans hle) _, Ideal.subset_span (by simp)⟩
  have h2 := span_teichmuller_le_span_teichmuller V a a' w w' hw he he' c
    (((le_max_left _ _).trans (le_max_right _ _)).trans hle)
    (((le_max_right _ _).trans (le_max_right _ _)).trans hle) h1
  rw [← neg_sub]
  exact (Ideal.neg_mem_iff _).2 h2

theorem ballPointSurjective_of_sharpSurjectiveOfAlgClosed (V : PerfectCompleteValuation p O) (n : ℕ) (S : Type w) [CommRing S] (hS : SharpSurjectiveOfAlgClosed V)
    (hE : ExistsBallPoint V n) (hN : UntiltNormIsValuation V) (hD : IsDistinguishedSubTeichmuller V) (hU : IsUnitOfDistinguishedDvd V) : BallPointSurjective V n S := by
  intro hac C j j' τ₀ τ₀' J hL hL' hG hC hd
  have hξ := liftEquationIsDistinguished_of_isDistinguishedSubTeichmuller (n := n) (S := S) hD C j' τ₀' hL'
  obtain ⟨ε, hε, hεt⟩ := exists_lt_one_coord_sub_mem_span_definingEquation V (hS hac) hN C j j' τ₀ hL hξ hd
  obtain ⟨ψ, hψ⟩ := hE ε hε
  obtain ⟨ϖ, hϖ, hnear⟩ := exists_sub_mem_span_of_isNear hC
  obtain ⟨a, w, ha, hw, he⟩ := hξ
  obtain ⟨c, hc, hle⟩ := exists_lt_one_le_valuation V (max (max (V.v ϖ) (ballRadius V ε)) (V.v a))
    (max_lt (max_lt hϖ (UnitBallSurjectivity.ballRadius_lt_one V hε)) ha)
  have hξ : IsDistinguished V (j' (C.definingEquation p)) := ⟨a, w, ha, hw, he⟩
  obtain ⟨-, -, -, hnle, -⟩ := hN _ hξ
  have hagree : ∀ s, j' s - ψ (J s) ∈ Ideal.span {j' (C.definingEquation p)} :=
    sub_mem_span_of_coord_sub_mem_span V hN hξ C j' (ψ.toRingHom.comp J)
      (fun i => by
        show j' (C.coord i) - ψ (J (C.coord i)) ∈ _
        rw [comp_formalExpansionMap_coord_eq C j J hG ψ hψ i]
        exact hεt i)
      c hc (natCast_mem_span_teichmuller_of_le V a w hw he c ((le_max_right _ _).trans hle))
      (fun s => by
        show j' s - ψ (J s) ∈ _
        rw [← hnle]
        have h1 : untiltNorm V (j' (C.definingEquation p)) (j' s - j s) ≤ V.v ϖ := (hnle _ _).2 (hnear s)
        have h2 := UnitBallSurjectivity.untiltNorm_map_sub_constantCoeff_le_ballRadius hN hξ hψ (J s)
        rw [hG.1 s] at h2
        have : j' s - ψ (J s) = (j' s - j s) - (ψ (J s) - j s) := by ring
        rw [this]
        refine (UnitBallSurjectivity.untiltNorm_sub_le_max hN hξ _ _).trans (max_le ?_ ?_)
        · exact h1.trans ((le_max_left _ _).trans ((le_max_left _ _).trans hle))
        · exact h2.trans ((le_max_right _ _).trans ((le_max_left _ _).trans hle)))
  refine ⟨ε, ψ, hψ, ?_, hagree⟩
  have hξ2 : IsDistinguished V (ψ (J (C.definingEquation p))) :=
    liftEquationIsDistinguished_of_isDistinguishedSubTeichmuller (n := n) (S := S) hD C (ψ.toRingHom.comp J) τ₀ (isLift_comp_formalExpansionMap V C j τ₀ J hG ψ hψ hL)
  have hmem : ψ (J (C.definingEquation p)) ∈ Ideal.span {j' (C.definingEquation p)} := by
    have : ψ (J (C.definingEquation p)) = j' (C.definingEquation p) - (j' (C.definingEquation p) - ψ (J (C.definingEquation p))) := by ring
    rw [this]
    exact Ideal.sub_mem _ (Ideal.mem_span_singleton_self _) (hagree _)
  obtain ⟨c', hc'⟩ := Ideal.mem_span_singleton'.1 hmem
  have hu := hU _ _ c' hξ hξ2 (by rw [← hc', mul_comm])
  rw [← hc', mul_comm, Ideal.span_singleton_mul_right_unit hu]

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltNormEstimates
