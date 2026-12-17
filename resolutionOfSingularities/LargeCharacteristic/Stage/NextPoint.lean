import LargeCharacteristic.Stage.GeneralStepPoints
import LargeCharacteristic.Stage.GradedLocal
import LargeCharacteristic.Stage.LaurentReduced
import LargeCharacteristic.Stage.NextPointPlus

noncomputable section

namespace LargeCharacteristic

variable {R : Type*} [CommRing R] {r : ℕ}

theorem AffineStage.exists_minimal_point [IsNoetherianRing R] [IsReduced R] (st : AffineStage R r)
    (h1 : st.S1) (h2 : st.S2) (h3 : st.S3) (q : Ideal st.algebra) (hq : st.IsPoint q) :
    ∃ q₀ : Ideal st.algebra, st.IsPoint q₀ ∧ q₀ ≤ q ∧ q₀ ∈ minimalPrimes st.algebra ∧
      (∀ _ : q₀.IsPrime, IsRegularLocalRing (Localization.AtPrime q₀)) ∧ degreeGroup q₀ = ⊤ := by
  classical
  have hqp := hq.1
  obtain ⟨q₀, hq₀, hle⟩ :=
    Ideal.exists_minimalPrimes_le (I := (⊥ : Ideal st.algebra)) (J := q) bot_le
  have hq₀p : q₀.IsPrime := hq₀.1.1
  obtain ⟨hcp, hch, -⟩ := homogeneousCore_isPrime st.algebra_isGraded q₀
  have hcore : homogeneousCore q₀ = q₀ :=
    le_antisymm (homogeneousCore_le q₀) (hq₀.2 ⟨hcp, bot_le⟩ (homogeneousCore_le q₀))
  have hhom : IsHomogeneousIdealOf q₀ := hcore ▸ hch
  have htau : ∀ j, st.tauElem j ∉ q₀ := by
    intro j hj
    have hnzd : st.tauElem j ∈ nonZeroDivisors st.algebra := by
      rw [mem_nonZeroDivisors_iff_right]
      intro x hx
      apply Subtype.ext
      have h1 : (x : Laurent R r) * Laurent.tau j = 0 := congrArg Subtype.val hx
      have h2 : (x : Laurent R r) =
          (x : Laurent R r) * Laurent.tau j * Laurent.monomial (-Pi.single j 1) 1 := by
        rw [mul_assoc, Laurent.tau, Laurent.monomial, Laurent.monomial,
          AddMonoidAlgebra.single_mul_single, add_neg_cancel, mul_one, ← AddMonoidAlgebra.one_def,
          mul_one]
      rw [h2, h1, zero_mul]
      rfl
    exact Set.disjoint_left.1 (Ideal.disjoint_nonZeroDivisors_of_mem_minimalPrimes hq₀) hj hnzd
  refine ⟨q₀, ⟨hq₀p, hhom, degreeSet_antitone hle hq.2.2⟩, hle, hq₀, fun _ => ?_, ?_⟩
  · have _ : IsReduced st.algebra := laurentReduced_algebra_isReduced st
    have hmax : IsLocalRing.maximalIdeal (Localization.AtPrime q₀) = ⊥ := by
      refine le_antisymm ?_ bot_le
      have hn : nilradical (Localization.AtPrime q₀) = ⊥ :=
        (nilradical_eq_zero (Localization.AtPrime q₀)).trans Ideal.zero_eq_bot
      rw [← hn, nilradical_eq_sInf]
      refine le_sInf fun P hP => ?_
      have hPp : P.IsPrime := hP
      have hPle : P.comap (algebraMap st.algebra (Localization.AtPrime q₀)) ≤ q₀ := fun x hx =>
        (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime q₀) q₀ x).1
          (IsLocalRing.le_maximalIdeal hPp.ne_top hx)
      have hc : P.comap (algebraMap st.algebra (Localization.AtPrime q₀)) = q₀ :=
        le_antisymm hPle (hq₀.2 ⟨Ideal.comap_isPrime _ _, bot_le⟩ hPle)
      have hmap : IsLocalRing.maximalIdeal (Localization.AtPrime q₀) =
          q₀.map (algebraMap st.algebra (Localization.AtPrime q₀)) :=
        Localization.AtPrime.map_eq_maximalIdeal.symm
      rw [hmap, Ideal.map_le_iff_le_comap]
      exact hc.ge
    have hfield := (IsLocalRing.isField_iff_maximalIdeal_eq).2 hmax
    let _ := hfield.toField
    infer_instance
  · refine eq_top_iff.2 fun v _ => ?_
    have hmem : ∀ j, (Pi.single j 1 : Fin r → ℤ) ∈ degreeGroup q₀ := fun j =>
      AddSubgroup.subset_closure ⟨st.tauElem j, Laurent.monomial_isHomogeneousOfDegree _ _, htau j⟩
    rw [← Finset.univ_sum_single v]
    refine AddSubgroup.sum_mem _ fun j _ => ?_
    have : (Pi.single j (v j) : Fin r → ℤ) = v j • (Pi.single j 1 : Fin r → ℤ) := by
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [this]
    exact AddSubgroup.zsmul_mem _ (hmem j) _

theorem AffineStage.StageFiltration.exists_next_point {st : AffineStage R r}
    (D : st.StageFiltration) {M j : ℕ} (hM : 1 ≤ M) (hl : D.Link M j hM)
    (q₀ : Ideal st.algebra) (hq₀ : st.IsPoint q₀) (hFF : ¬ D.FF 1 ≤ q₀) :
    ∃ q' : Ideal (D.next M j hM).algebra, (D.next M j hM).IsPoint q' := by
  exact D.nextPointPlus_exists_next_point hM hl q₀ hq₀ hFF

end LargeCharacteristic

end
