import Foliation.AllRanks.Global.Stages.BasicOpenPieces
import Foliation.AllRanks.Global.Stages.BlowupPointRootChart

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open Desingularization.LogRegularModels Compat.Torification Resolution Stages

universe u

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

set_option maxHeartbeats 1600000 in
theorem pointsUnderChartPrimes_of_pieces [IsAlgClosed k] (K : IntermediateField k E) (hk0 : CharZero k) (hE : IsAlgClosed E)
    (hKE : Algebra.IsAlgebraic K E) {Yi : Model k K} {c : IdealSheaf k K} {N' e : ℕ} (hN' : 0 < N') (he : 0 < e)
    (hYi : ∀ R ∈ Yi, IsLocalRing R ∧ IsIntegrallyClosed R ∧ IsFractionRing R K)
    {ι0 : Type} (O : ι0 → Subalgebra k E) (jf : Subalgebra k E → Set E)
    (hKO : ∀ a, ∀ x : K, (x : E) ∈ IntermediateField.adjoin k (O a : Set E))
    (hfinO : ∀ a, FiniteDimensional K (IntermediateField.adjoin K (O a : Set E)))
    (hcov0 : ∀ R ∈ Yi, ∃ a, ∃ Q : Ideal (O a), Q.IsPrime ∧ LiesOverPoint K (O a) Q R)
    (hz0 : ∀ a (Q : Ideal (O a)), Q.IsPrime → ∀ R ∈ Yi, LiesOverPoint K (O a) Q R →
      ∃ M : Ideal (integralClosureIn K R (IntermediateField.adjoin k (O a : Set E))), M.IsMaximal ∧
        locE (O a) Q = locE (integralClosureIn K R (IntermediateField.adjoin k (O a : Set E))) M)
    (hLIC0 : ∀ a (Q : Ideal (O a)), Q.IsPrime → ∀ R ∈ Yi, LiesOverPoint K (O a) Q R →
      (∀ f ∈ c R, (f : E) ∈ integralClosureIdeal (locE (O a) Q)
        (((Submodule.span (locE (O a) Q) (jf (O a))) ^ N' : Submodule (locE (O a) Q) E) : Set E)) ∧
      (∀ F ∈ jf (O a), F ^ N' ∈ integralClosureIdeal (locE (O a) Q) ((fun f : K => (f : E)) '' c R)))
    {ι : Type} (pa : ι → ι0) (pg : ι → E) (hpg : ∀ i, pg i ∈ O (pa i)) (hpg0 : ∀ i, pg i ≠ 0)
    (hpcov : ∀ a (Q : Ideal (O a)), Q.IsPrime → ∃ i, ∃ _ : pa i = a, pg i ∉ idealSet Q)
    (hjp : ∀ i, jf (awayE (O (pa i)) (pg i)) = spanIn (awayE (O (pa i)) (pg i)) (jf (O (pa i))))
    (hjI : ∀ i, ∃ I : Ideal (awayE (O (pa i)) (pg i)), jf (awayE (O (pa i)) (pg i)) = idealSet I)
    (Fs : ι → Finset E) (s : ι → E → E)
    (hFsj : ∀ i, (Fs i : Set E) ⊆ jf (awayE (O (pa i)) (pg i)))
    (hjspan : ∀ i, jf (awayE (O (pa i)) (pg i)) = spanIn (awayE (O (pa i)) (pg i)) (Fs i))
    (hFs0 : ∀ i, ∃ F ∈ Fs i, F ≠ 0) (hs : ∀ i, ∀ F ∈ Fs i, s i F ^ e = F)
    {ι' : Type} (C : ι' → Subalgebra k E)
    (hcomplete : ∀ i, ∀ F ∈ Fs i, F ≠ 0 → ∃ a', C a' =
      rootChart (awayE (O (pa i)) (pg i)) (jf (awayE (O (pa i)) (pg i))) F (s i F)) :
    ∀ R1 ∈ normalizedBlowup Yi c, ∃ a', ∃ Q : Ideal (C a'), Q.IsPrime ∧ LiesOverPoint K (C a') Q R1 := by
  intro R1 hR1
  have hIcl := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.integralClosureAxioms k
  have hloc : ∀ i (Q' : Ideal (awayE (O (pa i)) (pg i))), Q'.IsPrime →
      locE (awayE (O (pa i)) (pg i)) Q' = locE (O (pa i)) (Q'.comap (Subalgebra.inclusion (subalgebra_le_awayE _ (pg i)))) :=
    fun i Q' hQ' => locE_awayE (hpg i) (hpg0 i) Q' hQ'
  have hlo' : ∀ i (Q' : Ideal (awayE (O (pa i)) (pg i))), Q'.IsPrime → ∀ R, LiesOverPoint K (awayE (O (pa i)) (pg i)) Q' R →
      LiesOverPoint K (O (pa i)) (Q'.comap (Subalgebra.inclusion (subalgebra_le_awayE _ (pg i)))) R := by
    intro i Q' hQ' R hlo
    unfold LiesOverPoint at hlo ⊢
    rwa [hloc i Q' hQ'] at hlo
  obtain ⟨i, F, hF, hF0, Q1, hQ1, hlo1⟩ := blowupPointUnderRootChart hk0 hE K hKE Yi c N' e hN' he hYi
    (fun i => awayE (O (pa i)) (pg i)) (fun i => jf (awayE (O (pa i)) (pg i))) Fs s
    (fun i x => IntermediateField.adjoin.mono k _ _ (fun y hy => subalgebra_le_awayE _ (pg i) hy) (hKO (pa i) x))
    (fun i => by
      show FiniteDimensional K (IntermediateField.adjoin K (awayE (O (pa i)) (pg i) : Set E))
      rw [adjoinK_awayE K _ (hpg i)]; exact hfinO (pa i))
    (by
      intro R hR
      obtain ⟨a, Q, hQ, hlo⟩ := hcov0 R hR
      obtain ⟨i, rfl, hgi⟩ := hpcov a Q hQ
      obtain ⟨Q', hQ', hcm⟩ := exists_prime_awayE (hpg i) (hpg0 i) Q hQ hgi
      refine ⟨i, Q', hQ', ?_⟩
      show Dominates (locE (awayE (O (pa i)) (pg i)) Q') (Statement.mapToExtension K R)
      rw [hloc i Q' hQ', hcm]
      exact hlo)
    (by
      intro i Q' hQ' R hR hlo
      have hp : (Q'.comap (Subalgebra.inclusion (subalgebra_le_awayE (O (pa i)) (pg i)))).IsPrime := Ideal.comap_isPrime _ Q'
      obtain ⟨M, hM, hMe⟩ := hz0 (pa i) _ hp R hR (hlo' i Q' hQ' R hlo)
      show ∃ M : Ideal (integralClosureIn K R (IntermediateField.adjoin k (awayE (O (pa i)) (pg i) : Set E))), M.IsMaximal ∧
        locE (awayE (O (pa i)) (pg i)) Q' = locE (integralClosureIn K R (IntermediateField.adjoin k (awayE (O (pa i)) (pg i) : Set E))) M
      rw [adjoin_awayE _ (hpg i)]
      exact ⟨M, hM, (hloc i Q' hQ').trans hMe⟩)
    hjI hFsj hjspan hFs0 hs
    (by
      intro i Q' hQ' R hR hlo
      have hp : (Q'.comap (Subalgebra.inclusion (subalgebra_le_awayE (O (pa i)) (pg i)))).IsPrime := Ideal.comap_isPrime _ Q'
      obtain ⟨h1, h2⟩ := hLIC0 (pa i) _ hp R hR (hlo' i Q' hQ' R hlo)
      have hBT : awayE (O (pa i)) (pg i) ≤
          locE (O (pa i)) (Q'.comap (Subalgebra.inclusion (subalgebra_le_awayE (O (pa i)) (pg i)))) := by
        rw [← hloc i Q' hQ']; exact le_locE_self _ Q'
      show (∀ f ∈ c R, (f : E) ∈ integralClosureIdeal (locE (awayE (O (pa i)) (pg i)) Q')
          (((Submodule.span (locE (awayE (O (pa i)) (pg i)) Q') (jf (awayE (O (pa i)) (pg i)))) ^ N' :
            Submodule (locE (awayE (O (pa i)) (pg i)) Q') E) : Set E)) ∧
        (∀ F ∈ jf (awayE (O (pa i)) (pg i)), F ^ N' ∈ integralClosureIdeal (locE (awayE (O (pa i)) (pg i)) Q')
          ((fun f : K => (f : E)) '' c R))
      rw [hloc i Q' hQ']
      refine ⟨fun f hf => ?_, fun F hF => ?_⟩
      · rw [hjp i, span_spanIn hBT]
        exact h1 f hf
      · refine hIcl.val.2 (fun O' hO' hTO => ?_)
        have hFs : F ∈ Submodule.span (locE (O (pa i)) (Q'.comap (Subalgebra.inclusion (subalgebra_le_awayE (O (pa i)) (pg i)))))
            (jf (O (pa i))) := by
          rw [hjp i] at hF
          exact spanIn_subset_of_le' hBT hF
        exact pow_mem_spanIn_of_valuation hO' hTO hN' (fun x hx => (hIcl.val.1 (h2 x hx)) O' hO' hTO) F hFs)
    R1 hR1
  obtain ⟨a', hC⟩ := hcomplete i F hF hF0
  refine ⟨a', ?_⟩
  rw [hC]
  exact ⟨Q1, hQ1, hlo1⟩

end Foliation.AllRanks.Global.Stages

end
