import Foliation.AllRanks.Global.InvariantIdeals.DerivationPreservesIntermediateFields

universe u

set_option synthInstance.maxHeartbeats 400000

namespace Foliation.AllRanks.Global.InvariantIdeals

open Statement.RationalCharts

theorem extendedFoliation_inter_derivationsPreserving {k E : Type u} [Field k] [CharZero k] [Field E] [Algebra k E]
    (K K' : IntermediateField k E) (hK : Algebra.IsAlgebraic K E) (hKK' : K ≤ K')
    (F : Submodule K (Derivation k K K)) [Module.Finite K F] :
    ∃ θ : Fin (Module.finrank K F) → Derivation k E E, LinearIndependent E θ ∧
      ∀ η : Derivation k E E, (η ∈ extendedFoliation K F ∧ η ∈ derivationsPreserving K') ↔
        ∃ c : Fin (Module.finrank K F) → E, (∀ i, c i ∈ K') ∧ η = ∑ i, c i • θ i := by
  obtain ⟨D, θ, hDF, hD, hθ, hind, hspan⟩ := exists_extension_basis K hK F
  have hθK : ∀ i, θ i ∈ derivationsPreserving K := fun i a ha => by
    rw [show a = ((⟨a, ha⟩ : K) : E) from rfl, hθ]
    exact (D i ⟨a, ha⟩).2
  have hθK' : ∀ i, θ i ∈ derivationsPreserving K' := fun i => derivationsPreserving_mono K K K' hK le_rfl hKK' (θ i) (hθK i)
  refine ⟨θ, hind, fun η => ⟨?_, ?_⟩⟩
  · rintro ⟨hF, hP⟩
    rw [hspan] at hF
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun E).1 hF
    refine ⟨c, coeffs_mem_of_derivationsPreserving K K' hK hKK' D θ hθ hind c (by rw [hc]; exact hP), hc.symm⟩
  · rintro ⟨c, hc, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [hspan]
      exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
    · intro a ha
      rw [derivation_finsetSum_apply]
      refine K'.sum_mem (fun i _ => ?_)
      rw [Derivation.smul_apply, smul_eq_mul]
      exact K'.mul_mem (hc i) (hθK' i a ha)

theorem lmu_extension_of_span_eq
    (h1 : ∀ (k E : Type u) [Field k] [CharZero k] [IsAlgClosed k] [Field E] [Algebra k E] [IsAlgClosed E]
      (K : IntermediateField k E), Algebra.IsAlgebraic K E → ∀ F : Submodule K (Derivation k K K),
      ∀ K' K'' : IntermediateField k E, K ≤ K' → ∀ h' : K' ≤ K'',
      ∀ (μ : AddValuation K' (WithTop ℤ)) (μ'' : AddValuation K'' (WithTop ℤ)),
        Statement.CompleteModels.IsDivisorial k μ → Statement.CompleteModels.IsDivisorial k μ'' →
        (∃ e : ℕ, 0 < e ∧ ∀ x : K', μ'' (IntermediateField.inclusion h' x) = e • μ x) →
        foliationValuationLattice K F K'' μ'' = derivationSpan (valuationRingIn K'' μ'') (foliationValuationLattice K F K' μ)) :
    LatticeFiniteExtension.{u} := by
  intro k E _ _ _ _ _ _ K hK F K' K'' hKK' h' μ μ'' hdiv hdiv'' hext
  have hfirst := h1 k E K hK F K' K'' hKK' h' μ μ'' hdiv hdiv'' hext
  refine ⟨hfirst, le_antisymm (lmu_inter_baseChange_subset k E K F K' K'' h' μ μ'' hdiv hdiv'' hext) ?_⟩
  intro θ hθ
  refine ⟨?_, hθ.2.1⟩
  rw [hfirst]
  refine ⟨1, fun _ => 1, fun _ => θ, fun _ => ?_, fun _ => hθ, by simp⟩
  refine ⟨K''.one_mem, ?_⟩
  have : (⟨1, K''.one_mem⟩ : K'') = 1 := rfl
  rw [this, AddValuation.map_one]

end Foliation.AllRanks.Global.InvariantIdeals
