import Foliation.Curves.Local.Derivations.EmbeddingIntoCompletedAlgClosure

open UniformSpace

universe u

namespace Foliation.Curves.LocalToGlobal

open Local.Derivations

set_option maxHeartbeats 1000000 in

theorem exists_ambient_frame_of_fg {k K : Type u} [Field k] [CharZero k] [Field K] [Algebra k K]
    (hfg : (⊤ : IntermediateField k K).FG) (ν : AddValuation K (WithTop ℝ))
    (htriv : ∀ c : k, c ≠ 0 → ν (algebraMap k K c) = 0) (hnt : ∃ f : K, f ≠ 0 ∧ ν f ≠ 0) :
    ∃ (Ω : Type u) (_ : NormedField Ω) (_ : IsUltrametricDist Ω) (_ : Algebra k Ω) (ι : K →ₐ[k] Ω)
      (F : MonomialFrame ι.fieldRange), IsStandardFramedSetup ι.fieldRange F ∧ ∀ a : K, ‖ι a‖ = expNegWithTop (ν a) := by
  classical
  haveI : Fact (∃ f : K, f ≠ 0 ∧ ν f ≠ 0) := ⟨hnt⟩
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  letI : Algebra k (CompletedAlgClosure ν) := RingHom.toAlgebra ((toCompletedAlgClosure ν).comp (algebraMap k K))
  let ι : K →ₐ[k] CompletedAlgClosure ν := { toCompletedAlgClosure ν with commutes' := fun _ => rfl }
  set K' : IntermediateField k (CompletedAlgClosure ν) := ι.fieldRange with hK'
  have hmemK' : ∀ a : K, ι a ∈ K' := fun a => AlgHom.mem_fieldRange.mpr ⟨a, rfl⟩
  have hnorm : ∀ a : K, ‖ι a‖ = expNegWithTop (ν a) := fun a => norm_toCompletedAlgClosure ν a
  have hsetup : IsCompletedAlgClosureSetup K' := by
    refine ⟨?_, ?_, ?_, inferInstance, inferInstance, ?_⟩
    · obtain ⟨s, hs⟩ := hfg
      refine ⟨s.image ι, ?_⟩
      rw [Finset.coe_image, hK', AlgHom.fieldRange_eq_map, ← hs, IntermediateField.adjoin_map]
    · intro c hc
      show ‖ι (algebraMap k K c)‖ = 1
      rw [hnorm, htriv c hc, show (0 : WithTop ℝ) = ((0 : ℝ) : WithTop ℝ) from rfl, expNegWithTop_coe,
        neg_zero, Real.exp_zero]
    · obtain ⟨f, hf0, hf⟩ := hnt
      refine ⟨ι f, hmemK' f, (map_ne_zero_iff _ ι.toRingHom.injective).mpr hf0, ?_⟩
      have htop : ν f ≠ ⊤ := fun h => hf0 ((AddValuation.top_iff ν).mp h)
      obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp htop
      have hr0 : r ≠ 0 := by rintro rfl; exact hf (by rw [← hr]; rfl)
      rw [hnorm, ← hr, expNegWithTop_coe, Ne, Real.exp_eq_one_iff, neg_eq_zero]
      exact hr0
    · refine (denseRange_algClosureInValuationCompletion ν).mono ?_
      rintro _ ⟨e, rfl⟩
      obtain ⟨p, hp0, hp⟩ := exists_polynomial_of_algClosureInValuationCompletion ν e
      rw [SetLike.mem_coe, mem_relAlgClosure_iff_isAlgebraic]
      let φ : WithValuationNorm ν →+* K' := ((toCompletedAlgClosure ν).codRestrict K' hmemK' : K →+* K')
      have hφ : Function.Injective φ := φ.injective
      refine ⟨p.map φ, (Polynomial.map_ne_zero_iff hφ).mpr hp0, ?_⟩
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      have hc : (algebraMap K' (CompletedAlgClosure ν)).comp φ =
          (algebraMap (AlgClosureInValuationCompletion ν) (CompletedAlgClosure ν)).comp (algebraMap (WithValuationNorm ν) (AlgClosureInValuationCompletion ν)) := RingHom.ext fun _ => rfl
      rw [hc]; exact hp
  have hStdK : IsStandardSetup K' := ⟨inferInstance, inferInstance, hsetup⟩
  obtain ⟨F, hF⟩ := exists_frame_of_isStandardSetup K' hStdK
  exact ⟨CompletedAlgClosure ν, inferInstance, inferInstance, inferInstance, ι, F, ⟨hStdK, hF⟩, hnorm⟩

end Foliation.Curves.LocalToGlobal
