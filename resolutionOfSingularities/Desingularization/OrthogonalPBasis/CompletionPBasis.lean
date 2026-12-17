import Desingularization.OrthogonalPBasis.BoundedSeriesFractionField
open scoped Topology
open Filter

universe u
namespace Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap
open Desingularization.NonarchimedeanAnalysis (IsOrthonormalPBasis)
open UniformSpace

section
variable {n p : ℕ} [hp : Fact p.Prime] {F : Type u} [NormedField F] [IsUltrametricDist F]

instance instIsUltrametricDistCompletion : IsUltrametricDist (Completion F) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y =>
    Completion.induction_on₂ x y
      (isClosed_le (by fun_prop) (by fun_prop))
      fun a b => by
        rw [← Completion.coe_add, Completion.norm_coe, Completion.norm_coe, Completion.norm_coe]
        exact IsUltrametricDist.norm_add_le_max a b

abbrev toCompletion (F : Type u) [NormedField F] : F →+* Completion F := Completion.coeRingHom

lemma norm_toCompletion (x : F) : ‖toCompletion F x‖ = ‖x‖ := Completion.norm_coe x

instance instCharPCompletion [CharP F p] : CharP (Completion F) p :=
  charP_of_injective_ringHom (toCompletion F).injective p

theorem isOrthonormalPBasis_toCompletion [CharP F p] {u : Fin n → F} (hu : IsOrthonormalPBasis p u) :
    IsOrthonormalPBasis p (fun m => toCompletion F (u m)) := by
  refine ⟨fun x => ?_, fun a J => ⟨?_, fun m => ?_⟩⟩
  · have hx : x ∈ closure (Set.range (toCompletion F)) := Completion.denseRange_coe (α := F) x
    obtain ⟨s, hs, hlim⟩ := mem_closure_iff_seq_limit.mp hx
    choose y hy using hs
    have hcs : CauchySeq s := hlim.cauchySeq
    have hcR : ∀ R, CauchySeq fun k => toCompletion F (pthPowerExpansion hu (y k) R) := by
      intro R
      rw [Metric.cauchySeq_iff] at hcs ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hcs (ε ^ p) (pow_pos hε p)
      refine ⟨N, fun k hk l hl => ?_⟩
      have h1 := hN k hk l hl
      rw [← hy k, ← hy l, dist_eq_norm, ← map_sub, norm_toCompletion] at h1
      rw [dist_eq_norm, ← map_sub, norm_toCompletion]
      have h2 : ‖pthPowerExpansion hu (y k) R - pthPowerExpansion hu (y l) R‖ ^ p ≤ ‖y k - y l‖ := by
        have := norm_pthPowerExpansion_pow_le hu (y k - y l) R
        have e : pthPowerExpansion hu (y k - y l) = pthPowerExpansion hu (y k) - pthPowerExpansion hu (y l) := by
          refine pthPowerExpansion_eq_of_eq_sum hu _ ?_
          simp only [Pi.sub_apply, sub_pow_char, mul_sub, Finset.sum_sub_distrib, ← eq_sum_pthPowerExpansion hu]
        rwa [e] at this
      by_contra h3
      push Not at h3
      have := pow_le_pow_left₀ hε.le h3 p
      linarith
    choose A hA using fun R => cauchySeq_tendsto_of_complete (hcR R)
    refine ⟨A, ?_⟩
    have hlim2 : Tendsto (fun k => ∑ R, (∏ m, toCompletion F (u m) ^ (R m : ℕ)) * toCompletion F (pthPowerExpansion hu (y k) R) ^ p)
        atTop (𝓝 (∑ R, (∏ m, toCompletion F (u m) ^ (R m : ℕ)) * A R ^ p)) :=
      tendsto_finsetSum _ fun R _ => tendsto_const_nhds.mul ((hA R).pow p)
    have heq : (fun k => ∑ R, (∏ m, toCompletion F (u m) ^ (R m : ℕ)) * toCompletion F (pthPowerExpansion hu (y k) R) ^ p) = s := by
      funext k
      rw [← hy k]
      conv_rhs => rw [eq_sum_pthPowerExpansion hu (y k)]
      simp [basisMonomial, map_sum, map_mul, map_prod, map_pow]
    rw [heq] at hlim2
    exact tendsto_nhds_unique hlim hlim2
  · have hd : DenseRange (Pi.map fun (_ : Fin n → Fin p) => (toCompletion F : F → Completion F)) :=
      DenseRange.piMap fun _ => Completion.denseRange_coe
    refine isClosed_property hd (p := fun a : (Fin n → Fin p) → Completion F =>
      ‖a J‖ ^ p ≤ ‖∑ I, (∏ m, toCompletion F (u m) ^ (I m : ℕ)) * a I ^ p‖) ?_ ?_ a
    · exact isClosed_le (by fun_prop) (by fun_prop)
    · intro b
      simp only [Pi.map_apply]
      have e : (∑ I, (∏ m, toCompletion F (u m) ^ (I m : ℕ)) * toCompletion F (b I) ^ p) =
          toCompletion F (∑ I, (∏ m, u m ^ (I m : ℕ)) * b I ^ p) := by
        simp only [map_sum, map_mul, map_prod, map_pow]
      rw [e, norm_toCompletion, norm_toCompletion]
      exact (hu.2 b J).1
  · rw [norm_toCompletion]
    exact norm_basis_le_one hu m

end

end Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap
