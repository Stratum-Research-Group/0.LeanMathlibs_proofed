import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.CenterRingClosure
open IntermediateField
open scoped NNReal
universe u

namespace Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts Desingularization.LogResolution.ThickLocalUniformization.henselValues Desingularization.LogResolution.FFiniteRings.SharpClosureProperties
open Desingularization.LogResolution.PushedBall (normValuation adjoinTuple IsGaussTuple)

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κ : Subfield Ω} {K : IntermediateField k Ω}

theorem norm_le_pow_of_mem_span_pow {T : Type u} [CommRing T] (σ : T →+* Ω) (h : ∀ f, ‖σ f‖ ≤ 1) {m : ℕ} (z : Fin m → T) {δ : ℝ} (h0 : 0 ≤ δ)
    (hz : ∀ i, ‖σ (z i)‖ ≤ δ) : ∀ N : ℕ, ∀ f ∈ Ideal.span (Set.range z) ^ N, ‖σ f‖ ≤ δ ^ N
  | 0, f, _ => by rw [pow_zero]; exact h f
  | N + 1, f, hf => by
    rw [pow_succ] at hf
    refine Submodule.mul_induction_on hf (fun a ha b hb => ?_) fun x y hx hy => by rw [map_add]; exact DualDerivations.norm_add_le_of_le hx hy
    rw [map_mul, pow_succ]
    exact DualDerivations.norm_mul_le_of_le (norm_le_pow_of_mem_span_pow σ h z h0 hz N a ha) (MonomialBoundsOnBall.norm_map_le_of_mem_span σ h _ δ h0 (by rintro _ ⟨i, rfl⟩; exact hz i) b hb)

theorem exists_ringHom_extend_isPoint [CompleteSpace Ω] [IsAlgClosed Ω] {R T : Subring Ω} (hC : IsChartRing κ R) (hT : (T : Set Ω) ⊆ completionImage R)
    (hle : subring κ R hC.hκ ≤ T) (π : subring κ R hC.hκ →+* Ω) (hπ : IsPoint _ π) :
    ∃ σ : T →+* Ω, IsPoint T σ ∧ ∀ z : subring κ R hC.hκ, σ ⟨z, hle z.2⟩ = π z := by
  have h0 : IsPoint R (π.comp (Subring.inclusion (le_subring hC.hκ))) := fun r => hπ ⟨r, le_subring hC.hκ r.2⟩
  obtain ⟨σ, h1, h2⟩ := exists_isPoint_extension_of_subset_completionImage hC hT _ h0
  have := (existsUnique_isPoint_extension hC _ h0).unique (y₁ := σ.comp (Subring.inclusion hle)) (y₂ := π)
    ⟨fun x => h1 ⟨x, hle x.2⟩, RingHom.ext fun r => by
      have := h2 ⟨r, hle (le_subring hC.hκ r.2)⟩ (algebraMap R _ r) (extendPointToCompletion_algebraMap _ _ _ r)
      rw [extendPointToCompletion_algebraMap] at this; exact this⟩ ⟨hπ, rfl⟩
  exact ⟨σ, h1, fun z => RingHom.congr_fun this z⟩

theorem henselizationPointExtension_of_charP [CompleteSpace Ω] [IsAlgClosed Ω] (p : ℕ) [Fact p.Prime] [CharP Ω p]
    (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) : HenselizationPointExtension k Ω := by
  intro κ K C hG hT S h hS
  have hC := isChartRing_centerRing hk p hG hT
  have e : S.toSubring = subring κ C.R.toSubring hC.hκ := SetLike.ext' (hS.trans (localHenselization_centerRing_eq_henselValues κ C))
  let dn : (S →ₐ[k] Ω) → (subring κ C.R.toSubring hC.hκ →+* Ω) := fun π => π.toRingHom.comp (Subring.inclusion e.ge)
  have hdn : ∀ π, IsValuationPoint S ![] π → IsPoint _ (dn π) := fun π hπ f => hπ.1 ⟨f, e.ge f.2⟩
  refine ⟨fun π hπ => ?_, fun π hπ ρ hρ => ⟨fun hc f => ?_, fun θ hc f => ?_⟩, fun z => ⟨hC.hκ, ?_⟩⟩
  · obtain ⟨π', ⟨h1, h2⟩, hu⟩ := existsUnique_isPoint_extension hC π.toRingHom hπ.1
    let π₁ : S →ₐ[k] Ω :=
      { π'.comp (Subring.inclusion e.le) with
        commutes' := fun c => ringHom_apply_eq_of_mem_bot p (subring κ _ hC.hκ).subtype π' Subtype.val_injective ⟨_, e.le (S.algebraMap_mem c)⟩ (hk c) }
    refine ⟨π₁, ⟨⟨fun f => h1 ⟨f, e.le f.2⟩, fun i => i.elim0⟩, AlgHom.ext fun r => RingHom.congr_fun h2 r⟩, fun ρ hρ => ?_⟩
    have := hu (dn ρ) ⟨hdn ρ hρ.1, RingHom.ext fun r => AlgHom.congr_fun hρ.2 r⟩
    exact AlgHom.ext fun f => RingHom.congr_fun this ⟨f, e.le f.2⟩
  · exact norm_sub_lt_one_of_isPoint hC.loc.le hC.hκ (dn π) (dn ρ) (hdn π hπ) (hdn ρ hρ) hc ⟨f, e.le f.2⟩
  · have hd := isNoetherianLocalClosure_centerRing hk p C hT
    have hch := isNoetherianRing_centerRing_and_small_mem_pow hk p C hT
    have hH : ((centerRingClosure C : Subring Ω) : Set Ω) ⊆ completionImage C.R.toSubring := closure_subset_completionImage hC.loc.le hch.1 hch.2
    have hle : subring κ C.R.toSubring hC.hκ ≤ centerRingClosure C := fun x hx => mem_centerRingClosure_of_mem_localHenselization (κ := κ) C hch.1 (by rw [localHenselization_centerRing_eq_henselValues]; exact hx)
    have ext : ∀ π : S →ₐ[k] Ω, IsValuationPoint S ![] π → ∃ σ : centerRingClosure C →+* Ω, IsPoint _ σ ∧ (∀ r : C.R, σ (toCenterRingClosure C r) = π ⟨r, h r.2⟩) ∧
        σ ⟨f, hle (e.le f.2)⟩ = π f := fun π hπ => by
      obtain ⟨σ, h1, h2⟩ := exists_ringHom_extend_isPoint hC hH hle (dn π) (hdn π hπ)
      exact ⟨σ, h1, fun r => h2 ⟨r, le_subring hC.hκ r.2⟩, h2 ⟨f, e.le f.2⟩⟩
    obtain ⟨σ, s1, s2, s3⟩ := ext π hπ
    obtain ⟨τ, t1, t2, t3⟩ := ext ρ hρ
    have hu : ∀ i, ‖((toCenterRingClosure C ∘ paramInRing C) i : Ω)‖ < 1 := fun i => normValuation_lt_one_iff.1 (C.params_mem_and_valuation_lt_one _).2
    obtain ⟨δ, d0, d1, hδ⟩ := exists_norm_le_lt_one (F := Ω) (Fin.append (fun i => σ ((toCenterRingClosure C ∘ paramInRing C) i)) fun i => τ ((toCenterRingClosure C ∘ paramInRing C) i))
      fun i => by
        induction i using Fin.addCases with
        | left i => rw [Fin.append_left]; exact (s1 _).2 (hu i)
        | right i => rw [Fin.append_right]; exact (t1 _).2 (hu i)
    have h0 : 0 ≤ θ := (norm_nonneg _).trans (hc 0)
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε d1
    obtain ⟨r, hr⟩ := hd.dec N ⟨f, hle (e.le f.2)⟩
    have a1 := norm_le_pow_of_mem_span_pow σ (fun x => (s1 x).1) _ d0 (fun i => by simpa using hδ (Fin.castAdd _ i)) N _ hr
    have a2 := norm_le_pow_of_mem_span_pow τ (fun x => (t1 x).1) _ d0 (fun i => by simpa only [Fin.append_right] using hδ (Fin.natAdd _ i)) N _ hr
    rw [map_sub, s2, s3] at a1
    rw [map_sub, t2, t3] at a2
    rw [show ρ f - π f = (ρ ⟨r, h r.2⟩ - π ⟨r, h r.2⟩) + ((ρ f - ρ ⟨r, h r.2⟩) - (π f - π ⟨r, h r.2⟩)) by ring]
    exact (norm_add_le _ _).trans (add_le_add (hc r) ((DualDerivations.norm_sub_le_of_le a2 a1).trans hN.le))
  · letI := algebraOfLE hC.hκ
    obtain ⟨_, F, a, hF, hz⟩ := e.le z.2
    refine ⟨F, a, ?_, hF, fun π hπ => apply_comp_inclusion_eq_of_isPresentedFunctionWithResidue hC hF (dn π) (hdn π hπ) ⟨z, e.le z.2⟩ hz⟩
    rw [hz]; exact ((closedUnderRingOperations κ _).2.2.2.2.1 F a hF _ (isAdmissible_normLtOneIdeal_subtype hC.loc.le)).1

end Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization
