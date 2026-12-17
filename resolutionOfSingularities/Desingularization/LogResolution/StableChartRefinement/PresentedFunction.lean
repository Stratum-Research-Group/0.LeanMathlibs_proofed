import Desingularization.LogResolution.StableChartRefinement.HenselizationInProductCharts
import Desingularization.LogResolution.StableChartRefinement.PresentedFunctionIdentityPrinciple
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.LocalUniformizationCharts Desingularization.LogResolution.ThickLocalUniformization Desingularization.LogResolution.ThickLocalUniformization.henselValues Desingularization.LogResolution.FFiniteRings.SharpClosureProperties
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [CompleteSpace Ω] [IsAlgClosed Ω]

theorem isPoint_apply_eq_presentedFunction_of_isChartRing {κ : Subfield Ω} {R : Subring Ω} (hC : IsChartRing κ R) (hκ : IsFFiniteSubfield κ)
    (hsm : ∀ σ : subring κ R hC.hκ →+* Ω, IsPoint _ σ → ∃ θ : ℝ, θ < 1 ∧ ∀ z : subring κ R hC.hκ, ‖(z : Ω)‖ < 1 → ‖σ z‖ ≤ θ)
    {A : Type u} [CommRing A] {gA : Subring A} {I : Ideal A} {F : (A →+* Ω) → Ω} {a₀ : A} (hF : IsPresentedFunctionWithResidue gA I F a₀)
    (ψ : A →+* subring κ R hC.hκ) (hψ : ∀ x ∈ I, ‖(ψ x : Ω)‖ < 1)
    (hl : IsGround gA → ∃ ι : gA →+* κ, Function.Surjective ι ∧ ∀ c : gA, ‖(ψ c : Ω) - (ι c : Ω)‖ < 1)
    (σ : subring κ R hC.hκ →+* Ω) (hσ : IsPoint _ σ) (z : subring κ R hC.hκ)
    (hz : (z : Ω) = F ((subring κ R hC.hκ).subtype.comp ψ)) : σ z = F (σ.comp ψ) := by
  classical
  letI := algebraOfLE hC.hκ
  have hR := hC.loc.le
  let S := subring κ R hC.hκ
  let inc : R →+* S := Subring.inclusion (le_subring hC.hκ)
  have hS1 : ∀ z : S, ‖(z : Ω)‖ ≤ 1 := fun z => (norm_le_one_and_exists_close_of_mem hR z.2).1
  have hptS : IsPoint S S.subtype := fun z => ⟨hS1 z, id⟩
  let ext : (R →+* Ω) → (S →+* Ω) := fun ρ => if h : IsPoint R ρ then (existsUnique_isPoint_extension hC ρ h).choose else S.subtype
  have hext : ∀ ρ, IsPoint R ρ → IsPoint S (ext ρ) ∧ (ext ρ).comp inc = ρ := fun ρ h => by
    simp only [ext, dif_pos h]; exact (existsUnique_isPoint_extension hC ρ h).choose_spec.1
  have huniq : ∀ τ : S →+* Ω, IsPoint S τ → ext (τ.comp inc) = τ := fun τ hτ => by
    have h0 : IsPoint R (τ.comp inc) := fun r => hτ (inc r)
    exact (existsUnique_isPoint_extension hC _ h0).unique (hext _ h0) ⟨hτ, rfl⟩
  have hr0 : ∀ z : S, ∃ r : R, ‖(z : Ω) - r‖ < 1 := fun z => by
    obtain ⟨-, a, ha, h1⟩ := norm_le_one_and_exists_close_of_mem hR z.2; exact ⟨⟨a, ha⟩, h1⟩
  choose r0 hr0 using hr0
  have hq : ∀ (z : S) (r : R), ‖(z : Ω) - r‖ < 1 → Ideal.Quotient.mk (Desingularization.LogResolution.ThickLocalUniformization.normLtOneIdeal R) (r0 z) = Ideal.Quotient.mk (Desingularization.LogResolution.ThickLocalUniformization.normLtOneIdeal R) r :=
    fun z r h => by
      rw [Ideal.Quotient.eq, mem_normLtOneIdeal_iff hR]
      have : ((r0 z - r : R) : Ω) = ((z : Ω) - r) - ((z : Ω) - r0 z) := by push_cast; ring
      rw [this]; exact (norm_sub_le_max _ _).trans_lt (max_lt h (hr0 z))
  let res : S →+* R ⧸ Desingularization.LogResolution.ThickLocalUniformization.normLtOneIdeal R :=
    { toFun := fun z => Ideal.Quotient.mk _ (r0 z)
      map_one' := by rw [hq 1 1 (by simp), map_one]
      map_zero' := by rw [hq 0 0 (by simp), map_zero]
      map_mul' := fun x y => by
        rw [← map_mul]; refine hq _ _ ?_
        have : ((x * y : S) : Ω) - ((r0 x * r0 y : R) : Ω) = ((x : Ω) - r0 x) * y + r0 x * ((y : Ω) - r0 y) := by
          push_cast; ring
        rw [this]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_) <;> rw [norm_mul]
        · exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) (hr0 x) (hS1 y)
        · exact mul_lt_one_of_nonneg_of_lt_one_right (hR _ (r0 x).2) (norm_nonneg _) (hr0 y)
      map_add' := fun x y => by
        rw [← map_add]; refine hq _ _ ?_
        have : ((x + y : S) : Ω) - ((r0 x + r0 y : R) : Ω) = ((x : Ω) - r0 x) + ((y : Ω) - r0 y) := by push_cast; ring
        rw [this]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (hr0 x) (hr0 y)) }
  let T : (R →+* Ω) → (A →+* Ω) := fun ρ => (ext ρ).comp ψ
  have hT : ∀ b a, Ideal.Quotient.mk (Desingularization.LogResolution.ThickLocalUniformization.normLtOneIdeal R) a = (res.comp ψ) b → IsPresentedFunctionWithResidue (groundIn κ R) (Desingularization.LogResolution.ThickLocalUniformization.normLtOneIdeal R) (fun ρ => T ρ b) a := by
    intro b a hab
    obtain ⟨_, G, a₁, hG, hGz⟩ := (ψ b).2
    have hG' : IsPresentedFunctionWithResidue (groundIn κ R) (Desingularization.LogResolution.ThickLocalUniformization.normLtOneIdeal R) G a₁ := (IsPresentedFunction.groundIn_iff_overField hκ hC.hκ fun _ => rfl).2 hG
    have h1 : ‖(ψ b : Ω) - a₁‖ < 1 := by
      rw [hGz]; exact (IsPresentedFunction.norm_sub_lt_one_and_norm_le_one hG' R.subtype (isAdmissible_normLtOneIdeal_subtype hR)).1
    have h2 : a₁ - a ∈ Desingularization.LogResolution.ThickLocalUniformization.normLtOneIdeal R := by
      rw [← Ideal.Quotient.eq, hab]; exact (hq _ _ h1).symm
    refine IsPresentedFunction.congr (IsPresentedFunction.of_sub_mem hG' h2) fun ρ hρ => ?_
    have hp := (isAdmissible_normLtOneIdeal_iff_isPoint hR ρ).1 hρ
    have := apply_comp_inclusion_eq_of_isPresentedFunctionWithResidue hC hG (ext ρ) (hext ρ hp).1 (ψ b) hGz
    rw [(hext ρ hp).2] at this
    exact this.symm
  have hJ : ∀ b ∈ I, (res.comp ψ) b = 0 := fun b hb => by
    show Ideal.Quotient.mk _ (r0 (ψ b)) = 0
    rw [hq _ 0 (by simpa using hψ b hb), map_zero]
  have hL : IsGroundLinked R Ω (groundIn κ R) (Desingularization.LogResolution.ThickLocalUniformization.normLtOneIdeal R) gA T (res.comp ψ) := fun hg => by
    obtain ⟨ι, hι, hc⟩ := hl hg
    let e : κ →+* groundIn κ R := ((Subring.inclusion hC.hκ).codRestrict (groundIn κ R) fun c => c.2)
    refine ⟨(IsPresentedFunction.isGround_groundIn_iff hC.hκ).2 hκ, e.comp ι, fun y => ?_, fun c => hq _ _ (hc c), fun ρ hρ => ?_⟩
    · obtain ⟨c, hc⟩ := hι ⟨(y : R), y.2⟩
      exact ⟨c, Subtype.ext (Subtype.ext (congrArg (fun x : κ => (x : Ω)) hc))⟩
    · have hp := (isAdmissible_normLtOneIdeal_iff_isPoint hR ρ).1 hρ
      obtain ⟨θ, h1, h2⟩ := hsm _ (hext ρ hp).1
      refine ⟨θ, h1, fun c => ?_⟩
      have e1 : ρ (e.comp ι c) = ext ρ (inc (e.comp ι c)) := (RingHom.congr_fun (hext ρ hp).2 _).symm
      rw [e1]
      show ‖ext ρ (ψ c) - _‖ ≤ θ
      rw [← map_sub]
      exact h2 _ (hc c)
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective ((res.comp ψ) a₀)
  have hH := (IsPresentedFunction.presentedFunctionComp A gA I T (res.comp ψ) hL hT hJ).2 F a₀ a hF ha
  have hH' := (IsPresentedFunction.groundIn_iff_overField hκ hC.hκ fun _ => rfl).1 hH
  have e0 : ext R.subtype = S.subtype := huniq S.subtype hptS
  have := apply_comp_inclusion_eq_of_isPresentedFunctionWithResidue hC hH' σ hσ z (by show _ = F ((ext R.subtype).comp ψ); rw [e0]; exact hz)
  rw [← this]
  show F ((ext (σ.comp inc)).comp ψ) = _
  rw [huniq σ hσ]

variable [Desingularization.LogResolution.IsPerfectPrimeField k]

theorem exists_isChartRing_uniform_bound_isPoint {κ : Subfield Ω} {L : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) L) (hG : C.IsCenterOfFiniteType κ) (hT : IsFull (normValuation Ω) L) :
    ∃ hC : IsChartRing κ C.R.toSubring, ∀ σ : subring κ C.R.toSubring hC.hκ →+* Ω, IsPoint _ σ →
      ∃ θ : ℝ, θ < 1 ∧ ∀ z : subring κ C.R.toSubring hC.hκ, ‖(z : Ω)‖ < 1 → ‖σ z‖ ≤ θ := by
  obtain ⟨p, _, _, hk⟩ := exists_prime_charP_and_algebraMap_mem_bot k Ω
  have hC := ToricMonomialization.isChartRing_centerRing hk p hG hT
  refine ⟨hC, fun π hπ => ?_⟩
  have hd := ToricMonomialization.isNoetherianLocalClosure_centerRing hk p C hT
  have hch := ToricMonomialization.isNoetherianRing_centerRing_and_small_mem_pow hk p C hT
  have hH : ((ToricMonomialization.centerRingClosure C : Subring Ω) : Set Ω) ⊆ completionImage C.R.toSubring := closure_subset_completionImage hC.loc.le hch.1 hch.2
  have hle : subring κ C.R.toSubring hC.hκ ≤ ToricMonomialization.centerRingClosure C := fun x hx =>
    ToricMonomialization.mem_centerRingClosure_of_mem_localHenselization (κ := κ) C hch.1 (by rw [ToricMonomialization.localHenselization_centerRing_eq_henselValues]; exact hx)
  obtain ⟨σ, s1, s2⟩ := ToricMonomialization.exists_ringHom_extend_isPoint hC hH hle π hπ
  have hu : ∀ i, ‖((ToricMonomialization.toCenterRingClosure C ∘ LocalUniformizationCharts.paramInRing C) i : Ω)‖ < 1 := fun i => ToricMonomialization.normValuation_lt_one_iff.1 (C.params_mem_and_valuation_lt_one _).2
  let δ : ℝ≥0 := Finset.univ.sup fun i => ‖σ ((ToricMonomialization.toCenterRingClosure C ∘ LocalUniformizationCharts.paramInRing C) i)‖₊
  have d1 : δ < 1 := (Finset.sup_lt_iff (by simp)).2 fun i _ => by exact_mod_cast (s1 _).2 (hu i)
  refine ⟨δ, by exact_mod_cast d1, fun z hz => ?_⟩
  have := ToricMonomialization.norm_le_pow_of_mem_span_pow σ (fun x => (s1 x).1) _ δ.2
    (fun i => by exact_mod_cast Finset.le_sup (f := fun i => ‖σ ((ToricMonomialization.toCenterRingClosure C ∘ LocalUniformizationCharts.paramInRing C) i)‖₊) (Finset.mem_univ i))
    1 ⟨z, hle z.2⟩ (by rw [pow_one]; exact hd.max _ hz)
  rwa [pow_one, s2] at this

theorem presentedFunction_mem_and_point_apply_eq {κ : Subfield Ω} {L : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) L) (hG : C.IsCenterOfFiniteType κ) (hT : IsFull (normValuation Ω) L)
    (S : Subalgebra k Ω) (hS : (S : Set Ω) = localHenselization κ (normValuation Ω) C.R) (σ : S →ₐ[k] Ω)
    (hσ : ∀ f : S, ‖σ f‖ ≤ 1 ∧ (‖(f : Ω)‖ < 1 → ‖σ f‖ < 1))
    {A : Type u} [CommRing A] {gA : Subring A} {I : Ideal A} {F : (A →+* Ω) → Ω} {a₀ : A}
    (hF : IsPresentedFunctionWithResidue gA I F a₀) (ψ : A →+* S) (hψ : ∀ x ∈ I, ‖(ψ x : Ω)‖ < 1)
    (hl : IsGround gA → ∃ ι : gA →+* κ, Function.Surjective ι ∧ ∃ ρ : ℝ, ρ < 1 ∧ ∀ c : gA, ‖(ψ c : Ω) - (ι c : Ω)‖ ≤ ρ) :
    ∃ h : F ((S.val : S →+* Ω).comp ψ) ∈ S, σ ⟨_, h⟩ = F ((σ : S →+* Ω).comp ψ) := by
  have hw : ∀ c : k, c ≠ 0 → normValuation Ω (algebraMap k Ω c) = 1 := fun c hc => by
    obtain ⟨p, _, _, hk⟩ := exists_prime_charP_and_algebraMap_mem_bot k Ω
    exact Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.FrobeniusFiniteness.valuation_algebraMap_eq_one_of_ne_zero hk p c hc
  have hm : F ((S.val : S →+* Ω).comp ψ) ∈ S := by
    rw [← SetLike.mem_coe, hS]
    exact (henselianFunctionValuesMemHenselization hw κ L C hG A gA I F a₀ _ hF (fun z => by rw [← hS]; exact (ψ z).2) hψ hl).1
  refine ⟨hm, ?_⟩
  obtain ⟨hC, hsm⟩ := exists_isChartRing_uniform_bound_isPoint C hG hT
  have e : S.toSubring = subring κ C.R.toSubring hC.hκ := SetLike.ext' (hS.trans (ToricMonomialization.localHenselization_centerRing_eq_henselValues κ C))
  exact isPoint_apply_eq_presentedFunction_of_isChartRing hC (isFFiniteSubfield_of_isCenterOfFiniteType hG) hsm hF ((Subring.inclusion e.le).comp ψ) hψ
    (fun hg => let ⟨ι, h1, _, h2, h3⟩ := hl hg; ⟨ι, h1, fun c => (h3 c).trans_lt h2⟩)
    (σ.toRingHom.comp (Subring.inclusion e.ge)) (fun f => hσ ⟨f, e.ge f.2⟩) ⟨_, e.le hm⟩ rfl

theorem exists_lt_one_norm_sub_le_of_le_on_subfield {κ : Subfield Ω} {L : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) L) (hG : C.IsCenterOfFiniteType κ) (hT : IsFull (normValuation Ω) L)
    (S : Subalgebra k Ω) (hS : (S : Set Ω) = localHenselization κ (normValuation Ω) C.R) (h : C.R ≤ S) (π ρ : S →ₐ[k] Ω) (hπ : IsCentredPoint S ![] π)
    (hρ : IsCentredPoint S ![] ρ) (hc : ∀ f, ‖ρ f - π f‖ < 1) (hl : ∃ θ : ℝ, θ < 1 ∧ ∀ f : S, (f : Ω) ∈ κ → ‖ρ f - π f‖ ≤ θ) :
    ∃ θ : ℝ, θ < 1 ∧ ∀ f, ‖ρ f - π f‖ ≤ θ := by
  have hw : ∀ c : k, c ≠ 0 → normValuation Ω (algebraMap k Ω c) = 1 := fun c hc => NNReal.eq (norm_algebraMap_eq_one_of_ne_zero c hc)
  obtain ⟨θ, h1, h2⟩ := hl
  obtain ⟨θ', h1', h2'⟩ := LocalUniformizationCharts.TrivialOnGroundField.uniformlyCloseOfLinked_of_isTrivialOn hw κ L C hG Ω (normValuation Ω) (π.comp (Subalgebra.inclusion h))
    (ρ.comp (Subalgebra.inclusion h))
    (fun f => ⟨ToricMonomialization.normValuation_le_one_iff.2 (hπ.1 _).1, fun hf => ToricMonomialization.normValuation_lt_one_iff.2 ((hπ.1 _).2 (ToricMonomialization.normValuation_lt_one_iff.1 hf))⟩)
    (fun f => ToricMonomialization.normValuation_lt_one_iff.2 (hc _))
    ⟨θ.toNNReal, Real.toNNReal_lt_one.2 h1, fun f hf => by
      exact (Real.le_toNNReal_iff_coe_le ((norm_nonneg _).trans (h2 0 κ.zero_mem))).2
        (h2 (Subalgebra.inclusion h f) hf)⟩
  exact ⟨θ', by exact_mod_cast h1', ((pointsExtendToHenselization hw κ L C hG hT S h hS).2.1 π hπ ρ hρ).2 θ' fun f => h2' f⟩

end Desingularization.LogResolution.PushedBall
