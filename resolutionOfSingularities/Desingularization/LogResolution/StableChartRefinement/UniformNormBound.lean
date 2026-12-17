import Desingularization.LogResolution.StableChartRefinement.HenselizationInProductCharts
import Desingularization.LogResolution.StableChartRefinement.PresentedFunctionIdentityPrinciple
import Desingularization.LogResolution.StableChartRefinement.HenselizationSubalgebra
import Desingularization.LogResolution.StableChartRefinement.GaussExtension
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.LocalHenselizationNorms
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.ThickLocalUniformization Desingularization.LogResolution.ThickLocalUniformization.henselValues Desingularization.LogResolution.FFiniteRings.SharpClosureProperties

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω] [IsAlgClosed Ω] {κ : Subfield Ω}
  {R : Subring Ω}

theorem exists_uniform_norm_bound_of_isPoint (hC : IsChartRing κ R) (σ : subring κ R hC.hκ →+* Ω) (hσ : IsPoint _ σ) :
    ∃ θ : ℝ, θ < 1 ∧ ∀ z : subring κ R hC.hκ, ‖(z : Ω)‖ < 1 → ‖σ z‖ ≤ θ := by
  haveI := hC.noeth
  let π := σ.comp (Subring.inclusion (le_subring hC.hκ))
  have hπ : IsPoint R π := fun r => hσ _
  have hA := (isAdmissible_normLtOneIdeal_iff_isPoint hC.loc.le π).2 hπ
  obtain ⟨π', h1, h2⟩ := exists_isPoint_extension_of_subset_completionImage hC (S := subring κ R hC.hκ) (henselValues_subset_completionImage hC.loc.le hC.noeth) π hπ
  have h3 : π'.comp (Subring.inclusion (le_subring hC.hκ)) = π := RingHom.ext fun r =>
    (h2 (Subring.inclusion (le_subring hC.hκ) r) (algebraMap R _ r) (extendPointToCompletion_algebraMap hC.noeth _ _ r)).trans (extendPointToCompletion_algebraMap hC.noeth _ _ r)
  have e : σ = π' := (existsUnique_isPoint_extension hC π hπ).unique ⟨hσ, rfl⟩ ⟨h1, h3⟩
  obtain ⟨θ, -, t1, ht⟩ := ExtensionToCompletion.exists_norm_le_pow_of_mem_pow _ (Ideal.FG.map (IsNoetherian.noetherian (Desingularization.LogResolution.ThickLocalUniformization.normLtOneIdeal R)) _)
    (extendPointToCompletion hC.noeth π hA) (isCompletionExtension_extendPointToCompletion hC.noeth π hA).2
  refine ⟨θ, t1, fun z hz => ?_⟩
  have hz' := henselValues_subset_completionImage hC.loc.le hC.noeth z.2
  rw [completionImage_eq_range hC.loc.le hC.noeth] at hz'
  obtain ⟨c, hc⟩ := hz'
  rw [e, h2 z c hc]
  obtain ⟨s, rfl⟩ := AdicCompletion.mk_surjective _ _ c
  have k1 := ExtensionToCompletion.mk_sub_algebraMap_mem_map_pow _ (IsNoetherian.noetherian (Desingularization.LogResolution.ThickLocalUniformization.normLtOneIdeal R)) s 1
  rw [pow_one] at k1
  have k2 := (isCompletionExtension_extendPointToCompletion hC.noeth _ (isAdmissible_normLtOneIdeal_subtype hC.loc.le)).2.2 _ k1
  rw [map_sub, extendPointToCompletion_algebraMap] at k2
  have k3 : s 1 ∈ Desingularization.LogResolution.ThickLocalUniformization.normLtOneIdeal R := (mem_normLtOneIdeal_iff hC.loc.le _).2 (by
    have : ((s 1 : R) : Ω) = z - (extendPointToCompletion hC.noeth _ (isAdmissible_normLtOneIdeal_subtype hC.loc.le) (AdicCompletion.mk _ _ s) - R.subtype (s 1)) := by
      rw [hc]; simp
    rw [this]; exact (norm_sub_le_max _ _).trans_lt (max_lt hz k2))
  have k4 := add_mem k1 (Ideal.mem_map_of_mem _ k3)
  rw [sub_add_cancel] at k4
  simpa using ht 1 _ (by simpa using k4)

theorem exists_residueMap_eq_mk_iff_norm_sub_lt_one (hC : IsChartRing κ R) : ∃ res : subring κ R hC.hκ →+* R ⧸ Desingularization.LogResolution.ThickLocalUniformization.normLtOneIdeal R,
    ∀ (z : subring κ R hC.hκ) (r : R), res z = Ideal.Quotient.mk _ r ↔ ‖(z : Ω) - r‖ < 1 := by
  let S := subring κ R hC.hκ
  have hS : ∀ x ∈ S, ‖x‖ ≤ 1 := fun x hx => (norm_le_one_and_exists_close_of_mem hC.loc.le hx).1
  let i : R →+* S := Subring.inclusion (le_subring hC.hκ)
  have hi : ∀ r, r ∈ Desingularization.LogResolution.ThickLocalUniformization.normLtOneIdeal R ↔ i r ∈ Desingularization.LogResolution.ThickLocalUniformization.normLtOneIdeal S := fun r => by rw [mem_normLtOneIdeal_iff hC.loc.le, mem_normLtOneIdeal_iff hS]; rfl
  let q := Ideal.quotientMap (Desingularization.LogResolution.ThickLocalUniformization.normLtOneIdeal S) i (fun r hr => (hi r).1 hr)
  have hq : Function.Bijective q := by
    refine ⟨Ideal.quotientMap_injective' fun r hr => (hi r).2 hr, fun y => ?_⟩
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨-, a, ha, h1⟩ := norm_le_one_and_exists_close_of_mem hC.loc.le z.2
    refine ⟨Ideal.Quotient.mk _ ⟨a, ha⟩, ?_⟩
    show Ideal.Quotient.mk (Desingularization.LogResolution.ThickLocalUniformization.normLtOneIdeal S) (i ⟨a, ha⟩) = _
    rw [eq_comm, Ideal.Quotient.eq, mem_normLtOneIdeal_iff hS]; exact h1
  let E := RingEquiv.ofBijective q hq
  refine ⟨E.symm.toRingHom.comp (Ideal.Quotient.mk _), fun z r => ?_⟩
  show E.symm (Ideal.Quotient.mk _ z) = _ ↔ _
  rw [RingEquiv.symm_apply_eq]
  show _ = Ideal.Quotient.mk (Desingularization.LogResolution.ThickLocalUniformization.normLtOneIdeal S) (i r) ↔ _
  rw [Ideal.Quotient.eq, mem_normLtOneIdeal_iff hS]; rfl

theorem exists_eq_apply_of_isPresentedFunctionWithResidue (hC : IsChartRing κ R) (hκ : IsFFiniteSubfield κ) {A : Type u} [CommRing A] {gA : Subring A} {I : Ideal A}
    {F : (A →+* Ω) → Ω} {a₀ : A} (hF : IsPresentedFunctionWithResidue gA I F a₀) (ρ : A →+* subring κ R hC.hκ)
    (hρ : ∀ a ∈ I, ‖(ρ a : Ω)‖ < 1)
    (hl : IsGround gA → ∃ ι : gA →+* κ, Function.Surjective ι ∧ ∀ c : gA, ‖(ρ c : Ω) - ι c‖ < 1) :
    ∃ z : subring κ R hC.hκ, ∀ σ : subring κ R hC.hκ →+* Ω, IsPoint _ σ → F (σ.comp ρ) = σ z := by
  classical
  letI := algebraOfLE hC.hκ
  let S := subring κ R hC.hκ
  have hS : ∀ x ∈ S, ‖x‖ ≤ 1 := fun x hx => (norm_le_one_and_exists_close_of_mem hC.loc.le hx).1
  let i : R →+* S := Subring.inclusion (le_subring hC.hκ)
  obtain ⟨res, hres⟩ := exists_residueMap_eq_mk_iff_norm_sub_lt_one hC
  let ext : (R →+* Ω) → (S →+* Ω) := fun π => if h : IsPoint R π then (existsUnique_isPoint_extension hC π h).exists.choose else S.subtype
  have hext : ∀ π, IsPoint R π → IsPoint S (ext π) ∧ (ext π).comp i = π := fun π h => by
    simp only [ext, dif_pos h]; exact (existsUnique_isPoint_extension hC π h).exists.choose_spec
  have hext' : ∀ σ : S →+* Ω, IsPoint S σ → ext (σ.comp i) = σ := fun σ h =>
    (existsUnique_isPoint_extension hC (σ.comp i) fun r => h _).unique (hext _ fun r => h _) ⟨h, rfl⟩
  have hT : ∀ b a, Ideal.Quotient.mk (Desingularization.LogResolution.ThickLocalUniformization.normLtOneIdeal R) a = (res.comp ρ) b →
      IsPresentedFunctionWithResidue (groundIn κ R) (Desingularization.LogResolution.ThickLocalUniformization.normLtOneIdeal R) (fun π => ((ext π).comp ρ) b) a := fun b a hab => by
    obtain ⟨_, f, a₁, hf, hz⟩ := (ρ b).2
    have hf' := (IsPresentedFunction.groundIn_iff_overField hκ hC.hκ fun _ => rfl).2 hf
    have h1 := (IsPresentedFunction.norm_sub_lt_one_and_norm_le_one hf' R.subtype (isAdmissible_normLtOneIdeal_subtype hC.loc.le)).1
    rw [← hz] at h1
    have h2 := (hres (ρ b) a).1 hab.symm
    refine IsPresentedFunction.of_sub_mem (IsPresentedFunction.congr hf' fun π hπ => ?_) ((mem_normLtOneIdeal_iff hC.loc.le _).2 ?_)
    · have hp := hext π ((isAdmissible_normLtOneIdeal_iff_isPoint hC.loc.le π).1 hπ)
      have := apply_comp_inclusion_eq_of_isPresentedFunctionWithResidue hC hf (ext π) hp.1 (ρ b) hz
      rw [show (ext π).comp (Subring.inclusion (le_subring hC.hκ)) = π from hp.2] at this
      exact this.symm
    · have : ((a₁ - a : R) : Ω) = ((ρ b : Ω) - a) - ((ρ b : Ω) - R.subtype a₁) := by simp
      rw [this]; exact (norm_sub_le_max _ _).trans_lt (max_lt h2 h1)
  have hL : IsGroundLinked R Ω (groundIn κ R) (Desingularization.LogResolution.ThickLocalUniformization.normLtOneIdeal R) gA (fun π => (ext π).comp ρ) (res.comp ρ) := fun hg => by
    obtain ⟨ι, hι, hc⟩ := hl hg
    let j : κ →+* groundIn κ R := (Subring.inclusion hC.hκ).codRestrict _ fun c => c.2
    refine ⟨(IsPresentedFunction.isGround_groundIn_iff hC.hκ).2 hκ, j.comp ι, fun y => ?_, fun c => (hres _ _).2 (hc c), fun π hπ => ?_⟩
    · obtain ⟨c, hc'⟩ := hι ⟨y.1, y.2⟩
      exact ⟨c, Subtype.ext (Subtype.ext (show ((ι c : κ) : Ω) = _ from congrArg Subtype.val hc'))⟩
    · have hp := hext π ((isAdmissible_normLtOneIdeal_iff_isPoint hC.loc.le π).1 hπ)
      obtain ⟨θ, t1, ht⟩ := exists_uniform_norm_bound_of_isPoint hC (ext π) hp.1
      refine ⟨θ, t1, fun c => ?_⟩
      have := ht (ρ c - i (j (ι c))) (hc c)
      rwa [map_sub, show ext π (i (j (ι c))) = π (j (ι c)) from RingHom.congr_fun hp.2 _] at this
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective ((res.comp ρ) a₀)
  have hG := (IsPresentedFunction.presentedFunctionComp (F := Ω) A gA I _ _ hL hT fun b hb => (hres (ρ b) 0).2 (by simpa using hρ b hb)).2 F a₀ a hF ha
  have hG' := (IsPresentedFunction.groundIn_iff_overField hκ hC.hκ fun _ => rfl).1 hG
  refine ⟨⟨_, hC.hκ, _, a, hG', rfl⟩, fun σ hσ => ?_⟩
  have := apply_comp_inclusion_eq_of_isPresentedFunctionWithResidue hC hG' σ hσ ⟨_, hC.hκ, _, a, hG', rfl⟩ rfl
  rw [← this]
  exact congrArg (fun s : S →+* Ω => F (s.comp ρ)) (hext' σ hσ).symm
end

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] {κg : Subfield Ω}

theorem exists_presentedFunction_comp_eq_apply [CompleteSpace Ω] [IsAlgClosed Ω] [Desingularization.LogResolution.IsPerfectPrimeField k] {L : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) L)
    (hG : C.IsCenterOfFiniteType κg) (hT : IsFull (normValuation Ω) L) (S : Subalgebra k Ω) (hS : (S : Set Ω) = localHenselization κg (normValuation Ω) C.R)
    {A : Type u} [CommRing A] {gA : Subring A} {I : Ideal A} {F : (A →+* Ω) → Ω} {a₀ : A} (hF : IsPresentedFunctionWithResidue gA I F a₀)
    (ρ : A →+* S) (hρ : ∀ a ∈ I, ‖(ρ a : Ω)‖ < 1)
    (hl : IsGround gA → ∃ ι : gA →+* κg, Function.Surjective ι ∧ ∀ c : gA, ‖(ρ c : Ω) - ι c‖ < 1) :
    ∃ z : S, (z : Ω) = F ((S.val : S →+* Ω).comp ρ) ∧
      ∀ σ : S →+* Ω, (∀ f : S, ‖σ f‖ ≤ 1 ∧ (‖(f : Ω)‖ < 1 → ‖σ f‖ < 1)) → F (σ.comp ρ) = σ z := by
  obtain ⟨p, _, _, hk⟩ := Desingularization.LogResolution.LocalUniformizationCharts.exists_prime_charP_and_algebraMap_mem_bot k Ω
  have hC := Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization.isChartRing_centerRing hk p hG hT
  have e : S.toSubring = subring κg C.R.toSubring hC.hκ := SetLike.ext' (hS.trans (Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization.localHenselization_centerRing_eq_henselValues κg C))
  obtain ⟨z, hz⟩ := exists_eq_apply_of_isPresentedFunctionWithResidue hC (isFFiniteSubfield_of_isCenterOfFiniteType hG) hF ((Subring.inclusion e.le).comp ρ) hρ hl
  have hb : ∀ x ∈ subring κg C.R.toSubring hC.hκ, ‖x‖ ≤ 1 := fun x hx => (norm_le_one_and_exists_close_of_mem hC.loc.le hx).1
  refine ⟨⟨z, e.ge z.2⟩, (hz (Subring.subtype _) fun f => ⟨hb f f.2, id⟩).symm, fun σ hσ => ?_⟩
  exact hz (σ.comp (Subring.inclusion e.ge)) fun f => hσ _

theorem norm_le_one_and_lt_one_of_norm_sub_lt_one {S : Subalgebra k Ω} (hS : ∀ f ∈ S, ‖f‖ ≤ 1) (σ : S →+* Ω) (hσ : ∀ f : S, ‖σ f - f‖ < 1) (f : S) :
    ‖σ f‖ ≤ 1 ∧ (‖(f : Ω)‖ < 1 → ‖σ f‖ < 1) := by
  have e : σ f = (σ f - f) + f := by ring
  rw [e]
  exact ⟨(IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hσ f).le (hS f f.2)),
    fun h => (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (hσ f) h)⟩

omit [IsUltrametricDist Ω] in
theorem exists_surjective_groundPolynomial_norm_sub_lt_one {K : Type u} [Field K] (γ : Subfield K) (R : Subring K) (hγ : ∀ c ∈ γ, c ∈ R) (e : ℕ) (κ' : Subfield Ω)
    (ψ : K →+* Ω) (hκ' : ∀ z, z ∈ κ' ↔ ∃ c ∈ γ, ψ c = z) (ρ' : MvPolynomial (Fin e) R → Ω)
    (h : ∀ r : R, (r : K) ∈ γ → ‖ρ' (MvPolynomial.C r) - ψ r‖ < 1) :
    ∃ ι : groundPolynomial γ R e →+* κ', Function.Surjective ι ∧ ∀ c : groundPolynomial γ R e, ‖ρ' c - ι c‖ < 1 := by
  let φ : groundPolynomial γ R e →+* Ω := ((ψ.comp R.subtype).comp MvPolynomial.constantCoeff).comp (groundPolynomial γ R e).subtype
  have hφ : ∀ (c : groundPolynomial γ R e) (r : R), MvPolynomial.C r = c.1 → φ c = ψ r := fun c r hr => by
    simp [φ, ← hr]
  refine ⟨φ.codRestrict κ' fun c => ?_, fun z => ?_, fun c => ?_⟩
  · obtain ⟨r, hr, hc⟩ := c.2
    exact (hκ' _).2 ⟨r, hr, (hφ c r hc).symm⟩
  · obtain ⟨c, hc, hz⟩ := (hκ' z).1 z.2
    exact ⟨⟨MvPolynomial.C ⟨c, hγ c hc⟩, ⟨c, hγ c hc⟩, hc, rfl⟩, Subtype.ext ((hφ _ ⟨c, hγ c hc⟩ rfl).trans hz)⟩
  · obtain ⟨r, hr, hc⟩ := c.2
    show ‖ρ' c - φ c‖ < 1
    rw [hφ c r hc, ← hc]; exact h r hr

omit [IsUltrametricDist Ω] in
theorem mem_movedGround_iff_of_le {K L : IntermediateField k Ω} (h : K ≤ L) (hκ : ∀ c ∈ κg, c ∈ K) (ϑ : L →ₐ[k] Ω) (z : Ω) :
    z ∈ movedGround κg ϑ ↔ ∃ c ∈ groundComapSubfield κg K, ((ϑ : L →+* Ω).comp (IntermediateField.inclusion h : K →+* L)) c = z :=
  ⟨fun ⟨c, hc, e⟩ => ⟨⟨c, hκ c hc⟩, hc, e⟩, fun ⟨c, hc, e⟩ => ⟨IntermediateField.inclusion h c, hc, e⟩⟩

theorem norm_sub_lt_one_of_isInUnitBallOf {B : Subalgebra k Ω} {r : ℕ} {x : Fin r → Ω} {π π' : B →ₐ[k] Ω} (h : IsInUnitBallOf x π π') (f : B) :
    ‖π' f - π f‖ < 1 := let ⟨_, h1, h2⟩ := h.1; (h2 f).trans_lt h1

theorem centerRing_le_localHenselization [CompleteSpace Ω] [IsAlgClosed Ω] {L : IntermediateField k Ω} {C : ValuationChart (normValuation Ω) L} (hG : C.IsCenterOfFiniteType κg)
    {S : Subalgebra k Ω} (hS : (S : Set Ω) = localHenselization κg (normValuation Ω) C.R) : C.R ≤ S := fun f hf => by
  rw [← SetLike.mem_coe, hS]; exact LocalHenselization.mem_localHenselization (mem_centerRing_of_isCenterOfFiniteType hG) hf

theorem norm_le_one_and_inv_mem_of_localHenselization [CompleteSpace Ω] [IsAlgClosed Ω] [Desingularization.LogResolution.IsPerfectPrimeField k] {L : IntermediateField k Ω} {C : ValuationChart (normValuation Ω) L}
    (hG : C.IsCenterOfFiniteType κg) {S : Subalgebra k Ω} (hS : (S : Set Ω) = localHenselization κg (normValuation Ω) C.R) :
    (∀ f ∈ S, ‖f‖ ≤ 1) ∧ ∀ f ∈ S, ‖f‖ = 1 → f⁻¹ ∈ S := by
  obtain ⟨⟨S', hS', -, hS1, hS2⟩, -⟩ := HahnFieldRefinements.chartHenselizationClosed (fun c hc => NNReal.eq (by simpa using norm_algebraMap_eq_one_of_ne_zero c hc)) _ _ C hG
  obtain rfl : S' = S := SetLike.coe_injective (hS'.trans hS.symm)
  exact ⟨fun f hf => by exact_mod_cast hS1 f hf, fun f hf h => hS2 f hf (NNReal.eq h)⟩

theorem norm_le_one_of_mem_localHenselization [CompleteSpace Ω] [IsAlgClosed Ω] [Desingularization.LogResolution.IsPerfectPrimeField k] {L : IntermediateField k Ω} {C : ValuationChart (normValuation Ω) L}
    (hG : C.IsCenterOfFiniteType κg) {S : Subalgebra k Ω} (hS : (S : Set Ω) = localHenselization κg (normValuation Ω) C.R) : ∀ f ∈ S, ‖f‖ ≤ 1 :=
  (norm_le_one_and_inv_mem_of_localHenselization hG hS).1

end Desingularization.LogResolution.PushedBall.LocalHenselizationNorms
