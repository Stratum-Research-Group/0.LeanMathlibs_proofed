import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.BaseRingProperties.BaseRingProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.BaseRingProperties.LocalizedBlowupRing
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.TiltChartComparison
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.WittChartLifts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.UntiltValuationSubring
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChartCorrespondence.CompletionSeparability
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.PolydiscFactorization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.ChartDistance IsLocalRing NNReal
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltValuationSubring (untiltValuationSubring mem_untiltValuationSubring_iff untiltValuationSubring_valuation_lt_one_iff)
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (V : PerfectCompleteValuation p O)

theorem eq_of_agree_on_logLift (hAC : MonicPolynomialsHaveRoots V) (b : Bool) {n : ℕ} {S S' : Type u} [CommRing S] [CommRing S']
    {Co Cs : StrictLogChart p n S} {Co' Cs' : StrictLogChart p n S'} (h1 : IsTiltRelated b Co Cs) (h2 : IsTiltRelated b Co' Cs')
    (Lo : LogLift p Co Co') (Ls : LogLift p Cs Cs') (Del : S') (μ : Fin n → ℕ) (hΦ : Lo.Φ = Ls.Φ)
    (hTo : IsJacobianDeterminant V Lo Del) (hTs : IsJacobianDeterminant V Ls Del) (hNo : JacobianNormEqMonomial V Co' Del μ) (hNs : JacobianNormEqMonomial V Cs' Del μ) (hbir : IsWeaklyBirational Ls)
    {ξ : WittVector p O} (hξ : IsDistinguished V ξ) (η₁ η₂ : S' →+* UntiltRing V ξ) (f₁ : η₁ (Co'.definingEquation p) = 0) (f₂ : η₂ (Co'.definingEquation p) = 0)
    (x₁ : ∀ i ∈ Co'.xs, η₁ (Co'.coord i) ≠ 0) (x₂ : ∀ i ∈ Co'.xs, η₂ (Co'.coord i) ≠ 0)
    (n₁ : untiltRingNorm V ξ (η₁ Co'.monomial) < 1) (n₂ : untiltRingNorm V ξ (η₂ Co'.monomial) < 1) (hag : ∀ s, η₁ (Ls.Φ s) = η₂ (Ls.Φ s)) :
    η₁ = η₂ := by
  obtain ⟨j₁, τ₁, l₁, e₁, s₁⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.existsLiftOfPoint V n S' hAC Co' ξ η₁ hξ f₁ x₁ n₁
  obtain ⟨j₂, τ₂, l₂, e₂, s₂⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.existsLiftOfPoint V n S' hAC Co' ξ η₂ hξ f₂ x₂ n₂
  have hD := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.liftEquationIsDistinguished V n S' Co' j₁ τ₁ l₁
  have hag' : ∀ s, j₁ (Lo.Φ s) - j₂ (Lo.Φ s) ∈ Ideal.span {j₁ (Co'.definingEquation p)} := fun s => by
    rw [s₁, ← Ideal.Quotient.eq, e₁, e₂, hΦ]; exact hag s
  have key : ∀ s', j₁ s' - j₂ s' ∈ Ideal.span {j₁ (Co'.definingEquation p)} := by
    cases b with
    | true =>
      have a1 : Co = tiltChart Cs := h1
      have a2 : Co' = tiltChart Cs' := h2
      subst a1 a2
      exact sub_mem_span_of_comp_sub_mem_span_tiltChart V hAC Cs Cs' Lo Ls Del μ hΦ hTo hTs hNo hNs hbir j₁ j₂ τ₁ τ₂ l₁ l₂ hD (s₂.trans s₁.symm) hag'
    | false =>
      have a1 : Cs = tiltChart Co := h1
      have a2 : Cs' = tiltChart Co' := h2
      subst a1 a2
      exact sub_mem_span_of_comp_sub_mem_span V hAC Co Co' Lo Ls Del μ hΦ hTo hTs hNo hNs hbir j₁ j₂ τ₁ τ₂ l₁ l₂ hD (s₂.trans s₁.symm) hag'
  refine RingHom.ext fun s' => ?_
  rw [← e₁, ← e₂, Ideal.Quotient.eq, ← s₁]; exact key s'

theorem eq_zero_of_pow_dvd_of_untiltRingNorm_lt_one {ξ : WittVector p O} (hξ : IsDistinguished V ξ) {c d : UntiltRing V ξ} (hc : untiltRingNorm V ξ c < 1)
    (h : ∀ m : ℕ, c ^ m ∣ d) : d = 0 := by
  have hN := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V
  by_contra hd
  obtain ⟨m, hm⟩ := NNReal.exists_pow_lt_of_lt_one (UntiltFieldNorm.untiltRingNorm_pos V ξ hN hξ hd) hc
  obtain ⟨y, hy⟩ := h m
  have : untiltRingNorm V ξ d ≤ untiltRingNorm V ξ c ^ m := by
    rw [hy, UntiltFieldNorm.untiltRingNorm_mul V ξ hN hξ, LocalizedBlowupRing.untiltRingNorm_pow V hξ]
    exact mul_le_of_le_one_right' (UntiltFieldNorm.untiltRingNorm_le_one V ξ hN hξ _)
  exact absurd hm (not_lt.2 this)

theorem exists_sub_mem_map_maximalIdeal_pow {R A' : Type u} [CommRing R] [IsLocalRing R] [CommRing A'] [IsLocalRing A'] [Algebra R A']
    [IsLocalHom (algebraMap R A')] (c : IsCompletionOf R A') (m : ℕ) (x : A') :
    ∃ r, x - algebraMap R A' r ∈ (maximalIdeal R ^ m).map (algebraMap R A') := by
  have h0 : ∀ a : A', ∃ r, a - algebraMap R A' r ∈ (maximalIdeal R).map (algebraMap R A') := fun a => by
    obtain ⟨q, hq⟩ := c.res.2 (residue A' a)
    obtain ⟨r, rfl⟩ := residue_surjective q
    refine ⟨r, ?_⟩
    rw [c.maxl, ← residue_eq_zero_iff, map_sub, ← hq, ResidueField.map_residue, sub_self]
  induction m with
  | zero => exact ⟨0, by simp [Ideal.map_top]⟩
  | succ m ih =>
    obtain ⟨r, hr⟩ := ih
    have step : ∀ y ∈ (maximalIdeal R ^ m).map (algebraMap R A'), ∀ a : A',
        ∃ r', a * y - algebraMap R A' r' ∈ (maximalIdeal R ^ (m + 1)).map (algebraMap R A') := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨g, hg, rfl⟩ := hy
        intro a
        obtain ⟨r₀, h⟩ := h0 a
        refine ⟨r₀ * g, ?_⟩
        rw [map_mul, ← sub_mul, pow_succ', Ideal.map_mul]
        exact Ideal.mul_mem_mul h (Ideal.mem_map_of_mem _ hg)
      | zero => exact fun a => ⟨0, by simp⟩
      | add y z _ _ h1 h2 =>
        intro a
        obtain ⟨r₁, e₁⟩ := h1 a
        obtain ⟨r₂, e₂⟩ := h2 a
        exact ⟨r₁ + r₂, by convert add_mem e₁ e₂ using 1; rw [map_add]; ring⟩
      | smul s y _ h => intro a; obtain ⟨r₁, e⟩ := h (a * s); exact ⟨r₁, by rwa [smul_eq_mul, ← mul_assoc]⟩
    obtain ⟨r', h⟩ := step _ hr 1
    exact ⟨r + r', by convert h using 1; rw [map_add]; ring⟩

theorem exists_map_maximalIdeal_eq_span_singleton {R D : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [CommRing D] [IsDomain D] [ValuationRing D]
    (φ : R →+* D) (h : ∀ r ∈ maximalIdeal R, ¬ IsUnit (φ r)) :
    ∃ g, ¬ IsUnit g ∧ (maximalIdeal R).map φ = Ideal.span {g} := by
  obtain ⟨g, hg⟩ := (IsBezout.isPrincipal_of_FG ((maximalIdeal R).map φ)
    (Ideal.FG.map (IsNoetherian.noetherian _) _)).principal
  have hIm : (maximalIdeal R).map φ ≤ maximalIdeal D := Ideal.map_le_iff_le_comap.2 fun r hr => h r hr
  have hg' : (maximalIdeal R).map φ = Ideal.span {g} := hg
  exact ⟨g, hIm (hg'.ge (Ideal.mem_span_singleton_self g)), hg'⟩

theorem ringHom_ext_of_completion {R A' : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [CommRing A'] [IsLocalRing A']
    [Algebra R A'] [IsLocalHom (algebraMap R A')] (c : IsCompletionOf R A') {ξ : WittVector p O} (hξ : IsDistinguished V ξ)
    (θ₁ θ₂ : A' →+* UntiltRing V ξ) (h₁ : ∀ a ∈ maximalIdeal A', untiltRingNorm V ξ (θ₁ a) < 1)
    (h : θ₁.comp (algebraMap R A') = θ₂.comp (algebraMap R A')) : θ₁ = θ₂ := by
  have hN := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V
  have := UntiltFieldNorm.isDomain V ξ hN hξ
  have hd : ∀ a b : UntiltRing V ξ, untiltRingNorm V ξ a ≤ untiltRingNorm V ξ b → b ∣ a := fun a b h => UntiltFieldNorm.exists_eq_mul_of_untiltRingNorm_le V ξ hN hξ a b h
  have : ValuationRing (UntiltRing V ξ) := ValuationRing.iff_dvd_total.2
    ⟨fun a b => (_root_.le_total (untiltRingNorm V ξ b) (untiltRingNorm V ξ a)).imp (hd b a) (hd a b)⟩
  let I := (maximalIdeal R).map (θ₁.comp (algebraMap R A'))
  obtain ⟨g, hgu, hg⟩ := exists_map_maximalIdeal_eq_span_singleton (θ₁.comp (algebraMap R A')) fun r hr hu => by
    obtain ⟨v, hv⟩ := IsUnit.exists_right_inv hu
    have e := congrArg (untiltRingNorm V ξ) hv
    rw [UntiltFieldNorm.untiltRingNorm_mul V ξ hN hξ] at e
    have := mul_lt_one_of_nonneg_of_lt_one_left zero_le (h₁ _ (map_nonunit (algebraMap R A') r hr))
      (UntiltFieldNorm.untiltRingNorm_le_one V ξ hN hξ v)
    exact this.ne (e.trans (UntiltFieldNorm.untiltRingNorm_one V ξ hN hξ))
  have hg1 : untiltRingNorm V ξ g < 1 := by
    by_contra hn
    exact hgu (isUnit_of_dvd_one (hd _ _ (by rw [UntiltFieldNorm.untiltRingNorm_one V ξ hN hξ]; exact not_lt.1 hn)))
  refine RingHom.ext fun x => sub_eq_zero.1 (eq_zero_of_pow_dvd_of_untiltRingNorm_lt_one V hξ hg1 fun m => ?_)
  obtain ⟨r, hr⟩ := exists_sub_mem_map_maximalIdeal_pow c m x
  have e : ∀ θ : A' →+* UntiltRing V ξ, θ.comp (algebraMap R A') = θ₁.comp (algebraMap R A') → g ^ m ∣ θ (x - algebraMap R A' r) := by
    intro θ hθ
    have := Ideal.mem_map_of_mem θ hr
    rw [Ideal.map_map, hθ, Ideal.map_pow] at this
    rw [← Ideal.mem_span_singleton, ← Ideal.span_singleton_pow]
    exact (show I = Ideal.span {g} from hg) ▸ this
  have e2 : θ₁ (algebraMap R A' r) = θ₂ (algebraMap R A' r) := RingHom.congr_fun h r
  have := dvd_sub (e θ₁ rfl) (e θ₂ h.symm)
  rwa [map_sub, map_sub, e2, sub_sub_sub_cancel_right] at this

variable {n : ℕ} {S : Type u} [CommRing S] {Co Cs : StrictLogChart p n S} {κ ko Ko ks Ks : Type u} [Field κ] [CommRing ko]
  [Field Ko] [Algebra ko Ko] [CommRing ks] [Field Ks] [Algebra ks Ks]

theorem centredEmbeddingsUnique_completion_untiltField (hAC : MonicPolynomialsHaveRoots V) {b : Bool} {so : DoubleChartSide p Co κ ko Ko} {ss : DoubleChartSide p Cs κ ks Ks} (ht : IsTiltRelated b Co Cs)
    {Ro : Subalgebra ko Ko} {Rs : Subalgebra ks Ks} {sc : LogLiftChart ss Rs} (jd : JacobianData V b sc Co) (rd : ChartMapData so Ro sc)
    (rf : ChartMapProperties rd) [(quotientPrime (sc.twistedChart Co) sc.z).IsPrime] {O' A₀ A' : Type u} [CommRing O'] [IsLocalRing O']
    [IsNoetherianRing O'] [Algebra (ChartQuotient (sc.twistedChart Co)) O'] [IsLocalization.AtPrime O' (quotientPrime (sc.twistedChart Co) sc.z)]
    [CommRing A₀] [IsDomain A₀] [CommRing A'] [IsDomain A'] [IsLocalRing A'] [Algebra A₀ A'] [Algebra O' A']
    [IsLocalHom (algebraMap O' A')] (c : IsCompletionOf O' A')
    (hA : ∀ a : rd.R₁, ∃ a₀, algebraMap A₀ A' a₀ = algebraMap O' A' (algebraMap _ O' (rd.ρ a)))
    (hx : ∀ i ∈ sc.C'.xs, algebraMap (ChartQuotient (sc.twistedChart Co)) O' (Ideal.Quotient.mk _ (sc.C'.coord i)) ≠ 0)
    (hπz : rd.ρ (Subalgebra.inclusion rd.le so.π) ∈ quotientPrime (sc.twistedChart Co) sc.z)
    {ξ : WittVector p O} (hξ : IsDistinguished V ξ) [IsDomain (UntiltRing V ξ)] [Algebra (FractionRing A₀) (UntiltField V ξ)] :
    CentredEmbeddingsUnique A₀ A' (UntiltField V ξ) (untiltValuationSubring V hξ) := by
  intro σ₁ σ₂ a₁ a₂ m₁ l₁ m₂ l₂
  have hiL : Function.Injective (algebraMap (UntiltRing V ξ) (UntiltField V ξ)) := IsFractionRing.injective _ _
  let eD : UntiltRing V ξ ≃+* (algebraMap (UntiltRing V ξ) (UntiltField V ξ)).range := RingEquiv.ofBijective (algebraMap _ _).rangeRestrict
    ⟨fun a b h => hiL (congrArg Subtype.val h), (algebraMap (UntiltRing V ξ) (UntiltField V ξ)).rangeRestrict_surjective⟩
  have mk : ∀ σ : FractionRing A' →+* UntiltField V ξ, (∀ b : A', σ (algebraMap A' _ b) ∈ untiltValuationSubring V hξ) →
      ∃ θ : A' →+* UntiltRing V ξ, ∀ b, algebraMap _ (UntiltField V ξ) (θ b) = σ (algebraMap A' _ b) := fun σ m =>
    ⟨eD.symm.toRingHom.comp ((σ.comp (algebraMap A' _)).codRestrict _ m),
      fun b => congrArg Subtype.val (eD.apply_symm_apply ⟨_, m b⟩)⟩
  obtain ⟨θ₁, t₁⟩ := mk σ₁ m₁
  obtain ⟨θ₂, t₂⟩ := mk σ₂ m₂
  have c₁ : ∀ a ∈ maximalIdeal A', untiltRingNorm V ξ (θ₁ a) < 1 := fun a h => (untiltValuationSubring_valuation_lt_one_iff V hξ _).1 (by rw [t₁]; exact l₁ a h)
  have c₂ : ∀ a ∈ maximalIdeal A', untiltRingNorm V ξ (θ₂ a) < 1 := fun a h => (untiltValuationSubring_valuation_lt_one_iff V hξ _).1 (by rw [t₂]; exact l₂ a h)
  let β : ChartQuotient (sc.twistedChart Co) →+* A' := (algebraMap O' A').comp (algebraMap _ O')
  have hβm : ∀ y ∈ quotientPrime (sc.twistedChart Co) sc.z, β y ∈ maximalIdeal A' := fun y hy =>
    map_nonunit (algebraMap O' A') _ ((IsLocalization.AtPrime.to_map_mem_maximal_iff O' _ y).2 hy)
  have := c.ff
  have hinj : Function.Injective (algebraMap O' A') := FaithfulSMul.algebraMap_injective O' A'
  have hR : ∀ a : rd.R₁, θ₁ (β (rd.ρ a)) = θ₂ (β (rd.ρ a)) := fun a => by
    obtain ⟨a₀, e⟩ := hA a
    apply hiL
    rw [t₁, t₂]
    change σ₁ (algebraMap A' _ (algebraMap O' A' _)) = σ₂ (algebraMap A' _ (algebraMap O' A' _))
    rw [← e, a₁, a₂]
  have hxα : Ideal.Quotient.mk _ (sc.twistedChart Co).monomial ∈ quotientPrime (sc.twistedChart Co) sc.z :=
    (Ideal.span_singleton_le_iff_mem _).1 (rf.pi ▸ (Ideal.span_singleton_le_iff_mem _).2 hπz)
  have hne : ∀ (σ : FractionRing A' →+* UntiltField V ξ) (θ : A' →+* UntiltRing V ξ), (∀ b, algebraMap _ (UntiltField V ξ) (θ b) = σ (algebraMap A' _ b)) →
      ∀ i ∈ sc.C'.xs, θ (β (Ideal.Quotient.mk _ (sc.C'.coord i))) ≠ 0 := fun σ θ t i hi h0 => by
    have := t (β (Ideal.Quotient.mk _ (sc.C'.coord i)))
    rw [h0, map_zero, eq_comm, map_eq_zero_iff σ σ.injective,
      map_eq_zero_iff _ (IsFractionRing.injective A' (FractionRing A'))] at this
    exact hx i hi (hinj (this.trans (map_zero _).symm))
  have hFF : Ideal.Quotient.mk (Ideal.span {(sc.twistedChart Co).definingEquation p}) ((sc.twistedChart Co).definingEquation p) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
  have key : (θ₁.comp β).comp (Ideal.Quotient.mk _) = (θ₂.comp β).comp (Ideal.Quotient.mk _) := by
    refine eq_of_agree_on_logLift V hAC b ht jd.tilt' jd.Lo sc.L jd.Del jd.μ jd.sameΦ jd.tieO jd.tieS jd.normO jd.normS jd.bir hξ _ _
      (by simp only [RingHom.comp_apply, hFF, map_zero]) (by simp only [RingHom.comp_apply, hFF, map_zero])
      (hne σ₁ θ₁ t₁) (hne σ₂ θ₂ t₂) (c₁ _ (hβm _ hxα)) (c₂ _ (hβm _ hxα)) fun s => ?_
    refine sub_eq_zero.1 (eq_zero_of_pow_dvd_of_untiltRingNorm_lt_one V hξ (c₁ _ (hβm _ hπz)) fun m => ?_)
    obtain ⟨r, y, e⟩ := (so.fch.modπ m).1 s
    have e1 := rd.compat r (s - Co.monomial ^ m * y) (by rw [map_sub, ← e]; ring)
    have e2 := rd.compat so.π Co.monomial so.hπ.symm
    have e3 : Ideal.Quotient.mk (Ideal.span {(sc.twistedChart Co).definingEquation p}) (sc.L.Φ s) = rd.ρ (Subalgebra.inclusion rd.le r) +
        rd.ρ (Subalgebra.inclusion rd.le so.π) ^ m * Ideal.Quotient.mk _ (sc.L.Φ y) := by
      rw [e1, e2]; simp only [map_sub, map_mul, map_pow]; ring
    refine ⟨θ₁ (β (Ideal.Quotient.mk _ (sc.L.Φ y))) - θ₂ (β (Ideal.Quotient.mk _ (sc.L.Φ y))), ?_⟩
    simp only [RingHom.comp_apply, e3, map_add, map_mul, map_pow, hR]; ring
  have k2 : θ₁.comp β = θ₂.comp β := Ideal.Quotient.ringHom_ext key
  have k3 : θ₁.comp (algebraMap O' A') = θ₂.comp (algebraMap O' A') :=
    IsLocalization.ringHom_ext (quotientPrime (sc.twistedChart Co) sc.z).primeCompl k2
  have k4 := ringHom_ext_of_completion V c hξ θ₁ θ₂ c₁ k3
  exact IsLocalization.ringHom_ext (nonZeroDivisors A') (RingHom.ext fun b => by
    change σ₁ (algebraMap A' _ b) = σ₂ (algebraMap A' _ b)
    rw [← t₁, ← t₂, k4])

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChartCorrespondence.CompletionSeparability
