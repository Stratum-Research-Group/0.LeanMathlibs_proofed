import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.UnitBall
import Desingularization.LogResolution.ThickLocalUniformization.CoeffNormEstimates
import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.StableToricRefinement
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.MonomialProperties
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.ProductCharts
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FormalFlows
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts
open Desingularization.LogResolution.PushedBall (adjoinTuple IsGaussTuple)

namespace MonomialScaledCoefficients
section
open MvPolynomial
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {R : Type u} [CommRing R]

theorem dvd_coeff_of_hasSum_of_gaussNorm [IsNoetherianRing R] [IsLocalRing R] {N : ℕ} (ψ : R →+* Ω) (m : Ideal R) (hle : ∀ r, ‖ψ r‖ ≤ 1)
    (hm : ∀ r, r ∈ m ↔ ‖ψ r‖ < 1) (hu : ∀ r, r ∉ m → IsUnit r)
    (hch : ∀ n : ℕ, ∃ ε : ℝ, 0 < ε ∧ ∀ r, ‖ψ r‖ < ε → r ∈ m ^ n)
    (a : Fin N → Ω) (ha : ∀ i, ‖a i‖ ≤ 1) (hG : ∀ (p : MvPolynomial (Fin N) R) d, ‖ψ (p.coeff d)‖ ≤ ‖eval₂ ψ a p‖)
    (j : Fin N) (c : ℕ → R) (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ : θ < 1) (hc : ∀ e, ‖ψ (c e)‖ ≤ θ ^ e) (ζ : Ω)
    (hζ : HasSum (fun e => ψ (c e) * a j ^ e) ζ) (b : R) (hb : ψ b ≠ 0)
    (hz : ∀ ε : ℝ, 0 < ε → ∃ B H : MvPolynomial (Fin N) R, ‖eval₂ ψ a H‖ = 1 ∧
      ‖ζ / ψ b - eval₂ ψ a B / eval₂ ψ a H‖ < ε) (e₀ : ℕ) : b ∣ c e₀ := by
  classical
  have hm1 : m ≠ ⊤ := fun h => by have := (hm 1).1 (h ▸ trivial); simp at this
  rw [← Ideal.mem_span_singleton]
  refine Desingularization.LogResolution.ThickLocalUniformization.ChevalleyLemma.mem_of_forall_mem_sup_pow m _ hm1 _ fun n => ?_
  set I := Ideal.span {b} ⊔ m ^ n
  obtain ⟨ε, hε, hch⟩ := hch n
  obtain ⟨M₀, hM₀⟩ := exists_pow_lt_of_lt_one hε hθ
  set M := max M₀ (e₀ + 1)
  let P : MvPolynomial (Fin N) R := ∑ e ∈ Finset.range M, monomial (Finsupp.single j e) (c e)
  have hPe : eval₂ ψ a P = ∑ e ∈ Finset.range M, ψ (c e) * a j ^ e := by
    simp only [P, eval₂_sum, eval₂_monomial]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finsupp.prod_single_index (by simp)]
  have hv : ‖ζ - eval₂ ψ a P‖ < ε := by
    have h1 := (hasSum_nat_add_iff' M).2 hζ
    rw [hPe, ← h1.tsum_eq]
    refine lt_of_le_of_lt (IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (pow_nonneg hθ0 M₀) fun e => ?_) hM₀
    rw [norm_mul, norm_pow]
    calc ‖ψ (c (e + M))‖ * ‖a j‖ ^ (e + M) ≤ θ ^ (e + M) * 1 :=
          mul_le_mul (hc _) (pow_le_one₀ (norm_nonneg _) (ha j)) (by positivity) (by positivity)
      _ ≤ θ ^ M₀ := by rw [mul_one]; exact pow_le_pow_of_le_one hθ0 hθ.le (le_add_left (le_max_left _ _))
  obtain ⟨B, H, hH, hB⟩ := hz ε hε
  have hH0 : eval₂ ψ a H ≠ 0 := fun h => by rw [h] at hH; simp at hH
  have hD : ‖eval₂ ψ a (P * H - C b * B)‖ < ε := by
    have : eval₂ ψ a (P * H - C b * B) =
        (ζ / ψ b - eval₂ ψ a B / eval₂ ψ a H) * (ψ b * eval₂ ψ a H) - (ζ - eval₂ ψ a P) * eval₂ ψ a H := by
      rw [eval₂_sub, eval₂_mul, eval₂_mul, eval₂_C]; field_simp; ring
    rw [this]
    refine (Desingularization.LogResolution.ThickLocalUniformization.ChevalleyLemma.norm_sub_le_max _ _).trans_lt (max_lt ?_ ?_)
    · rw [norm_mul]
      refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans_lt hB
      rw [norm_mul, hH, mul_one]; exact hle b
    · rw [norm_mul, hH, mul_one]; exact hv
  obtain ⟨d₀, hd₀⟩ := Desingularization.LogResolution.ThickLocalUniformization.ChevalleyLemma.exists_not_norm_coeff_lt_one ψ a ha H hH
  have hP : ∀ d, P.coeff d ∈ I := Desingularization.LogResolution.ThickLocalUniformization.ChevalleyLemma.coeff_mem_of_coeff_mul_mem_of_coeff_notMem m I hu n le_sup_right H _ d₀ (fun h => hd₀ ((hm _).1 h)) fun d => by
    have h1 : (P * H - C b * B).coeff d ∈ I := Ideal.mem_sup_right (hch _ ((hG _ d).trans_lt hD))
    have h2 : (C b * B).coeff d ∈ I := by
      rw [coeff_C_mul]; exact Ideal.mem_sup_left (Ideal.mem_span_singleton.2 (dvd_mul_right _ _))
    have := I.add_mem h1 h2
    rwa [AddMonoidAlgebra.coeff_sub_apply, sub_add_cancel] at this
  have h := hP (Finsupp.single j e₀)
  have he : P.coeff (Finsupp.single j e₀) = c e₀ := by
    simp only [P, coeff_sum, coeff_monomial]
    rw [Finset.sum_eq_single e₀]
    · simp
    · intro e _ hne
      rw [if_neg (fun h => hne (Finsupp.single_injective j h))]
    · intro h; exact absurd (Finset.mem_range.2 (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _))) h
  rwa [he] at h
end

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem exists_mvPolynomial_eval₂_eq_of_mem_sup_adjoin (R : Subalgebra k Ω) {N : ℕ} (a : Fin N → Ω) {y : Ω} (hy : y ∈ R ⊔ Algebra.adjoin k (Set.range a)) :
    ∃ B : MvPolynomial (Fin N) R.toSubring, MvPolynomial.eval₂ R.toSubring.subtype a B = y := by
  let T : Subalgebra k Ω :=
    { (MvPolynomial.eval₂Hom R.toSubring.subtype a).range with
      algebraMap_mem' := fun c => ⟨MvPolynomial.C ⟨algebraMap k Ω c, R.algebraMap_mem c⟩, MvPolynomial.eval₂Hom_C _ _ _⟩ }
  have : R ⊔ Algebra.adjoin k (Set.range a) ≤ T :=
    sup_le (fun f hf => ⟨MvPolynomial.C ⟨f, hf⟩, MvPolynomial.eval₂Hom_C _ _ _⟩)
      (Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact ⟨MvPolynomial.X i, MvPolynomial.eval₂Hom_X' _ _ _⟩))
  exact this hy

theorem scaled_coeff_div_mem_centerRing_of_isFormalFlowAutomorphism [CompleteSpace Ω] [IsAlgClosed Ω] (p : ℕ) [Fact p.Prime] [CharP Ω p]
    (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) {κ : Subfield Ω} {L : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω}
    (A : PowerSeriesFlow L) (z : Ω) (j : Fin N) (g : Ω ≃ₐ[k] Ω) (C : ValuationChart (normValuation Ω) L) (hT : IsThick (normValuation Ω) L)
    (hGa : IsGaussTuple (normValuation Ω) L.val a 1) (hAx : IsFormalFlowAutomorphism (a := a) A z j g) (hSg : (A.Sg : Set Ω) ⊆ C.R) (hz : z ∈ C.R)
    (hz1 : ‖z‖ < 1) (n : L) (μ : Ω) (hn : (n : Ω) ∈ A.Sg) (hμ : C.IsMonomial μ) (hμR : μ ∈ C.R)
    (hζ : g n / μ ∈ Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization.localHenselization κ (C.R ⊔ Algebra.adjoin k (Set.range a))) (e : ℕ) : z ^ e * A.coeff e n / μ ∈ C.R := by
  obtain ⟨hN, hch⟩ := isNoetherianRing_centerRing_and_small_mem_pow hk p C hT
  obtain ⟨D, hD, -, -⟩ := exists_chart_adjoinTuple (existsChartAdjoinGaussUnits p hk) C hGa
  have hcl : g n / μ ∈ centerRingClosure D := by
    refine mem_centerRingClosure_of_mem_localHenselization (κ := κ) D (D.isNoetherianRing_centerRing hk) ?_
    rw [hD, localHenselization_centerSubalgebra]; exact hζ
  letI : IsLocalRing C.R.toSubring := isLocalRing_chartRing C
  have hmem : ∀ r : C.R.toSubring, r ∈ Desingularization.LogResolution.ThickLocalUniformization.normLtOneIdeal C.R.toSubring ↔ ‖(r : Ω)‖ < 1 :=
    fun r => Desingularization.LogResolution.ThickLocalUniformization.henselValues.mem_normLtOneIdeal_iff (isValuationLocal_centerRing C).le r
  let c : ℕ → C.R.toSubring := fun e => ⟨z ^ e * A.coeff e n, C.R.mul_mem (C.R.pow_mem hz e) (hSg (A.Sg_co n e hn))⟩
  have hdvd := dvd_coeff_of_hasSum_of_gaussNorm C.R.toSubring.subtype (Desingularization.LogResolution.ThickLocalUniformization.normLtOneIdeal C.R.toSubring) (fun r => (isValuationLocal_centerRing C).le r r.2) hmem
    (fun r hr => by
      have h1 : ‖(r : Ω)‖ = 1 := le_antisymm ((isValuationLocal_centerRing C).le r r.2) (not_lt.1 fun h => hr ((hmem r).2 h))
      have h0 : (r : Ω) ≠ 0 := fun h => by rw [h] at h1; simp at h1
      exact IsUnit.of_mul_eq_one ⟨(r : Ω)⁻¹, (isValuationLocal_centerRing C).inv r r.2 h1⟩ (Subtype.ext (mul_inv_cancel₀ h0)))
    hch a (fun i => le_of_eq (normValuation_eq_one_iff.1 (hGa.1 i)))
    (fun q d => by
      let φ : C.R.toSubring →+* L := C.R.toSubring.subtype.codRestrict L.toSubalgebra.toSubring (fun r => C.mem_of_mem_centerRing r.2)
      have h := hGa.2 (MvPolynomial.map φ q) d
      rw [MvPolynomial.eval₂_map, MvPolynomial.coeff_map] at h
      simp only [Pi.one_apply, one_pow, Finset.prod_const_one, mul_one] at h
      exact normValuation_le_iff.1 h)
    j c ‖z‖ (norm_nonneg _) hz1
    (fun e => by
      change ‖z ^ e * A.coeff e n‖ ≤ _
      rw [norm_mul, norm_pow]
      exact mul_le_of_le_one_right (by positivity) (RingAlphaBetaBallCriterion.norm_le_one_of_mem_centerRing C (hSg (A.Sg_co n e hn))))
    (g n) (by
      convert hAx.1 n hn using 2 with e
      change z ^ e * A.coeff e n * a j ^ e = _
      rw [mul_pow]; ring)
    ⟨μ, hμR⟩ hμ.ne_zero
    (fun ε hε => by
      obtain ⟨r, hr, hd⟩ := Metric.mem_closure_iff.1 hcl ε hε
      have hr' : r ∈ centerRingAdjoin C a := hD ▸ hr
      obtain ⟨u, hu, v, hv, h1, rfl⟩ := mem_centerSubalgebra.1 hr'
      obtain ⟨B, rfl⟩ := exists_mvPolynomial_eval₂_eq_of_mem_sup_adjoin C.R a hu
      obtain ⟨H, rfl⟩ := exists_mvPolynomial_eval₂_eq_of_mem_sup_adjoin C.R a hv
      exact ⟨B, H, normValuation_eq_one_iff.1 h1, by rwa [dist_eq_norm] at hd⟩) e
  obtain ⟨q, hq⟩ := hdvd
  have : z ^ e * A.coeff e n = μ * (q : Ω) := congrArg Subtype.val hq
  rw [this, mul_div_cancel_left₀ _ hμ.ne_zero]; exact q.2

theorem mem_of_antidiagonal_sum_mem_of_zero_eq_one (R : Subalgebra k Ω) (F β ν : ℕ → Ω) (hβ0 : β 0 = 1) (hβ : ∀ e, β e ∈ R)
    (hν : ∀ e, ν e ∈ R) (h : ∀ e, ν e = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal e, F p.1 * β p.2) : ∀ e, F e ∈ R := by
  intro e
  induction e using Nat.strong_induction_on with
  | _ e ih =>
    have h1 := h e
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ, Nat.sub_self, hβ0,
      mul_one] at h1
    have h2 : F e = ν e - ∑ i ∈ Finset.range e, F i * β (e - i) := by rw [h1]; ring
    rw [h2]
    exact sub_mem (hν e) (sum_mem fun i hi => mul_mem (ih i (Finset.mem_range.1 hi)) (hβ _))

theorem scaled_coeff_mul_div_mul_eq_sum_antidiagonal {L : IntermediateField k Ω} (A : PowerSeriesFlow L) (z m₁ m₂ : Ω) (f b : L) (e : ℕ) :
    z ^ e * A.coeff e (f * b) / (m₁ * m₂) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal e, (z ^ p.1 * A.coeff p.1 f / m₁) * (z ^ p.2 * A.coeff p.2 b / m₂) := by
  rw [RingAlphaBetaBallCriterion.coeff_mul, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  rw [← hp, pow_add]; ring

theorem zpow_mem_of_inv_mem (S : Subalgebra k Ω) {t : Ω} (ht : t ∈ S) (hti : t⁻¹ ∈ S) (m : ℤ) : t ^ m ∈ S := by
  cases m with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast]; exact pow_mem ht n
  | negSucc n => rw [zpow_negSucc, ← inv_pow]; exact pow_mem hti _

theorem ne_zero_of_isMonomial {L : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) L) {b : Ω} (hb : C.IsMonomial b) : b ≠ 0 := by
  obtain ⟨u, -, hu, m, rfl⟩ := hb
  refine mul_ne_zero (fun h0 => ?_) (Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (C.valIndep.1 i))
  rw [h0, map_zero] at hu; exact zero_ne_one hu

theorem isMonomial_mul {L : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) L) {b b' : Ω} (hb : C.IsMonomial b)
    (hb' : C.IsMonomial b') : C.IsMonomial (b * b') := by
  obtain ⟨u, huR, hu, m, rfl⟩ := hb
  obtain ⟨u', huR', hu', m', rfl⟩ := hb'
  refine ⟨u * u', mul_mem huR huR', by rw [map_mul, hu, hu', one_mul], m + m', ?_⟩
  have : ∏ i, C.x i ^ (m + m') i = (∏ i, C.x i ^ m i) * ∏ i, C.x i ^ m' i := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by rw [Pi.add_apply, zpow_add₀ (C.valIndep.1 i)]
  rw [this]; ring

theorem isMonomial_monomialCoords {L : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) L) (i : Fin C.r) : C.IsMonomial (C.x i) := by
  refine ⟨1, one_mem _, map_one _, fun l => if l = i then 1 else 0, ?_⟩
  rw [one_mul, Finset.prod_eq_single i (fun l _ hl => by simp [hl])
    (fun h => absurd (Finset.mem_univ i) h)]
  simp

theorem apply_monomialCoords_div_mem_and_inv_mem {L : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) L) {N : ℕ} {a : Fin N → Ω} (κ : Subfield Ω) (g : Ω ≃ₐ[k] Ω) (hiso : ∀ y, ‖g y‖ = ‖y‖)
    (S : Subalgebra k Ω) (hSe : (S : Set Ω) = Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization.localHenselization κ (C.R ⊔ Algebra.adjoin k (Set.range a)))
    (hinv : ∀ f ∈ S, normValuation Ω f = 1 → f⁻¹ ∈ S) (hSt : IsStableOnHenselization κ C a g) (i : Fin C.r) :
    g (C.x i) / C.x i ∈ S ∧ (g (C.x i) / C.x i)⁻¹ ∈ S := by
  have h1 : g (C.x i) / C.x i ∈ S := by
    have := hSt.2 i; rw [← hSe] at this; exact this
  refine ⟨h1, hinv _ h1 ?_⟩
  show ‖g (C.x i) / C.x i‖₊ = 1
  have hn : ‖g (C.x i)‖₊ = ‖C.x i‖₊ := Subtype.ext (hiso _)
  rw [nnnorm_div, hn, div_self (nnnorm_ne_zero_iff.2 (C.valIndep.1 i))]

theorem apply_div_self_mem_of_isMonomial {L : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) L) {N : ℕ} {a : Fin N → Ω} (κ : Subfield Ω) (g : Ω ≃ₐ[k] Ω) (hiso : ∀ y, ‖g y‖ = ‖y‖)
    (S : Subalgebra k Ω) (hSe : (S : Set Ω) = Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization.localHenselization κ (C.R ⊔ Algebra.adjoin k (Set.range a)))
    (hRS : ∀ f ∈ C.R, f ∈ S) (hinv : ∀ f ∈ S, normValuation Ω f = 1 → f⁻¹ ∈ S) (hSt : IsStableOnHenselization κ C a g)
    {b : Ω} (hb : C.IsMonomial b) : g b / b ∈ S := by
  have gS : ∀ f ∈ S, g f ∈ S := fun f hf => by
    have hf' : f ∈ Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization.localHenselization κ (C.R ⊔ Algebra.adjoin k (Set.range a)) := by rw [← hSe]; exact hf
    have := Set.mem_image_of_mem g hf'
    rw [hSt.1, ← hSe] at this; exact this
  obtain ⟨u, huR, hu, m, rfl⟩ := hb
  have key : g (u * ∏ i, C.x i ^ m i) / (u * ∏ i, C.x i ^ m i) =
      (g u * u⁻¹) * ∏ i, (g (C.x i) / C.x i) ^ m i := by
    rw [map_mul, map_prod]; simp only [map_zpow₀, div_zpow, Finset.prod_div_distrib]; ring
  rw [key]
  refine mul_mem (mul_mem (gS u (hRS u huR)) (hinv u (hRS u huR) hu)) (prod_mem fun i _ => ?_)
  obtain ⟨h1, h2⟩ := apply_monomialCoords_div_mem_and_inv_mem C κ g hiso S hSe hinv hSt i
  exact zpow_mem_of_inv_mem S h1 h2 (m i)

end MonomialScaledCoefficients

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem ringAlphaOfStable_of_charP (p : ℕ) [Fact p.Prime] [CharP Ω p] (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) :
    HenselianChartStability k Ω := by
  intro _ _ κ L N a A z j g C hT hGa hiso hAx hSt hA₀ hSg hz hz1
  obtain ⟨A₀, hAff, hA₀S, hDen⟩ := hA₀
  have H := isBoundedAlgebraOverGround_centerRing_sup_adjoin hk p ((chartGroundedOfDenOverOrLE_of_charP p hk κ L C).1 A₀ hAff hDen) hGa
  set S := H.henselizationSubalgebra
  have hSe : (S : Set Ω) = Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization.localHenselization κ (C.R ⊔ Algebra.adjoin k (Set.range a)) := Set.ext fun _ => H.mem_henselizationSubalgebra_iff
  have hRS : ∀ f ∈ C.R, f ∈ S := fun f hf => H.le_henselizationSubalgebra (Algebra.mem_sup_left hf)
  have hinv : ∀ f ∈ S, normValuation Ω f = 1 → f⁻¹ ∈ S := fun f hf h => H.inv_mem hf (normValuation_eq_one_iff.1 h)
  have hP' := MonomialScaledCoefficients.scaled_coeff_div_mem_centerRing_of_isFormalFlowAutomorphism (κ := κ) p hk A z j g C hT hGa hAx hSg hz hz1
  have gS : ∀ f ∈ C.R, g f ∈ S := fun f hf => by
    have hf' : f ∈ Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization.localHenselization κ (C.R ⊔ Algebra.adjoin k (Set.range a)) := by rw [← hSe]; exact hRS f hf
    have := Set.mem_image_of_mem g hf'
    rw [hSt.1, ← hSe] at this; exact this
  have hbeta : ∀ b : L, (b : Ω) ∈ A₀ → C.IsMonomial (b : Ω) → ∀ e, z ^ e * A.coeff e b / b ∈ C.R := fun b hbA hbM =>
    hP' b b (hA₀S hbA) hbM (hDen.1 hbA) (by rw [← hSe]; exact MonomialScaledCoefficients.apply_div_self_mem_of_isMonomial C κ g hiso S hSe hRS hinv hSt hbM)
  refine ⟨fun f hf e => ?_, fun i f hf e => ?_⟩
  · obtain ⟨b, hbA, hbM, hfb⟩ := hDen.2 _ hf
    set bL : L := ⟨b, RingAlphaBetaBallCriterion.mem_of_mem_centerRing C (hDen.1 hbA)⟩ with hbL
    have hb0 : (b : Ω) ≠ 0 := MonomialScaledCoefficients.ne_zero_of_isMonomial C hbM
    have hn : (((f * bL : L)) : Ω) = f * b := rfl
    have hν := hP' (f * bL) b (by rw [hn]; exact hA₀S hfb) hbM (hDen.1 hbA) (by
      rw [← hSe, hn, map_mul, mul_div_assoc]
      exact mul_mem (gS f hf) (MonomialScaledCoefficients.apply_div_self_mem_of_isMonomial C κ g hiso S hSe hRS hinv hSt hbM))
    refine MonomialScaledCoefficients.mem_of_antidiagonal_sum_mem_of_zero_eq_one C.R (fun e => z ^ e * A.coeff e f) (fun e => z ^ e * A.coeff e bL / b)
      (fun e => z ^ e * A.coeff e (f * bL) / b) ?_ (hbeta bL hbA hbM) hν (fun e => ?_) e
    · simp only [pow_zero, one_mul, RingAlphaBetaBallCriterion.coeff_zero_eq_self]; exact div_self hb0
    · have := MonomialScaledCoefficients.scaled_coeff_mul_div_mul_eq_sum_antidiagonal A z 1 b f bL e
      simp only [one_mul, div_one] at this
      exact this
  · have hxR : C.x i ∈ C.R := (C.x_mem i).1
    obtain ⟨b, hbA, hbM, hfb⟩ := hDen.2 _ hxR
    set bL : L := ⟨b, RingAlphaBetaBallCriterion.mem_of_mem_centerRing C (hDen.1 hbA)⟩ with hbL
    have hb0 : (b : Ω) ≠ 0 := MonomialScaledCoefficients.ne_zero_of_isMonomial C hbM
    have hn : (((f * bL : L)) : Ω) = C.x i * b := by rw [← hf]; rfl
    have hμ : C.IsMonomial (C.x i * b) := MonomialScaledCoefficients.isMonomial_mul C (MonomialScaledCoefficients.isMonomial_monomialCoords C i) hbM
    have hν := hP' (f * bL) (C.x i * b) (by rw [hn]; exact hA₀S hfb) hμ (mul_mem hxR (hDen.1 hbA)) (by
      rw [← hSe, hn, map_mul, mul_div_mul_comm]
      exact mul_mem (MonomialScaledCoefficients.apply_monomialCoords_div_mem_and_inv_mem C κ g hiso S hSe hinv hSt i).1 (MonomialScaledCoefficients.apply_div_self_mem_of_isMonomial C κ g hiso S hSe hRS hinv hSt hbM))
    refine MonomialScaledCoefficients.mem_of_antidiagonal_sum_mem_of_zero_eq_one C.R (fun e => z ^ e * A.coeff e f / C.x i) (fun e => z ^ e * A.coeff e bL / b)
      (fun e => z ^ e * A.coeff e (f * bL) / (C.x i * b)) ?_ (hbeta bL hbA hbM) hν (fun e => ?_) e
    · simp only [pow_zero, one_mul, RingAlphaBetaBallCriterion.coeff_zero_eq_self]; exact div_self hb0
    · exact MonomialScaledCoefficients.scaled_coeff_mul_div_mul_eq_sum_antidiagonal A z (C.x i) b f bL e

end Desingularization.LogResolution.FormalFlows
