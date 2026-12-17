import Desingularization.MathlibCompat.RingHom
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.NormalizationAtForms.VerticalMonomialMaximalIdeal
open scoped BigOperators NNReal
open MvPowerSeries IsLocalRing

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.MonomialHasseExpansion
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra

theorem coeff_prodOneAddXZpow_natCast_eq_zero {R : Type u} [CommRing R] {σ : Type} [Fintype σ] [DecidableEq σ] (n : σ → ℕ) (N : σ →₀ ℕ)
    (h : ∃ i, n i < N i) : coeff N ((prodOneAddXZpow (fun i => (n i : ℤ)) : (MvPowerSeries σ R)ˣ) : MvPowerSeries σ R) = 0 := by
  nontriviality R
  obtain ⟨i, hi⟩ := h
  rw [coe_prodOneAddXZpow_natCast, MvPolynomial.coeff_coe]
  by_contra hne
  have hmem : N ∈ (∏ j, (1 + MvPolynomial.X j) ^ n j : MvPolynomial σ R).support := MvPolynomial.mem_support_iff.2 hne
  have h1 := MvPolynomial.monomial_le_degreeOf i hmem
  have hb : ∀ j, MvPolynomial.degreeOf i ((1 + MvPolynomial.X j) ^ n j : MvPolynomial σ R) ≤ if j = i then n i else 0 := by
    intro j
    refine (MvPolynomial.degreeOf_pow_le i _ _).trans ?_
    have h3 : MvPolynomial.degreeOf i (1 + MvPolynomial.X j : MvPolynomial σ R) ≤ if j = i then 1 else 0 := by
      refine (MvPolynomial.degreeOf_add_le i _ _).trans (max_le ?_ ?_)
      · rw [← MvPolynomial.C_1, MvPolynomial.degreeOf_C]; exact Nat.zero_le _
      · rw [MvPolynomial.degreeOf_X]
        by_cases hij : j = i
        · subst hij; simp
        · rw [if_neg (Ne.symm hij), if_neg hij]
    split_ifs with hj
    · subst hj; exact (Nat.mul_le_mul_left (n j) (by simpa using h3)).trans_eq (mul_one _)
    · simp only [hj, if_false] at h3; simp [Nat.le_zero.1 h3]
  have h2 : MvPolynomial.degreeOf i (∏ j, (1 + MvPolynomial.X j) ^ n j : MvPolynomial σ R) ≤ n i := by
    refine (MvPolynomial.degreeOf_prod_le i _ _).trans ?_
    refine (Finset.sum_le_sum fun j _ => hb j).trans ?_
    simp
  omega

namespace LogCoordTaylorData
variable {k K : Type u} [Field k] {vk : Valuation k ℝ≥0} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] (Q : LogCoordTaylorData k K vk)

def IsYSupported (β : Q.TaylorIndex →₀ ℕ) : Prop := ∀ i, Q.isYDirection i = false → β i = 0

noncomputable def yMonomial (β : Q.TaylorIndex →₀ ℕ) : Q.R := Q.monomial (yExponentPair Q.isYDirection β)

abbrev YSupportedIndexOfDegree (n : ℕ) := {β : Q.TaylorIndex →₀ ℕ // Q.IsYSupported β ∧ β.degree = n}

theorem coe_yMonomial (β : Q.TaylorIndex →₀ ℕ) : ((Q.yMonomial β : Q.R) : K) = Q.fieldMonomial (yExponentPair Q.isYDirection β) :=
  Q.coe_monomial monomialsInSubalgebra (Q.isExponent_yExponentPair β)

theorem yExponentPair_add (β γ : Q.TaylorIndex →₀ ℕ) : yExponentPair Q.isYDirection (β + γ) = yExponentPair Q.isYDirection β + yExponentPair Q.isYDirection γ := by
  refine Prod.ext (by simp [yExponentPair]) ?_
  funext i
  simp only [yExponentPair, yExponent, Prod.snd_add, Pi.add_apply, Finsupp.add_apply]
  split_ifs <;> simp

theorem yMonomial_add (β γ : Q.TaylorIndex →₀ ℕ) : Q.yMonomial (β + γ) = Q.yMonomial β * Q.yMonomial γ := by
  apply Subtype.ext
  rw [MulMemClass.coe_mul, coe_yMonomial, coe_yMonomial, coe_yMonomial, yExponentPair_add]
  exact (monomialsInSubalgebra k K vk Q).2.1 _ _

theorem yMonomial_zero : Q.yMonomial 0 = 1 := by
  apply Subtype.ext
  rw [coe_yMonomial, show yExponentPair Q.isYDirection (0 : Q.TaylorIndex →₀ ℕ) = 0 by refine Prod.ext rfl ?_; funext i; simp [yExponentPair, yExponent]]
  rw [(monomialsInSubalgebra k K vk Q).2.2.1]
  rfl

theorem isYDirection_iff (i : Q.TaylorIndex) : Q.isYDirection i = true ↔ ∃ j, i = Sum.inr (Sum.inl j) := by
  rcases i with i | j | w <;> simp [isYDirection]

theorem coe_yMonomial_single (j : Fin Q.L.c) : ((Q.yMonomial (Finsupp.single (Sum.inr (Sum.inl j)) 1) : Q.R) : K) = Q.L.y j := by
  rw [coe_yMonomial, fieldMonomial, laurentMonomial, Finset.prod_eq_single (Sum.inr (Sum.inl j))]
  · simp [coordUnit, yExponentPair, yExponent, isYDirection]
  · intro b _ hb
    simp [yExponentPair, yExponent, Ne.symm hb]
  · simp

theorem yMonomial_single_mem_maximalIdeal [IsLocalRing Q.R] (j : Fin Q.L.c) :
    Q.yMonomial (Finsupp.single (Sum.inr (Sum.inl j)) 1) ∈ maximalIdeal Q.R := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, ← Q.isU_iff, coe_yMonomial_single]
  intro h
  have : Q.L.y j ∈ nonunitsIn Q.R := by rw [Q.L.maxl]; exact Submodule.subset_span (Or.inr ⟨j, rfl⟩)
  exact this.2 h

theorem exists_single_le_of_isYSupported {β : Q.TaylorIndex →₀ ℕ} (hY : Q.IsYSupported β) (h0 : β ≠ 0) :
    ∃ j : Fin Q.L.c, Finsupp.single (Sum.inr (Sum.inl j)) 1 ≤ β := by
  obtain ⟨i, hi⟩ : ∃ i, β i ≠ 0 := by
    by_contra h; push_neg at h; exact h0 (Finsupp.ext h)
  have hiY : Q.isYDirection i = true := by
    by_contra h; exact hi (hY i (by simpa using h))
  obtain ⟨j, rfl⟩ := (Q.isYDirection_iff i).1 hiY
  exact ⟨j, Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hi)⟩

theorem isYSupported_sub {β : Q.TaylorIndex →₀ ℕ} (hY : Q.IsYSupported β) (γ : Q.TaylorIndex →₀ ℕ) : Q.IsYSupported (β - γ) :=
  fun i hi => by simp [hY i hi]

theorem yMonomial_mem_maximalIdeal [IsLocalRing Q.R] {β : Q.TaylorIndex →₀ ℕ} (hY : Q.IsYSupported β) (h0 : β ≠ 0) :
    Q.yMonomial β ∈ maximalIdeal Q.R := by
  obtain ⟨j, hle⟩ := Q.exists_single_le_of_isYSupported hY h0
  rw [← add_tsub_cancel_of_le hle, yMonomial_add]
  exact Ideal.mul_mem_right _ _ (Q.yMonomial_single_mem_maximalIdeal j)

theorem yMonomial_mem_maximalIdeal_pow [IsLocalRing Q.R] (n : ℕ) : ∀ β : Q.TaylorIndex →₀ ℕ, Q.IsYSupported β → β.degree = n →
    Q.yMonomial β ∈ maximalIdeal Q.R ^ n := by
  induction n with
  | zero => intro β _ _; rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
  | succ n ih =>
    intro β hY hd
    have h0 : β ≠ 0 := by rintro rfl; simp at hd
    obtain ⟨j, hle⟩ := Q.exists_single_le_of_isYSupported hY h0
    have hdeg := congrArg Finsupp.degree (add_tsub_cancel_of_le hle)
    rw [map_add, Finsupp.degree_single] at hdeg
    rw [← add_tsub_cancel_of_le hle, yMonomial_add, pow_succ']
    exact Ideal.mul_mem_mul (Q.yMonomial_single_mem_maximalIdeal j) (ih _ (Q.isYSupported_sub hY _) (by omega))

theorem fieldMonomial_mul_hasse_yMonomial (β N : Q.TaylorIndex →₀ ℕ) :
    Q.fieldMonomial (yExponentPair Q.isYDirection N) * ((Q.hasse N (Q.yMonomial β) : Q.R) : K) =
      ((coeffProdOneAddXZpow (yExponentPair Q.isYDirection β).2 N : Q.R) : K) * Q.fieldMonomial (yExponentPair Q.isYDirection β) := by
  rw [hasse_coe, coe_yMonomial]
  exact (logHasseMonomialFormula k K vk Q).1 _ (Q.isExponent_yExponentPair β) N

theorem yExponentPair_snd_eq {β : Q.TaylorIndex →₀ ℕ} (hY : Q.IsYSupported β) : (yExponentPair Q.isYDirection β).2 = fun i => (β i : ℤ) := by
  funext i
  simp only [yExponentPair, yExponent]
  cases h : Q.isYDirection i
  · simp [hY i h]
  · simp

theorem coeffProdOneAddXZpow_eq_zero_of_not_le {β N : Q.TaylorIndex →₀ ℕ} (hY : Q.IsYSupported β) (h : ¬ N ≤ β) : (coeffProdOneAddXZpow (yExponentPair Q.isYDirection β).2 N : Q.R) = 0 := by
  rw [Q.yExponentPair_snd_eq hY]
  apply coeff_prodOneAddXZpow_natCast_eq_zero
  by_contra h'
  push_neg at h'
  exact h (Finsupp.le_def.2 h')

theorem coeffProdOneAddXZpow_self_of_isYSupported {β : Q.TaylorIndex →₀ ℕ} (hY : Q.IsYSupported β) : (coeffProdOneAddXZpow (yExponentPair Q.isYDirection β).2 β : Q.R) = 1 := by
  have he : Q.yPart (yExponentPair Q.isYDirection β) = β := by
    ext i
    simp only [yPart, Finsupp.coe_equivFunOnFinite_symm, yExponentPair, yExponent]
    cases h : Q.isYDirection i
    · simp [hY i h]
    · simp
  have := ((logHasseMonomialFormula k K vk Q).2.2 (yExponentPair Q.isYDirection β) (Q.isExponent_yExponentPair β)).1
  rwa [he] at this

theorem residue_hasse_yMonomial [IsLocalRing Q.R] {β : Q.TaylorIndex →₀ ℕ} (hY : Q.IsYSupported β) (N : Q.TaylorIndex →₀ ℕ) :
    residue Q.R (Q.hasse N (Q.yMonomial β)) = if N = β then 1 else 0 := by
  have hD := Q.fieldMonomial_mul_hasse_yMonomial β N
  have hne : Q.fieldMonomial (yExponentPair Q.isYDirection N) ≠ 0 := Q.fieldMonomial_ne_zero _
  by_cases hle : N ≤ β
  · have hsplit : β = N + (β - N) := (add_tsub_cancel_of_le hle).symm
    have hmon : Q.fieldMonomial (yExponentPair Q.isYDirection β) = Q.fieldMonomial (yExponentPair Q.isYDirection N) * Q.fieldMonomial (yExponentPair Q.isYDirection (β - N)) := by
      rw [← (monomialsInSubalgebra k K vk Q).2.1, ← yExponentPair_add, ← hsplit]
    have hval : Q.hasse N (Q.yMonomial β) = (coeffProdOneAddXZpow (yExponentPair Q.isYDirection β).2 N : Q.R) * Q.yMonomial (β - N) := by
      apply Subtype.ext
      apply mul_left_cancel₀ hne
      rw [hD, MulMemClass.coe_mul, coe_yMonomial, hmon]
      ring
    split_ifs with h
    · subst h
      rw [hval, tsub_self, yMonomial_zero, mul_one, Q.coeffProdOneAddXZpow_self_of_isYSupported hY, map_one]
    · rw [hval, map_mul, (residue_eq_zero_iff _).2 (Q.yMonomial_mem_maximalIdeal (Q.isYSupported_sub hY N) ?_), mul_zero]
      intro h0
      apply h
      rw [hsplit, h0, add_zero]
  · have hval : Q.hasse N (Q.yMonomial β) = 0 := by
      apply Subtype.ext
      apply mul_left_cancel₀ hne
      rw [hD, Q.coeffProdOneAddXZpow_eq_zero_of_not_le hY hle]
      simp
    rw [hval, map_zero, if_neg]
    rintro rfl
    exact hle le_rfl

theorem residue_hasse_mul_yMonomial [IsLocalRing Q.R] {n : ℕ} (a : Q.R) {β β' : Q.TaylorIndex →₀ ℕ} (hY' : Q.IsYSupported β')
    (hd : β.degree = n) (hd' : β'.degree = n) :
    residue Q.R (Q.hasse β (a * Q.yMonomial β')) = if β' = β then residue Q.R a else 0 := by
  rw [Q.hasse_mul, RingHom.map_finsetSum]
  simp_rw [map_mul, Q.residue_hasse_yMonomial hY']
  rw [Finset.sum_eq_single (0, β)]
  · simp only [Q.hasse_zero]
    by_cases h : β' = β
    · subst h; simp
    · simp [h, Ne.symm h]
  · rintro x hx hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [if_neg, mul_zero]
    intro h2
    apply hne
    have h3 : x.1.degree + x.2.degree = β.degree := by rw [← map_add, hx]
    rw [h2, hd, hd'] at h3
    have h4 : x.1 = 0 := (Finsupp.degree_eq_zero_iff _).1 (by omega)
    refine Prod.ext h4 ?_
    show x.2 = β
    rw [← hx, h4, zero_add]
  · intro h
    exfalso
    exact h (by simp)

theorem maximalIdeal_le_span_freeParameters [IsLocalRing Q.R] (hm : Q.L.m = 0) :
    maximalIdeal Q.R ≤ Ideal.span (Set.range fun j : Fin Q.L.c => Q.yMonomial (Finsupp.single (Sum.inr (Sum.inl j)) 1)) := by
  intro x hx
  have hx' : (x : K) ∈ nonunitsIn Q.R := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, ← Q.isU_iff] at hx
    exact ⟨x.2, hx⟩
  rw [Q.L.maxl] at hx'
  have hT : {f | ∃ q ∈ polytopeMonoid vk Q.L.t, q.1 ≠ 0 ∧ (q.1⁻¹, -q.2) ∉ polytopeMonoid vk Q.L.t ∧ f = monomialTerm Q.L.e q} ∪ Set.range Q.L.y =
      Set.range Q.L.y := by
    refine Set.union_eq_right.2 ?_
    rintro f ⟨q, _, _, hq, _⟩
    exact (hq fun s => absurd s.2 (by omega)).elim
  rw [hT] at hx'
  have key : ∀ z ∈ Submodule.span Q.R (Set.range Q.L.y), ∃ hz : z ∈ Q.R,
      (⟨z, hz⟩ : Q.R) ∈ Ideal.span (Set.range fun j : Fin Q.L.c => Q.yMonomial (Finsupp.single (Sum.inr (Sum.inl j)) 1)) := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨j, rfl⟩ := hz
      refine ⟨Q.freeParameters_mem j, Ideal.subset_span ⟨j, ?_⟩⟩
      apply Subtype.ext
      exact Q.coe_yMonomial_single j
    | zero => exact ⟨Q.R.zero_mem, Ideal.zero_mem _⟩
    | add a b _ _ ha hb =>
      obtain ⟨ha1, ha2⟩ := ha
      obtain ⟨hb1, hb2⟩ := hb
      exact ⟨Q.R.add_mem ha1 hb1, Ideal.add_mem _ ha2 hb2⟩
    | smul r a _ ha =>
      obtain ⟨ha1, ha2⟩ := ha
      exact ⟨Q.R.mul_mem r.2 ha1, Ideal.mul_mem_left _ r ha2⟩
  obtain ⟨_, h⟩ := key _ hx'
  exact h

theorem maximalIdeal_pow_le_span_yMonomial [IsLocalRing Q.R] (hm : Q.L.m = 0) (n : ℕ) :
    maximalIdeal Q.R ^ n ≤ Ideal.span (Set.range fun β : Q.YSupportedIndexOfDegree n => Q.yMonomial β.1) := by
  induction n with
  | zero =>
    rw [pow_zero, Ideal.one_eq_top, top_le_iff, Ideal.eq_top_iff_one]
    exact Ideal.subset_span ⟨⟨0, fun _ _ => rfl, by simp⟩, Q.yMonomial_zero⟩
  | succ n ih =>
    rw [pow_succ]
    refine (Ideal.mul_mono ih (Q.maximalIdeal_le_span_freeParameters hm)).trans ?_
    rw [Ideal.span_mul_span', Ideal.span_le]
    rintro x ⟨a, ⟨β, rfl⟩, b, ⟨j, rfl⟩, rfl⟩
    refine Ideal.subset_span ⟨⟨β.1 + Finsupp.single (Sum.inr (Sum.inl j)) 1, fun i hi => ?_, ?_⟩, Q.yMonomial_add _ _⟩
    · rw [Finsupp.add_apply, β.2.1 i hi, zero_add, Finsupp.single_apply, if_neg]
      rintro rfl
      simp [isYDirection] at hi
    · rw [map_add, β.2.2, Finsupp.degree_single]

end LogCoordTaylorData

theorem stableIdealIsMonomialHorizontal_of_isDiscreteBase {k : Type u} [Field k] (vk : Valuation k ℝ≥0) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]
    (hD : IsDiscreteBase vk) (hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties vk) : StableIdealIsMonomialHorizontal vk := by
  intro K _ _ R πR hR C hm τ I ⟨h0, hTay, hIdealSubset, hspan, hIst⟩
  have hGC : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartNearGoodPoint vk := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.logChartNearGoodPoint_of_chartEtaleOverLogCoordinates k hB (Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.LogChart.dimensionFormulaFiniteType (vk := vk) k)
    (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartsNearGoodPoints.chartEtaleOverLogCoordinates_of_isIntegrallyClosed k hB (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.etaleOfFormallyUnramifiedInjective vk) (Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.LogChart.monoidTermAlgebra_isIntegrallyClosed k) Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.polytopeMonoidFinitelyGenerated)
    Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.polytopeMonoidFinitelyGenerated
  have hLogChartTaylorUnique : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartTaylorExistsUnique vk := Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.LogChart.logChartTaylorExistsUnique_of_specLocalization k hB
  obtain ⟨hex, huniq⟩ := Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.LogChart.taylorMapExistsUnique_of_logChartTaylor k hB hGC hLogChartTaylorUnique K (fun _ => πR) R hR C
  obtain ⟨τ1, h01, hT1, hkeep⟩ := hex 1
  have hτ : τ = τ1 := huniq τ τ1 h0 h01 (fun i => by rw [hTay.1, hT1.1]) (fun i => by rw [hTay.2.1, hT1.2.1])
    (fun i => by rw [hTay.2.2, hT1.2.2])
  have hK : ∀ f ∈ R, HasCoeffsIn (R : Set K) (τ f) := by rw [hτ]; exact hkeep R.one_mem
  have hy : ∀ j, C.y j ≠ 0 := fun j => by
    have := (logCoordIsSeparatingTranscendenceBasis_of_logChart k hB hGC K (fun _ => πR) R hR C).1.ne_zero (Sum.inr (Sum.inl j))
    simpa using this
  let Q : LogCoordTaylorData k K vk := ⟨R, πR, C, τ, h0, hTay, hK, hy, fun x => hB.isU_iff x⟩
  have hpt := hB.pt hR
  haveI hloc : IsLocalRing R := hB.loc_iff.1 hpt.1
  haveI hnoe : IsNoetherianRing R := hD.isNoetherianRing_of_isPoint R hR
  haveI : IsLocalRing Q.R := hloc
  haveI : IsNoetherianRing Q.R := hnoe
  have hsm : ∀ (r : R) (x : K), x ∈ I → (r : K) * x ∈ I := by
    intro r x hx
    rw [← hspan]
    exact Submodule.smul_mem _ r (Submodule.subset_span hx)
  have h1 : (∀ x ∈ I, x = 0) ∨ (1 : K) ∈ I := by
    by_cases hz : ∀ x ∈ I, x = 0
    · exact Or.inl hz
    right
    push_neg at hz
    obtain ⟨f, hfI, hf0⟩ := hz
    let fR : Q.R := ⟨f, hIdealSubset hfI⟩
    have hfR0 : fR ≠ 0 := fun h => hf0 (congrArg Subtype.val h)
    have hex' : ∃ n, fR ∉ maximalIdeal Q.R ^ n := by
      by_contra hall
      push_neg at hall
      have hmem : fR ∈ ⨅ i, maximalIdeal Q.R ^ i := (Submodule.mem_iInf _).2 hall
      rw [Ideal.iInf_pow_eq_bot_of_isLocalRing (I := maximalIdeal Q.R) (IsLocalRing.maximalIdeal.isMaximal _).ne_top] at hmem
      exact hfR0 ((Submodule.mem_bot _).1 hmem)
    classical
    obtain ⟨n, hn, hn1⟩ : ∃ n, fR ∈ maximalIdeal Q.R ^ n ∧ fR ∉ maximalIdeal Q.R ^ (n + 1) := by
      have hN0 : Nat.find hex' ≠ 0 := by
        intro h
        have hs := Nat.find_spec hex'
        rw [h, pow_zero, Ideal.one_eq_top] at hs
        exact hs Submodule.mem_top
      refine ⟨Nat.find hex' - 1, ?_, ?_⟩
      · have hmin := Nat.find_min hex' (show Nat.find hex' - 1 < Nat.find hex' by omega)
        push_neg at hmin
        exact hmin
      · rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hN0)]
        exact Nat.find_spec hex'
    obtain ⟨c, hc⟩ := Finsupp.mem_ideal_span_range_iff_exists_finsupp.1 (Q.maximalIdeal_pow_le_span_yMonomial hm n hn)
    obtain ⟨β, hβ⟩ : ∃ β : Q.YSupportedIndexOfDegree n, c β ∉ maximalIdeal Q.R := by
      by_contra hall
      push_neg at hall
      apply hn1
      rw [← hc, pow_succ']
      unfold Finsupp.sum
      exact Ideal.sum_mem _ fun β _ => Ideal.mul_mem_mul (hall β) (Q.yMonomial_mem_maximalIdeal_pow n β.1 β.2.1 β.2.2)
    have hDf : residue Q.R (Q.hasse β.1 fR) = residue Q.R (c β) := by
      rw [← hc]
      unfold Finsupp.sum
      rw [map_sum (Q.hasse β.1), RingHom.map_finsetSum, Finset.sum_eq_single β]
      · rw [Q.residue_hasse_mul_yMonomial _ β.2.1 β.2.2 β.2.2, if_pos rfl]
      · intro β' _ hne
        rw [Q.residue_hasse_mul_yMonomial _ β'.2.1 β.2.2 β'.2.2, if_neg (fun h => hne (Subtype.ext h))]
      · intro hβ'
        exfalso
        apply hβ
        rw [Finsupp.notMem_support_iff.1 hβ']
        exact Ideal.zero_mem _
    have hu : IsUnit (Q.hasse β.1 fR) := by
      by_contra hnu
      have hmx : Q.hasse β.1 fR ∈ maximalIdeal Q.R := (IsLocalRing.mem_maximalIdeal _).2 (mem_nonunits_iff.2 hnu)
      rw [← residue_eq_zero_iff, hDf, residue_eq_zero_iff] at hmx
      exact hβ hmx
    have hmem : ((Q.hasse β.1 fR : Q.R) : K) ∈ I := by
      rw [LogCoordTaylorData.hasse_coe]
      exact hIst f hfI β.1
    obtain ⟨u, hu'⟩ := hu
    have hI1 := hsm ((u⁻¹ : (Q.R)ˣ) : Q.R) _ hmem
    rw [← hu'] at hI1
    have e : (((u⁻¹ : (Q.R)ˣ) : Q.R) : K) * ((u : Q.R) : K) = 1 := by
      rw [← MulMemClass.coe_mul, Units.inv_mul]
      rfl
    rwa [e] at hI1
  show I = span R (I ∩ {m | ∃ q ∈ C.monoid, q.1 ≠ 0 ∧ m = monomialTerm C.e q})
  apply Set.Subset.antisymm
  · intro x hx
    rcases h1 with hz | h1
    · rw [hz x hx]
      exact Submodule.zero_mem _
    · have hone : (1 : K) ∈ I ∩ {m | ∃ q ∈ C.monoid, q.1 ≠ 0 ∧ m = monomialTerm C.e q} := by
        refine ⟨h1, ((1 : k), 0), fun s => absurd s.2 (by omega), one_ne_zero, ?_⟩
        simp [monomialTerm]
      have hsp := Submodule.smul_mem (Submodule.span R (I ∩ {m | ∃ q ∈ C.monoid, q.1 ≠ 0 ∧ m = monomialTerm C.e q}))
        (⟨x, hIdealSubset hx⟩ : R) (Submodule.subset_span hone)
      convert hsp using 1
      rw [Algebra.smul_def, mul_one]
      rfl
  · intro x hx
    have hx' : x ∈ span R I := Submodule.span_mono Set.inter_subset_left hx
    rwa [hspan] at hx'

end Desingularization.SemistableReduction.LevelIdeals.MonomialHasseExpansion
