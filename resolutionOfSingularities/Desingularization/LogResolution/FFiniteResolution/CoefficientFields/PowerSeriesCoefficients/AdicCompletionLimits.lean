import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.RegularModelsInCompletion.CompletionRegularWithCoordinates
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.PBasisOfAdicFiner
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisFractionRing
import Desingularization.LogResolution.ThickLocalUniformization.HenselFunctionIdentityPrinciple
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ApproxByPowerSpan
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ValuationClosure
import Desingularization.LogResolution.FFiniteResolution.PBasis.SmallValuationOfResidueLift
import Desingularization.LogResolution.FFiniteResolution.GroundChange.PBasisMonomial
open scoped NNReal IntermediateField
open IsLocalRing

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AdicCompletionMembership

def AdicCompletionNoetherianDimPrime : Prop :=
  ∀ (R : Type u) [CommRing R] [IsRegularLocalRing R] (n : ℕ) (v : Fin n → R),
    Ideal.span (Set.range v) = maximalIdeal R → ringKrullDim R = n →
    IsNoetherianRing (AdicCompletion (maximalIdeal R) R) ∧
    ringKrullDim (AdicCompletion (maximalIdeal R) R) = n ∧
    ∀ i, Prime (algebraMap R (AdicCompletion (maximalIdeal R) R) (v i))

variable (p : ℕ) [Fact p.Prime] (Ω : Type u) [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0)

def AdicCompletionEquivClosure : Prop :=
  ThickLocalUniformization.IsCompleteValuation w →
  ∀ (κ : Subfield Ω) (K : IntermediateField κ Ω), ThickLocalUniformization.IsFFinite κ p → Desingularization.IsRankOneFunctionFieldValuation κ (Desingularization.restrict w K) → ThickLocalUniformization.IsThick p (Desingularization.restrict w K) →
    ∀ (A₀ : Subalgebra κ K), A₀.FG → (∀ f : K, ∃ a ∈ A₀, ∃ b ∈ A₀, f = a / b) → (∀ g ∈ A₀, w (g : Ω) ≤ 1) →
    ∀ (N : ℕ) (τ : Fin N → K) (d : RegularLocalChartData p w κ (fun i => (τ i : Ω))), (∀ i, τ i ∈ A₀) → ThickLocalUniformization.IsPBasis p τ →
      (∀ g ∈ A₀, (g : Ω) ∈ adicCompletion w d.R.toSubring) → CoordsIsPBasisOfClosure p w K d → HasRankAndResidueCoords p w K d →
      (∀ f ∈ d.R, f ∈ monomialFractionClosure w ((A₀.map K.val : Subalgebra κ Ω) : Set Ω) d.R.toSubring (fun i => ((d.x i : d.R) : Ω))) →
      haveI := d.reg
      ∃ e : AdicCompletion (maximalIdeal d.R) d.R ≃+* completionSubring w d.R.toSubring (regularLocalChartData_valuation_le_one d),
        ∀ f : d.R, ((e (algebraMap d.R _ f) : completionSubring w d.R.toSubring (regularLocalChartData_valuation_le_one d)) : Ω) = (f : Ω)

def CompletionPSpannedByCoordinates : Prop :=
  ThickLocalUniformization.IsCompleteValuation w →
  ∀ (κ : Subfield Ω) (K : IntermediateField κ Ω), ThickLocalUniformization.IsFFinite κ p → Desingularization.IsRankOneFunctionFieldValuation κ (Desingularization.restrict w K) → ThickLocalUniformization.IsThick p (Desingularization.restrict w K) →
    ∀ (A₀ : Subalgebra κ K), A₀.FG → (∀ f : K, ∃ a ∈ A₀, ∃ b ∈ A₀, f = a / b) → (∀ g ∈ A₀, w (g : Ω) ≤ 1) →
    ∀ (N : ℕ) (τ : Fin N → K) (d : RegularLocalChartData p w κ (fun i => (τ i : Ω))), (∀ i, τ i ∈ A₀) → ThickLocalUniformization.IsPBasis p τ →
      (∀ g ∈ A₀, (g : Ω) ∈ adicCompletion w d.R.toSubring) → CoordsIsPBasisOfClosure p w K d → HasRankAndResidueCoords p w K d →
      (∀ f ∈ d.R, f ∈ monomialFractionClosure w ((A₀.map K.val : Subalgebra κ Ω) : Set Ω) d.R.toSubring (fun i => ((d.x i : d.R) : Ω))) →
      PBasisAndFrobeniusFiniteness.PSpansWithin p (adicCompletion w d.R.toSubring) (Fin.append (Fin.append (fun i => ((d.x i : d.R) : Ω))
        (fun i => ((d.y i : d.R) : Ω))) (fun i => ((d.W i : d.R) : Ω)))

def ValuationTopologyFinerThanAdic : Prop :=
  ThickLocalUniformization.IsCompleteValuation w →
  ∀ (κ : Subfield Ω) (K : IntermediateField κ Ω), ThickLocalUniformization.IsFFinite κ p → Desingularization.IsRankOneFunctionFieldValuation κ (Desingularization.restrict w K) → ThickLocalUniformization.IsThick p (Desingularization.restrict w K) →
    ∀ (A₀ : Subalgebra κ K), A₀.FG → (∀ f : K, ∃ a ∈ A₀, ∃ b ∈ A₀, f = a / b) → (∀ g ∈ A₀, w (g : Ω) ≤ 1) →
    ∀ (N : ℕ) (τ : Fin N → K) (d : RegularLocalChartData p w κ (fun i => (τ i : Ω))), (∀ i, τ i ∈ A₀) → ThickLocalUniformization.IsPBasis p τ →
      (∀ g ∈ A₀, (g : Ω) ∈ adicCompletion w d.R.toSubring) → CoordsIsPBasisOfClosure p w K d → HasRankAndResidueCoords p w K d →
      (∀ f ∈ d.R, f ∈ monomialFractionClosure w ((A₀.map K.val : Subalgebra κ Ω) : Set Ω) d.R.toSubring (fun i => ((d.x i : d.R) : Ω))) →
      haveI := d.reg
      ∀ k : ℕ, ∃ ε : ℝ≥0, 0 < ε ∧ ∀ f : d.R, w (f : Ω) < ε → f ∈ maximalIdeal d.R ^ k

def ChartRingPSpannedByCoordinates : Prop :=
  ThickLocalUniformization.IsCompleteValuation w →
  ∀ (κ : Subfield Ω) (K : IntermediateField κ Ω), ThickLocalUniformization.IsFFinite κ p → Desingularization.IsRankOneFunctionFieldValuation κ (Desingularization.restrict w K) → ThickLocalUniformization.IsThick p (Desingularization.restrict w K) →
    ∀ (A₀ : Subalgebra κ K), A₀.FG → (∀ f : K, ∃ a ∈ A₀, ∃ b ∈ A₀, f = a / b) → (∀ g ∈ A₀, w (g : Ω) ≤ 1) →
    ∀ (N : ℕ) (τ : Fin N → K) (d : RegularLocalChartData p w κ (fun i => (τ i : Ω))), (∀ i, τ i ∈ A₀) → ThickLocalUniformization.IsPBasis p τ →
      (∀ g ∈ A₀, (g : Ω) ∈ adicCompletion w d.R.toSubring) → CoordsIsPBasisOfClosure p w K d → HasRankAndResidueCoords p w K d →
      (∀ f ∈ d.R, f ∈ monomialFractionClosure w ((A₀.map K.val : Subalgebra κ Ω) : Set Ω) d.R.toSubring (fun i => ((d.x i : d.R) : Ω))) →
      PBasisAndFrobeniusFiniteness.PSpansWithin p (d.R : Set Ω) (Fin.append (Fin.append (fun i => ((d.x i : d.R) : Ω))
        (fun i => ((d.y i : d.R) : Ω))) (fun i => ((d.W i : d.R) : Ω)))

variable {p Ω w}

theorem isRegularLocalRing_of_ringEquiv_adicCompletion (hC : AdicCompletionNoetherianDimPrime.{u}) {R S : Type u} [CommRing R] [CommRing S] [IsRegularLocalRing R] (m : ℕ)
    (v : Fin m → R) (hsp : Ideal.span (Set.range v) = maximalIdeal R) (hdim : ringKrullDim R = m)
    (e : AdicCompletion (maximalIdeal R) R ≃+* S) :
    ∃ _ : IsRegularLocalRing S, IsAdicComplete (maximalIdeal S) S ∧
      Ideal.span (Set.range (fun i => e (algebraMap R _ (v i)))) = maximalIdeal S ∧
      ringKrullDim S = m ∧ ∀ i, Prime (e (algebraMap R _ (v i))) := by
  obtain ⟨hN, hD, hP⟩ := hC R m v hsp hdim
  have hregC : IsRegularLocalRing (AdicCompletion (maximalIdeal R) R) := by
    rw [isRegularLocalRing_iff, AdicCompletion.spanFinrank_maximalIdeal_eq, hD,
      IsRegularLocalRing.spanFinrank_maximalIdeal, hdim]
  have hregS : IsRegularLocalRing S := IsRegularLocalRing.of_ringEquiv e
  have hmax : (maximalIdeal (AdicCompletion (maximalIdeal R) R)).map e = maximalIdeal S :=
    map_ringEquiv_maximalIdeal e
  refine ⟨hregS, ?_, ?_, ?_, ?_⟩
  · rw [← hmax, IsAdicComplete.congr_ringEquiv]
    infer_instance
  · have h1 : (maximalIdeal R).map (algebraMap R (AdicCompletion (maximalIdeal R) R)) =
        (Ideal.span (Set.range v)).map (algebraMap R (AdicCompletion (maximalIdeal R) R)) := by rw [hsp]
    rw [← hmax, AdicCompletion.maximalIdeal_eq_map, h1, Ideal.map_span, Ideal.map_span, ← Set.range_comp,
      ← Set.range_comp]
    rfl
  · rw [← ringKrullDim_eq_of_ringEquiv e, hD]
  · intro i
    exact (MulEquiv.prime_iff e.toMulEquiv).mpr (hP i)

theorem completionIsRegularWithCoords_of_ringEquiv (hC : AdicCompletionNoetherianDimPrime.{u}) {κ : Subfield Ω} {n : ℕ} {τ : Fin n → Ω} (d : RegularLocalChartData p w κ τ)
    (he : haveI := d.reg
      ∃ e : AdicCompletion (maximalIdeal d.R) d.R ≃+* completionSubring w d.R.toSubring (regularLocalChartData_valuation_le_one d),
        ∀ f : d.R, ((e (algebraMap d.R _ f) : completionSubring w d.R.toSubring (regularLocalChartData_valuation_le_one d)) : Ω) = (f : Ω))
    (hS : PBasisAndFrobeniusFiniteness.PSpansWithin p (adicCompletion w d.R.toSubring) (Fin.append (Fin.append (fun i => ((d.x i : d.R) : Ω))
        (fun i => ((d.y i : d.R) : Ω))) (fun i => ((d.W i : d.R) : Ω)))) : CompletionIsRegularWithCoords p Ω w d := by
  have := d.reg
  obtain ⟨e, he⟩ := he
  have hdim : ringKrullDim d.R = ((d.r + d.c : ℕ) : WithBot ℕ∞) := by rw [d.rsp.2]; push_cast; rfl
  obtain ⟨hreg, hcomp, hspan, hd, hpr⟩ := isRegularLocalRing_of_ringEquiv_adicCompletion hC (d.r + d.c) (Fin.append d.x d.y) d.rsp.1 hdim e
  have hfun : (fun i => e (algebraMap d.R _ (Fin.append d.x d.y i))) = Fin.append (boundaryCoordInCompletion p w d) (paramInCompletion p w d) := by
    funext i
    apply Subtype.ext
    rw [he]
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [boundaryCoordInCompletion, paramInCompletion]
  refine ⟨hreg, hcomp, ?_, ?_, ?_, hS⟩
  · rw [← hfun]; exact hspan
  · rw [hd]; push_cast; rfl
  · intro i
    have : boundaryCoordInCompletion p w d i = e (algebraMap d.R _ (Fin.append d.x d.y (Fin.castAdd d.c i))) := by
      rw [show e (algebraMap d.R _ (Fin.append d.x d.y (Fin.castAdd d.c i))) =
        (fun i => e (algebraMap d.R _ (Fin.append d.x d.y i))) (Fin.castAdd d.c i) from rfl, hfun]
      simp
    rw [this]; exact hpr _

theorem completionIsRegularWithCoordsOfIsComplete_of_equiv_of_pSpanned (hC : AdicCompletionNoetherianDimPrime.{u}) (hI : AdicCompletionEquivClosure p Ω w) (hS : CompletionPSpannedByCoordinates p Ω w) :
    CompletionIsRegularWithCoordsOfIsComplete p Ω w := by
  intro hc κ K hκ hK hth A₀ hfg hfr hle N τ d hτ hpb hA hsp hrk hD
  exact completionIsRegularWithCoords_of_ringEquiv hC d (hI hc κ K hκ hK hth A₀ hfg hfr hle N τ d hτ hpb hA hsp hrk hD)
    (hS hc κ K hκ hK hth A₀ hfg hfr hle N τ d hτ hpb hA hsp hrk hD)

theorem completionPSpannedByCoordinates_of_valuationTopologyFinerThanAdic (hE : ValuationTopologyFinerThanAdic p Ω w) (hK2 : ChartRingPSpannedByCoordinates p Ω w) : CompletionPSpannedByCoordinates p Ω w := by
  intro hc κ K hκ hK hth A₀ hfg hfr hle N τ d hτ hpb hA hsp hrk hD
  have := d.reg
  have hε := hE hc κ K hκ hK hth A₀ hfg hfr hle N τ d hτ hpb hA hsp hrk hD
  have hR := hK2 hc κ K hκ hK hth A₀ hfg hfr hle N τ d hτ hpb hA hsp hrk hD
  haveI : IsLocalRing d.R.toSubring := inferInstanceAs (IsLocalRing d.R)
  haveI : IsNoetherianRing d.R.toSubring := inferInstanceAs (IsNoetherianRing d.R)
  have hF := CompletionInClosure.adicCompletion_subset_closureSubfield w K A₀ d hD
  refine (completionPBasisOfPBasisOfAdicFiner p Ω w hc d.R.toSubring (fun f => d.dom f) hε _ _ ?_ hR ?_).1
  · intro i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp
    · simp
  · intro a ha h0
    exact hsp.2 a (fun I => hF (mem_adicCompletion_of_mem w _ (ha I))) h0

theorem completionIsRegularWithCoordsOfIsComplete_of_equiv_of_finer (hC : AdicCompletionNoetherianDimPrime.{u}) (hI : AdicCompletionEquivClosure p Ω w) (hE : ValuationTopologyFinerThanAdic p Ω w) (hK2 : ChartRingPSpannedByCoordinates p Ω w) :
    CompletionIsRegularWithCoordsOfIsComplete p Ω w :=
  completionIsRegularWithCoordsOfIsComplete_of_equiv_of_pSpanned hC hI (completionPSpannedByCoordinates_of_valuationTopologyFinerThanAdic hE hK2)

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel


namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.CompletionIsomorphism

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ClosedBallIdeal Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.PMonomialExpansion Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AdicCompletionMembership AdicCompletion

variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0)

def TendsTo (a : ℕ → Ω) (y : Ω) : Prop := ∀ ε : ℝ≥0, 0 < ε → ∃ N, ∀ n, N ≤ n → w (a n - y) < ε

theorem tendsTo_unique {a : ℕ → Ω} {y z : Ω} (hy : TendsTo w a y) (hz : TendsTo w a z) : y = z := by
  have : y - z = 0 := eq_zero_of_forall_valuation_lt w (fun ε hε => by
    obtain ⟨N1, h1⟩ := hy ε hε
    obtain ⟨N2, h2⟩ := hz ε hε
    have e : y - z = -(a (max N1 N2) - y) + (a (max N1 N2) - z) := by ring
    rw [e]
    exact w.map_add_lt (by rw [Valuation.map_neg]; exact h1 _ (le_max_left _ _)) (h2 _ (le_max_right _ _)))
  exact sub_eq_zero.mp this

theorem tendsTo_const (y : Ω) : TendsTo w (fun _ => y) y := fun ε hε => ⟨0, fun n _ => by simpa using hε⟩

theorem tendsTo_add {a b : ℕ → Ω} {y z : Ω} (hy : TendsTo w a y) (hz : TendsTo w b z) :
    TendsTo w (fun n => a n + b n) (y + z) := by
  intro ε hε
  obtain ⟨N1, h1⟩ := hy ε hε
  obtain ⟨N2, h2⟩ := hz ε hε
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have e : a n + b n - (y + z) = (a n - y) + (b n - z) := by ring
  rw [e]
  exact w.map_add_lt (h1 n (le_of_max_le_left hn)) (h2 n (le_of_max_le_right hn))

theorem valuation_le_one_of_tendsTo {a : ℕ → Ω} {y : Ω} (hy : TendsTo w a y) (ha : ∀ n, w (a n) ≤ 1) : w y ≤ 1 := by
  obtain ⟨N, h⟩ := hy 1 one_pos
  have e : y = a N - (a N - y) := by ring
  rw [e]
  exact (w.map_sub _ _).trans (max_le (ha N) (h N le_rfl).le)

theorem tendsTo_mul {a b : ℕ → Ω} {y z : Ω} (hy : TendsTo w a y) (hz : TendsTo w b z) (ha : ∀ n, w (a n) ≤ 1)
    (hz1 : w z ≤ 1) : TendsTo w (fun n => a n * b n) (y * z) := by
  intro ε hε
  obtain ⟨N1, h1⟩ := hy ε hε
  obtain ⟨N2, h2⟩ := hz ε hε
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have e : a n * b n - y * z = a n * (b n - z) + (a n - y) * z := by ring
  rw [e]
  refine w.map_add_lt ?_ ?_
  · rw [map_mul]
    exact (mul_le_of_le_one_left zero_le (ha n)).trans_lt (h2 n (le_of_max_le_right hn))
  · rw [map_mul]
    exact (mul_le_of_le_one_right zero_le hz1).trans_lt (h1 n (le_of_max_le_left hn))

variable (R : Subring Ω) [IsLocalRing R] [IsNoetherianRing R] (hw : ∀ x : R, w (x : Ω) ≤ 1)
  (hdom : ∀ f : R, f ∈ maximalIdeal R ↔ w (f : Ω) < 1)

theorem sub_mem_maximalIdeal_pow (f : AdicCauchySequence (maximalIdeal R) R) {m n : ℕ} (h : m ≤ n) :
    f n - f m ∈ maximalIdeal R ^ m := by
  have h1 := (SModEq.sub_mem).mp (f.property h)
  rw [smul_eq_mul, Ideal.mul_top] at h1
  have e : f n - f m = -(f m - f n) := by abel
  rw [e]; exact neg_mem h1

include hdom in
theorem span_valuation_lt_one_eq_maximalIdeal : Ideal.span {x : R | w (x : Ω) < 1} = maximalIdeal R := by
  have : {x : R | w (x : Ω) < 1} = (maximalIdeal R : Set R) := by
    ext x; exact (hdom x).symm
  rw [this, Ideal.span_eq]

include hw hdom in
theorem exists_lt_one_valuation_le_pow : ∃ c : ℝ≥0, c < 1 ∧ ∀ n, ∀ x ∈ maximalIdeal R ^ n, w (x : Ω) ≤ c ^ n := by
  obtain ⟨c, hc1, hc⟩ := exists_lt_one_le_closedBallIdeal w R hw (maximalIdeal R) (fun x hx => (hdom x).1 hx)
  exact ⟨c, hc1, fun n x hx => Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.PMonomialExpansion.pow_le_closedBallIdeal_pow w R hw hc n hx⟩

include hw hdom in
theorem exists_tendsTo (hc : ThickLocalUniformization.IsCompleteValuation w) (f : AdicCauchySequence (maximalIdeal R) R) :
    ∃ y, TendsTo w (fun n => ((f n : R) : Ω)) y := by
  obtain ⟨c, hc1, hcb⟩ := exists_lt_one_valuation_le_pow w R hw hdom
  refine hc _ (fun ε hε => ?_)
  obtain ⟨j, hj⟩ := CompletionInClosure.exists_pow_lt_of_lt_one hc1 hε
  refine ⟨j, fun m hm n hn => ?_⟩
  have h1 := sub_mem_maximalIdeal_pow R f hm
  have h2 := sub_mem_maximalIdeal_pow R f hn
  have h3 : f m - f n ∈ maximalIdeal R ^ j := by
    have e : f m - f n = (f m - f j) - (f n - f j) := by abel
    rw [e]; exact sub_mem h1 h2
  have h4 := hcb j _ h3
  push_cast at h4
  exact h4.trans_lt hj

noncomputable def limit (hc : ThickLocalUniformization.IsCompleteValuation w) (f : AdicCauchySequence (maximalIdeal R) R) : Ω :=
  Classical.choose (exists_tendsTo w R hw hdom hc f)

theorem tendsTo_limit (hc : ThickLocalUniformization.IsCompleteValuation w) (f : AdicCauchySequence (maximalIdeal R) R) :
    TendsTo w (fun n => ((f n : R) : Ω)) (limit w R hw hdom hc f) :=
  Classical.choose_spec (exists_tendsTo w R hw hdom hc f)

noncomputable def limitRingHom (hc : ThickLocalUniformization.IsCompleteValuation w) : AdicCauchySequence (maximalIdeal R) R →+* Ω where
  toFun f := limit w R hw hdom hc f
  map_one' := tendsTo_unique w (tendsTo_limit w R hw hdom hc 1) (by
    have e : (fun n => (((1 : AdicCauchySequence (maximalIdeal R) R) n : R) : Ω)) = fun _ => 1 := by
      funext n; rfl
    rw [e]; exact tendsTo_const w 1)
  map_mul' f g := tendsTo_unique w (tendsTo_limit w R hw hdom hc (f * g)) (by
    have e : (fun n => (((f * g) n : R) : Ω)) = fun n => ((f n : R) : Ω) * ((g n : R) : Ω) := by
      funext n; rfl
    rw [e]
    exact tendsTo_mul w (tendsTo_limit w R hw hdom hc f) (tendsTo_limit w R hw hdom hc g) (fun n => hw (f n))
      (valuation_le_one_of_tendsTo w (tendsTo_limit w R hw hdom hc g) (fun n => hw (g n))))
  map_zero' := tendsTo_unique w (tendsTo_limit w R hw hdom hc 0) (by
    have e : (fun n => (((0 : AdicCauchySequence (maximalIdeal R) R) n : R) : Ω)) = fun _ => 0 := by
      funext n; rfl
    rw [e]; exact tendsTo_const w 0)
  map_add' f g := tendsTo_unique w (tendsTo_limit w R hw hdom hc (f + g)) (by
    have e : (fun n => (((f + g) n : R) : Ω)) = fun n => ((f n : R) : Ω) + ((g n : R) : Ω) := by
      funext n; rfl
    rw [e]
    exact tendsTo_add w (tendsTo_limit w R hw hdom hc f) (tendsTo_limit w R hw hdom hc g))

theorem limitRingHom_apply (hc : ThickLocalUniformization.IsCompleteValuation w) (f : AdicCauchySequence (maximalIdeal R) R) :
    limitRingHom w R hw hdom hc f = limit w R hw hdom hc f := rfl

theorem limitRingHom_eq_zero_of_mk_eq_zero (hc : ThickLocalUniformization.IsCompleteValuation w) (f : AdicCauchySequence (maximalIdeal R) R)
    (h : AdicCompletion.mk (maximalIdeal R) R f = 0) : limitRingHom w R hw hdom hc f = 0 := by
  obtain ⟨c, hc1, hcb⟩ := exists_lt_one_valuation_le_pow w R hw hdom
  have hmem : ∀ n, f n ∈ maximalIdeal R ^ n := by
    intro n
    have h1 := congrArg (fun x => x.val n) h
    simp only [AdicCompletion.mk_apply_coe, Submodule.mkQ_apply, AdicCompletion.val_zero, Pi.zero_apply] at h1
    rw [Submodule.Quotient.mk_eq_zero, smul_eq_mul, Ideal.mul_top] at h1
    exact h1
  refine tendsTo_unique w (tendsTo_limit w R hw hdom hc f) (fun ε hε => ?_)
  obtain ⟨j, hj⟩ := CompletionInClosure.exists_pow_lt_of_lt_one hc1 hε
  refine ⟨j, fun n hn => ?_⟩
  rw [sub_zero]
  exact (hcb n _ (hmem n)).trans_lt ((pow_le_pow_of_le_one zero_le hc1.le hn).trans_lt hj)

theorem limitRingHom_eq_of_mk_eq (hc : ThickLocalUniformization.IsCompleteValuation w) (f g : AdicCauchySequence (maximalIdeal R) R)
    (h : AdicCompletion.mk (maximalIdeal R) R f = AdicCompletion.mk (maximalIdeal R) R g) :
    limitRingHom w R hw hdom hc f = limitRingHom w R hw hdom hc g := by
  have h0 : AdicCompletion.mk (maximalIdeal R) R (f - g) = 0 := by rw [map_sub, h, sub_self]
  have := limitRingHom_eq_zero_of_mk_eq_zero w R hw hdom hc (f - g) h0
  rw [map_sub, sub_eq_zero] at this
  exact this

noncomputable def completionToFun (hc : ThickLocalUniformization.IsCompleteValuation w) (ξ : AdicCompletion (maximalIdeal R) R) : Ω :=
  limitRingHom w R hw hdom hc (Classical.choose (AdicCompletion.mk_surjective (maximalIdeal R) R ξ))

theorem completionToFun_mk (hc : ThickLocalUniformization.IsCompleteValuation w) (f : AdicCauchySequence (maximalIdeal R) R) :
    completionToFun w R hw hdom hc (AdicCompletion.mk (maximalIdeal R) R f) = limitRingHom w R hw hdom hc f :=
  limitRingHom_eq_of_mk_eq w R hw hdom hc _ _ (Classical.choose_spec (AdicCompletion.mk_surjective (maximalIdeal R) R _))

noncomputable def completionRingHom (hc : ThickLocalUniformization.IsCompleteValuation w) : AdicCompletion (maximalIdeal R) R →+* Ω where
  toFun := completionToFun w R hw hdom hc
  map_one' := by
    have : AdicCompletion.mk (maximalIdeal R) R 1 = 1 := (mkₐ (maximalIdeal R)).map_one
    rw [← this, completionToFun_mk, map_one]
  map_mul' ξ η := by
    obtain ⟨f, rfl⟩ := AdicCompletion.mk_surjective (maximalIdeal R) R ξ
    obtain ⟨g, rfl⟩ := AdicCompletion.mk_surjective (maximalIdeal R) R η
    have : AdicCompletion.mk (maximalIdeal R) R f * AdicCompletion.mk (maximalIdeal R) R g =
      AdicCompletion.mk (maximalIdeal R) R (f * g) := ((mkₐ (maximalIdeal R)).map_mul f g).symm
    rw [this, completionToFun_mk, completionToFun_mk, completionToFun_mk, map_mul]
  map_zero' := by
    rw [← (AdicCompletion.mk (maximalIdeal R) R).map_zero, completionToFun_mk, _root_.map_zero]
  map_add' ξ η := by
    obtain ⟨f, rfl⟩ := AdicCompletion.mk_surjective (maximalIdeal R) R ξ
    obtain ⟨g, rfl⟩ := AdicCompletion.mk_surjective (maximalIdeal R) R η
    rw [← map_add, completionToFun_mk, completionToFun_mk, completionToFun_mk, map_add]

theorem completionRingHom_mk (hc : ThickLocalUniformization.IsCompleteValuation w) (f : AdicCauchySequence (maximalIdeal R) R) :
    completionRingHom w R hw hdom hc (AdicCompletion.mk (maximalIdeal R) R f) = limit w R hw hdom hc f :=
  completionToFun_mk w R hw hdom hc f

theorem completionRingHom_mem_completionSubring (hc : ThickLocalUniformization.IsCompleteValuation w) (ξ : AdicCompletion (maximalIdeal R) R) :
    completionRingHom w R hw hdom hc ξ ∈ completionSubring w R hw := by
  obtain ⟨f, rfl⟩ := AdicCompletion.mk_surjective (maximalIdeal R) R ξ
  rw [completionRingHom_mk]
  refine ⟨fun n => f n, fun N => ?_, fun ε hε => ?_⟩
  · rw [span_valuation_lt_one_eq_maximalIdeal w R hdom]; exact sub_mem_maximalIdeal_pow R f (Nat.le_succ N)
  · obtain ⟨N, h⟩ := tendsTo_limit w R hw hdom hc f ε hε
    exact ⟨N, fun n hn => by rw [Valuation.map_sub_swap]; exact h n hn⟩

theorem eq_zero_of_completionRingHom_eq_zero (hc : ThickLocalUniformization.IsCompleteValuation w)
    (hε : ∀ k : ℕ, ∃ ε : ℝ≥0, 0 < ε ∧ ∀ f : R, w (f : Ω) < ε → f ∈ maximalIdeal R ^ k)
    (ξ : AdicCompletion (maximalIdeal R) R) (h0 : completionRingHom w R hw hdom hc ξ = 0) : ξ = 0 := by
  obtain ⟨f, rfl⟩ := AdicCompletion.mk_surjective (maximalIdeal R) R ξ
  rw [completionRingHom_mk] at h0
  have ht := tendsTo_limit w R hw hdom hc f
  rw [h0] at ht
  apply AdicCompletion.mk_zero_of
  refine ⟨0, fun n _ => ?_⟩
  obtain ⟨ε, hε0, hεk⟩ := hε n
  obtain ⟨N, hN⟩ := ht ε hε0
  refine ⟨max n N, le_max_left _ _, n, le_rfl, ?_⟩
  have := hεk _ (by simpa using hN (max n N) (le_max_right _ _))
  rw [smul_eq_mul, Ideal.mul_top]; exact this

theorem exists_completionRingHom_eq_of_mem (hc : ThickLocalUniformization.IsCompleteValuation w) (y : Ω) (hy : y ∈ completionSubring w R hw) :
    ∃ ξ, completionRingHom w R hw hdom hc ξ = y := by
  obtain ⟨r, hr, hconv⟩ := hy
  let s : AdicCauchySequence (maximalIdeal R) R := AdicCauchySequence.mk (maximalIdeal R) R r (fun n => by
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
    have := hr n
    rw [span_valuation_lt_one_eq_maximalIdeal w R hdom] at this
    have e : r n - r (n + 1) = -(r (n + 1) - r n) := by abel
    rw [e]; exact neg_mem this)
  refine ⟨AdicCompletion.mk (maximalIdeal R) R s, ?_⟩
  rw [completionRingHom_mk]
  refine tendsTo_unique w (tendsTo_limit w R hw hdom hc s) (fun ε hε => ?_)
  obtain ⟨N, h⟩ := hconv ε hε
  exact ⟨N, fun n hn => by rw [Valuation.map_sub_swap]; exact h n hn⟩

theorem completionRingHom_algebraMap (hc : ThickLocalUniformization.IsCompleteValuation w) (f : R) :
    completionRingHom w R hw hdom hc (algebraMap R (AdicCompletion (maximalIdeal R) R) f) = f := by
  have : algebraMap R (AdicCompletion (maximalIdeal R) R) f =
      AdicCompletion.mk (maximalIdeal R) R (algebraMap R (AdicCauchySequence (maximalIdeal R) R) f) :=
    ((mkₐ (maximalIdeal R)).commutes f).symm
  rw [this, completionRingHom_mk]
  refine tendsTo_unique w (tendsTo_limit w R hw hdom hc _) ?_
  have e : (fun n => (((algebraMap R (AdicCauchySequence (maximalIdeal R) R) f) n : R) : Ω)) = fun _ => (f : Ω) := by
    funext n; rfl
  rw [e]; exact tendsTo_const w _

include hdom in
theorem exists_adicCompletion_ringEquiv_completionSubring (hc : ThickLocalUniformization.IsCompleteValuation w)
    (hε : ∀ k : ℕ, ∃ ε : ℝ≥0, 0 < ε ∧ ∀ f : R, w (f : Ω) < ε → f ∈ maximalIdeal R ^ k) :
    ∃ e : AdicCompletion (maximalIdeal R) R ≃+* completionSubring w R hw,
      ∀ f : R, ((e (algebraMap R _ f) : completionSubring w R hw) : Ω) = f := by
  let Φ' : AdicCompletion (maximalIdeal R) R →+* completionSubring w R hw :=
    (completionRingHom w R hw hdom hc).codRestrict (completionSubring w R hw) (completionRingHom_mem_completionSubring w R hw hdom hc)
  have hinj : Function.Injective Φ' := by
    rw [injective_iff_map_eq_zero]
    intro ξ h
    exact eq_zero_of_completionRingHom_eq_zero w R hw hdom hc hε ξ (congrArg Subtype.val h)
  have hsurj : Function.Surjective Φ' := by
    rintro ⟨y, hy⟩
    obtain ⟨ξ, hξ⟩ := exists_completionRingHom_eq_of_mem w R hw hdom hc y hy
    exact ⟨ξ, Subtype.ext hξ⟩
  exact ⟨RingEquiv.ofBijective Φ' ⟨hinj, hsurj⟩, fun f => completionRingHom_algebraMap w R hw hdom hc f⟩

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.CompletionIsomorphism


namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AdicCompletionMembership

variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}

theorem adicCompletionEquivClosure_of_valuationTopologyFinerThanAdic (hE : ValuationTopologyFinerThanAdic p Ω w) : AdicCompletionEquivClosure p Ω w := by
  intro hc κ K hκ hK hth A₀ hfg hfr hle N τ d hτ hpb hA hsp hrk hD
  have := d.reg
  have hε := hE hc κ K hκ hK hth A₀ hfg hfr hle N τ d hτ hpb hA hsp hrk hD
  have : IsLocalRing d.R.toSubring := inferInstanceAs (IsLocalRing d.R)
  have : IsNoetherianRing d.R.toSubring := inferInstanceAs (IsNoetherianRing d.R)
  exact CompletionIsomorphism.exists_adicCompletion_ringEquiv_completionSubring w d.R.toSubring (regularLocalChartData_valuation_le_one d) (fun f => (d.dom f).2) hc hε

theorem completionIsRegularWithCoordsOfIsComplete_of_finer_of_pSpanned (hC : AdicCompletionNoetherianDimPrime.{u}) (hE : ValuationTopologyFinerThanAdic p Ω w) (hK2 : ChartRingPSpannedByCoordinates p Ω w) : CompletionIsRegularWithCoordsOfIsComplete p Ω w :=
  completionIsRegularWithCoordsOfIsComplete_of_equiv_of_finer hC (adicCompletionEquivClosure_of_valuationTopologyFinerThanAdic hE) hE hK2

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AdicCompletionMembership

variable (p : ℕ) [Fact p.Prime] (Ω : Type u) [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0)

theorem charP_ring {κ : Subfield Ω} {n : ℕ} {τ : Fin n → Ω} (d : RegularLocalChartData p w κ τ) : CharP d.R p := ⟨fun n => by
  rw [← CharP.cast_eq_zero_iff Ω p n]
  constructor
  · intro h
    have := congrArg (fun z : d.R => (z : Ω)) h
    simpa using this
  · intro h
    apply Subtype.ext
    simpa using h⟩

def ChartRingFrobeniusFinite : Prop :=
  ThickLocalUniformization.IsCompleteValuation w →
  ∀ (κ : Subfield Ω) (K : IntermediateField κ Ω), ThickLocalUniformization.IsFFinite κ p → Desingularization.IsRankOneFunctionFieldValuation κ (Desingularization.restrict w K) → ThickLocalUniformization.IsThick p (Desingularization.restrict w K) →
    ∀ (A₀ : Subalgebra κ K), A₀.FG → (∀ f : K, ∃ a ∈ A₀, ∃ b ∈ A₀, f = a / b) → (∀ g ∈ A₀, w (g : Ω) ≤ 1) →
    ∀ (N : ℕ) (τ : Fin N → K) (d : RegularLocalChartData p w κ (fun i => (τ i : Ω))), (∀ i, τ i ∈ A₀) → ThickLocalUniformization.IsPBasis p τ →
      (∀ g ∈ A₀, (g : Ω) ∈ adicCompletion w d.R.toSubring) → CoordsIsPBasisOfClosure p w K d → HasRankAndResidueCoords p w K d →
      (∀ f ∈ d.R, f ∈ monomialFractionClosure w ((A₀.map K.val : Subalgebra κ Ω) : Set Ω) d.R.toSubring (fun i => ((d.x i : d.R) : Ω))) →
      haveI := charP_ring p Ω w d
      PBasisAndFrobeniusFiniteness.IsFrobeniusFinite p d.R

variable {p Ω w}

theorem chartRingPSpannedByCoordinates_of_chartRingFrobeniusFinite (hF : ChartRingFrobeniusFinite p Ω w) : ChartRingPSpannedByCoordinates p Ω w := by
  intro hc κ K hκ hK hth A₀ hfg hfr hle N τ d hτ hpb hA hsp hrk hD
  have := d.reg
  have := charP_ring p Ω w d
  have hfin := hF hc κ K hκ hK hth A₀ hfg hfr hle N τ d hτ hpb hA hsp hrk hD
  have hdim : ringKrullDim d.R = ((d.r + d.c : ℕ) : WithBot ℕ∞) := by rw [d.rsp.2]; push_cast; rfl
  have hpbR := PBasisAndFrobeniusFiniteness.ResiduePIndependence.isPBasisRegularParamsAppendResidueLift (p := p) d.R d.reg hfin (d.r + d.c) d.s (Fin.append d.x d.y) d.W d.rsp.1 hdim d.resP
  intro f hf
  obtain ⟨a, ha, -⟩ := hpbR ⟨f, hf⟩
  refine ⟨fun I => (a I : Ω), fun I => (a I).2, ?_⟩
  have h1 := congrArg (fun z : d.R => (z : Ω)) ha
  simp only [PBasisAndFrobeniusFiniteness.pMonomial] at h1 ⊢
  push_cast at h1
  rw [h1]
  refine Finset.sum_congr rfl fun I _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  congr 1
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp
  · simp

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AdicCompletionMembership

variable (p : ℕ) [Fact p.Prime] (Ω : Type u) [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0)

def ClosureThick : Prop :=
  ThickLocalUniformization.IsCompleteValuation w →
  ∀ (κ : Subfield Ω) (K : IntermediateField κ Ω), ThickLocalUniformization.IsFFinite κ p → Desingularization.IsRankOneFunctionFieldValuation κ (Desingularization.restrict w K) → ThickLocalUniformization.IsThick p (Desingularization.restrict w K) →
    ∀ (A₀ : Subalgebra κ K), A₀.FG → (∀ f : K, ∃ a ∈ A₀, ∃ b ∈ A₀, f = a / b) → (∀ g ∈ A₀, w (g : Ω) ≤ 1) →
    ∀ (N : ℕ) (τ : Fin N → K) (d : RegularLocalChartData p w κ (fun i => (τ i : Ω))), (∀ i, τ i ∈ A₀) → ThickLocalUniformization.IsPBasis p τ →
      (∀ g ∈ A₀, (g : Ω) ∈ adicCompletion w d.R.toSubring) → CoordsIsPBasisOfClosure p w K d → HasRankAndResidueCoords p w K d →
      (∀ f ∈ d.R, f ∈ monomialFractionClosure w ((A₀.map K.val : Subalgebra κ Ω) : Set Ω) d.R.toSubring (fun i => ((d.x i : d.R) : Ω))) →
      ThickLocalUniformization.IsThick p (w.comap (closureSubfield w (K : Set Ω)).subtype)

theorem charP_subfield (F : Subfield Ω) : CharP F p := ⟨fun n => by
  rw [← CharP.cast_eq_zero_iff Ω p n]
  constructor
  · intro h
    have := congrArg (fun z : F => (z : Ω)) h
    simpa using this
  · intro h
    apply Subtype.ext
    simpa using h⟩

variable {p Ω w}

theorem valuationTopologyFinerThanAdic_of_closureThick (hT : ClosureThick p Ω w) (hK2 : ChartRingPSpannedByCoordinates p Ω w) : ValuationTopologyFinerThanAdic p Ω w := by
  intro hc κ K hκ hK hth A₀ hfg hfr hle N τ d hτ hpb hA hsp hrk hD
  have := d.reg
  have hthF := hT hc κ K hκ hK hth A₀ hfg hfr hle N τ d hτ hpb hA hsp hrk hD
  have hR := hK2 hc κ K hκ hK hth A₀ hfg hfr hle N τ d hτ hpb hA hsp hrk hD
  obtain ⟨hspF, hindF⟩ := hsp
  set F : Subfield Ω := closureSubfield w (K : Set Ω) with hFdef
  have : CharP F p := charP_subfield p Ω F
  have hRF : ∀ f ∈ d.R, f ∈ F := fun f hf => CompletionInClosure.adicCompletion_subset_closureSubfield w K A₀ d hD (mem_adicCompletion_of_mem w _ hf)
  set t : Fin (d.r + d.c + d.s) → Ω := Fin.append (Fin.append (fun i => ((d.x i : d.R) : Ω))
    (fun i => ((d.y i : d.R) : Ω))) (fun i => ((d.W i : d.R) : Ω)) with htdef
  have htR : ∀ i, t i ∈ d.R := by
    intro i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [htdef]
    · simp [htdef]
  let tF : Fin (d.r + d.c + d.s) → F := fun i => ⟨t i, hRF _ (htR i)⟩
  let R₀ : Subring F := d.R.toSubring.comap F.subtype
  let E : R₀ ≃+* d.R :=
    { toFun := fun r => ⟨((r : F) : Ω), r.2⟩
      invFun := fun f => ⟨⟨f, hRF _ f.2⟩, f.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  have hpbF : ThickLocalUniformization.IsPBasis p tF := by
    intro f
    obtain ⟨a, ha, hfa⟩ := hspF (f : Ω) f.2
    refine ⟨fun I => ⟨a I, ha I⟩, ?_, ?_⟩
    · apply Subtype.ext
      simp only [PBasisAndFrobeniusFiniteness.pMonomial] at hfa
      rw [hfa]
      push_cast
      rfl
    · intro b hb
      funext I
      apply Subtype.ext
      have h2 := congrArg (fun z : F => (z : Ω)) hb
      push_cast at h2
      have h0 : ∑ J, (∏ i, t i ^ (J i : ℕ)) * (((b J : F) : Ω) - a J) ^ p = 0 := by
        simp only [sub_pow_char, mul_sub, Finset.sum_sub_distrib]
        simp only [PBasisAndFrobeniusFiniteness.pMonomial] at hfa
        rw [← hfa]
        have : (∑ J, (∏ i, t i ^ (J i : ℕ)) * ((b J : F) : Ω) ^ p) = (f : Ω) := by rw [h2]
        rw [this, sub_self]
      have := hindF (fun J => ((b J : F) : Ω) - a J) (fun J => F.sub_mem (b J).2 (ha J)) h0 I
      exact sub_eq_zero.mp this
  have hspan : PBasisAndFrobeniusFiniteness.PSpansWithin p (R₀ : Set F) tF := by
    intro f hf
    obtain ⟨a, ha, hfa⟩ := hR (f : Ω) hf
    refine ⟨fun I => ⟨a I, hRF _ (ha I)⟩, fun I => ha I, ?_⟩
    apply Subtype.ext
    simp only [PBasisAndFrobeniusFiniteness.pMonomial] at hfa ⊢
    rw [hfa]
    push_cast
    rfl
  have hTR : ThickLocalUniformization.IsThickPBasisRing p (w.comap F.subtype) R₀ tF :=
    { thick := hthF
      pb := hpbF
      span := hspan
      mem := fun i => htR i
      le := fun r hr => (d.dom ⟨_, hr⟩).1
      noeth := isNoetherianRing_of_ringEquiv d.R E.symm }
  let m : Ideal R₀ := (maximalIdeal d.R).comap E
  have hm : ∀ r : R₀, r ∈ m ↔ (w.comap F.subtype) (r : F) < 1 := fun r => (d.dom (E r)).2
  intro k
  obtain ⟨ε, hε, hch⟩ := ThickLocalUniformization.AdmissibleGaussIdeals.exists_pos_forall_valuation_lt_mem_pow hTR m hm k
  refine ⟨ε, hε, fun f hf => ?_⟩
  have h3 := hch (E.symm f) hf
  have h4 := Ideal.mem_map_of_mem E h3
  rw [Ideal.map_pow, Ideal.map_comap_of_surjective E E.surjective] at h4
  simpa using h4

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AdicCompletionMembership

variable {p : ℕ} [hp : Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}

theorem isClosedForValuation_closureSubfield (hc : ThickLocalUniformization.IsCompleteValuation w) {κ : Subfield Ω} (K : IntermediateField κ Ω) :
    IsClosedForValuation w (closureSubfield w (K : Set Ω) : Set Ω) := by
  intro f hf
  have h2 : (0 : ℝ≥0) < 1 / 2 := by norm_num
  have hlt : (1 / 2 : ℝ≥0) < 1 := by
    rw [one_div]; exact inv_lt_one_of_one_lt₀ one_lt_two
  choose g hg hgf using fun n : ℕ => hf ((1 / 2 : ℝ≥0) ^ n) (pow_pos h2 n)
  obtain ⟨y, hy, hconv⟩ := PowerSpanApproximation.exists_tendsto_of_cauchy_mem_closureSubfield hc K g hg (by
    intro ε hε
    obtain ⟨j, hj⟩ := CompletionInClosure.exists_pow_lt_of_lt_one hlt hε
    refine ⟨j, fun m hm n hn => ?_⟩
    have e : g m - g n = -(f - g m) + (f - g n) := by ring
    rw [e]
    refine w.map_add_lt ?_ ?_
    · rw [Valuation.map_neg]
      exact ((hgf m).trans_le (pow_le_pow_of_le_one zero_le hlt.le hm)).trans hj
    · exact ((hgf n).trans_le (pow_le_pow_of_le_one zero_le hlt.le hn)).trans hj)
  have h0 : f - y = 0 := PMonomialExpansion.eq_zero_of_forall_valuation_lt w (fun ε hε => by
    obtain ⟨N1, h1⟩ := hconv ε hε
    obtain ⟨j, hj⟩ := CompletionInClosure.exists_pow_lt_of_lt_one hlt hε
    have e : f - y = (f - g (max N1 j)) + (g (max N1 j) - y) := by ring
    rw [e]
    exact w.map_add_lt (((hgf _).trans_le (pow_le_pow_of_le_one zero_le hlt.le (le_max_right _ _))).trans hj)
      (h1 _ (le_max_left _ _)))
  rw [sub_eq_zero.mp h0]; exact hy

theorem closureThick : ClosureThick p Ω w := by
  intro hc κ K hκ hK hth A₀ hfg hfr hle N τ d hτ hpb hA hsp hrk hD
  obtain ⟨hspF, hindF⟩ := hsp
  set F : Subfield Ω := closureSubfield w (K : Set Ω) with hFdef
  have hRF : ∀ f ∈ d.R, f ∈ F := fun f hf => CompletionInClosure.adicCompletion_subset_closureSubfield w K A₀ d hD (mem_adicCompletion_of_mem w _ hf)
  set t : Fin (d.r + d.c + d.s) → Ω := Fin.append (Fin.append (fun i => ((d.x i : d.R) : Ω))
    (fun i => ((d.y i : d.R) : Ω))) (fun i => ((d.W i : d.R) : Ω)) with htdef
  have htR : ∀ i, t i ∈ d.R := by
    intro i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [htdef]
    · simp [htdef]
  let tF : Fin (d.r + d.c + d.s) → F := fun i => ⟨t i, hRF _ (htR i)⟩
  have hpbF : PBasisAndFrobeniusFiniteness.IsPBasis p tF := by
    intro f
    obtain ⟨a, ha, hfa⟩ := hspF (f : Ω) f.2
    refine ⟨fun I => ⟨a I, ha I⟩, ?_, ?_⟩
    · apply Subtype.ext
      simp only [PBasisAndFrobeniusFiniteness.pMonomial] at hfa ⊢
      rw [hfa]
      push_cast
      rfl
    · intro b hb
      funext I
      apply Subtype.ext
      have h2 := congrArg (fun z : F => (z : Ω)) hb
      push_cast at h2
      simp only [PBasisAndFrobeniusFiniteness.pMonomial] at h2
      have h0 : ∑ J, (∏ i, t i ^ (J i : ℕ)) * (((b J : F) : Ω) - a J) ^ p = 0 := by
        simp only [sub_pow_char, mul_sub, Finset.sum_sub_distrib]
        simp only [PBasisAndFrobeniusFiniteness.pMonomial] at hfa
        rw [← hfa]
        have : (∑ J, (∏ i, t i ^ (J i : ℕ)) * ((b J : F) : Ω) ^ p) = (f : Ω) := by rw [h2]; push_cast; try rfl
        rw [this, sub_self]
      have := hindF (fun J => ((b J : F) : Ω) - a J) (fun J => F.sub_mem (b J).2 (ha J)) h0 I
      exact sub_eq_zero.mp this
  refine PMonomialSpan.isThick_comap_of_linearIndependent_pMonomial w hc (PMonomialSpan.frobeniusImage p F) (PMonomialSpan.isClosedForValuation_frobeniusImage w hc F (isClosedForValuation_closureSubfield hc K)) F
    (fun x hx => PMonomialSpan.pow_mem_frobeniusImage hx) tF hpbF ?_
  rw [Fintype.linearIndependent_iff]
  intro g hg I
  choose y hyF hy using fun J => PMonomialSpan.mem_frobeniusImage.1 (g J).2
  have h0 : ∑ J, (∏ i, t i ^ (J i : ℕ)) * y J ^ p = 0 := by
    rw [← hg]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [PMonomialSpan.subfield_smul_eq_mul, ← hy J, mul_comm]
    rfl
  have := hindF y hyF h0 I
  apply Subtype.ext
  show (g I : Ω) = 0
  rw [← hy I, this, zero_pow hp.out.ne_zero]

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AdicCompletionMembership

variable {p : ℕ} [hp : Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}

theorem eq_of_valuation_sub_lt_one_of_isTriviallyValued {κ'' : Subfield Ω} (ht : IsTriviallyValued w κ'') {a : Ω} {b b' : κ''} (h : w (a - b) < 1)
    (h' : w (a - b') < 1) : b = b' := by
  by_contra hne
  have h0 : ((b - b' : κ'') : Ω) ≠ 0 := by
    intro h0; apply hne; exact sub_eq_zero.mp (Subtype.ext h0)
  have h1 := ht (b - b') h0
  have e : ((b - b' : κ'') : Ω) = (a - b') - (a - b) := by push_cast; ring
  rw [e] at h1
  have := (w.map_sub _ _).trans_lt (max_lt h' h)
  rw [h1] at this
  exact lt_irrefl _ this

theorem valuation_le_one_of_isTriviallyValued {κ'' : Subfield Ω} (ht : IsTriviallyValued w κ'') (b : κ'') : w (b : Ω) ≤ 1 := by
  by_cases h : (b : Ω) = 0
  · rw [h, map_zero]; exact zero_le
  · exact (ht b h).le

theorem nonempty_ringEquiv_ground {κ : Subfield Ω} {n : ℕ} {τ : Fin n → Ω} (d : RegularLocalChartData p w κ τ)
    (hκ1 : ∀ c : κ, (c : Ω) ≠ 0 → w (c : Ω) = 1) : Nonempty (κ ≃+* d.κ'') := by
  have hle1 : ∀ c : κ, w (c : Ω) ≤ 1 := fun c => by
    by_cases h : (c : Ω) = 0
    · rw [h, map_zero]; exact zero_le
    · exact (hκ1 c h).le
  choose φ hφ using d.res.1
  have key : ∀ (a : κ) (b : d.κ''), w ((a : Ω) - b) < 1 → φ a = b := fun a b h => eq_of_valuation_sub_lt_one_of_isTriviallyValued d.triv (hφ a) h
  let f : κ →+* d.κ'' :=
    { toFun := φ
      map_one' := key 1 1 (by simp)
      map_mul' := fun a1 a2 => key _ _ (by
        have e : ((a1 * a2 : κ) : Ω) - ((φ a1 * φ a2 : d.κ'') : Ω) =
            (a1 : Ω) * ((a2 : Ω) - φ a2) + ((a1 : Ω) - φ a1) * (φ a2 : Ω) := by push_cast; ring
        rw [e]
        refine w.map_add_lt ?_ ?_
        · rw [map_mul]; exact (mul_le_of_le_one_left zero_le (hle1 a1)).trans_lt (hφ a2)
        · rw [map_mul]; exact (mul_le_of_le_one_right zero_le (valuation_le_one_of_isTriviallyValued d.triv _)).trans_lt (hφ a1))
      map_zero' := key 0 0 (by simp)
      map_add' := fun a1 a2 => key _ _ (by
        have e : ((a1 + a2 : κ) : Ω) - ((φ a1 + φ a2 : d.κ'') : Ω) =
            ((a1 : Ω) - φ a1) + ((a2 : Ω) - φ a2) := by push_cast; ring
        rw [e]
        exact w.map_add_lt (hφ a1) (hφ a2)) }
  have hsurj : Function.Surjective f := by
    intro b
    obtain ⟨a, ha⟩ := d.res.2 b
    exact ⟨a, key a b ha⟩
  exact ⟨RingEquiv.ofBijective f ⟨f.injective, hsurj⟩⟩

theorem chartRingFrobeniusFinite : ChartRingFrobeniusFinite p Ω w := by
  intro hc κ K hκ hK hth A₀ hfg hfr hle N τ d hτ hpb hA hsp hrk hD
  have hκ1 : ∀ c : κ, (c : Ω) ≠ 0 → w (c : Ω) = 1 := by
    intro c hc0
    have hne : c ≠ 0 := fun h => hc0 (by rw [h]; rfl)
    exact hK.2.1 c hne
  obtain ⟨e⟩ := nonempty_ringEquiv_ground d hκ1
  have hκ'' : ThickLocalUniformization.IsFFinite d.κ'' p := GroundFieldChange.isFFinite_of_ringEquiv e hκ
  have := charP_ring p Ω w d
  have := d.eft
  exact PBasisAndFrobeniusFiniteness.FrobeniusFiniteEssFiniteType.frobenius_finite_of_essFiniteType d.κ'' d.R hκ''

theorem completionIsRegularWithCoordsOfIsComplete_of_noetherianDimPrime (hC : AdicCompletionNoetherianDimPrime.{u}) : CompletionIsRegularWithCoordsOfIsComplete p Ω w :=
  completionIsRegularWithCoordsOfIsComplete_of_finer_of_pSpanned hC (valuationTopologyFinerThanAdic_of_closureThick closureThick (chartRingPSpannedByCoordinates_of_chartRingFrobeniusFinite chartRingFrobeniusFinite)) (chartRingPSpannedByCoordinates_of_chartRingFrobeniusFinite chartRingFrobeniusFinite)

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
