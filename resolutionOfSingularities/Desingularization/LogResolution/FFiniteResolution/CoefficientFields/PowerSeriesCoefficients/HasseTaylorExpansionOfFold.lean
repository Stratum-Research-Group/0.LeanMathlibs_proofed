import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ChartRingsInCompletion
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.MonomialFractionClosure
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ClosedBallIdeal
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.DominantCoefficientInCompletion
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.StepCompletionInclusions
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.ChainToZeroPotential
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ExchangeNextChart
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.RegularLocalCharts
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LocalUniformization.ResolutionAndUniformization
import Desingularization.LogResolution.AbhyankarInequality.ValuedFieldProperties
import Desingularization.LogResolution.AbhyankarInequality.HenselizationField
import Desingularization.LogResolution.AbhyankarInequality.ValuationCompletionEmbedding
import Desingularization.LogResolution.ValuationCharts.NewtonPolynomial
import Desingularization.LogResolution.ValuationCharts.ResidueTranscendence
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisPropositions
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisComponents
import Desingularization.LogResolution.FFiniteResolution.PBasis.RegularLocalFormCoefficients
import Desingularization.RegularLocalRing.RegularLocalRingIsDomain
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisFractionRing
import Desingularization.LogResolution.FFiniteResolution.PBasis.SmallValuationOfResidueLift
import Desingularization.LogResolution.FFiniteResolution.PBasis.FrobeniusFieldRange
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisLiftUniqueness
import Desingularization.LogResolution.FFiniteResolution.PBasis.PCombinations
import Desingularization.LogResolution.FFiniteResolution.PBasis.FrobeniusFieldRangeFinrank
import Desingularization.LogResolution.FFiniteResolution.PBasis.FormallySmoothOfPBasis
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisDifferentialDeterminant
import Desingularization.LogResolution.FFiniteResolution.PBasis.RegularityCriterionOfFormallySmooth
import Desingularization.LogResolution.FFiniteResolution.PBasis.LiftModPow
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.PBasisOfAdicFiner
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.AdicCompletionLimits
import Desingularization.LogResolution.FFiniteResolution.PBasis.AffineModelCompletion.CompletionSetting
import Desingularization.LogResolution.PurelyInseparableApproximation.TateSpanFiniteness
import Desingularization.LogResolution.FFiniteResolution.PBasis.KaehlerBasisOfPBasis
import Desingularization.LogResolution.ThickLocalUniformization.SpectralValuationCompletion
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.ValuedFieldDefs
import Desingularization.LogResolution.FFiniteResolution.GroundChange.NormalizedGroundChange
import Desingularization.LogResolution.FFiniteResolution.PBasis.FrobeniusFiniteEquivalences
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.ThickComponents
open scoped NNReal IntermediateField
open IsLocalRing

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.HasseTaylorExpansion

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ClosedBallIdeal

section
variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0)

theorem pow_le_closedBallIdeal_pow (R : Subring Ω) (hw : ∀ x : R, w (x : Ω) ≤ 1) {J : Ideal R} {c : ℝ≥0}
    (hJ : J ≤ closedBallIdeal w R hw c) : ∀ n, J ^ n ≤ closedBallIdeal w R hw (c ^ n) := by
  intro n
  induction n with
  | zero => intro x _; rw [mem_closedBallIdeal, pow_zero]; exact hw x
  | succ n ih =>
    rw [pow_succ, Ideal.mul_le]
    intro a ha b hb
    rw [mem_closedBallIdeal]
    show w ((a : Ω) * b) ≤ c ^ (n + 1)
    rw [map_mul, pow_succ]
    exact mul_le_mul' (ih ha) (hJ hb)

theorem exists_valuation_sub_le_pow_of_geometric_cauchy (hc : ThickLocalUniformization.IsCompleteValuation w) {c : ℝ≥0} (hc1 : c < 1) (A : ℕ → Ω)
    (hA : ∀ M n, M ≤ n → w (A n - A M) ≤ c ^ M) :
    ∃ L, ∀ M, w (L - A M) ≤ c ^ M := by
  obtain ⟨L, hL⟩ := hc A (fun ε hε => by
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε hc1
    refine ⟨N, fun m hm n hn => ?_⟩
    have e : A m - A n = (A m - A N) - (A n - A N) := by ring
    rw [e]
    exact (w.map_sub _ _).trans_lt (max_lt ((hA N m hm).trans_lt hN) ((hA N n hn).trans_lt hN)))
  refine ⟨L, fun M => ?_⟩
  by_contra hlt
  have hlt' := not_le.mp hlt
  obtain ⟨N, hN⟩ := hL _ (lt_of_le_of_lt zero_le hlt')
  have e : L - A M = -(A (max N M) - L) + (A (max N M) - A M) := by ring
  have h1 := hN (max N M) (le_max_left _ _)
  have h2 := hA M (max N M) (le_max_right _ _)
  have h3 := w.map_add (-(A (max N M) - L)) (A (max N M) - A M)
  rw [← e, Valuation.map_neg] at h3
  exact lt_irrefl _ (h3.trans_lt (max_lt h1 (h2.trans_lt hlt')))

theorem exists_lt_one_forall_valuation_le {m : ℕ} (z : Fin m → Ω) (hz1 : ∀ j, w (z j) < 1) :
    ∃ c : ℝ≥0, c < 1 ∧ ∀ j, w (z j) ≤ c := by
  refine ⟨(Finset.univ.sup fun j => w (z j)) ⊔ (1 / 2), sup_lt_iff.2
    ⟨(Finset.sup_lt_iff zero_lt_one).2 fun j _ => hz1 j, by norm_num⟩, fun j => le_sup_of_le_left
      (Finset.le_sup (f := fun j => w (z j)) (Finset.mem_univ j))⟩

theorem exists_eq_sum_mul_of_valuation_lt_one (hc : ThickLocalUniformization.IsCompleteValuation w) (R : Subring Ω) (hw : ∀ x : R, w (x : Ω) ≤ 1) {m : ℕ} (z : Fin m → R)
    (hJ : ∀ f : R, f ∈ Ideal.span (Set.range z) ↔ w (f : Ω) < 1)
    {h : Ω} (hh : h ∈ adicCompletion w R) (h1 : w h < 1) :
    ∃ b : Fin m → Ω, (∀ j, b j ∈ adicCompletion w R) ∧ h = ∑ j, (z j : Ω) * b j := by
  classical
  set J := Ideal.span (Set.range z) with hJdef
  have hSpanLe : spanValuationLtOne w R ≤ J := by
    rw [spanValuationLtOne, Ideal.span_le]; intro f hf; exact (hJ f).2 hf
  have hz1 : ∀ j, w (z j : Ω) < 1 := fun j => (hJ _).1 (Ideal.subset_span ⟨j, rfl⟩)
  have hJI : J ≤ spanValuationLtOne w R := by
    rw [hJdef, Ideal.span_le]; rintro _ ⟨j, rfl⟩; exact Ideal.subset_span (hz1 j)
  obtain ⟨c, hc1, hzc⟩ := exists_lt_one_forall_valuation_le w (fun j => (z j : Ω)) hz1
  have hJb : J ≤ closedBallIdeal w R hw c := by
    rw [hJdef, Ideal.span_le]; rintro _ ⟨j, rfl⟩; exact (mem_closedBallIdeal w).2 (hzc j)
  have hdec : ∀ N, ∀ d ∈ J ^ (N + 1), ∃ a : Fin m → R, (∀ j, a j ∈ J ^ N) ∧ d = ∑ j, a j * z j := by
    intro N d hd
    rw [pow_succ] at hd
    refine Submodule.mul_induction_on hd (fun x hx y hy => ?_) (fun x y hx hy => ?_)
    · obtain ⟨cf, hcf⟩ := (Ideal.mem_span_range_iff_exists_fun).1 hy
      refine ⟨fun j => x * cf j, fun j => Ideal.mul_mem_right _ _ hx, ?_⟩
      rw [← hcf, Finset.mul_sum]; simp only [mul_assoc]
    · obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨a', ha', rfl⟩ := hy
      exact ⟨a + a', fun j => Ideal.add_mem _ (ha j) (ha' j), by
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]⟩
  obtain ⟨r, hr, hlim⟩ := hh
  obtain ⟨K0, hK0⟩ := hlim 1 one_pos
  have hK : w (h - r (K0 + 1)) < 1 := hK0 (K0 + 1) (by omega)
  have hrK : w (r (K0 + 1) : Ω) < 1 := by
    have e : (r (K0 + 1) : Ω) = h - (h - r (K0 + 1)) := by ring
    rw [e]; exact (w.map_sub _ _).trans_lt (max_lt h1 hK)
  obtain ⟨e0, he0⟩ := (Ideal.mem_span_range_iff_exists_fun).1 ((hJ _).2 hrK)
  have hd : ∀ N, r (N + 1 + (K0 + 1)) - r (N + (K0 + 1)) ∈ J ^ (N + 1) := fun N => by
    have := hr (N + (K0 + 1))
    rw [show N + (K0 + 1) + 1 = N + 1 + (K0 + 1) by omega] at this
    exact Ideal.pow_right_mono hSpanLe _ (Ideal.pow_le_pow_right (by omega) this)
  choose a ha hae using fun N => hdec N _ (hd N)
  let A : Fin m → ℕ → R := fun j M => ∑ N ∈ Finset.range M, a N j
  have hAd : ∀ j M, A j (M + 1) - A j M ∈ J ^ M := fun j M => by
    simp only [A, Finset.sum_range_succ, add_sub_cancel_left]; exact ha M j
  have hAb : ∀ j M n, M ≤ n → w ((A j n : Ω) - A j M) ≤ c ^ M := fun j M n hMn => by
    have := pow_le_closedBallIdeal_pow w R hw hJb M (sub_mem_pow_of_succ_sub_mem_pow (hAd j) M n hMn)
    rw [mem_closedBallIdeal] at this; push_cast at this; exact this
  choose L hL using fun j => exists_valuation_sub_le_pow_of_geometric_cauchy w hc hc1 (fun M => (A j M : Ω)) (hAb j)
  have hsumR : ∀ M, ∑ j, (e0 j + A j M) * z j = r (M + (K0 + 1)) := fun M => by
    have h2 : ∑ j, A j M * z j = r (M + (K0 + 1)) - r (K0 + 1) := by
      simp only [A, Finset.sum_mul]
      rw [Finset.sum_comm]
      simp_rw [← hae]
      rw [Finset.sum_range_sub (fun i => r (i + (K0 + 1)))]
      simp
    rw [Finset.sum_congr rfl (fun j _ => add_mul _ _ _), Finset.sum_add_distrib, he0, h2]
    abel
  have hΩ : ∀ M, ∑ j, (z j : Ω) * ((e0 j : Ω) + A j M) = r (M + (K0 + 1)) := fun M => by
    have := congrArg (fun t : R => (t : Ω)) (hsumR M)
    push_cast at this
    rw [← this]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  refine ⟨fun j => (e0 j : Ω) + L j, fun j => ?_, ?_⟩
  · refine AdicCompletionMembership.add_mem_adicCompletion w R (AdicCompletionMembership.mem_adicCompletion_of_mem w R (e0 j).2) ⟨A j, fun N => Ideal.pow_right_mono hJI N (hAd j N), fun ε hε => ?_⟩
    · obtain ⟨N1, hN1⟩ := exists_pow_lt_of_lt_one hε hc1
      exact ⟨N1, fun N hN => (hL j N).trans_lt
        ((pow_le_pow_right_of_le_one' hc1.le hN).trans_lt hN1)⟩
  · have key : ∀ ε : ℝ≥0, 0 < ε → w (h - ∑ j, (z j : Ω) * ((e0 j : Ω) + L j)) < ε := by
      intro ε hε
      obtain ⟨N1, hN1⟩ := exists_pow_lt_of_lt_one hε hc1
      obtain ⟨N2, hN2⟩ := hlim ε hε
      have e : h - ∑ j, (z j : Ω) * ((e0 j : Ω) + L j) =
          (h - r ((N1 + N2) + (K0 + 1))) + ∑ j, (z j : Ω) * ((A j (N1 + N2) : Ω) - L j) := by
        rw [← hΩ (N1 + N2)]
        simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
        ring
      rw [e]
      refine w.map_add_lt (hN2 _ (by omega)) ?_
      refine lt_of_le_of_lt (w.map_sum_le (fun j _ => ?_))
        ((pow_le_pow_right_of_le_one' hc1.le (show N1 ≤ N1 + N2 by omega)).trans_lt hN1)
      rw [map_mul, Valuation.map_sub_swap]
      exact (mul_le_of_le_one_left zero_le (hw (z j))).trans (hL j _)
    by_contra hne
    have h0 : 0 < w (h - ∑ j, (z j : Ω) * ((e0 j : Ω) + L j)) :=
      (Valuation.pos_iff w).2 (sub_ne_zero.2 hne)
    exact lt_irrefl _ (key _ h0)

end
end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.HasseTaylorExpansion

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.HasseTaylorExpansion

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ClosedBallIdeal

section
variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0)

theorem mem_adicCompletion_of_subset_of_coefficientField (hc : ThickLocalUniformization.IsCompleteValuation w) (R : Subring Ω) (hw : ∀ x : R, w (x : Ω) ≤ 1) {m : ℕ} (z : Fin m → R)
    (hJ : ∀ f : R, f ∈ Ideal.span (Set.range z) ↔ w (f : Ω) < 1) (κS : Subfield Ω)
    (hres : ∀ f ∈ adicCompletion w R, ∃ g ∈ κS, w (f - g) < 1) (T : Subring Ω) (hκT : ∀ x ∈ κS, x ∈ T)
    (hzT : ∀ j, (z j : Ω) ∈ T) (hTH : ∀ t ∈ T, t ∈ adicCompletion w R) :
    ∀ f ∈ adicCompletion w R, f ∈ adicCompletion w T := by
  classical
  have hz1 : ∀ j, w (z j : Ω) < 1 := fun j => (hJ _).1 (Ideal.subset_span ⟨j, rfl⟩)
  have hwT : ∀ t : T, w (t : Ω) ≤ 1 := fun t => AdicCompletionMembership.valuation_le_one_of_mem_adicCompletion w R hw (hTH t t.2)
  let zT : Fin m → T := fun j => ⟨z j, hzT j⟩
  set JT : Ideal T := Ideal.span (Set.range zT) with hJTdef
  obtain ⟨c, hc1, hzc⟩ := exists_lt_one_forall_valuation_le w (fun j => (z j : Ω)) hz1
  have hJTb : JT ≤ closedBallIdeal w T hwT c := by
    rw [hJTdef, Ideal.span_le]; rintro _ ⟨j, rfl⟩; exact (mem_closedBallIdeal w).2 (hzc j)
  have hJTI : JT ≤ spanValuationLtOne w T := by
    rw [hJTdef, Ideal.span_le]; rintro _ ⟨j, rfl⟩; exact Ideal.subset_span (hz1 j)
  let P : ℕ → AddSubmonoid Ω := fun N =>
    AddSubmonoid.closure {e | ∃ t ∈ JT ^ N, ∃ g ∈ adicCompletion w R, e = (t : Ω) * g}
  have hPb : ∀ N, ∀ e ∈ P N, w e ≤ c ^ N := by
    intro N e he
    induction he using AddSubmonoid.closure_induction with
    | mem x hx =>
      obtain ⟨t, ht, g, hg, rfl⟩ := hx
      rw [map_mul]
      exact (mul_le_of_le_one_right zero_le (AdicCompletionMembership.valuation_le_one_of_mem_adicCompletion w R hw hg)).trans
        ((mem_closedBallIdeal w).1 (pow_le_closedBallIdeal_pow w T hwT hJTb N ht))
    | zero => simp
    | add x y _ _ hx hy => exact (w.map_add _ _).trans (max_le hx hy)
  have hstep : ∀ N, ∀ e ∈ P N, ∃ d ∈ JT ^ N, e - (d : Ω) ∈ P (N + 1) := by
    intro N e he
    induction he using AddSubmonoid.closure_induction with
    | mem x hx =>
      obtain ⟨t, ht, g, hg, rfl⟩ := hx
      obtain ⟨c0, hc0, hgc⟩ := hres g hg
      have hgc' : g - c0 ∈ adicCompletion w R := sub_eq_add_neg g c0 ▸
        AdicCompletionMembership.add_mem_adicCompletion w R hg (AdicCompletionMembership.neg_mem_adicCompletion w R (hTH _ (hκT _ hc0)))
      obtain ⟨b, hb, hbe⟩ := exists_eq_sum_mul_of_valuation_lt_one w hc R hw z hJ hgc' hgc
      refine ⟨t * ⟨c0, hκT _ hc0⟩, Ideal.mul_mem_right _ _ ht, ?_⟩
      have e : (t : Ω) * g - ((t * ⟨c0, hκT _ hc0⟩ : T) : Ω) = ∑ j, ((t * zT j : T) : Ω) * b j := by
        show (t : Ω) * g - (t : Ω) * c0 = _
        rw [← mul_sub, hbe, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        show (t : Ω) * ((z j : Ω) * b j) = (t : Ω) * (z j : Ω) * b j
        ring
      rw [e]
      exact AddSubmonoid.sum_mem _ fun j _ => AddSubmonoid.subset_closure
        ⟨t * zT j, by rw [pow_succ]; exact Ideal.mul_mem_mul ht (Ideal.subset_span ⟨j, rfl⟩), b j, hb j, rfl⟩
    | zero => exact ⟨0, zero_mem _, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨d, hd, hde⟩ := hx
      obtain ⟨d', hd', hde'⟩ := hy
      refine ⟨d + d', add_mem hd hd', ?_⟩
      have : x + y - ((d + d' : T) : Ω) = (x - d) + (y - d') := by push_cast; ring
      rw [this]; exact add_mem hde hde'
  intro f hf
  choose D hD hDP using hstep
  have hP0 : f - ((0 : T) : Ω) ∈ P 0 := AddSubmonoid.subset_closure
    ⟨1, by rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top, f, hf, by simp⟩
  let sq : (N : ℕ) → {t : T // f - (t : Ω) ∈ P N} := fun N =>
    Nat.rec ⟨0, hP0⟩ (fun N t => ⟨t.1 + D N _ t.2, by
      have := hDP N _ t.2
      push_cast
      rwa [sub_add_eq_sub_sub]⟩) N
  refine ⟨fun N => (sq N).1, fun N => ?_, fun ε hε => ?_⟩
  · show (sq N).1 + D N _ (sq N).2 - (sq N).1 ∈ _
    rw [add_sub_cancel_left]
    exact Ideal.pow_right_mono hJTI N (hD N _ (sq N).2)
  · obtain ⟨N1, hN1⟩ := exists_pow_lt_of_lt_one hε hc1
    exact ⟨N1, fun N hN => (hPb N _ (sq N).2).trans_lt
      ((pow_le_pow_right_of_le_one' hc1.le hN).trans_lt hN1)⟩

end

section
variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}

private noncomputable def localizationEquivAmbientSubring {κ : Subfield Ω} {l : IntermediateField κ Ω} (S : CoordinateChart p w κ l) :
    S.S ≃+* S.ambientSubring :=
  RingEquiv.ofBijective
    ({ toFun := fun s => ⟨((s : l) : Ω), Subalgebra.mem_map.2 ⟨(s : l), s.2, rfl⟩⟩
       map_one' := rfl
       map_mul' := fun _ _ => rfl
       map_zero' := rfl
       map_add' := fun _ _ => rfl } : S.S →+* S.ambientSubring)
    ⟨fun a b h => by
      have h' := congrArg (fun z : S.ambientSubring => (z : Ω)) h
      exact Subtype.ext (Subtype.ext h'), fun f => by
      obtain ⟨y, hy, hyf⟩ := Subalgebra.mem_map.1 f.2
      exact ⟨⟨y, hy⟩, Subtype.ext hyf⟩⟩

private theorem valuation_le_one_and_mem_span_coords_iff_lt_one {κ : Subfield Ω} {l : IntermediateField κ Ω} (S : CoordinateChart p w κ l) :
    (∀ f : S.ambientSubring, w (f : Ω) ≤ 1) ∧
      ∀ f : S.ambientSubring, f ∈ Ideal.span (Set.range (localizationEquivAmbientSubring S ∘ Fin.append S.x S.y)) ↔ w (f : Ω) < 1 := by
  obtain ⟨hreg, -, -, hle, hmax, hsp, -⟩ := S.regm
  let e := localizationEquivAmbientSubring S
  have : IsRegularLocalRing S.ambientSubring := IsRegularLocalRing.of_ringEquiv e
  have hspan : Ideal.span (Set.range (e ∘ Fin.append S.x S.y)) = maximalIdeal S.ambientSubring := by
    rw [Set.range_comp]
    have e1 := Ideal.map_span e (Set.range (Fin.append S.x S.y))
    rw [← e1, hsp]
    exact map_ringEquiv_maximalIdeal e
  refine ⟨fun f => ?_, fun f => ?_⟩
  · obtain ⟨s, rfl⟩ := e.surjective f; exact hle s
  · rw [hspan]
    obtain ⟨s, rfl⟩ := e.surjective f
    have h1 := hmax s
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at h1 ⊢
    rw [isUnit_map_iff e s]; exact h1

end

variable (p : ℕ) [Fact p.Prime]

theorem chartRingSubsetCompletionOfCoefficientField : ChartRingsInCompletion.ChartRingSubsetCompletionOfCoefficientField.{u} p := by
  intro Ω _ _ w κ l S κS hc hκ hres
  obtain ⟨hw, hJ⟩ := valuation_le_one_and_mem_span_coords_iff_lt_one S
  set T := Subring.closure ((κS : Set Ω) ∪ Set.range (S.boundary p w) ∪
      Set.range (fun i => ((S.y i : S.S) : Ω))) with hT
  have hbdR : ∀ i, S.boundary p w i ∈ S.ambientSubring := fun i => Subalgebra.mem_map.2 ⟨_, (S.x i).2, rfl⟩
  have hyR : ∀ i, ((S.y i : S.S) : Ω) ∈ S.ambientSubring := fun i => Subalgebra.mem_map.2 ⟨_, (S.y i).2, rfl⟩
  have hTH : ∀ t ∈ T, t ∈ adicCompletion w S.ambientSubring := by
    intro t ht
    have hle : T ≤ AdicCompletionMembership.completionSubring w S.ambientSubring hw := by
      rw [hT, Subring.closure_le]
      rintro x ((hx | ⟨i, rfl⟩) | ⟨i, rfl⟩)
      · exact hκ x hx
      · exact AdicCompletionMembership.mem_adicCompletion_of_mem w _ (hbdR i)
      · exact AdicCompletionMembership.mem_adicCompletion_of_mem w _ (hyR i)
    exact hle ht
  have hzT : ∀ j, ((localizationEquivAmbientSubring S ∘ Fin.append S.x S.y) j : Ω) ∈ T := by
    intro j
    refine Fin.addCases (motive := fun j => ((localizationEquivAmbientSubring S ∘ Fin.append S.x S.y) j : Ω) ∈ T) (fun i => ?_) (fun i => ?_) j
    · show (((Fin.append S.x S.y (Fin.castAdd _ i) : S.S) : l) : Ω) ∈ T
      rw [Fin.append_left]
      exact Subring.subset_closure (Or.inl (Or.inr ⟨i, rfl⟩))
    · show (((Fin.append S.x S.y (Fin.natAdd _ i) : S.S) : l) : Ω) ∈ T
      rw [Fin.append_right]
      exact Subring.subset_closure (Or.inr ⟨i, rfl⟩)
  intro f hf
  exact mem_adicCompletion_of_subset_of_coefficientField w hc S.ambientSubring hw _ hJ κS hres T (fun x hx => Subring.subset_closure (Or.inl (Or.inl hx))) hzT hTH f
    (AdicCompletionMembership.mem_adicCompletion_of_mem w _ hf)

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.HasseTaylorExpansion

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.HasseTaylorExpansion

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.NextChart Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ChartRingsInCompletion

variable (p : ℕ) [Fact p.Prime]

def RefinedChartSubsetCompletionOfFold : Prop :=
  ForallStateContextOfSubfield.{u} p fun Ω _ _ w κ₀ K₀ n r₀ d₀ ψ => ∀ (σ : ThickUniformizationState p w κ₀ K₀ (n + 1) r₀ d₀ ψ) (j : ℕ) (a : Ω)
    (rc : StepRecord p w σ.toUniformizationState), StepHypotheses σ j a rc → HasNextFieldInvariants σ.toUniformizationState rc →
    ∀ ch : CoordinateChart p w (nextGround σ.toUniformizationState rc) (nextField σ.toUniformizationState rc), IsNextChart σ.toUniformizationState rc ch →
    rc.fold = true → ∀ S1p : CoordinateChart p w rc.κ1 rc.l1, rc.S1p = some S1p →
      (S1p.ambientSubring : Set Ω) ⊆ adicCompletion w (nextRing σ.toUniformizationState rc ch)

variable {p}

theorem chartRingsSubsetCompletionOfFold_of_refinedChart (hT : RefinedChartSubsetCompletionOfFold.{u} p) : ChartRingsSubsetCompletionOfFold.{u} p := by
  intro Ω _ _ _ w hΩ κ₀ K₀ n r₀ d₀ ψ hψ hMonomialChartUniformization hK σ j a rc hHy hF ch hCh hf
  have hTT := hT Ω w hΩ κ₀ K₀ n r₀ d₀ ψ hψ hMonomialChartUniformization hK σ j a rc hHy hF ch hCh hf
  refine ⟨?_, hTT⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, hζ1, -, -, -, -, hbd, -, hκS, -, hres, -, -, -, -, -, -, -, S1, hS1, hring, -, -,
    hfd⟩ := hHy.2.2.1.1
  obtain ⟨S1p, hS1p', hRef, -⟩ := hfd hf
  obtain ⟨-, hζR, -⟩ := hCh.2 hf S1p hS1p'
  set R' := nextRing σ.toUniformizationState rc ch
  let H := StepCompletionInclusions.completionSubring w R'
  have hS1H : ∀ f ∈ S1.ambientSubring, f ∈ H := fun f hf' => hTT S1p hS1p' (StepCompletionInclusions.ambientSubring_subset_of_isDenRefinement hRef.1 hf')
  have hadj : ∀ g ∈ Algebra.adjoin rc.κS (Set.range rc.xn ∪ Set.range (fun i => ((rc.Sp.y i : rc.Sp.S) : Ω))),
      g ∈ H := fun g hg =>
    hS1H g ((hring g).2 ⟨g, hg, 1, Subalgebra.one_mem _, map_one w, (div_one g).symm⟩)
  have hζD : rc.ζ ∈ chartSupAdjoin σ.toUniformizationState rc ch := mem_chartSupAdjoin_of_mem_ambientSubring _ _ _ hζR
  have hzp : ∀ B : ℤ, rc.ζ ^ B ∈ H := fun B =>
    AdicCompletionMembership.mem_adicCompletion_of_mem w _ (zpow_mem_of_inv_mem _ (mem_nextRing_of_mem_chartSupAdjoin _ _ _ hζD) (inv_mem_nextRing_of_valuation_eq_one _ _ _ hζD hζ1) B)
  have hP : Subring.closure ((rc.κS : Set Ω) ∪ Set.range (rc.Sp.boundary p w) ∪
      Set.range (fun i => ((rc.Sp.y i : rc.Sp.S) : Ω))) ≤ H := by
    rw [Subring.closure_le]
    rintro x ((hx | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · exact hadj x (Subalgebra.algebraMap_mem _ (⟨x, hx⟩ : rc.κS))
    · obtain ⟨A, B, hAB⟩ := hbd i
      rw [hAB]
      exact H.mul_mem (H.prod_mem fun k _ => H.pow_mem (hadj _ (Algebra.subset_adjoin (Or.inl ⟨k, rfl⟩))) _) (hzp B)
    · exact hadj _ (Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩))
  intro g hg
  exact StepCompletionInclusions.adicCompletion_subset_of_subset w (fun x hx => hP hx) (chartRingSubsetCompletionOfCoefficientField p Ω w σ.κ σ.l rc.Sp rc.κS hΩ hκS hres hg)

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.HasseTaylorExpansion

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.HasseTaylorExpansion

section
variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0)

theorem valuation_le_max_of_mem_closure_of_approx (S : Subring Ω) (hwS : ∀ s ∈ S, w s ≤ 1) {c0 u : ℝ≥0} (hc0 : ∀ s ∈ S, w s < 1 → w s ≤ c0)
    (hu : u < 1) (C : Set Ω) (hwC : ∀ f ∈ C, w f ≤ 1)
    (hC : ∀ f ∈ C, ∃ s ∈ S, ∃ t ∈ S, w t = 1 ∧ w (f - s / t) ≤ u) :
    ∀ f ∈ Subring.closure C, w f < 1 → w f ≤ max c0 u := by
  have hQ : ∀ f ∈ Subring.closure C, w f ≤ 1 ∧ ∃ s ∈ S, ∃ t ∈ S, w t = 1 ∧ w (f - s / t) ≤ u := by
    intro f hf
    induction hf using Subring.closure_induction with
    | mem x hx => exact ⟨hwC x hx, hC x hx⟩
    | zero => exact ⟨by simp, 0, S.zero_mem, 1, S.one_mem, map_one w, by simp⟩
    | one => exact ⟨by simp, 1, S.one_mem, 1, S.one_mem, map_one w, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨hx1, s, hs, t, ht, ht1, hxe⟩ := hx
      obtain ⟨hy1, s', hs', t', ht', ht1', hye⟩ := hy
      have ht0 : t ≠ 0 := fun h => by rw [h, map_zero] at ht1; exact zero_ne_one ht1
      have ht0' : t' ≠ 0 := fun h => by rw [h, map_zero] at ht1'; exact zero_ne_one ht1'
      refine ⟨(w.map_add _ _).trans (max_le hx1 hy1), s * t' + s' * t, S.add_mem (S.mul_mem hs ht') (S.mul_mem hs' ht),
        t * t', S.mul_mem ht ht', by rw [map_mul, ht1, ht1', one_mul], ?_⟩
      have e : x + y - (s * t' + s' * t) / (t * t') = (x - s / t) + (y - s' / t') := by
        field_simp; ring
      rw [e]; exact (w.map_add _ _).trans (max_le hxe hye)
    | neg x _ hx =>
      obtain ⟨hx1, s, hs, t, ht, ht1, hxe⟩ := hx
      refine ⟨by rwa [Valuation.map_neg], -s, S.neg_mem hs, t, ht, ht1, ?_⟩
      have e : -x - -s / t = -(x - s / t) := by ring
      rw [e, Valuation.map_neg]; exact hxe
    | mul x y _ _ hx hy =>
      obtain ⟨hx1, s, hs, t, ht, ht1, hxe⟩ := hx
      obtain ⟨hy1, s', hs', t', ht', ht1', hye⟩ := hy
      have hst : w (s' / t') ≤ 1 := by rw [map_div₀, ht1', div_one]; exact hwS _ hs'
      refine ⟨by rw [map_mul]; exact mul_le_one' hx1 hy1, s * s', S.mul_mem hs hs', t * t', S.mul_mem ht ht',
        by rw [map_mul, ht1, ht1', one_mul], ?_⟩
      have e : x * y - s * s' / (t * t') = x * (y - s' / t') + (x - s / t) * (s' / t') := by
        rw [mul_div_mul_comm]; ring
      rw [e]
      refine (w.map_add _ _).trans (max_le ?_ ?_)
      · rw [map_mul]; exact (mul_le_of_le_one_left zero_le hx1).trans hye
      · rw [map_mul]; exact (mul_le_of_le_one_right zero_le hst).trans hxe
  intro f hf hf1
  obtain ⟨-, s, hs, t, ht, ht1, hfe⟩ := hQ f hf
  have hst : w (s / t) = w s := by rw [map_div₀, ht1, div_one]
  have e : s / t = f - (f - s / t) := by ring
  have h1 : w (s / t) < 1 := by
    rw [e]; exact (w.map_sub _ _).trans_lt (max_lt hf1 (hfe.trans_lt hu))
  have h2 : w (s / t) ≤ c0 := by rw [hst] at h1 ⊢; exact hc0 s hs h1
  have e2 : f = s / t + (f - s / t) := by ring
  rw [e2]
  exact (w.map_add _ _).trans (max_le_max h2 hfe)

end

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.NextChart Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ChartRingsInCompletion

variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}
  {κ₀ : Subfield Ω} {K₀ : Set Ω} {n₀ r₀ d₀ : ℕ} {ψ : Ω}

theorem exists_bound_lt_one_of_mem_nextRing (σ : UniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (rc : StepRecord p w σ) (ch : CoordinateChart p w (nextGround σ rc) (nextField σ rc))
    (hU : w (nextCoord σ rc) < 1) : ∃ c : ℝ≥0, c < 1 ∧ ∀ f ∈ nextRing σ rc ch, w f < 1 → w f ≤ c := by
  obtain ⟨hw, hJ⟩ := valuation_le_one_and_mem_span_coords_iff_lt_one ch
  have hz1 : ∀ j, w (((localizationEquivAmbientSubring ch ∘ Fin.append ch.x ch.y) j : ch.ambientSubring) : Ω) < 1 :=
    fun j => (hJ _).1 (Ideal.subset_span ⟨j, rfl⟩)
  obtain ⟨c0, hc01, hzc⟩ := exists_lt_one_forall_valuation_le w (fun j => (((localizationEquivAmbientSubring ch ∘ Fin.append ch.x ch.y) j : ch.ambientSubring) : Ω)) hz1
  have hwS : ∀ s ∈ ch.ambientSubring, w s ≤ 1 := fun s hs => hw ⟨s, hs⟩
  have hc0 : ∀ s ∈ ch.ambientSubring, w s < 1 → w s ≤ c0 := by
    intro s hs hs1
    have hm := (hJ ⟨s, hs⟩).2 hs1
    have hle : Ideal.span (Set.range (localizationEquivAmbientSubring ch ∘ Fin.append ch.x ch.y)) ≤ ClosedBallIdeal.closedBallIdeal w ch.ambientSubring hw c0 := by
      rw [Ideal.span_le]; rintro _ ⟨j, rfl⟩; exact (ClosedBallIdeal.mem_closedBallIdeal w).2 (hzc j)
    exact (ClosedBallIdeal.mem_closedBallIdeal w).1 (hle hm)
  set u := w (nextCoord σ rc)
  let A : Subalgebra (nextGround σ rc) Ω :=
    { carrier := {g | w g ≤ 1 ∧ ∃ s ∈ ch.ambientSubring, w (g - s) ≤ u}
      mul_mem' := by
        rintro g g' ⟨hg1, s, hs, hgs⟩ ⟨hg1', s', hs', hgs'⟩
        refine ⟨by rw [map_mul]; exact mul_le_one' hg1 hg1', s * s', ch.ambientSubring.mul_mem hs hs', ?_⟩
        have e : g * g' - s * s' = g * (g' - s') + (g - s) * s' := by ring
        rw [e]
        refine (w.map_add _ _).trans (max_le ?_ ?_)
        · rw [map_mul]; exact (mul_le_of_le_one_left zero_le hg1).trans hgs'
        · rw [map_mul]; exact (mul_le_of_le_one_right zero_le (hwS _ hs')).trans hgs
      add_mem' := by
        rintro g g' ⟨hg1, s, hs, hgs⟩ ⟨hg1', s', hs', hgs'⟩
        refine ⟨(w.map_add _ _).trans (max_le hg1 hg1'), s + s', ch.ambientSubring.add_mem hs hs', ?_⟩
        have e : g + g' - (s + s') = (g - s) + (g' - s') := by ring
        rw [e]; exact (w.map_add _ _).trans (max_le hgs hgs')
      algebraMap_mem' := fun r => ⟨hwS _ (ground_mem_ambientSubring ch r), _, ground_mem_ambientSubring ch r, by erw [sub_self, map_zero]; exact zero_le⟩ }
  have hD : chartSupAdjoin σ rc ch ≤ A := by
    refine sup_le ?_ ?_
    · intro f hf; exact ⟨hwS f hf, f, hf, by simp⟩
    · rw [Algebra.adjoin_le_iff]
      rintro _ rfl
      exact ⟨hU.le, 0, ch.ambientSubring.zero_mem, by simp [u]⟩
  refine ⟨max c0 u, max_lt hc01 hU, valuation_le_max_of_mem_closure_of_approx w ch.ambientSubring hwS hc0 hU _ ?_ ?_⟩
  · rintro _ ⟨g, hg, h, hh, hh1, rfl⟩
    rw [map_div₀, hh1, div_one]; exact (hD hg).1
  · rintro _ ⟨g, hg, h, hh, hh1, rfl⟩
    obtain ⟨-, s, hs, hgs⟩ := hD hg
    obtain ⟨-, t, ht, hht⟩ := hD hh
    have ht1 : w t = 1 := by
      have : w (t - h) < w h := by rw [Valuation.map_sub_swap, hh1]; exact hht.trans_lt hU
      exact (Valuation.map_eq_of_sub_lt w this).trans hh1
    have ht0 : t ≠ 0 := fun h => by rw [h, map_zero] at ht1; exact zero_ne_one ht1
    have hh0 : h ≠ 0 := fun h' => by rw [h', map_zero] at hh1; exact zero_ne_one hh1
    refine ⟨s, hs, t, ht, ht1, ?_⟩
    have e : g / h - s / t = ((g - s) * t - (h - t) * s) / (h * t) := by field_simp; ring
    rw [e, map_div₀, map_mul, hh1, ht1, mul_one, div_one]
    refine (w.map_sub _ _).trans (max_le ?_ ?_)
    · rw [map_mul, ht1, mul_one]; exact hgs
    · rw [map_mul]; exact (mul_le_of_le_one_right zero_le (hwS _ hs)).trans hht

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.HasseTaylorExpansion

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.HasseTaylorExpansion

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.NextChart Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ChartRingsInCompletion

section
variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}
  {κ₀ : Subfield Ω} {K₀ : Set Ω} {n₀ r₀ d₀ : ℕ} {ψ : Ω}

theorem mem_adicCompletion_nextRing_of_valuationHasSum (σ : UniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (rc : StepRecord p w σ) (ch : CoordinateChart p w (nextGround σ rc) (nextField σ rc))
    (hU : w (nextCoord σ rc) < 1) (e : ℕ → Ω) (he : ∀ k, e k ∈ adicCompletion w (nextRing σ rc ch)) (F : Ω)
    (hF : ValuationHasSum w (fun k => e k * nextCoord σ rc ^ k) F) : F ∈ adicCompletion w (nextRing σ rc ch) := by
  obtain ⟨c, hc1, hcb⟩ := exists_bound_lt_one_of_mem_nextRing σ rc ch hU
  have hw := valuation_nextRing_le_one σ rc ch hU.le
  have hI : ClosedBallIdeal.spanValuationLtOne w (nextRing σ rc ch) ≤ ClosedBallIdeal.closedBallIdeal w (nextRing σ rc ch) hw c :=
    Ideal.span_le.2 fun x hx => (ClosedBallIdeal.mem_closedBallIdeal w).2 (hcb x x.2 hx)
  let μ : nextRing σ rc ch := ⟨nextCoord σ rc, mem_nextRing_of_mem_chartSupAdjoin _ _ _ (nextCoord_mem_chartSupAdjoin _ _ _)⟩
  have hμ : μ ∈ ClosedBallIdeal.spanValuationLtOne w (nextRing σ rc ch) := Ideal.subset_span hU
  refine AdicCompletionSeries.series_mem_adicCompletion w (nextRing σ rc ch) hw hc1 hI μ hμ e he F fun ε hε => ?_
  obtain ⟨N, hN⟩ := hF ε hε
  refine ⟨N, fun M hM => ?_⟩
  have e1 : ∑ k ∈ Finset.range M, (μ : Ω) ^ k * e k = ∑ k ∈ Finset.range M, e k * nextCoord σ rc ^ k :=
    Finset.sum_congr rfl fun k _ => mul_comm _ _
  rw [e1]; exact hN M hM

end

variable (p : ℕ) [Fact p.Prime]

def HasseSumMemCompletionOfFold : Prop :=
  ForallStateContextOfSubfield.{u} p fun Ω _ _ w κ₀ K₀ n r₀ d₀ ψ => ∀ (σ : ThickUniformizationState p w κ₀ K₀ (n + 1) r₀ d₀ ψ) (j : ℕ) (a : Ω)
    (rc : StepRecord p w σ.toUniformizationState), StepHypotheses σ j a rc → HasNextFieldInvariants σ.toUniformizationState rc →
    ∀ ch : CoordinateChart p w (nextGround σ.toUniformizationState rc) (nextField σ.toUniformizationState rc), IsNextChart σ.toUniformizationState rc ch →
    rc.fold = true → ∀ S1p : CoordinateChart p w rc.κ1 rc.l1, rc.S1p = some S1p →
      ∀ h ∈ adicCompletion w S1p.ambientSubring, ∀ s : Ω, ValuationHasSum w (fun k => rc.DD1 k h * rc.δ1 ^ k) s →
        s ∈ adicCompletion w (nextRing σ.toUniformizationState rc ch)

def HasseTaylorExpansionOfFold : Prop :=
  ForallStateContextOfSubfield.{u} p fun Ω _ _ w κ₀ K₀ n r₀ d₀ ψ => ∀ (σ : ThickUniformizationState p w κ₀ K₀ (n + 1) r₀ d₀ ψ) (j : ℕ) (a : Ω)
    (rc : StepRecord p w σ.toUniformizationState), StepHypotheses σ j a rc → HasNextFieldInvariants σ.toUniformizationState rc →
    rc.fold = true → ∀ S1p : CoordinateChart p w rc.κ1 rc.l1, rc.S1p = some S1p →
      ∀ g ∈ S1p.ambientSubring, ∃ E : ℕ → Ω, (∀ i, ValuationHasSum w (fun k => rc.DD1 k (rc.DD1 i g) * rc.δ1 ^ k) (E i)) ∧
        ValuationHasSum w (fun i => E i * nextCoord σ.toUniformizationState rc ^ i) g

variable {p}

theorem refinedChartSubsetCompletionOfFold_of_hasseTaylor (hT : HasseTaylorExpansionOfFold.{u} p) (hS : HasseSumMemCompletionOfFold.{u} p) : RefinedChartSubsetCompletionOfFold.{u} p := by
  intro Ω _ _ _ w hΩ κ₀ K₀ n r₀ d₀ ψ hψ hMonomialChartUniformization hK σ j a rc hHy hF ch hCh hf S1p hS1p g hg
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, S1, -, -, -, -,
    hfd⟩ := hHy.2.2.1.1
  obtain ⟨S1p', hS1p', -, -, -, -, -, -, -, -, hHa, -⟩ := hfd hf
  have hEq : S1p' = S1p := Option.some.inj (hS1p'.symm.trans hS1p)
  subst hEq
  obtain ⟨E, hE, hsum⟩ := hT Ω w hΩ κ₀ K₀ n r₀ d₀ ψ hψ hMonomialChartUniformization hK σ j a rc hHy hF hf S1p' hS1p g hg
  exact mem_adicCompletion_nextRing_of_valuationHasSum σ.toUniformizationState rc ch (valuation_nextCoord_lt_one σ j a rc hHy.2.2) E
    (fun i => hS Ω w hΩ κ₀ K₀ n r₀ d₀ ψ hψ hMonomialChartUniformization hK σ j a rc hHy hF ch hCh hf S1p' hS1p _
      (hHa.2.2.1 i g (AdicCompletionMembership.mem_adicCompletion_of_mem w _ hg)) _ (hE i)) g hsum

theorem chartRingsSubsetCompletionOfFold_of_hasseTaylor_of_sumMem (hT : HasseTaylorExpansionOfFold.{u} p) (hS : HasseSumMemCompletionOfFold.{u} p) : ChartRingsSubsetCompletionOfFold.{u} p :=
  chartRingsSubsetCompletionOfFold_of_refinedChart (refinedChartSubsetCompletionOfFold_of_hasseTaylor hT hS)

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.HasseTaylorExpansion

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.HasseTaylorExpansion

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ClosedBallIdeal

section
variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0)

theorem exists_sum_mul_of_mem_span_pow_succ (R : Subring Ω) {m : ℕ} (z : Fin m → R) (N : ℕ) :
    ∀ d ∈ Ideal.span (Set.range z) ^ (N + 1), ∃ a : Fin m → R,
      (∀ j, a j ∈ Ideal.span (Set.range z) ^ N) ∧ d = ∑ j, a j * z j := by
  intro d hd
  rw [pow_succ] at hd
  refine Submodule.mul_induction_on hd (fun x hx y hy => ?_) (fun x y hx hy => ?_)
  · obtain ⟨cf, hcf⟩ := (Ideal.mem_span_range_iff_exists_fun).1 hy
    refine ⟨fun j => x * cf j, fun j => Ideal.mul_mem_right _ _ hx, ?_⟩
    rw [← hcf, Finset.mul_sum]; simp only [mul_assoc]
  · obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨a', ha', rfl⟩ := hy
    exact ⟨a + a', fun j => Ideal.add_mem _ (ha j) (ha' j), by
      simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]⟩

theorem exists_sum_monomial_mul_of_mem_span_pow_add (R : Subring Ω) {m : ℕ} (z : Fin m → R) (n : ℕ) : ∀ N,
    ∀ d ∈ Ideal.span (Set.range z) ^ (N + n), ∃ b : (Fin N → Fin m) → R,
      (∀ α, b α ∈ Ideal.span (Set.range z) ^ n) ∧ d = ∑ α, (∏ i, z (α i)) * b α := by
  intro N
  induction N with
  | zero =>
    intro d hd
    refine ⟨fun _ => d, fun _ => by simpa using hd, ?_⟩
    simp
  | succ N ih =>
    intro d hd
    rw [show N + 1 + n = (N + n) + 1 by omega] at hd
    obtain ⟨a, ha, rfl⟩ := exists_sum_mul_of_mem_span_pow_succ R z (N + n) d hd
    choose b hb hbe using fun j => ih (a j) (ha j)
    refine ⟨fun α => b (α 0) (Fin.tail α), fun α => hb _ _, ?_⟩
    rw [← (Fin.consEquiv (fun _ : Fin (N + 1) => Fin m)).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hbe j, Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ => ?_
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.tail_cons]
    ring

end
end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.HasseTaylorExpansion

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.HasseTaylorExpansion

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ClosedBallIdeal

section
variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0)

theorem exists_sub_eq_sum_monomial_mul_mem_adicCompletion (hc : ThickLocalUniformization.IsCompleteValuation w) (R : Subring Ω) (hw : ∀ x : R, w (x : Ω) ≤ 1) {m : ℕ} (z : Fin m → R)
    (hJ : ∀ f : R, f ∈ Ideal.span (Set.range z) ↔ w (f : Ω) < 1)
    {h : Ω} (r : ℕ → R) (hr : ∀ N, r (N + 1) - r N ∈ spanValuationLtOne w R ^ N)
    (hlim : ∀ ε : ℝ≥0, 0 < ε → ∃ N₀, ∀ N, N₀ ≤ N → w (h - r N) < ε) (N : ℕ) :
    ∃ b : (Fin N → Fin m) → Ω, (∀ α, b α ∈ adicCompletion w R) ∧
      h - r N = ∑ α, (∏ i, (z (α i) : Ω)) * b α := by
  classical
  set J := Ideal.span (Set.range z) with hJdef
  have hSpanLe : spanValuationLtOne w R ≤ J := by
    rw [spanValuationLtOne, Ideal.span_le]; intro f hf; exact (hJ f).2 hf
  have hz1 : ∀ j, w (z j : Ω) < 1 := fun j => (hJ _).1 (Ideal.subset_span ⟨j, rfl⟩)
  have hJI : J ≤ spanValuationLtOne w R := by
    rw [hJdef, Ideal.span_le]; rintro _ ⟨j, rfl⟩; exact Ideal.subset_span (hz1 j)
  obtain ⟨c, hc1, hzc⟩ := exists_lt_one_forall_valuation_le w (fun j => (z j : Ω)) hz1
  have hJb : J ≤ closedBallIdeal w R hw c := by
    rw [hJdef, Ideal.span_le]; rintro _ ⟨j, rfl⟩; exact (mem_closedBallIdeal w).2 (hzc j)
  have hd : ∀ n, r (N + (n + 1)) - r (N + n) ∈ J ^ (N + n) := fun n =>
    Ideal.pow_right_mono hSpanLe _ (hr (N + n))
  choose a ha hae using fun n => exists_sum_monomial_mul_of_mem_span_pow_add R z n N _ (hd n)
  let A : (Fin N → Fin m) → ℕ → R := fun α M => ∑ n ∈ Finset.range M, a n α
  have hAd : ∀ α M, A α (M + 1) - A α M ∈ J ^ M := fun α M => by
    simp only [A, Finset.sum_range_succ, add_sub_cancel_left]; exact ha M α
  have hAb : ∀ α M n, M ≤ n → w ((A α n : Ω) - A α M) ≤ c ^ M := fun α M n hMn => by
    have := pow_le_closedBallIdeal_pow w R hw hJb M (sub_mem_pow_of_succ_sub_mem_pow (hAd α) M n hMn)
    rw [mem_closedBallIdeal] at this; push_cast at this; exact this
  choose L hL using fun α => exists_valuation_sub_le_pow_of_geometric_cauchy w hc hc1 (fun M => (A α M : Ω)) (hAb α)
  have hsumR : ∀ M, ∑ α, (∏ i, z (α i)) * A α M = r (N + M) - r N := fun M => by
    simp only [A, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [← hae]
    rw [Finset.sum_range_sub (fun i => r (N + i))]
    simp
  have hΩ : ∀ M, ∑ α, (∏ i, (z (α i) : Ω)) * (A α M : Ω) = r (N + M) - r N := fun M => by
    have := congrArg (fun t : R => (t : Ω)) (hsumR M)
    push_cast at this
    exact this
  have hP1 : ∀ α : Fin N → Fin m, w (∏ i, (z (α i) : Ω)) ≤ 1 := fun α => by
    rw [map_prod]; exact Finset.prod_le_one' fun i _ => hw _
  refine ⟨L, fun α => ⟨A α, fun M => Ideal.pow_right_mono hJI M (hAd α M), fun ε hε => ?_⟩, ?_⟩
  · obtain ⟨N1, hN1⟩ := exists_pow_lt_of_lt_one hε hc1
    exact ⟨N1, fun M hM => (hL α M).trans_lt ((pow_le_pow_right_of_le_one' hc1.le hM).trans_lt hN1)⟩
  · have key : ∀ ε : ℝ≥0, 0 < ε → w (h - r N - ∑ α, (∏ i, (z (α i) : Ω)) * L α) < ε := by
      intro ε hε
      obtain ⟨N1, hN1⟩ := exists_pow_lt_of_lt_one hε hc1
      obtain ⟨N2, hN2⟩ := hlim ε hε
      have e : h - r N - ∑ α, (∏ i, (z (α i) : Ω)) * L α =
          (h - r (N + (N1 + N2))) + ∑ α, (∏ i, (z (α i) : Ω)) * ((A α (N1 + N2) : Ω) - L α) := by
        simp only [mul_sub, Finset.sum_sub_distrib]
        rw [hΩ (N1 + N2)]
        ring
      rw [e]
      refine w.map_add_lt (hN2 _ (by omega)) ?_
      refine lt_of_le_of_lt (w.map_sum_le (fun α _ => ?_))
        ((pow_le_pow_right_of_le_one' hc1.le (show N1 ≤ N1 + N2 by omega)).trans_lt hN1)
      rw [map_mul, Valuation.map_sub_swap]
      exact (mul_le_of_le_one_left zero_le (hP1 α)).trans (hL α _)
    have : h - r N - ∑ α, (∏ i, (z (α i) : Ω)) * L α = 0 := by
      by_contra hne
      exact lt_irrefl _ (key _ ((Valuation.pos_iff w).2 hne))
    exact sub_eq_zero.1 this

end
end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.HasseTaylorExpansion

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.HasseTaylorExpansion

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ClosedBallIdeal

section
variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (R : Subring Ω) (hw : ∀ x : R, w (x : Ω) ≤ 1)
  (DD : ℕ → Ω → Ω) (hD0 : ∀ g ∈ adicCompletion w R, DD 0 g = g)
  (hLb : ∀ j, ∀ f ∈ adicCompletion w R, ∀ g ∈ adicCompletion w R, DD j (f * g) = ∑ i ∈ Finset.range (j + 1), DD i f * DD (j - i) g)
  (hP : ∀ j, ∀ g ∈ adicCompletion w R, DD j g ∈ adicCompletion w R)
  {m : ℕ} (z : Fin m → Ω) (hzH : ∀ j, z j ∈ adicCompletion w R) {c : ℝ≥0} (hc1 : c ≤ 1) (hzc : ∀ j, w (z j) ≤ c)
  (hz1 : ∀ j, w (DD 1 (z j)) ≤ 1) (hz2 : ∀ j i, 2 ≤ i → DD i (z j) = 0)
include hw hD0 hLb hP hzH hc1 hzc hz1 hz2

theorem valuation_hasseDeriv_prod_mul_le_pow_sub : ∀ N (α : Fin N → Fin m) (g : Ω), g ∈ adicCompletion w R → ∀ k,
    w (DD k ((∏ i, z (α i)) * g)) ≤ c ^ (N - k) := by
  intro N
  induction N with
  | zero =>
    intro α g hg k
    simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul, Nat.zero_sub, pow_zero]
    exact AdicCompletionMembership.valuation_le_one_of_mem_adicCompletion w R hw (hP k g hg)
  | succ N ih =>
    intro α g hg k
    let H := AdicCompletionMembership.completionSubring w R hw
    have hPH : (∏ i : Fin N, z (α i.succ)) ∈ H := H.prod_mem fun i _ => hzH _
    have hG : (∏ i : Fin N, z (α i.succ)) * g ∈ adicCompletion w R := H.mul_mem hPH hg
    rw [Fin.prod_univ_succ, mul_assoc, hLb k _ (hzH _) _ hG]
    refine w.map_sum_le fun i hi => ?_
    have hik : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    rcases Nat.lt_or_ge i 2 with h2 | h2
    · interval_cases i
      · rw [hD0 _ (hzH _), map_mul]
        calc w (z (α 0)) * w (DD (k - 0) ((∏ i : Fin N, z (α i.succ)) * g)) ≤ c * c ^ (N - k) :=
              mul_le_mul' (hzc _) (by simpa using ih (fun i => α i.succ) g hg k)
          _ = c ^ (N - k + 1) := (pow_succ' c _).symm
          _ ≤ c ^ (N + 1 - k) := pow_le_pow_right_of_le_one' hc1 (by omega)
      · rw [map_mul]
        calc w (DD 1 (z (α 0))) * w (DD (k - 1) ((∏ i : Fin N, z (α i.succ)) * g)) ≤ 1 * c ^ (N - (k - 1)) :=
              mul_le_mul' (hz1 _) (ih (fun i => α i.succ) g hg (k - 1))
          _ = c ^ (N + 1 - k) := by rw [one_mul]; congr 1; omega
    · rw [hz2 _ i h2, zero_mul, map_zero]; exact zero_le

end
end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.HasseTaylorExpansion

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.HasseTaylorExpansion

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ClosedBallIdeal

section
variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0)

theorem valuation_le_of_valuationHasSum {a : ℕ → Ω} {s : Ω} (hs : ValuationHasSum w a s) {B : ℝ≥0} (hB : ∀ i, w (a i) ≤ B) : w s ≤ B := by
  by_contra hlt
  have hlt' := not_le.mp hlt
  obtain ⟨N, hN⟩ := hs _ (lt_of_le_of_lt zero_le hlt')
  have h1 := hN N le_rfl
  have h2 : w (∑ j ∈ Finset.range N, a j) ≤ B := w.map_sum_le fun i _ => hB i
  have e : s = (s - ∑ j ∈ Finset.range N, a j) + ∑ j ∈ Finset.range N, a j := by ring
  have h3 := w.map_add (s - ∑ j ∈ Finset.range N, a j) (∑ j ∈ Finset.range N, a j)
  rw [← e] at h3
  exact lt_irrefl _ (h3.trans_lt (max_lt h1 (h2.trans_lt hlt')))

theorem valuationHasSum_sub {a b : ℕ → Ω} {s t : Ω} (hs : ValuationHasSum w a s) (ht : ValuationHasSum w b t) :
    ValuationHasSum w (fun i => a i - b i) (s - t) := by
  intro ε hε
  obtain ⟨N1, h1⟩ := hs ε hε
  obtain ⟨N2, h2⟩ := ht ε hε
  refine ⟨max N1 N2, fun M hM => ?_⟩
  have e : s - t - ∑ j ∈ Finset.range M, (a j - b j) =
      (s - ∑ j ∈ Finset.range M, a j) - (t - ∑ j ∈ Finset.range M, b j) := by
    rw [Finset.sum_sub_distrib]; ring
  rw [e]
  exact (w.map_sub _ _).trans_lt (max_lt (h1 M (le_of_max_le_left hM)) (h2 M (le_of_max_le_right hM)))

theorem valuationHasSum_hasseDeriv_mem_adicCompletion (hc : ThickLocalUniformization.IsCompleteValuation w) (S : Subring Ω) (hw : ∀ x : S, w (x : Ω) ≤ 1) {m : ℕ} (z : Fin m → S)
    (hJ : ∀ f : S, f ∈ Ideal.span (Set.range z) ↔ w (f : Ω) < 1)
    (DD : ℕ → Ω → Ω) (hD0 : ∀ g ∈ adicCompletion w S, DD 0 g = g)
    (hAd : ∀ j, ∀ f ∈ adicCompletion w S, ∀ g ∈ adicCompletion w S, DD j (f + g) = DD j f + DD j g)
    (hLb : ∀ j, ∀ f ∈ adicCompletion w S, ∀ g ∈ adicCompletion w S, DD j (f * g) = ∑ i ∈ Finset.range (j + 1), DD i f * DD (j - i) g)
    (hP : ∀ j, ∀ g ∈ adicCompletion w S, DD j g ∈ adicCompletion w S)
    (hz1 : ∀ j, w (DD 1 (z j : Ω)) ≤ 1) (hz2 : ∀ j i, 2 ≤ i → DD i (z j : Ω) = 0)
    {δ : Ω} (hδ : w δ < 1) (sig : Ω → Ω) (hsig : ∀ g ∈ S, ValuationHasSum w (fun i => DD i g * δ ^ i) (sig g))
    (hsigm : ∀ f ∈ S, ∀ g ∈ S, sig (f * g) = sig f * sig g ∧ sig (f + g) = sig f + sig g) (hsig1 : sig 1 = 1)
    (R' : Subring Ω) (hR' : ∀ g ∈ S, sig g ∈ R') :
    ∀ h ∈ adicCompletion w S, ∀ s : Ω, ValuationHasSum w (fun k => DD k h * δ ^ k) s → s ∈ adicCompletion w R' := by
  classical
  intro h hh s hs
  let H := AdicCompletionMembership.completionSubring w S hw
  have hz1' : ∀ j, w (z j : Ω) < 1 := fun j => (hJ _).1 (Ideal.subset_span ⟨j, rfl⟩)
  obtain ⟨c, hc1, hzc⟩ := exists_lt_one_forall_valuation_le w (fun j => (z j : Ω)) hz1'
  have hsig0 : sig 0 = 0 := by
    have := (hsigm 0 S.zero_mem 0 S.zero_mem).2
    rw [add_zero] at this
    simpa using this
  have hlt : ∀ f ∈ S, w f < 1 → w (sig f) < 1 := by
    intro f hf hf1
    refine (valuation_le_of_valuationHasSum w (hsig f hf) (B := max (w f) (w δ)) fun i => ?_).trans_lt (max_lt hf1 hδ)
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · rw [hD0 _ (AdicCompletionMembership.mem_adicCompletion_of_mem w S hf), pow_zero, mul_one]; exact le_max_left _ _
    · rw [map_mul, map_pow]
      exact (mul_le_of_le_one_left zero_le (AdicCompletionMembership.valuation_le_one_of_mem_adicCompletion w S hw (hP i _ (AdicCompletionMembership.mem_adicCompletion_of_mem w S hf)))).trans
        ((pow_le_of_le_one zero_le hδ.le hi.ne').trans (le_max_right _ _))
  let φ : S →+* R' :=
    { toFun := fun g => ⟨sig g, hR' g g.2⟩
      map_one' := Subtype.ext hsig1
      map_mul' := fun f g => Subtype.ext (hsigm f f.2 g g.2).1
      map_zero' := Subtype.ext hsig0
      map_add' := fun f g => Subtype.ext (hsigm f f.2 g g.2).2 }
  have hφI : Ideal.map φ (spanValuationLtOne w S) ≤ spanValuationLtOne w R' := by
    rw [Ideal.map_span, Ideal.span_le]
    rintro _ ⟨x, hx, rfl⟩
    exact Ideal.subset_span (show w (sig x) < 1 from hlt x x.2 hx)
  have hh0 := hh
  obtain ⟨r, hr, hlim⟩ := hh
  have hdd : ∀ N k, w (DD k (h - r N)) ≤ c ^ (N - k) := by
    intro N k
    obtain ⟨b, hb, hbe⟩ := exists_sub_eq_sum_monomial_mul_mem_adicCompletion w hc S hw z hJ r hr hlim N
    rw [hbe]
    have hmem : ∀ α : Fin N → Fin m, (∏ i, (z (α i) : Ω)) * b α ∈ adicCompletion w S := fun α =>
      H.mul_mem (H.prod_mem fun i _ => AdicCompletionMembership.mem_adicCompletion_of_mem w S (z _).2) (hb α)
    have hsum : ∀ T : Finset (Fin N → Fin m), DD k (∑ α ∈ T, (∏ i, (z (α i) : Ω)) * b α) =
        ∑ α ∈ T, DD k ((∏ i, (z (α i) : Ω)) * b α) := by
      intro T
      induction T using Finset.induction_on with
      | empty =>
        have h0 := hAd k 0 (H.zero_mem) 0 (H.zero_mem)
        rw [add_zero] at h0
        simpa using h0
      | insert α T hα ih =>
        rw [Finset.sum_insert hα, Finset.sum_insert hα, hAd k _ (hmem α) _ (H.sum_mem fun a _ => hmem a), ih]
    rw [hsum]
    exact w.map_sum_le fun α _ => valuation_hasseDeriv_prod_mul_le_pow_sub w S hw DD hD0 hLb hP (fun j => (z j : Ω))
      (fun j => AdicCompletionMembership.mem_adicCompletion_of_mem w S (z j).2) hc1.le hzc hz1 hz2 N α (b α) (hb α) k
  set e := max c (w δ)
  have he1 : e < 1 := max_lt hc1 hδ
  refine ⟨fun N => φ (r N), fun N => ?_, fun ε hε => ?_⟩
  · rw [← map_sub]
    exact Ideal.pow_right_mono hφI N (by rw [← Ideal.map_pow]; exact Ideal.mem_map_of_mem _ (hr N))
  · obtain ⟨N1, hN1⟩ := exists_pow_lt_of_lt_one hε he1
    refine ⟨N1, fun N hN => ?_⟩
    have hrH : ((r N : S) : Ω) ∈ adicCompletion w S := AdicCompletionMembership.mem_adicCompletion_of_mem w S (r N).2
    have hhr : h - r N ∈ adicCompletion w S := H.sub_mem hh0 hrH
    have hS := valuationHasSum_sub w hs (hsig _ (r N).2)
    have e1 : (fun i => DD i h * δ ^ i - DD i (r N : Ω) * δ ^ i) = fun i => DD i (h - r N) * δ ^ i := by
      funext i
      have := hAd i _ hhr _ hrH
      rw [sub_add_cancel] at this
      rw [this]; ring
    rw [e1] at hS
    show w (s - sig (r N)) < ε
    refine (valuation_le_of_valuationHasSum w hS (B := e ^ N) fun k => ?_).trans_lt
      ((pow_le_pow_right_of_le_one' he1.le hN).trans_lt hN1)
    rw [map_mul, map_pow]
    calc w (DD k (h - r N)) * w δ ^ k ≤ e ^ (N - k) * e ^ k :=
          mul_le_mul' ((hdd N k).trans (pow_le_pow_left₀ zero_le (le_max_left _ _) _))
            (pow_le_pow_left₀ zero_le (le_max_right _ _) _)
      _ = e ^ (N - k + k) := (pow_add _ _ _).symm
      _ ≤ e ^ N := pow_le_pow_right_of_le_one' he1.le (by omega)

end
end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.HasseTaylorExpansion

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.HasseTaylorExpansion

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.NextChart Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ChartRingsInCompletion

variable {p : ℕ} [Fact p.Prime]

theorem hasseSumMemCompletionOfFold : HasseSumMemCompletionOfFold.{u} p := by
  intro Ω _ _ _ w hΩ κ₀ K₀ n r₀ d₀ ψ hψ hMonomialChartUniformization hK σ j a rc hHy hF ch hCh hf S1p hS1p
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, S1, -, -, -, -,
    hfd⟩ := hHy.2.2.1.1
  obtain ⟨S1p', hS1p', -, -, -, -, -, -, -, hw1, hHa, -, -, -, hsig, hsigm, hsig1, -, hδ, -⟩ := hfd hf
  have hEq : S1p' = S1p := Option.some.inj (hS1p'.symm.trans hS1p)
  subst hEq
  obtain ⟨hw, hJ⟩ := valuation_le_one_and_mem_span_coords_iff_lt_one S1p'
  have hcoord : ∀ j, (∃ i, ((localizationEquivAmbientSubring S1p' ∘ Fin.append S1p'.x S1p'.y) j : Ω) = S1p'.boundary p w i) ∨
      (∃ i, ((localizationEquivAmbientSubring S1p' ∘ Fin.append S1p'.x S1p'.y) j : Ω) = ((S1p'.y i : S1p'.S) : Ω)) ∨
      (∃ i, ((localizationEquivAmbientSubring S1p' ∘ Fin.append S1p'.x S1p'.y) j : Ω) = ((S1p'.W i : S1p'.S) : Ω)) := by
    intro j
    refine Fin.addCases (motive := fun j => (∃ i, ((localizationEquivAmbientSubring S1p' ∘ Fin.append S1p'.x S1p'.y) j : Ω) = S1p'.boundary p w i) ∨
      (∃ i, ((localizationEquivAmbientSubring S1p' ∘ Fin.append S1p'.x S1p'.y) j : Ω) = ((S1p'.y i : S1p'.S) : Ω)) ∨
      (∃ i, ((localizationEquivAmbientSubring S1p' ∘ Fin.append S1p'.x S1p'.y) j : Ω) = ((S1p'.W i : S1p'.S) : Ω))) (fun i => ?_) (fun i => ?_) j
    · refine Or.inl ⟨i, ?_⟩
      show (((Fin.append S1p'.x S1p'.y (Fin.castAdd _ i) : S1p'.S) : _) : Ω) = _
      rw [Fin.append_left]; rfl
    · refine Or.inr (Or.inl ⟨i, ?_⟩)
      show (((Fin.append S1p'.x S1p'.y (Fin.natAdd _ i) : S1p'.S) : _) : Ω) = _
      rw [Fin.append_right]
  have hw1' : w rc.w1 ≤ 1 := hw ⟨_, hw1⟩
  have hz1 : ∀ j, w (rc.DD1 1 ((localizationEquivAmbientSubring S1p' ∘ Fin.append S1p'.x S1p'.y) j : Ω)) ≤ 1 := by
    intro j
    by_cases ht : ((localizationEquivAmbientSubring S1p' ∘ Fin.append S1p'.x S1p'.y) j : Ω) = rc.w1
    · rw [ht, hHa.2.2.2.2.2.1]
      split_ifs
      · exact hw1'
      · rw [map_one]
    · rw [hHa.2.2.2.2.1 1 le_rfl _ ht (hcoord j), map_zero]; exact zero_le
  have hz2 : ∀ j i, 2 ≤ i → rc.DD1 i ((localizationEquivAmbientSubring S1p' ∘ Fin.append S1p'.x S1p'.y) j : Ω) = 0 := by
    intro j i hi
    by_cases ht : ((localizationEquivAmbientSubring S1p' ∘ Fin.append S1p'.x S1p'.y) j : Ω) = rc.w1
    · rw [ht]; exact hHa.2.2.2.2.2.2 i hi
    · exact hHa.2.2.2.2.1 i (by omega) _ ht (hcoord j)
  have hR' : ∀ g ∈ S1p'.ambientSubring, rc.sig1 g ∈ nextRing σ.toUniformizationState rc ch := fun g hg =>
    mem_nextRing_of_mem_chartSupAdjoin _ _ _ (mem_chartSupAdjoin_of_mem_ambientSubring _ _ _ ((hCh.2 hf S1p' hS1p).1 ⟨g, hg, rfl⟩))
  exact valuationHasSum_hasseDeriv_mem_adicCompletion w hΩ S1p'.ambientSubring hw _ hJ rc.DD1 hHa.1 (fun j f hf g hg => (hHa.2.1 j f hf g hg).1)
    (fun j f hf g hg => (hHa.2.1 j f hf g hg).2) hHa.2.2.1 hz1 hz2 hδ rc.sig1 hsig hsigm hsig1 _ hR'

theorem chartRingsSubsetCompletionOfFold_of_hasseTaylor (hT : HasseTaylorExpansionOfFold.{u} p) : ChartRingsSubsetCompletionOfFold.{u} p := chartRingsSubsetCompletionOfFold_of_hasseTaylor_of_sumMem hT hasseSumMemCompletionOfFold

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.HasseTaylorExpansion
