import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.AdicCompletionLimits
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ChartRingEquiv
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.HasseDerivationChart
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ClosedBallIdeal
open scoped NNReal IntermediateField
open IsLocalRing

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ChartRefinement.MonomialTaylorExpansion
open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

section
variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}

noncomputable def coords {κ : Subfield Ω} {l : IntermediateField κ Ω} (S : CoordinateChart p w κ l) :
    Fin (Desingularization.rationalRank (Desingularization.restrict w l) + S.c) → Ω :=
  fun k => (((Fin.append S.x S.y k : S.S) : l) : Ω)

theorem coords_mem_ambientSubring {κ : Subfield Ω} {l : IntermediateField κ Ω} (S : CoordinateChart p w κ l) (k) : coords S k ∈ S.ambientSubring :=
  ⟨_, (Fin.append S.x S.y k).2, rfl⟩

theorem coords_mem_adjoin_boundary_param {κ : Subfield Ω} {l : IntermediateField κ Ω} (S : CoordinateChart p w κ l) (κS : Subfield Ω) (k) :
    coords S k ∈ Algebra.adjoin κS (Set.range (S.boundary p w) ∪ Set.range (fun i => ((S.y i : S.S) : Ω))) := by
  refine Algebra.subset_adjoin ?_
  refine Fin.addCases (fun i => ?_) (fun i => ?_) k
  · left; exact ⟨i, by simp [coords, CoordinateChart.boundary, Fin.append_left]⟩
  · right; exact ⟨i, by simp [coords, Fin.append_right]⟩

theorem maximalIdeal_eq_span_coords {κ : Subfield Ω} {l : IntermediateField κ Ω} (S : CoordinateChart p w κ l) [IsLocalRing S.ambientSubring]
    (hdom : ∀ f : S.ambientSubring, f ∈ maximalIdeal S.ambientSubring ↔ w (f : Ω) < 1) :
    maximalIdeal S.ambientSubring = Ideal.span (Set.range (fun k => (⟨coords S k, coords_mem_ambientSubring S k⟩ : S.ambientSubring))) := by
  obtain ⟨hreg, -, -, -, hmax, hspan, -⟩ := S.regm
  let φ : S.S →+* S.ambientSubring := RingHom.codRestrict ((IntermediateField.val l).toRingHom.comp (S.S.val.toRingHom))
    S.ambientSubring (fun a => ⟨(a : l), a.2, rfl⟩)
  apply le_antisymm
  · intro f hf
    obtain ⟨y, hy, hyf⟩ := f.2
    have hwf : w (f : Ω) < 1 := (hdom f).1 hf
    have hys : (⟨y, hy⟩ : S.S) ∈ maximalIdeal S.S := by
      rw [hmax]; show w ((y : Ω)) < 1; rw [show ((y : Ω)) = (f : Ω) from hyf]; exact hwf
    rw [← hspan] at hys
    have h2 := Ideal.mem_map_of_mem φ hys
    rw [Ideal.map_span, ← Set.range_comp] at h2
    have hφ : φ ⟨y, hy⟩ = f := Subtype.ext hyf
    rw [hφ] at h2
    refine (Ideal.span_mono ?_) h2
    rintro _ ⟨k, rfl⟩
    exact ⟨k, rfl⟩
  · rw [Ideal.span_le]
    rintro _ ⟨k, rfl⟩
    refine (hdom _).2 ?_
    have := (hmax (Fin.append S.x S.y k)).1 (by rw [← hspan]; exact Ideal.subset_span ⟨k, rfl⟩)
    exact this

end

section
variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}

theorem exists_valuationHasSum_homogeneous_coords [IsAlgClosed Ω] (hc : ThickLocalUniformization.IsCompleteValuation w) {κ : Subfield Ω} {l : IntermediateField κ Ω}
    (hFF : ThickLocalUniformization.IsFFinite κ p) (hvff : Desingularization.IsRankOneFunctionFieldValuation κ (Desingularization.restrict w l)) (hth : ThickLocalUniformization.IsThick p (Desingularization.restrict w l)) (S : CoordinateChart p w κ l)
    (κS : Subfield Ω) (hκS : ∀ x ∈ κS, x ∈ adicCompletion w S.ambientSubring) (happ : ∀ f ∈ adicCompletion w S.ambientSubring, ∃ g ∈ κS, w (f - g) < 1) :
    ∃ c0 : ℝ≥0, c0 < 1 ∧ (∀ k, w (coords S k) ≤ c0) ∧ ∀ f ∈ adicCompletion w S.ambientSubring, ∃ gs : ℕ → Ω,
      (∀ i, gs i ∈ (Submodule.span κS (Set.range (coords S))) ^ i) ∧ (∀ i, gs i ∈ adicCompletion w S.ambientSubring) ∧
      (∀ i, w (gs i) ≤ c0 ^ i) ∧ (∀ N, w (f - ∑ i ∈ Finset.range N, gs i) ≤ c0 ^ N) ∧ ValuationHasSum w gs f := by
  classical
  obtain ⟨hL, hN, hprop, hε0⟩ := chartRingLocalNoetherianAdicFiner p Ω w hc κ l hFF hvff hth S
    (chartCoordsArePBasis p Ω w κ l hFF hvff S)
  have hw : ∀ x : S.ambientSubring, w (x : Ω) ≤ 1 := fun x => (hprop x).1
  have hdom : ∀ f : S.ambientSubring, f ∈ maximalIdeal S.ambientSubring ↔ w (f : Ω) < 1 := fun f => (hprop f).2
  obtain ⟨e, he⟩ := CompletionIsomorphism.exists_adicCompletion_ringEquiv_completionSubring w S.ambientSubring hw hdom hc hε0
  let A := AdicCompletionMembership.completionSubring w S.ambientSubring hw
  have hA1 : ∀ a : A, w (a : Ω) ≤ 1 := fun a => AdicCompletionMembership.valuation_le_one_of_mem_adicCompletion w S.ambientSubring hw a.2
  let zR : Fin (Desingularization.rationalRank (Desingularization.restrict w l) + S.c) → S.ambientSubring := fun k => ⟨coords S k, coords_mem_ambientSubring S k⟩
  let zA : Fin (Desingularization.rationalRank (Desingularization.restrict w l) + S.c) → A := fun k => ⟨coords S k, AdicCompletionMembership.mem_adicCompletion_of_mem w S.ambientSubring (coords_mem_ambientSubring S k)⟩
  let I : Ideal A := Ideal.span (Set.range zA)
  have hmaxR := maximalIdeal_eq_span_coords S hdom
  have hz1 : ∀ k, w (coords S k) < 1 := fun k => (hdom (zR k)).1 (by rw [hmaxR]; exact Ideal.subset_span ⟨k, rfl⟩)
  let c0 : ℝ≥0 := Finset.univ.sup (fun k => w (coords S k))
  have hc0 : c0 < 1 := by
    show Finset.univ.sup (fun k => w (coords S k)) < 1
    rw [Finset.sup_lt_iff (by norm_num)]
    exact fun k _ => hz1 k
  have hzc0 : ∀ k, w (coords S k) ≤ c0 := fun k => Finset.le_sup (f := fun k => w (coords S k)) (Finset.mem_univ k)
  have memI : ∀ f : A, w (f : Ω) < 1 → f ∈ I := by
    intro f hf
    have hnu : e.symm f ∈ maximalIdeal (AdicCompletion (maximalIdeal S.ambientSubring) S.ambientSubring) := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      have hu' : IsUnit f := by simpa using hu.map e
      obtain ⟨g, hg⟩ := hu'.exists_right_inv
      have h1 : (f : Ω) * (g : Ω) = 1 := by rw [← Subring.coe_mul, hg]; rfl
      have h2 : w (f : Ω) * w (g : Ω) < 1 :=
        lt_of_le_of_lt (mul_le_of_le_one_right zero_le (hA1 g)) hf
      rw [← map_mul, h1, map_one] at h2
      exact lt_irrefl _ h2
    have hmm := congrArg (Ideal.map (algebraMap S.ambientSubring (AdicCompletion (maximalIdeal S.ambientSubring) S.ambientSubring))) hmaxR
    rw [AdicCompletion.maximalIdeal_eq_map, hmm, Ideal.map_span] at hnu
    have h3 := Ideal.mem_map_of_mem (e : AdicCompletion (maximalIdeal S.ambientSubring) S.ambientSubring →+* A) hnu
    rw [Ideal.map_span] at h3
    simp only [RingEquiv.coe_toRingHom, RingEquiv.apply_symm_apply] at h3
    refine (Ideal.span_mono ?_) h3
    rintro _ ⟨_, ⟨_, ⟨k, rfl⟩, rfl⟩, rfl⟩
    refine ⟨k, Subtype.ext ?_⟩
    exact (he (zR k)).symm
  have hI1 : ∀ b ∈ I, w (b : Ω) ≤ c0 := by
    intro b hb
    induction hb using Submodule.span_induction with
    | mem x hx => obtain ⟨k, rfl⟩ := hx; exact hzc0 k
    | zero => simp
    | add x y _ _ hx hy =>
      rw [Subring.coe_add]; exact (Valuation.map_add _ _ _).trans (max_le hx hy)
    | smul a x _ hx =>
      rw [smul_eq_mul, Subring.coe_mul, map_mul]
      exact (mul_le_of_le_one_left zero_le (hA1 a)).trans hx
  have bound : ∀ N, ∀ h ∈ I ^ N, w (h : Ω) ≤ c0 ^ N := by
    intro N
    induction N with
    | zero => intro h _; rw [pow_zero]; exact hA1 h
    | succ N ih =>
      intro h hh
      rw [pow_succ] at hh
      refine Submodule.mul_induction_on hh (fun a ha b hb => ?_) (fun x y hx hy => ?_)
      · rw [Subring.coe_mul, map_mul, pow_succ]
        exact mul_le_mul (ih a ha) (hI1 b hb) zero_le zero_le
      · rw [Subring.coe_add]; exact (Valuation.map_add _ _ _).trans (max_le hx hy)
  have hspA : ∀ b ∈ Submodule.span κS (Set.range (coords S)), b ∈ adicCompletion w S.ambientSubring := by
    intro b hb
    induction hb using Submodule.span_induction with
    | mem x hx => obtain ⟨k, rfl⟩ := hx; exact AdicCompletionMembership.mem_adicCompletion_of_mem w S.ambientSubring (coords_mem_ambientSubring S k)
    | zero => exact A.zero_mem
    | add x y _ _ hx hy => exact A.add_mem hx hy
    | smul a x _ hx => exact A.mul_mem (hκS _ a.2) hx
  have hDA : ∀ i, ∀ g ∈ (Submodule.span κS (Set.range (coords S))) ^ i, g ∈ adicCompletion w S.ambientSubring := by
    intro i
    induction i with
    | zero =>
      intro g hg
      rw [pow_zero, Submodule.mem_one] at hg
      obtain ⟨y, rfl⟩ := hg
      exact hκS _ y.2
    | succ i ih =>
      intro g hg
      rw [pow_succ] at hg
      refine Submodule.mul_induction_on hg (fun a ha b hb => A.mul_mem (ih a ha) (hspA b hb))
        (fun x y hx hy => A.add_mem hx hy)
  have dec1 : ∀ h : A, ∃ g0 ∈ κS, ∃ h0 : A, h0 ∈ I ∧ (h : Ω) = g0 + h0 := by
    intro h
    obtain ⟨g0, hg0, hlt⟩ := happ h h.2
    refine ⟨g0, hg0, ⟨(h : Ω) - g0, A.sub_mem h.2 (hκS g0 hg0)⟩, memI _ hlt, by ring⟩
  have claim : ∀ N, ∀ h ∈ I ^ N, ∃ g ∈ (Submodule.span κS (Set.range (coords S))) ^ N,
      ∃ h' : A, h' ∈ I ^ (N + 1) ∧ (h : Ω) = g + h' := by
    intro N
    induction N with
    | zero =>
      intro h _
      obtain ⟨g0, hg0, h0, hh0, he0⟩ := dec1 h
      exact ⟨g0, by rw [pow_zero, Submodule.mem_one]; exact ⟨⟨g0, hg0⟩, rfl⟩, h0, by rwa [zero_add, pow_one], he0⟩
    | succ N ih =>
      intro h hh
      rw [pow_succ'] at hh
      refine Submodule.mul_induction_on hh (fun a ha b hb => ?_) (fun x y hx hy => ?_)
      · induction ha using Submodule.span_induction with
        | mem x hx =>
          obtain ⟨k, rfl⟩ := hx
          obtain ⟨gb, hgb, hb', hhb', heb⟩ := ih b hb
          refine ⟨coords S k * gb, ?_, zA k * hb', ?_, ?_⟩
          · rw [pow_succ']
            exact Submodule.mul_mem_mul (Submodule.subset_span ⟨k, rfl⟩) hgb
          · rw [pow_succ']
            exact Submodule.mul_mem_mul (Ideal.subset_span ⟨k, rfl⟩) hhb'
          · rw [Subring.coe_mul, heb, Subring.coe_mul]; ring
        | zero =>
          exact ⟨0, Submodule.zero_mem _, 0, Submodule.zero_mem _, by simp⟩
        | add x y _ _ hx hy =>
          obtain ⟨gx, hgx, hx', hhx', hex⟩ := hx
          obtain ⟨gy, hgy, hy', hhy', hey⟩ := hy
          refine ⟨gx + gy, Submodule.add_mem _ hgx hgy, hx' + hy', Submodule.add_mem _ hhx' hhy', ?_⟩
          rw [add_mul, Subring.coe_add, hex, hey, Subring.coe_add]
          ring
        | smul c x hxI hx =>
          obtain ⟨g, hg, h', hh', he'⟩ := hx
          obtain ⟨g0, hg0, h0, hh0, he0⟩ := dec1 c
          have hxb : x * b ∈ I ^ (N + 1) := by rw [pow_succ']; exact Submodule.mul_mem_mul hxI hb
          refine ⟨g0 * g, ?_, ⟨g0, hκS g0 hg0⟩ * h' + h0 * (x * b), ?_, ?_⟩
          · exact Submodule.smul_mem _ (⟨g0, hg0⟩ : κS) hg
          · refine Submodule.add_mem _ (Ideal.mul_mem_left _ _ hh') ?_
            rw [pow_succ' I (N + 1)]
            exact Submodule.mul_mem_mul hh0 hxb
          · have e1 : ((x * b : A) : Ω) = g + h' := he'
            rw [show c • x = c * x from rfl, mul_assoc, Subring.coe_mul, he0, e1, Subring.coe_add, Subring.coe_mul,
              Subring.coe_mul]
            have e2 : (x : Ω) * (b : Ω) = g + h' := by rw [← Subring.coe_mul]; exact e1
            simp only [Subring.coe_mul]
            linear_combination (-(h0 : Ω)) * e2
      · obtain ⟨gx, hgx, hx', hhx', hex⟩ := hx
        obtain ⟨gy, hgy, hy', hhy', hey⟩ := hy
        refine ⟨gx + gy, Submodule.add_mem _ hgx hgy, hx' + hy', Submodule.add_mem _ hhx' hhy', ?_⟩
        rw [Subring.coe_add, hex, hey, Subring.coe_add]; ring
  choose G hGD H hHI hGH using claim
  refine ⟨c0, hc0, hzc0, fun f hf => ?_⟩
  let R0 : (N : ℕ) → {h : A // h ∈ I ^ N} := fun N => Nat.rec (motive := fun N => {h : A // h ∈ I ^ N})
    ⟨⟨f, hf⟩, by rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top⟩
    (fun N r => ⟨H N r.1 r.2, hHI N r.1 r.2⟩) N
  have hR0 : ∀ N, R0 (N + 1) = ⟨H N (R0 N).1 (R0 N).2, hHI N (R0 N).1 (R0 N).2⟩ := fun N => rfl
  let gs : ℕ → Ω := fun N => G N (R0 N).1 (R0 N).2
  have hrem : ∀ N, f - ∑ i ∈ Finset.range N, gs i = ((R0 N).1 : Ω) := by
    intro N
    induction N with
    | zero => simp [R0]
    | succ N ih =>
      rw [Finset.sum_range_succ, ← sub_sub, ih, hGH N (R0 N).1 (R0 N).2, hR0 N]
      ring
  have hremb : ∀ N, w (f - ∑ i ∈ Finset.range N, gs i) ≤ c0 ^ N := fun N => by
    rw [hrem N]; exact bound N _ (R0 N).2
  refine ⟨gs, fun i => hGD i _ _, fun i => hDA i _ (hGD i _ _), fun i => ?_, hremb, ?_⟩
  · have e1 : gs i = (f - ∑ j ∈ Finset.range i, gs j) - (f - ∑ j ∈ Finset.range (i + 1), gs j) := by
      rw [Finset.sum_range_succ]; ring
    rw [e1]
    refine (Valuation.map_sub _ _ _).trans (max_le (hremb i) ((hremb (i + 1)).trans ?_))
    exact pow_le_pow_right_of_le_one' hc0.le (Nat.le_succ i)
  · intro ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε hc0
    exact ⟨N, fun M hM => lt_of_le_of_lt ((hremb M).trans (pow_le_pow_right_of_le_one' hc0.le hM)) hN⟩

end

section
variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}

theorem coords_eq_append {κ : Subfield Ω} {l : IntermediateField κ Ω} (S : CoordinateChart p w κ l) :
    coords S = Fin.append (S.boundary p w) (fun i => ((S.y i : S.S) : Ω)) := by
  funext k
  refine Fin.addCases (fun i => ?_) (fun i => ?_) k
  · simp [coords, CoordinateChart.boundary, Fin.append_left]
  · simp [coords, Fin.append_right]

theorem exists_eq_sum_mul_of_mem_adicCompletion_of_lt_one [IsAlgClosed Ω] (hc : ThickLocalUniformization.IsCompleteValuation w) {κ : Subfield Ω} {l : IntermediateField κ Ω}
    (hFF : ThickLocalUniformization.IsFFinite κ p) (hvff : Desingularization.IsRankOneFunctionFieldValuation κ (Desingularization.restrict w l)) (hth : ThickLocalUniformization.IsThick p (Desingularization.restrict w l)) (S : CoordinateChart p w κ l)
    (h : Ω) (hh : h ∈ adicCompletion w S.ambientSubring) (hlt : w h < 1) :
    ∃ s : Fin (Desingularization.rationalRank (Desingularization.restrict w l) + S.c) → Ω, (∀ k, s k ∈ adicCompletion w S.ambientSubring) ∧
      h = ∑ k, Fin.append (S.boundary p w) (fun i => ((S.y i : S.S) : Ω)) k * s k := by
  classical
  obtain ⟨hL, hN, hprop, hε0⟩ := chartRingLocalNoetherianAdicFiner p Ω w hc κ l hFF hvff hth S
    (chartCoordsArePBasis p Ω w κ l hFF hvff S)
  have hw : ∀ x : S.ambientSubring, w (x : Ω) ≤ 1 := fun x => (hprop x).1
  have hdom : ∀ f : S.ambientSubring, f ∈ maximalIdeal S.ambientSubring ↔ w (f : Ω) < 1 := fun f => (hprop f).2
  obtain ⟨e, he⟩ := CompletionIsomorphism.exists_adicCompletion_ringEquiv_completionSubring w S.ambientSubring hw hdom hc hε0
  let A := AdicCompletionMembership.completionSubring w S.ambientSubring hw
  have hA1 : ∀ a : A, w (a : Ω) ≤ 1 := fun a => AdicCompletionMembership.valuation_le_one_of_mem_adicCompletion w S.ambientSubring hw a.2
  let zR : Fin (Desingularization.rationalRank (Desingularization.restrict w l) + S.c) → S.ambientSubring := fun k => ⟨coords S k, coords_mem_ambientSubring S k⟩
  let zA : Fin (Desingularization.rationalRank (Desingularization.restrict w l) + S.c) → A := fun k => ⟨coords S k, AdicCompletionMembership.mem_adicCompletion_of_mem w S.ambientSubring (coords_mem_ambientSubring S k)⟩
  have hmaxR := maximalIdeal_eq_span_coords S hdom
  have memI : ∀ f : A, w (f : Ω) < 1 → f ∈ Ideal.span (Set.range zA) := by
    intro f hf
    have hnu : e.symm f ∈ maximalIdeal (AdicCompletion (maximalIdeal S.ambientSubring) S.ambientSubring) := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      have hu' : IsUnit f := by simpa using hu.map e
      obtain ⟨g, hg⟩ := hu'.exists_right_inv
      have h1 : (f : Ω) * (g : Ω) = 1 := by rw [← Subring.coe_mul, hg]; rfl
      have h2 : w (f : Ω) * w (g : Ω) < 1 :=
        lt_of_le_of_lt (mul_le_of_le_one_right zero_le (hA1 g)) hf
      rw [← map_mul, h1, map_one] at h2
      exact lt_irrefl _ h2
    have hmm := congrArg (Ideal.map (algebraMap S.ambientSubring (AdicCompletion (maximalIdeal S.ambientSubring) S.ambientSubring))) hmaxR
    rw [AdicCompletion.maximalIdeal_eq_map, hmm, Ideal.map_span] at hnu
    have h3 := Ideal.mem_map_of_mem (e : AdicCompletion (maximalIdeal S.ambientSubring) S.ambientSubring →+* A) hnu
    rw [Ideal.map_span] at h3
    simp only [RingEquiv.coe_toRingHom, RingEquiv.apply_symm_apply] at h3
    refine (Ideal.span_mono ?_) h3
    rintro _ ⟨_, ⟨_, ⟨k, rfl⟩, rfl⟩, rfl⟩
    refine ⟨k, Subtype.ext ?_⟩
    exact (he (zR k)).symm
  obtain ⟨cf, hcf⟩ := (Ideal.mem_span_range_iff_exists_fun).1 (memI ⟨h, hh⟩ hlt)
  refine ⟨fun k => (cf k : Ω), fun k => (cf k).2, ?_⟩
  have := congrArg (fun a : A => (a : Ω)) hcf
  simp only [AddSubmonoidClass.coe_finsetSum, Subring.coe_mul] at this
  rw [← coords_eq_append, ← this]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

theorem exists_mem_adjoin_lt_of_mem_adicCompletion [IsAlgClosed Ω] (hc : ThickLocalUniformization.IsCompleteValuation w) {κ : Subfield Ω} {l : IntermediateField κ Ω}
    (hFF : ThickLocalUniformization.IsFFinite κ p) (hvff : Desingularization.IsRankOneFunctionFieldValuation κ (Desingularization.restrict w l)) (hth : ThickLocalUniformization.IsThick p (Desingularization.restrict w l)) (S : CoordinateChart p w κ l)
    (κS : Subfield Ω) (hκS : ∀ x ∈ κS, x ∈ adicCompletion w S.ambientSubring) (happ : ∀ f ∈ adicCompletion w S.ambientSubring, ∃ g ∈ κS, w (f - g) < 1)
    (f : Ω) (hf : f ∈ adicCompletion w S.ambientSubring) (ε : ℝ≥0) (hε : 0 < ε) :
    ∃ g ∈ Algebra.adjoin κS (Set.range (S.boundary p w) ∪ Set.range (fun i => ((S.y i : S.S) : Ω))), w (f - g) < ε := by
  classical
  obtain ⟨c0, hc0, -, hser⟩ := exists_valuationHasSum_homogeneous_coords hc hFF hvff hth S κS hκS happ
  obtain ⟨gs, hgs, -, -, hrem, -⟩ := hser f hf
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε hc0
  have hsp : Submodule.span κS (Set.range (coords S)) ≤
      (Algebra.adjoin κS (Set.range (S.boundary p w) ∪ Set.range (fun i => ((S.y i : S.S) : Ω)))).toSubmodule := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact coords_mem_adjoin_boundary_param S κS k
  have hpow : ∀ i, (Submodule.span κS (Set.range (coords S))) ^ i ≤
      (Algebra.adjoin κS (Set.range (S.boundary p w) ∪ Set.range (fun i => ((S.y i : S.S) : Ω)))).toSubmodule := by
    intro i
    induction i with
    | zero => rw [pow_zero, Submodule.one_le]; exact Subalgebra.one_mem _
    | succ i ih =>
      rw [pow_succ, Submodule.mul_le]
      intro a ha b hb
      exact Subalgebra.mul_mem _ (ih ha) (hsp hb)
  refine ⟨∑ i ∈ Finset.range N, gs i, Subalgebra.sum_mem _ fun i _ => hpow i (hgs i), lt_of_le_of_lt (hrem N) hN⟩

end

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ChartRefinement.MonomialTaylorExpansion
