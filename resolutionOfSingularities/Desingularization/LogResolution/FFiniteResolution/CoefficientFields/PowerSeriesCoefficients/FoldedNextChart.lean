import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.StepListRecords
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ExchangeNextChart
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.RecenteringStepConstruction
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.PBasisOfAdicFiner
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.MonomialFractionClosure
open scoped NNReal IntermediateField
open Polynomial

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.NextChart

variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}
  {κ₀ : Subfield Ω} {K₀ : Set Ω} {n₀ r₀ d₀ : ℕ} {ψ : Ω}

theorem ground_mem_ambientSubring {κ : Subfield Ω} {l : IntermediateField κ Ω} (S : CoordinateChart p w κ l) (g : κ) : (g : Ω) ∈ S.ambientSubring :=
  ⟨algebraMap κ l g, S.S.algebraMap_mem g, rfl⟩

theorem mem_ambientSubring_of_refinesMonomially {κ : Subfield Ω} {l : IntermediateField κ Ω} {S S' : CoordinateChart p w κ l} (h : RefinesMonomially p w S S')
    {g : Ω} (hg : g ∈ S.ambientSubring) : g ∈ S'.ambientSubring := by
  obtain ⟨x, hx, rfl⟩ := (show g ∈ S.S.map l.val from hg)
  exact ⟨x, h.1.1 hx, rfl⟩

theorem coe_adjoin_eq_closure_union (K : Subfield Ω) (X : Set Ω) :
    ((IntermediateField.adjoin K X : IntermediateField K Ω) : Set Ω) = (Subfield.closure ((K : Set Ω) ∪ X) : Set Ω) := by
  have h := IntermediateField.adjoin_toSubfield K X
  have hr : Set.range (algebraMap K Ω) = (K : Set Ω) := by
    ext x; constructor
    · rintro ⟨y, rfl⟩; exact y.2
    · intro hx; exact ⟨⟨x, hx⟩, rfl⟩
  rw [hr] at h
  rw [← h]
  rfl

theorem isFFinite_of_ringEquiv {K L : Subfield Ω} (e : K ≃+* L) (h : ThickLocalUniformization.IsFFinite K p) : ThickLocalUniformization.IsFFinite L p := by
  unfold ThickLocalUniformization.IsFFinite at h ⊢
  have hfr : frobenius L p = ((e : K →+* L).comp (frobenius K p)).comp (e.symm : L →+* K) := by
    refine RingHom.ext fun x => ?_
    rw [RingHom.comp_apply, RingHom.comp_apply, frobenius_def, frobenius_def]
    show x ^ p = e ((e.symm x) ^ p)
    rw [map_pow, RingEquiv.apply_symm_apply]
  rw [hfr]
  exact (RingHom.Finite.of_surjective _ e.surjective).comp h |>.comp
    (RingHom.Finite.of_surjective _ e.symm.surjective)

def twistOnGround (κ1 : Subfield Ω) (R : Subring Ω) (s : Ω → Ω) (hκR : ∀ g ∈ κ1, g ∈ R)
    (hm : ∀ f ∈ R, ∀ g ∈ R, s (f * g) = s f * s g ∧ s (f + g) = s f + s g) (h1 : s 1 = 1) : κ1 →+* Ω where
  toFun g := s g
  map_one' := by simpa using h1
  map_mul' x y := by
    show s ((x : Ω) * y) = s x * s y
    exact (hm _ (hκR _ x.2) _ (hκR _ y.2)).1
  map_zero' := by
    have := (hm _ (hκR _ (zero_mem κ1)) _ (hκR _ (zero_mem κ1))).2
    show s 0 = 0
    simpa using this
  map_add' x y := by
    show s ((x : Ω) + y) = s x + s y
    exact (hm _ (hκR _ x.2) _ (hκR _ y.2)).2

theorem closure_image_eq_fieldRange_twistOnGround (κ1 : Subfield Ω) (R : Subring Ω) (s : Ω → Ω) (hκR : ∀ g ∈ κ1, g ∈ R)
    (hm : ∀ f ∈ R, ∀ g ∈ R, s (f * g) = s f * s g ∧ s (f + g) = s f + s g) (h1 : s 1 = 1) :
    Subfield.closure (s '' (κ1 : Set Ω)) = (twistOnGround κ1 R s hκR hm h1).fieldRange := by
  apply le_antisymm
  · rw [Subfield.closure_le]
    rintro _ ⟨g, hg, rfl⟩
    exact ⟨⟨g, hg⟩, rfl⟩
  · rintro _ ⟨g, rfl⟩
    exact Subfield.subset_closure ⟨g, g.2, rfl⟩

def nextFieldGenerators (σ : UniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (rc : StepRecord p w σ) : Set Ω :=
  if rc.fold then rc.sig1 '' (rc.S1p.elim ∅ fun S => (S.ambientSubring : Set Ω)) ∪ {rc.ζ}
  else (rc.κS : Set Ω) ∪ Set.range rc.xn ∪ Set.range (fun i => ((rc.Sp.y i : rc.Sp.S) : Ω))

noncomputable def nextGround (σ : UniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (rc : StepRecord p w σ) : Subfield Ω :=
  if rc.fold then Subfield.closure (rc.sig1 '' (rc.κ1 : Set Ω)) else rc.κ1

noncomputable def nextField (σ : UniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (rc : StepRecord p w σ) : IntermediateField (nextGround σ rc) Ω :=
  IntermediateField.adjoin (nextGround σ rc) (nextFieldGenerators σ rc)

noncomputable def nextCoord (σ : UniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (rc : StepRecord p w σ) : Ω :=
  if rc.fold then (if rc.w1log then rc.w1 / rc.sig1 rc.w1 - 1 else rc.w1 - rc.sig1 rc.w1) else rc.ζ - rc.c2

def StepHypotheses (σ : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (j : ℕ) (a : Ω) (rc : StepRecord p w σ.toUniformizationState) : Prop :=
  IsPrepared p w σ.toUniformizationState j a ∧ IsRamifiedCase p w σ ∧ MonomialCaseListConditions p w σ j a rc

def HasCloseGroundEquiv (σ : UniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (rc : StepRecord p w σ) : Prop :=
  ∃ (φ : σ.κ ≃+* rc.κ1) (ρ1 : ℝ≥0), ρ1 < 1 ∧ (∀ a : σ.κ, w ((φ a : Ω) - a) ≤ ρ1) ∧
    (rc.fold = true → ∀ g ∈ rc.κ1, w (rc.sig1 g - g) ≤ ρ1)

def HasNextFieldInvariants (σ : UniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (rc : StepRecord p w σ) : Prop :=
  Desingularization.IsRankOneFunctionFieldValuation (nextGround σ rc) (Desingularization.restrict w (nextField σ rc)) ∧ ThickLocalUniformization.IsThick p (Desingularization.restrict w (nextField σ rc)) ∧
  Algebra.trdeg (nextGround σ rc) (nextField σ rc) + 1 = (n₀ : Cardinal) ∧ ThickLocalUniformization.InValuationClosure w ((nextField σ rc : Set Ω)) K₀ ∧
  Desingularization.rationalRank (Desingularization.restrict w (nextField σ rc)) = r₀ ∧ Desingularization.residueTrdeg (nextGround σ rc) (Desingularization.restrict w (nextField σ rc)) = d₀ ∧
  (∀ ε : ℝ≥0, 0 < ε → ∃ g ∈ K₀, w (nextCoord σ rc - g) < ε) ∧
  ThickLocalUniformization.InValuationClosure w K₀ ((nextField σ rc ⊔ (nextGround σ rc)⟮nextCoord σ rc⟯ : IntermediateField (nextGround σ rc) Ω) : Set Ω) ∧
  ThickLocalUniformization.IsThick p (Desingularization.restrict w (nextField σ rc ⊔ (nextGround σ rc)⟮nextCoord σ rc⟯)) ∧
  Desingularization.rationalRank (Desingularization.restrict w (nextField σ rc ⊔ (nextGround σ rc)⟮nextCoord σ rc⟯)) = r₀ ∧
  Desingularization.residueTrdeg (nextGround σ rc) (Desingularization.restrict w (nextField σ rc ⊔ (nextGround σ rc)⟮nextCoord σ rc⟯)) = d₀ ∧
  Transcendental (nextField σ rc) (nextCoord σ rc)

def IsNextChart (σ : UniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (rc : StepRecord p w σ) (ch : CoordinateChart p w (nextGround σ rc) (nextField σ rc)) : Prop :=
  (rc.fold = false → ∀ S1 : CoordinateChart p w rc.κ1 rc.l1, rc.S1 = some S1 →
     rc.c2 ∈ ch.ambientSubring ∧ (S1.ambientSubring : Set Ω) ⊆ ch.ambientSubring ∧
     BaseLeMonomialFractionRing p w ((S1.B.map rc.l1.val : Subalgebra rc.κ1 Ω) : Set Ω) ch ∧
     (∀ i, IsMonomialInChart p w ch (S1.boundary p w i)) ∧ (∀ i, IsMonomialInChart p w ch ((S1.y i : S1.S) : Ω)) ∧
     (rc.c2 ≠ 0 → IsMonomialInChart p w ch rc.c2)) ∧
  (rc.fold = true → ∀ S1p : CoordinateChart p w rc.κ1 rc.l1, rc.S1p = some S1p →
     rc.sig1 '' (S1p.ambientSubring : Set Ω) ⊆ ch.ambientSubring ∧ rc.ζ ∈ ch.ambientSubring ∧
     BaseLeMonomialFractionRing p w (rc.sig1 '' ((S1p.B.map rc.l1.val : Subalgebra rc.κ1 Ω) : Set Ω) ∪ {rc.ζ}) ch ∧
     (∀ i, IsMonomialInChart p w ch (rc.sig1 (S1p.boundary p w i))) ∧ (∀ i, IsMonomialInChart p w ch (rc.sig1 ((S1p.y i : S1p.S) : Ω))) ∧
     IsMonomialInChart p w ch (rc.sig1 rc.h1))

noncomputable def nextRing (σ : UniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (rc : StepRecord p w σ) (ch : CoordinateChart p w (nextGround σ rc) (nextField σ rc)) :
    Subring Ω :=
  Subring.closure (Desingularization.LogResolution.LocalMonomialization.centerLocalization w ((ch.S.map (nextField σ rc).val) ⊔ Algebra.adjoin (nextGround σ rc) {nextCoord σ rc}))

variable (p) in
def HasCloseGroundEquivOfStepHypotheses : Prop :=
  ForallStateContextOfSubfield.{u} p fun Ω _ _ w κ₀ K₀ n r₀ d₀ ψ => ∀ (σ : ThickUniformizationState p w κ₀ K₀ (n + 1) r₀ d₀ ψ) (j : ℕ) (a : Ω)
    (rc : StepRecord p w σ.toUniformizationState), StepHypotheses σ j a rc → HasCloseGroundEquiv σ.toUniformizationState rc

variable (p) in
def HasNextFieldInvariantsOfStepHypotheses : Prop :=
  ForallStateContextOfSubfield.{u} p fun Ω _ _ w κ₀ K₀ n r₀ d₀ ψ => ∀ (σ : ThickUniformizationState p w κ₀ K₀ (n + 1) r₀ d₀ ψ) (j : ℕ) (a : Ω)
    (rc : StepRecord p w σ.toUniformizationState), StepHypotheses σ j a rc → HasNextFieldInvariants σ.toUniformizationState rc

variable (p) in
def ExistsChart : Prop :=
  ForallStateContextOfSubfield.{u} p fun Ω _ _ w κ₀ K₀ n r₀ d₀ ψ => ∀ (σ : ThickUniformizationState p w κ₀ K₀ (n + 1) r₀ d₀ ψ) (j : ℕ) (a : Ω)
    (rc : StepRecord p w σ.toUniformizationState), StepHypotheses σ j a rc → HasNextFieldInvariants σ.toUniformizationState rc →
    ∃ ch : CoordinateChart p w (nextGround σ.toUniformizationState rc) (nextField σ.toUniformizationState rc), IsNextChart σ.toUniformizationState rc ch

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.NextChart

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.NextChart

variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}
  {κ₀ : Subfield Ω} {K₀ : Set Ω} {n₀ r₀ d₀ : ℕ} {ψ : Ω}

theorem valuation_sub_le_max_sub (x y z : Ω) : w (x - z) ≤ max (w (x - y)) (w (y - z)) := by
  have := w.map_add (x - y) (y - z)
  rwa [sub_add_sub_cancel] at this

theorem nextGround_eq_of_not_folded (σ : UniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (rc : StepRecord p w σ) (hf : rc.fold = false) :
    nextGround σ rc = rc.κ1 := by
  rw [nextGround, if_neg (by simp [hf])]

theorem nextGround_eq_fieldRange_of_folded (σ : UniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (rc : StepRecord p w σ) (hf : rc.fold = true)
    (S1p : CoordinateChart p w rc.κ1 rc.l1)
    (hm : ∀ f ∈ S1p.ambientSubring, ∀ g ∈ S1p.ambientSubring, rc.sig1 (f * g) = rc.sig1 f * rc.sig1 g ∧ rc.sig1 (f + g) = rc.sig1 f + rc.sig1 g)
    (h1 : rc.sig1 1 = 1) :
    nextGround σ rc = (twistOnGround rc.κ1 S1p.ambientSubring rc.sig1 (fun g hg => ground_mem_ambientSubring S1p ⟨g, hg⟩) hm h1).fieldRange := by
  rw [nextGround, if_pos hf]
  exact closure_image_eq_fieldRange_twistOnGround _ _ _ _ _ _

theorem exists_ringEquiv_nextGround_close (σ : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (j : ℕ) (a : Ω) (rc : StepRecord p w σ.toUniformizationState)
    (hC : MonomialCaseListConditions p w σ j a rc) (hG : HasCloseGroundEquiv σ.toUniformizationState rc) :
    ∃ (ι : κ₀ ≃+* nextGround σ.toUniformizationState rc) (ρ' : ℝ≥0), ρ' < 1 ∧
      (∀ b : κ₀, w (((ι b : nextGround σ.toUniformizationState rc) : Ω) - b) ≤ ρ') ∧
      IsTriviallyValued w (nextGround σ.toUniformizationState rc) ∧ ThickLocalUniformization.IsFFinite (nextGround σ.toUniformizationState rc) p := by
  obtain ⟨φ, ρ1, hρ1, hφ, hsig⟩ := hG
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, htv1, hff1, -, -, -, -, S1, -, -, -, -, hfd⟩ :=
    hC.1.1
  cases hf : rc.fold with
  | false =>
    have hk := nextGround_eq_of_not_folded σ.toUniformizationState rc hf
    let e : rc.κ1 ≃+* nextGround σ.toUniformizationState rc := RingEquiv.subfieldCongr hk.symm
    refine ⟨σ.ι.trans (φ.trans e), max ρ1 σ.ρ, max_lt hρ1 σ.hρ, fun b => ?_, ?_, isFFinite_of_ringEquiv e hff1⟩
    · show w ((φ (σ.ι b) : Ω) - b) ≤ _
      exact (valuation_sub_le_max_sub _ ((σ.ι b : σ.κ) : Ω) _).trans (max_le_max (hφ _) (σ.hι b))
    · rw [hk]; exact htv1
  | true =>
    obtain ⟨S1p, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hmul, hs1, -⟩ := hfd hf
    have hk := nextGround_eq_fieldRange_of_folded σ.toUniformizationState rc hf S1p hmul hs1
    let sK := twistOnGround rc.κ1 S1p.ambientSubring rc.sig1 (fun g hg => ground_mem_ambientSubring S1p ⟨g, hg⟩) hmul hs1
    let e : rc.κ1 ≃+* nextGround σ.toUniformizationState rc := sK.rangeRestrictFieldEquiv.trans (RingEquiv.subfieldCongr hk.symm)
    refine ⟨σ.ι.trans (φ.trans e), max ρ1 σ.ρ, max_lt hρ1 σ.hρ, fun b => ?_, ?_, isFFinite_of_ringEquiv e hff1⟩
    · show w (rc.sig1 (φ (σ.ι b) : Ω) - b) ≤ _
      refine (valuation_sub_le_max_sub _ ((φ (σ.ι b) : rc.κ1) : Ω) _).trans (max_le ((hsig hf _ (φ _).2).trans (le_max_left _ _)) ?_)
      exact (valuation_sub_le_max_sub _ ((σ.ι b : σ.κ) : Ω) _).trans (max_le_max (hφ _) (σ.hι b))
    · rintro ⟨x, hx⟩ hx0
      have hx' : x ∈ sK.fieldRange := hk ▸ hx
      obtain ⟨g, rfl⟩ := hx'
      have hg0 : (g : Ω) ≠ 0 := by
        intro h
        apply hx0
        have : g = 0 := Subtype.ext h
        simp [this]
      have h1 : w (g : Ω) = 1 := htv1 g hg0
      show w (rc.sig1 g) = 1
      rw [← h1]
      apply Valuation.map_eq_of_sub_lt
      rw [h1]
      exact lt_of_le_of_lt (hsig hf g g.2) hρ1

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.NextChart

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.NextChart

variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}
  {κ₀ : Subfield Ω} {K₀ : Set Ω} {n₀ r₀ d₀ : ℕ} {ψ : Ω}

theorem apply_exchangeCoord_eq_add {κ : Subfield Ω} {l : IntermediateField κ Ω} (S : CoordinateChart p w κ l) {wc : Ω} {wlog : Bool}
    {DD : ℕ → Ω → Ω} (hHa : IsHasseDerivationAlong p w S wc wlog DD) (s : Ω → Ω) {δ : Ω}
    (hS : ∀ g ∈ S.ambientSubring, ValuationHasSum w (fun i => DD i g * δ ^ i) (s g)) (hw : wc ∈ S.ambientSubring) :
    s wc = wc + (if wlog then wc else 1) * δ := by
  have h := ExchangeNextChart.eq_sum_range_of_valuationHasSum 2 (fun i hi => by rw [hHa.2.2.2.2.2.2 i hi, zero_mul]) (hS wc hw)
  rw [h, Finset.sum_range_succ, Finset.sum_range_one, hHa.1 _ (ExchangeNextChart.mem_adicCompletion_of_mem _ hw), hHa.2.2.2.2.2.1]
  ring

theorem valuation_fold_sub_lt_one_of_isHasseDerivationAlong {κ : Subfield Ω} {l : IntermediateField κ Ω} (S : CoordinateChart p w κ l) {wc : Ω} {wlog : Bool}
    {DD : ℕ → Ω → Ω} (hHa : IsHasseDerivationAlong p w S wc wlog DD) (s : Ω → Ω) {δ : Ω} (hδ : w δ < 1)
    (hS : ∀ g ∈ S.ambientSubring, ValuationHasSum w (fun i => DD i g * δ ^ i) (s g)) (hw : wc ∈ S.ambientSubring) :
    w (if wlog then wc / s wc - 1 else wc - s wc) < 1 := by
  have hsw := apply_exchangeCoord_eq_add S hHa s hS hw
  have h1 : w (1 + δ) = 1 := by
    rw [add_comm, Valuation.map_add_eq_of_lt_right w (by rw [map_one]; exact hδ), map_one]
  have h10 : (1 + δ) ≠ 0 := by intro h; rw [h, map_zero] at h1; exact zero_ne_one h1
  cases hl : wlog
  · simp only [hl, Bool.false_eq_true, if_false] at hsw ⊢
    rw [hsw, show wc - (wc + 1 * δ) = -δ by ring, Valuation.map_neg]
    exact hδ
  · simp only [hl, if_true] at hsw ⊢
    have hw0 : wc ≠ 0 := by
      rcases hHa.2.2.2.1 with ⟨_, i, hi⟩ | ⟨hf, _⟩
      · rw [hi]; exact fun h => S.chart.2.1.1 i (Subtype.ext h)
      · rw [hl] at hf; exact absurd hf (by decide)
    rw [hsw, show wc + wc * δ = wc * (1 + δ) by ring,
      div_mul_cancel_left₀ hw0, show (1 + δ)⁻¹ - 1 = -δ / (1 + δ) by field_simp; ring,
      map_div₀, Valuation.map_neg, h1, div_one]
    exact hδ

theorem valuation_nextCoord_lt_one (σ : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (j : ℕ) (a : Ω) (rc : StepRecord p w σ.toUniformizationState)
    (hC : MonomialCaseListConditions p w σ j a rc) : w (nextCoord σ.toUniformizationState rc) < 1 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, S1, -, -, -, hnf, hfd⟩ :=
    hC.1.1
  cases hf : rc.fold with
  | false =>
    rw [nextCoord, if_neg (by simp [hf])]
    exact (hnf hf).2
  | true =>
    obtain ⟨S1p, -, -, -, -, -, -, -, -, r8, r9, -, -, -, r13, -, -, -, r17, -⟩ := hfd hf
    rw [nextCoord, if_pos hf]
    exact valuation_fold_sub_lt_one_of_isHasseDerivationAlong S1p r9 rc.sig1 r17 r13 r8

theorem valuation_sub_le_of_mem_adicCompletion (R : Subring Ω) (hw : ∀ x : R, w (x : Ω) ≤ 1) {c : ℝ≥0}
    (hI : ClosedBallIdeal.spanValuationLtOne w R ≤ ClosedBallIdeal.closedBallIdeal w R hw c) {a b : Ω} (ha : a ∈ R) (hb : b ∈ adicCompletion w R)
    (hab : w (a - b) < 1) : w (a - b) ≤ c := by
  by_cases hc : c < 1
  swap
  · exact (hab.trans_le (not_lt.1 hc)).le
  obtain ⟨r, hr, hl⟩ := hb
  have h1 : w (b - r 1) ≤ c := by
    have := PMonomialExpansion.valuation_sub_le_pow_of_sub_mem_pow w R hw hI hr hl 1
    simpa using this
  have hx : w (((⟨a, ha⟩ - r 1 : R)) : Ω) < 1 := by
    have e : (((⟨a, ha⟩ - r 1 : R)) : Ω) = (a - b) + (b - r 1) := by push_cast; ring
    rw [e]
    exact (w.map_add _ _).trans_lt (max_lt hab (lt_of_le_of_lt h1 hc))
  have hm : (⟨a, ha⟩ - r 1 : R) ∈ ClosedBallIdeal.spanValuationLtOne w R := Ideal.subset_span hx
  have h2 : w (((⟨a, ha⟩ - r 1 : R)) : Ω) ≤ c := hI hm
  have h2' : w (a - r 1) ≤ c := by simpa using h2
  have e : a - b = (a - r 1) - (b - r 1) := by ring
  rw [e]
  exact (w.map_sub _ _).trans (max_le h2' h1)

theorem exists_uniform_bound_residueLiftField (σ : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (j : ℕ) (a : Ω) (rc : StepRecord p w σ.toUniformizationState)
    (hC : MonomialCaseListConditions p w σ j a rc) : ∃ ρ1 : ℝ≥0, ρ1 < 1 ∧ ∀ x : σ.κ, ∃ y ∈ rc.κ1, w ((x : Ω) - y) ≤ ρ1 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hκS, -, -, hκ1, -, -, hκa, -⟩ := hC.1.1
  have hw : ∀ x : rc.Sp.ambientSubring, w (x : Ω) ≤ 1 := fun x => ExchangeNextChart.valuation_le_one_of_mem_ambientSubring rc.Sp x.2
  obtain ⟨c0, hc0, hI⟩ := TaylorCoeffCompletion.exists_spanValuationLtOne_le_closedBallIdeal rc.Sp hw
  refine ⟨c0, hc0, fun x => ?_⟩
  obtain ⟨y, hy, hxy⟩ := hκa x x.2
  exact ⟨y, hy, valuation_sub_le_of_mem_adicCompletion _ hw hI (ExchangeNextChart.ground_mem_ambientSubring σ.toUniformizationState rc.Sp x) (hκS y (hκ1 hy)) hxy⟩

theorem exists_ringEquiv_close_of_isTriviallyValued (K K1 : Subfield Ω) (hK : IsTriviallyValued w K) (hK1 : IsTriviallyValued w K1) {ρ1 : ℝ≥0} (hρ1 : ρ1 < 1)
    (hb : ∀ x : K, ∃ y ∈ K1, w ((x : Ω) - y) ≤ ρ1) (hb' : ∀ y ∈ K1, ∃ x ∈ K, w (x - y) < 1) :
    ∃ φ : K ≃+* K1, ∀ x : K, w ((φ x : Ω) - x) ≤ ρ1 := by
  classical
  choose f hf1 hf2 using hb
  have uniq : ∀ (x y y' : Ω), y ∈ K1 → y' ∈ K1 → w (x - y) < 1 → w (x - y') < 1 → y = y' := by
    intro x y y' hy hy' h1 h2
    by_contra hne
    have hyy : w (y - y') < 1 := by
      have e : y - y' = (x - y') - (x - y) := by ring
      rw [e]; exact (w.map_sub _ _).trans_lt (max_lt h2 h1)
    have := hK1 ⟨y - y', K1.sub_mem hy hy'⟩ (sub_ne_zero.2 hne)
    exact (ne_of_lt hyy) this
  have wle : ∀ x : K, w (x : Ω) ≤ 1 := fun x => by
    by_cases h : (x : Ω) = 0
    · rw [h, map_zero]; exact zero_le
    · exact (hK x h).le
  have wle1 : ∀ y ∈ K1, w y ≤ 1 := fun y hy => by
    by_cases h : y = 0
    · rw [h, map_zero]; exact zero_le
    · exact (hK1 ⟨y, hy⟩ h).le
  have hfl : ∀ x : K, w ((x : Ω) - f x) < 1 := fun x => (hf2 x).trans_lt hρ1
  let F : K →+* K1 :=
    { toFun := fun x => ⟨f x, hf1 x⟩
      map_one' := Subtype.ext (uniq 1 _ 1 (hf1 1) K1.one_mem (by simpa using hfl 1) (by simp))
      map_mul' := fun x y => Subtype.ext <| by
        refine uniq ((x : Ω) * y) _ _ (hf1 (x * y)) (K1.mul_mem (hf1 x) (hf1 y)) (hfl (x * y)) ?_
        show w ((x : Ω) * y - f x * f y) < 1
        have e : (x : Ω) * y - f x * f y = (x : Ω) * (y - f y) + ((x : Ω) - f x) * f y := by ring
        rw [e]
        refine (w.map_add _ _).trans_lt (max_lt ?_ ?_)
        · rw [map_mul]
          exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (wle x)) (hfl y)
        · rw [map_mul]
          exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le (wle1 _ (hf1 y))) (hfl x)
      map_zero' := Subtype.ext (uniq 0 _ 0 (hf1 0) K1.zero_mem (by simpa using hfl 0) (by simp))
      map_add' := fun x y => Subtype.ext <| by
        refine uniq ((x : Ω) + y) _ _ (hf1 (x + y)) (K1.add_mem (hf1 x) (hf1 y)) (hfl (x + y)) ?_
        show w ((x : Ω) + y - (f x + f y)) < 1
        have e : (x : Ω) + y - (f x + f y) = ((x : Ω) - f x) + ((y : Ω) - f y) := by ring
        rw [e]
        exact (w.map_add _ _).trans_lt (max_lt (hfl x) (hfl y)) }
  have surj : Function.Surjective F := by
    intro y
    obtain ⟨x, hx, h⟩ := hb' y y.2
    exact ⟨⟨x, hx⟩, Subtype.ext (uniq x _ _ (hf1 _) y.2 (hfl ⟨x, hx⟩) h)⟩
  refine ⟨RingEquiv.ofBijective F ⟨F.injective, surj⟩, fun x => ?_⟩
  show w (f x - x) ≤ ρ1
  rw [Valuation.map_sub_swap]
  exact hf2 x

theorem valuation_sub_le_of_isHasseDerivationAlong {κ : Subfield Ω} {l : IntermediateField κ Ω} (S : CoordinateChart p w κ l) {wc : Ω} {wlog : Bool}
    {DD : ℕ → Ω → Ω} (hD : IsHasseDerivationAlong p w S wc wlog DD) (s : Ω → Ω) {δ : Ω} (hδ : w δ < 1)
    (hs : ∀ g ∈ S.ambientSubring, ValuationHasSum w (fun i => DD i g * δ ^ i) (s g)) {g : Ω} (hg : g ∈ S.ambientSubring) :
    w (s g - g) ≤ w δ := by
  have hgh : g ∈ adicCompletion w S.ambientSubring := ExchangeNextChart.mem_adicCompletion_of_mem S.ambientSubring hg
  have hD0 : DD 0 g = g := hD.1 g hgh
  have hDle : ∀ i, w (DD i g) ≤ 1 := fun i =>
    AdicCompletionMembership.valuation_le_one_of_mem_adicCompletion w S.ambientSubring (fun x => ExchangeNextChart.valuation_le_one_of_mem_ambientSubring S x.2) (hD.2.2.1 i g hgh)
  have htail : ∀ N, w ((∑ i ∈ Finset.range (N + 1), DD i g * δ ^ i) - g) ≤ w δ := by
    intro N
    rw [Finset.sum_range_succ', pow_zero, mul_one, hD0, add_sub_cancel_right]
    apply Valuation.map_sum_le
    intro i _
    rw [map_mul, map_pow, pow_succ]
    calc w (DD (i + 1) g) * (w δ ^ i * w δ) ≤ 1 * (1 * w δ) := by
          gcongr
          · exact hDle _
          · exact pow_le_one₀ zero_le hδ.le
      _ = w δ := by ring
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨N, hN⟩ := hs g hg (w (s g - g)) (lt_of_le_of_lt zero_le hlt)
  have h1 := hN (N + 1) (Nat.le_succ N)
  have e : s g - g = (s g - ∑ i ∈ Finset.range (N + 1), DD i g * δ ^ i) +
      ((∑ i ∈ Finset.range (N + 1), DD i g * δ ^ i) - g) := by ring
  have h3 := w.map_add (s g - ∑ i ∈ Finset.range (N + 1), DD i g * δ ^ i)
    ((∑ i ∈ Finset.range (N + 1), DD i g * δ ^ i) - g)
  rw [← e] at h3
  exact lt_irrefl _ (h3.trans_lt (max_lt h1 ((htail N).trans_lt hlt)))

theorem nextGroundProperties_of_monomialCaseListConditions (σ : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (j : ℕ) (a : Ω) (rc : StepRecord p w σ.toUniformizationState)
    (hC : MonomialCaseListConditions p w σ j a rc) : HasCloseGroundEquiv σ.toUniformizationState rc := by
  obtain ⟨c0, hc0, hb⟩ := exists_uniform_bound_residueLiftField σ j a rc hC
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, htv1, -, -, hκb, -, -, S1, -, -, -, -, hfd⟩ :=
    hC.1.1
  obtain ⟨φ, hφ⟩ := exists_ringEquiv_close_of_isTriviallyValued σ.κ rc.κ1 σ.triv htv1 hc0 hb hκb
  cases hf : rc.fold with
  | false => exact ⟨φ, c0, hc0, hφ, fun h => absurd (hf.symm.trans h) Bool.false_ne_true⟩
  | true =>
    obtain ⟨S1p, -, -, -, -, -, -, -, -, -, r9, -, -, -, r13, -, -, -, r17, -⟩ := hfd hf
    refine ⟨φ, max c0 (w rc.δ1), max_lt hc0 r17, fun x => (hφ x).trans (le_max_left _ _), fun _ g hg => ?_⟩
    exact (valuation_sub_le_of_isHasseDerivationAlong S1p r9 rc.sig1 r17 r13 (ground_mem_ambientSubring S1p ⟨g, hg⟩)).trans (le_max_right _ _)

variable (p) in
theorem nextGround_ringEquiv_isTriviallyValued_isFFinite : HasCloseGroundEquivOfStepHypotheses.{u} p := by
  intro Ω _ _ _ w hc κ₀ K₀ n r₀ d₀ ψ hψ hE hK σ j a rc hH
  exact nextGroundProperties_of_monomialCaseListConditions σ j a rc hH.2.2

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.NextChart

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.NextChart

variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}
  {κ₀ : Subfield Ω} {K₀ : Set Ω} {n₀ r₀ d₀ : ℕ} {ψ : Ω}

theorem coe_algebraAdjoin_eq_closure_union (K : Subfield Ω) (X : Set Ω) :
    ((Algebra.adjoin K X : Subalgebra K Ω) : Set Ω) = (Subring.closure ((K : Set Ω) ∪ X) : Set Ω) := by
  have h := Algebra.adjoin_eq_ring_closure (R := K) X
  have hr : Set.range (algebraMap K Ω) = (K : Set Ω) := by
    ext x; constructor
    · rintro ⟨y, rfl⟩; exact y.2
    · intro hx; exact ⟨⟨x, hx⟩, rfl⟩
  rw [hr] at h
  rw [← h]
  rfl

theorem coe_nextField_eq_of_not_folded (σ : UniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (rc : StepRecord p w σ) (hf : rc.fold = false)
    (hl1 : (rc.l1 : Set Ω) = (IntermediateField.adjoin rc.κ1 ((rc.κS : Set Ω) ∪ Set.range rc.xn ∪
      Set.range (fun i => ((rc.Sp.y i : rc.Sp.S) : Ω))) : Set Ω)) :
    ((nextField σ rc : IntermediateField _ Ω) : Set Ω) = rc.l1 := by
  show ((IntermediateField.adjoin (nextGround σ rc) (nextFieldGenerators σ rc) : IntermediateField _ Ω) : Set Ω) = rc.l1
  rw [hl1, coe_adjoin_eq_closure_union, coe_adjoin_eq_closure_union, nextGround_eq_of_not_folded σ rc hf, nextFieldGenerators, if_neg (by simp [hf])]

theorem mem_of_mem_ambientSubring {κ : Subfield Ω} {l : IntermediateField κ Ω} (S : CoordinateChart p w κ l) {g : Ω} (hg : g ∈ S.ambientSubring) :
    g ∈ l := by
  obtain ⟨y, -, rfl⟩ := (show g ∈ S.S.map l.val from hg)
  exact y.2

theorem mem_ambientSubring_of_isMonomialInChart {κ : Subfield Ω} {l : IntermediateField κ Ω} (C : CoordinateChart p w κ l) {g : Ω}
    (hm : IsMonomialInChart p w C g) (h1 : w g = 1) : g ∈ C.ambientSubring := by
  obtain ⟨gl, rfl, e, a, he⟩ := hm
  obtain ⟨-, -, -, hle, -⟩ := C.regm
  have hev : Desingularization.restrict w l ((e : C.S) : l) = 1 := by
    have h1e := hle (e : C.S)
    have h2e := hle ((e⁻¹ : C.Sˣ) : C.S)
    have hp : Desingularization.restrict w l ((e : C.S) : l) * Desingularization.restrict w l (((e⁻¹ : C.Sˣ) : C.S) : l) = 1 := by
      rw [← map_mul]
      have : ((e : C.S) : l) * (((e⁻¹ : C.Sˣ) : C.S) : l) = 1 := by
        rw [← Subalgebra.coe_mul, Units.mul_inv]; rfl
      rw [this, map_one]
    by_contra hne
    have hlt : Desingularization.restrict w l ((e : C.S) : l) < 1 := lt_of_le_of_ne h1e hne
    have : Desingularization.restrict w l ((e : C.S) : l) * Desingularization.restrict w l (((e⁻¹ : C.Sˣ) : C.S) : l) < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_right zero_le h2e) hlt
    rw [hp] at this
    exact lt_irrefl _ this
  have hprod : ∏ i, Desingularization.restrict w l ((C.x i : C.S) : l) ^ a i = 1 := by
    have h1' : Desingularization.restrict w l gl = 1 := h1
    rw [he, map_mul, hev, one_mul, map_prod] at h1'
    simpa [map_zpow₀] using h1'
  have ha0 : a = 0 := C.chart.2.1.2 a hprod
  have : gl = ((e : C.S) : l) := by rw [he, ha0]; simp
  rw [this]
  exact ExchangeNextChart.coe_localization_mem_ambientSubring C (e : C.S)

variable (p) in
def ExistsChartOfFold : Prop :=
  ForallStateContextOfSubfield.{u} p fun Ω _ _ w κ₀ K₀ n r₀ d₀ ψ => ∀ (σ : ThickUniformizationState p w κ₀ K₀ (n + 1) r₀ d₀ ψ) (j : ℕ) (a : Ω)
    (rc : StepRecord p w σ.toUniformizationState), StepHypotheses σ j a rc → HasNextFieldInvariants σ.toUniformizationState rc → rc.fold = true →
    ∃ ch : CoordinateChart p w (nextGround σ.toUniformizationState rc) (nextField σ.toUniformizationState rc), IsNextChart σ.toUniformizationState rc ch

variable (p) in
theorem existsChart_of_existsChartOfFold (hN : ExistsChartOverAlgebraWithMonomials.{u} p) (hB : ExistsChartOfFold.{u} p) : ExistsChart.{u} p := by
  intro Ω _ _ _ w hc κ₀ K₀ n r₀ d₀ ψ hψ hEL hK σ j a rc hH hFC
  cases hf : rc.fold with
  | true => exact hB Ω w hc κ₀ K₀ n r₀ d₀ ψ hψ hEL hK σ j a rc hH hFC hf
  | false =>
  classical
  obtain ⟨-, -, -, -, -, -, -, -, -, hζ, -, -, -, -, -, -, -, -, -, -, htv1, hff1, -, -, -, hl1, S1, hS1, -, -, hnf, -⟩ :=
    hH.2.2.1.1
  obtain ⟨hc2l, hwζ⟩ := hnf hf
  have hk := nextGround_eq_of_not_folded σ.toUniformizationState rc hf
  have hff : ThickLocalUniformization.IsFFinite (nextGround σ.toUniformizationState rc) p := by rw [hk]; exact hff1
  obtain ⟨f1, f2, f3, -⟩ := hFC
  have htr : Algebra.trdeg (nextGround σ.toUniformizationState rc) (nextField σ.toUniformizationState rc) = (n : Cardinal) := by
    rw [Nat.cast_succ] at f3; exact Cardinal.add_one_inj.1 f3
  have hEliminationRestricted := hEL (nextGround σ.toUniformizationState rc) hff (nextField σ.toUniformizationState rc) (Desingularization.restrict w (nextField σ.toUniformizationState rc)) f1 f2 htr
  have hlset := coe_nextField_eq_of_not_folded σ.toUniformizationState rc hf hl1
  obtain ⟨s, hs⟩ := S1.fg
  let t : Finset Ω := s.image (fun z : rc.l1 => (z : Ω))
  let A : Subalgebra (nextGround σ.toUniformizationState rc) Ω := Algebra.adjoin (nextGround σ.toUniformizationState rc) (t : Set Ω)
  have hAB : (A : Set Ω) = ((S1.B.map rc.l1.val : Subalgebra rc.κ1 Ω) : Set Ω) := by
    have e1 : (S1.B.map rc.l1.val : Subalgebra rc.κ1 Ω) = Algebra.adjoin rc.κ1 (t : Set Ω) := by
      rw [← hs, ← Algebra.adjoin_image]
      congr 1
      simp [t]
    rw [e1, coe_algebraAdjoin_eq_closure_union, coe_algebraAdjoin_eq_closure_union, hk]
  have hAr : ∀ x ∈ A, x ∈ S1.ambientSubring := fun x hx => ExchangeNextChart.mem_ambientSubring_of_mem_base S1 (show x ∈ (S1.B.map rc.l1.val : Set Ω) from hAB ▸ hx)
  have hAl : ∀ x ∈ A, x ∈ nextField σ.toUniformizationState rc ∧ w x ≤ 1 := fun x hx => by
    refine ⟨?_, ExchangeNextChart.valuation_le_one_of_mem_ambientSubring S1 (hAr x hx)⟩
    show x ∈ ((nextField σ.toUniformizationState rc : IntermediateField _ Ω) : Set Ω)
    rw [hlset]; exact mem_of_mem_ambientSubring S1 (hAr x hx)
  have hBA : ∀ g ∈ S1.B, ((g : rc.l1) : Ω) ∈ A := fun g hg => by
    show ((g : rc.l1) : Ω) ∈ (A : Set Ω)
    rw [hAB]; exact Subalgebra.mem_map.2 ⟨g, hg, rfl⟩
  have hFrac : ∀ f ∈ nextField σ.toUniformizationState rc, ∃ a ∈ A, ∃ b ∈ A, f = a / b := by
    intro f hf'
    have hfl : f ∈ rc.l1 := by
      have : f ∈ ((nextField σ.toUniformizationState rc : IntermediateField _ Ω) : Set Ω) := hf'
      rw [hlset] at this; exact this
    obtain ⟨hreg, -, hfr, -⟩ := S1.regm
    obtain ⟨x, y, hy, hxy⟩ := IsFractionRing.div_surjective (A := S1.S) (⟨f, hfl⟩ : rc.l1)
    obtain ⟨g, hg, h, hh, hh1, hxgh⟩ := (S1.loc x).1 x.2
    obtain ⟨g', hg', h', hh', hh1', hygh⟩ := (S1.loc y).1 y.2
    have hy0 : (y : rc.l1) ≠ 0 := by
      intro h0
      have : y = 0 := Subtype.ext h0
      exact nonZeroDivisors.ne_zero hy this
    have hh0 : (h : rc.l1) ≠ 0 := by
      intro h0; rw [h0, map_zero] at hh1; exact zero_ne_one hh1
    have hh0' : (h' : rc.l1) ≠ 0 := by
      intro h0; rw [h0, map_zero] at hh1'; exact zero_ne_one hh1'
    have hg0' : (g' : rc.l1) ≠ 0 := by
      intro h0; apply hy0; rw [hygh, h0, zero_div]
    refine ⟨((g * h' : rc.l1) : Ω), hBA _ (S1.B.mul_mem hg hh'), ((h * g' : rc.l1) : Ω), hBA _ (S1.B.mul_mem hh hg'), ?_⟩
    have e : (⟨f, hfl⟩ : rc.l1) = (g * h') / (h * g') := by
      rw [← hxy]
      show (x : rc.l1) / (y : rc.l1) = _
      rw [hxgh, hygh]
      field_simp
    have := congrArg (fun z : rc.l1 => (z : Ω)) e
    simpa using this
  let Ψ : Finset Ω := (Finset.univ.image fun i => S1.boundary p w i) ∪
      (Finset.univ.image fun i => ((S1.y i : S1.S) : Ω)) ∪ (if rc.c2 = 0 then ∅ else {rc.c2})
  have inl : ∀ g, g ∈ rc.l1 → g ∈ nextField σ.toUniformizationState rc := fun g hg => by
    show g ∈ ((nextField σ.toUniformizationState rc : IntermediateField _ Ω) : Set Ω)
    rw [hlset]; exact hg
  have hΨ : ∀ g ∈ Ψ, g ∈ nextField σ.toUniformizationState rc ∧ g ≠ 0 := by
    intro g hg
    simp only [Ψ, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hg
    rcases hg with (⟨i, rfl⟩ | ⟨i, rfl⟩) | hg
    · refine ⟨inl _ (mem_of_mem_ambientSubring S1 (ExchangeNextChart.coe_localization_mem_ambientSubring S1 (S1.x i))), ?_⟩
      have hx := S1.chart.2.1.1 i
      exact fun h => hx (Subtype.ext h)
    · exact ⟨inl _ (mem_of_mem_ambientSubring S1 (ExchangeNextChart.coe_localization_mem_ambientSubring S1 (S1.y i))), ExchangeNextChart.chartParametersNeZero Ω w rc.κ1 rc.l1 S1 i⟩
    · by_cases h0 : rc.c2 = 0
      · rw [if_pos h0] at hg; exact absurd hg (Finset.notMem_empty _)
      · rw [if_neg h0, Finset.mem_singleton] at hg
        subst hg
        exact ⟨inl _ hc2l, h0⟩
  obtain ⟨C, hDen, hAC, hMono⟩ := hN Ω w (nextGround σ.toUniformizationState rc) (nextField σ.toUniformizationState rc) hff f1 f2 hEliminationRestricted
    A Ψ ⟨t, rfl⟩ hAl hFrac hΨ
  have hwc2 : w rc.c2 = 1 := by
    have : w (rc.ζ - (rc.ζ - rc.c2)) = w rc.ζ := by
      apply Valuation.map_sub_eq_of_lt_left
      rw [hζ]; exact hwζ
    rw [sub_sub_cancel] at this
    rw [this, hζ]
  refine ⟨C, fun _ S1' hS1' => ?_, fun h => absurd (hf.symm.trans h) Bool.false_ne_true⟩
  have hSS : S1' = S1 := Option.some.inj (hS1'.symm.trans hS1)
  subst hSS
  have hmc2 : rc.c2 ≠ 0 → IsMonomialInChart p w C rc.c2 := fun h0 => hMono _ (by simp [Ψ, h0])
  refine ⟨?_, ?_, ExchangeNextChart.baseLeMonomialFractionRing_of_subset_closure C (fun x hx => Subring.subset_closure (hAB ▸ hx)) hDen,
    fun i => hMono _ (by simp [Ψ]), fun i => hMono _ (by simp [Ψ]), hmc2⟩
  · by_cases h0 : rc.c2 = 0
    · rw [h0]; exact C.ambientSubring.zero_mem
    · exact mem_ambientSubring_of_isMonomialInChart C (hmc2 h0) hwc2
  · intro g hg
    obtain ⟨X, hX, Z, hZ, hZ1, hgZ⟩ := ExchangeNextChart.exists_mul_eq_of_mem_ambientSubring S1' hg
    have hXA : X ∈ A := by
      show X ∈ (A : Set Ω); rw [hAB]; exact hX
    have hZA : Z ∈ A := by
      show Z ∈ (A : Set Ω); rw [hAB]; exact hZ
    have hZ0 : Z ≠ 0 := by intro h0; rw [h0, map_zero] at hZ1; exact zero_ne_one hZ1
    have : g = X * Z⁻¹ := by rw [← hgZ]; field_simp
    show g ∈ C.ambientSubring
    rw [this]
    exact mul_mem (hAC _ hXA) (ExchangeNextChart.inv_mem_ambientSubring C (hAC _ hZA) hZ1)

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.NextChart

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.NextChart

variable {p : ℕ} [Fact p.Prime]

variable (p) in
def TwistInjective : Prop :=
  ForallStateContextOfSubfield.{u} p fun Ω _ _ w κ₀ K₀ n r₀ d₀ ψ => ∀ (σ : ThickUniformizationState p w κ₀ K₀ (n + 1) r₀ d₀ ψ) (j : ℕ) (a : Ω)
    (rc : StepRecord p w σ.toUniformizationState), StepHypotheses σ j a rc → HasNextFieldInvariants σ.toUniformizationState rc → rc.fold = true →
    ∀ S1p : CoordinateChart p w rc.κ1 rc.l1, rc.S1p = some S1p → Set.InjOn rc.sig1 (S1p.ambientSubring : Set Ω)

variable (p) in
theorem existsChartOfFold_of_twistInjective (hN : ExistsChartOverAlgebraWithMonomials.{u} p) (hI : TwistInjective.{u} p) : ExistsChartOfFold.{u} p := by
  intro Ω _ _ _ w hc κ₀ K₀ n r₀ d₀ ψ hψ hEL hK σ j a rc hH hFC hf
  classical
  have hInj := hI Ω w hc κ₀ K₀ n r₀ d₀ ψ hψ hEL hK σ j a rc hH hFC hf
  obtain ⟨ι, ρ', hρ', hι, htv, hff⟩ := exists_ringEquiv_nextGround_close σ j a rc hH.2.2 (nextGroundProperties_of_monomialCaseListConditions σ j a rc hH.2.2)
  obtain ⟨-, -, -, -, -, -, -, -, -, hζ, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, S1, hS1, -, -, -, hfd⟩ :=
    hH.2.2.1.1
  obtain ⟨S1p, hS1p, -, -, -, -, -, -, -, -, r9, -, r11, r12, r13, hmul, hs1, -, r17, -⟩ := hfd hf
  have hInj1 := hInj S1p hS1p
  have hk := nextGround_eq_fieldRange_of_folded σ.toUniformizationState rc hf S1p hmul hs1
  let sK := twistOnGround rc.κ1 S1p.ambientSubring rc.sig1 (fun g hg => ground_mem_ambientSubring S1p ⟨g, hg⟩) hmul hs1
  obtain ⟨f1, f2, f3, -⟩ := hFC
  have htr : Algebra.trdeg (nextGround σ.toUniformizationState rc) (nextField σ.toUniformizationState rc) = (n : Cardinal) := by
    rw [Nat.cast_succ] at f3; exact Cardinal.add_one_inj.1 f3
  have hEliminationRestricted := hEL (nextGround σ.toUniformizationState rc) hff (nextField σ.toUniformizationState rc) (Desingularization.restrict w (nextField σ.toUniformizationState rc)) f1 f2 htr
  have hcl : ∀ g ∈ S1p.ambientSubring, w (rc.sig1 g - g) ≤ w rc.δ1 := fun g hg => valuation_sub_le_of_isHasseDerivationAlong S1p r9 rc.sig1 r17 r13 hg
  have sle : ∀ g ∈ S1p.ambientSubring, w (rc.sig1 g) ≤ 1 := fun g hg => by
    have e : rc.sig1 g = (rc.sig1 g - g) + g := by ring
    rw [e]
    exact (w.map_add _ _).trans (max_le ((hcl g hg).trans r17.le) (ExchangeNextChart.valuation_le_one_of_mem_ambientSubring S1p hg))
  have sone : ∀ g ∈ S1p.ambientSubring, w g = 1 → w (rc.sig1 g) = 1 := fun g hg h1 => by
    rw [← h1]
    apply Valuation.map_eq_of_sub_lt
    rw [h1]; exact lt_of_le_of_lt (hcl g hg) r17
  have sig0 : rc.sig1 0 = 0 := by
    have := (hmul 0 S1p.ambientSubring.zero_mem 0 S1p.ambientSubring.zero_mem).2
    simpa using this
  have signeg : ∀ x ∈ S1p.ambientSubring, rc.sig1 (-x) = -rc.sig1 x := fun x hx => by
    have := (hmul x hx (-x) (S1p.ambientSubring.neg_mem hx)).2
    rw [add_neg_cancel, sig0] at this
    exact eq_neg_of_add_eq_zero_right this.symm
  have hgl : ∀ g ∈ S1p.ambientSubring, rc.sig1 g ∈ nextField σ.toUniformizationState rc := fun g hg => by
    apply IntermediateField.subset_adjoin
    show rc.sig1 g ∈ nextFieldGenerators σ.toUniformizationState rc
    rw [nextFieldGenerators, if_pos hf, hS1p]
    exact Or.inl ⟨g, hg, rfl⟩
  have hζl : rc.ζ ∈ nextField σ.toUniformizationState rc := by
    apply IntermediateField.subset_adjoin
    show rc.ζ ∈ nextFieldGenerators σ.toUniformizationState rc
    rw [nextFieldGenerators, if_pos hf]
    exact Or.inr rfl
  obtain ⟨s, hs⟩ := S1p.fg
  let t : Finset Ω := s.image (fun z : rc.l1 => rc.sig1 (z : Ω)) ∪ {rc.ζ}
  let A : Subalgebra (nextGround σ.toUniformizationState rc) Ω := Algebra.adjoin (nextGround σ.toUniformizationState rc) (t : Set Ω)
  have hsB : ∀ z ∈ s, (z : Ω) ∈ S1p.ambientSubring := fun z hz =>
    ExchangeNextChart.mem_ambientSubring_of_mem_base S1p (Subalgebra.mem_map.2 ⟨z, hs ▸ Algebra.subset_adjoin hz, rfl⟩)
  let T : Subring Ω :=
    { carrier := {x | x ∈ S1p.ambientSubring ∧ rc.sig1 x ∈ A}
      mul_mem' := fun {x y} hx hy => ⟨S1p.ambientSubring.mul_mem hx.1 hy.1, by
        rw [(hmul x hx.1 y hy.1).1]; exact A.mul_mem hx.2 hy.2⟩
      one_mem' := ⟨S1p.ambientSubring.one_mem, by rw [hs1]; exact A.one_mem⟩
      add_mem' := fun {x y} hx hy => ⟨S1p.ambientSubring.add_mem hx.1 hy.1, by
        rw [(hmul x hx.1 y hy.1).2]; exact A.add_mem hx.2 hy.2⟩
      zero_mem' := ⟨S1p.ambientSubring.zero_mem, by rw [sig0]; exact A.zero_mem⟩
      neg_mem' := fun {x} hx => ⟨S1p.ambientSubring.neg_mem hx.1, by rw [signeg x hx.1]; exact A.neg_mem hx.2⟩ }
  have hBset : ((S1p.B.map rc.l1.val : Subalgebra rc.κ1 Ω) : Set Ω) =
      (Subring.closure ((rc.κ1 : Set Ω) ∪ rc.l1.val '' (s : Set rc.l1)) : Set Ω) := by
    rw [← hs, ← Algebra.adjoin_image, coe_algebraAdjoin_eq_closure_union]
  have hBT : ∀ x ∈ (S1p.B.map rc.l1.val : Subalgebra rc.κ1 Ω), x ∈ T := by
    intro x hx
    have hx' : x ∈ (Subring.closure ((rc.κ1 : Set Ω) ∪ rc.l1.val '' (s : Set rc.l1)) : Set Ω) := by
      rw [← hBset]; exact hx
    refine (Subring.closure_le.2 ?_) hx'
    rintro y (hy | ⟨z, hz, rfl⟩)
    · refine ⟨ground_mem_ambientSubring S1p ⟨y, hy⟩, ?_⟩
      apply A.algebraMap_mem' ⟨rc.sig1 y, ?_⟩
      rw [hk]; exact ⟨⟨y, hy⟩, rfl⟩
    · refine ⟨hsB z hz, Algebra.subset_adjoin ?_⟩
      simp only [t, Finset.coe_union, Finset.coe_image, Finset.coe_singleton]
      exact Or.inl ⟨z, hz, rfl⟩
  have hfrac : ∀ g ∈ S1p.ambientSubring, ∃ X ∈ A, ∃ Z ∈ A, w Z = 1 ∧ rc.sig1 g = X / Z := by
    intro g hg
    obtain ⟨X, hX, Z, hZ, hZ1, hgZ⟩ := ExchangeNextChart.exists_mul_eq_of_mem_ambientSubring S1p hg
    have hZr := ExchangeNextChart.mem_ambientSubring_of_mem_base S1p hZ
    have hsZ := sone Z hZr hZ1
    have hZ0 : rc.sig1 Z ≠ 0 := by intro h0; rw [h0, map_zero] at hsZ; exact zero_ne_one hsZ
    refine ⟨rc.sig1 X, (hBT X hX).2, rc.sig1 Z, (hBT Z hZ).2, hsZ, ?_⟩
    rw [← hgZ, (hmul g hg Z hZr).1]
    field_simp
  have hζA : rc.ζ ∈ A := Algebra.subset_adjoin (by simp [t])
  have hAl : ∀ x ∈ A, x ∈ nextField σ.toUniformizationState rc ∧ w x ≤ 1 := by
    let SV : Subalgebra (nextGround σ.toUniformizationState rc) Ω :=
      (nextField σ.toUniformizationState rc).toSubalgebra ⊓ ExchangeNextChart.valuationSubalgebra (nextGround σ.toUniformizationState rc) htv
    have hts : (t : Set Ω) ⊆ (SV : Set Ω) := by
      intro x hx
      simp only [t, Finset.coe_union, Finset.coe_image, Finset.coe_singleton] at hx
      rcases hx with ⟨z, hz, rfl⟩ | hx
      · exact ⟨hgl _ (hsB z hz), sle _ (hsB z hz)⟩
      · rw [Set.mem_singleton_iff] at hx; subst hx
        exact ⟨hζl, hζ.le⟩
    intro x hx
    exact Algebra.mem_inf.1 ((Algebra.adjoin_le (S := SV) hts) hx)
  have hFrac : ∀ f ∈ nextField σ.toUniformizationState rc, ∃ a ∈ A, ∃ b ∈ A, f = a / b := by
    intro f hf'
    have hle : nextField σ.toUniformizationState rc ≤ IntermediateField.adjoin (nextGround σ.toUniformizationState rc) (t : Set Ω) := by
      have hAle := IntermediateField.algebra_adjoin_le_adjoin (nextGround σ.toUniformizationState rc) (t : Set Ω)
      refine IntermediateField.adjoin_le_iff.2 ?_
      intro x hx
      rw [nextFieldGenerators, if_pos hf, hS1p] at hx
      rcases hx with ⟨g, hg, rfl⟩ | hx
      · obtain ⟨X, hX, Z, hZ, -, he⟩ := hfrac g hg
        rw [he]; exact div_mem (hAle hX) (hAle hZ)
      · rw [Set.mem_singleton_iff] at hx; subst hx; exact hAle hζA
    exact IntermediateField.mem_adjoin_iff_div.1 (hle hf')
  let Ψ : Finset Ω := (Finset.univ.image fun i => rc.sig1 (S1p.boundary p w i)) ∪
      (Finset.univ.image fun i => rc.sig1 ((S1p.y i : S1p.S) : Ω)) ∪ {rc.sig1 rc.h1}
  have sne : ∀ g ∈ S1p.ambientSubring, g ≠ 0 → rc.sig1 g ≠ 0 := fun g hg h0 h =>
    h0 (hInj1 hg S1p.ambientSubring.zero_mem (h.trans sig0.symm))
  have hΨ : ∀ g ∈ Ψ, g ∈ nextField σ.toUniformizationState rc ∧ g ≠ 0 := by
    intro g hg
    simp only [Ψ, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton] at hg
    rcases hg with (⟨i, rfl⟩ | ⟨i, rfl⟩) | rfl
    · refine ⟨hgl _ (ExchangeNextChart.coe_localization_mem_ambientSubring S1p (S1p.x i)), sne _ (ExchangeNextChart.coe_localization_mem_ambientSubring S1p (S1p.x i)) ?_⟩
      have hx := S1p.chart.2.1.1 i
      exact fun h => hx (Subtype.ext h)
    · exact ⟨hgl _ (ExchangeNextChart.coe_localization_mem_ambientSubring S1p (S1p.y i)),
        sne _ (ExchangeNextChart.coe_localization_mem_ambientSubring S1p (S1p.y i)) (ExchangeNextChart.chartParametersNeZero Ω w rc.κ1 rc.l1 S1p i)⟩
    · refine ⟨hgl _ r11, sne _ r11 ?_⟩
      intro h0
      rw [h0, map_zero] at r12; exact zero_ne_one r12
  obtain ⟨C, hDen, hAC, hMono⟩ := hN Ω w (nextGround σ.toUniformizationState rc) (nextField σ.toUniformizationState rc) hff f1 f2 hEliminationRestricted
    A Ψ ⟨t, rfl⟩ hAl hFrac hΨ
  refine ⟨C, fun h => absurd (h.symm.trans hf) Bool.false_ne_true, fun _ S1p' hS1p' => ?_⟩
  have hSS : S1p' = S1p := Option.some.inj (hS1p'.symm.trans hS1p)
  subst hSS
  refine ⟨?_, hAC _ hζA, ExchangeNextChart.baseLeMonomialFractionRing_of_subset_closure C ?_ hDen, fun i => hMono _ (by simp [Ψ]),
    fun i => hMono _ (by simp [Ψ]), hMono _ (by simp [Ψ])⟩
  · rintro _ ⟨g, hg, rfl⟩
    obtain ⟨X, hX, Z, hZ, hZ1, he⟩ := hfrac g hg
    show rc.sig1 g ∈ C.ambientSubring
    rw [he, div_eq_mul_inv]
    exact mul_mem (hAC _ hX) (ExchangeNextChart.inv_mem_ambientSubring C (hAC _ hZ) hZ1)
  · intro x hx
    have hx' : x ∈ (Subring.closure ((nextGround σ.toUniformizationState rc : Set Ω) ∪ (t : Set Ω)) : Set Ω) := by
      rw [← coe_algebraAdjoin_eq_closure_union]; exact hx
    refine (Subring.closure_mono ?_) hx'
    rintro y (hy | hy)
    · have hy' : y ∈ sK.fieldRange := hk ▸ hy
      obtain ⟨g, rfl⟩ := hy'
      refine Or.inl ⟨(g : Ω), ?_, rfl⟩
      exact Subalgebra.mem_map.2 ⟨algebraMap rc.κ1 rc.l1 g, Subalgebra.algebraMap_mem S1p'.B g, rfl⟩
    · simp only [t, Finset.coe_union, Finset.coe_image, Finset.coe_singleton] at hy
      rcases hy with ⟨z, hz, rfl⟩ | hy
      · exact Or.inl ⟨(z : Ω), Subalgebra.mem_map.2 ⟨z, hs ▸ Algebra.subset_adjoin hz, rfl⟩, rfl⟩
      · exact Or.inr hy

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.NextChart
