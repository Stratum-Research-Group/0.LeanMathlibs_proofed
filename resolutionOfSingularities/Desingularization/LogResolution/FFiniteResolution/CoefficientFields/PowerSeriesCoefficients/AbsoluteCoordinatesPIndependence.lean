import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ExchangeFieldConditions
import Desingularization.LogResolution.AbhyankarInequality.AbhyankarInequality
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.GaussNormOfRoots
open scoped NNReal IntermediateField
open Polynomial

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AbsoluteCoordinatePBasis

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.PMonomialSpan

variable {p : ℕ} [hp : Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p]

theorem closure_range_eq_range {R : Subring Ω} (φ : R →+* Ω) : Subring.closure (Set.range φ) = φ.range := by
  rw [← RingHom.coe_range]; exact Subring.closure_eq _

theorem map_pMonomial {R : Subring Ω} (φ : R →+* Ω) {N : ℕ} (t : Fin N → R) (I : Fin N → Fin p) :
    φ (PBasisAndFrobeniusFiniteness.pMonomial p t I) = pMonomial (p := p) (fun i => φ (t i)) I := by
  simp [pMonomial, PBasisAndFrobeniusFiniteness.pMonomial, map_prod, map_pow]

theorem coe_pMonomial {R : Subring Ω} {N : ℕ} (t : Fin N → R) (I : Fin N → Fin p) :
    ((PBasisAndFrobeniusFiniteness.pMonomial p t I : R) : Ω) = PBasisAndFrobeniusFiniteness.pMonomial p (fun i => (t i : Ω)) I := by
  simp [PBasisAndFrobeniusFiniteness.pMonomial]

theorem mem_span_pMonomial_map_of_pSpansWithin (R : Subring Ω) (φ : R →+* Ω) {N : ℕ} (t : Fin N → R)
    (hS : PBasisAndFrobeniusFiniteness.PSpansWithin p (R : Set Ω) (fun i => (t i : Ω))) :
    ∀ f ∈ Subfield.closure (Set.range φ), f ∈ Submodule.span (frobeniusImage p (Subfield.closure (Set.range φ)))
      (Set.range (pMonomial (p := p) (fun i => φ (t i)))) := by
  intro f hf
  rw [Subfield.mem_closure_iff, closure_range_eq_range] at hf
  obtain ⟨y, ⟨gy, rfl⟩, z, ⟨gz, rfl⟩, rfl⟩ := hf
  by_cases hz0 : φ gz = 0
  · rw [hz0, div_zero]; exact Submodule.zero_mem _
  obtain ⟨a, haR, ha⟩ := hS ((gy * gz ^ (p - 1) : R) : Ω) (gy * gz ^ (p - 1)).2
  let b : (Fin N → Fin p) → R := fun I => ⟨a I, haR I⟩
  have hR : gy * gz ^ (p - 1) = ∑ I, PBasisAndFrobeniusFiniteness.pMonomial p t I * b I ^ p := by
    apply Subtype.ext
    rw [ha]; push_cast [b]; simp [coe_pMonomial]
  have hφ : φ gy * φ gz ^ (p - 1) = ∑ I, pMonomial (p := p) (fun i => φ (t i)) I * φ (b I) ^ p := by
    have := congrArg φ hR
    simpa [map_sum, map_mul, map_pow, map_pMonomial] using this
  have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.out.one_lt.le
  have key : φ gy / φ gz = ∑ I, (φ (b I) / φ gz) ^ p * pMonomial (p := p) (fun i => φ (t i)) I := by
    have hzp : φ gz ^ p ≠ 0 := pow_ne_zero _ hz0
    rw [eq_comm, ← sub_eq_zero]
    have : (∑ I, (φ (b I) / φ gz) ^ p * pMonomial (p := p) (fun i => φ (t i)) I) =
        (∑ I, pMonomial (p := p) (fun i => φ (t i)) I * φ (b I) ^ p) / φ gz ^ p := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun I _ => ?_; rw [div_pow]; ring
    have hpow : φ gz ^ p = φ gz * φ gz ^ (p - 1) := by
      conv_lhs => rw [← hp1]
      exact pow_succ' _ _
    rw [this, ← hφ, hpow, mul_div_mul_right _ _ (pow_ne_zero _ hz0), sub_self]
  rw [key]
  refine Submodule.sum_mem _ fun I _ => ?_
  have hc : (φ (b I) / φ gz) ^ p ∈ frobeniusImage p (Subfield.closure (Set.range φ)) :=
    pow_mem_frobeniusImage (div_mem (Subfield.subset_closure ⟨_, rfl⟩) (Subfield.subset_closure ⟨_, rfl⟩))
  have := Submodule.smul_mem (Submodule.span (frobeniusImage p (Subfield.closure (Set.range φ)))
      (Set.range (pMonomial (p := p) (fun i => φ (t i))))) (⟨_, hc⟩ : frobeniusImage p (Subfield.closure (Set.range φ)))
    (Submodule.subset_span ⟨I, rfl⟩)
  simpa [subfield_smul_eq_mul] using this

theorem injective_of_linearIndependent_pMonomial (w : Valuation Ω ℝ≥0) (R : Subring Ω) (hw : ∀ x ∈ R, w x ≤ 1) (φ : R →+* Ω) {N : ℕ}
    (t : Fin N → R) (hS : PBasisAndFrobeniusFiniteness.PSpansWithin p (R : Set Ω) (fun i => (t i : Ω)))
    (hind : LinearIndependent (frobeniusImage p (Subfield.closure (Set.range φ))) (pMonomial (p := p) (fun i => φ (t i))))
    (c : ℝ≥0) (hc : c < 1) (hE : ∀ g : R, w (φ g - g) ≤ c) : Function.Injective φ := by
  rw [injective_iff_map_eq_zero]
  have hc1 : c ≤ 1 := hc.le
  have claim : ∀ k : ℕ, ∀ g : R, φ g = 0 → w (g : Ω) ≤ c ^ (k + 1) := by
    intro k
    induction k with
    | zero =>
      intro g hg
      have := hE g
      rw [hg, zero_sub, Valuation.map_neg] at this
      simpa using this
    | succ k ih =>
      intro g hg
      obtain ⟨a, haR, ha⟩ := hS (g : Ω) g.2
      let b : (Fin N → Fin p) → R := fun I => ⟨a I, haR I⟩
      have hR : g = ∑ I, PBasisAndFrobeniusFiniteness.pMonomial p t I * b I ^ p := by
        apply Subtype.ext
        rw [ha]; push_cast [b]; simp [coe_pMonomial]
      have hφ : ∑ I, φ (b I) ^ p * pMonomial (p := p) (fun i => φ (t i)) I = 0 := by
        have := congrArg φ hR
        rw [hg] at this
        rw [this]
        simp [map_sum, map_mul, map_pow, map_pMonomial, mul_comm]
      have hb0 : ∀ I, φ (b I) = 0 := by
        intro I
        rw [Fintype.linearIndependent_iff] at hind
        have hmem : ∀ I, φ (b I) ^ p ∈ frobeniusImage p (Subfield.closure (Set.range φ)) := fun I =>
          pow_mem_frobeniusImage (Subfield.subset_closure ⟨_, rfl⟩)
        have := hind (fun I => ⟨_, hmem I⟩) (by
          simp only [subfield_smul_eq_mul]
          exact hφ)
        have h2 := congrArg Subtype.val (this I)
        simp only [ZeroMemClass.coe_zero] at h2
        exact pow_eq_zero_iff hp.out.ne_zero |>.1 h2
      rw [hR]
      push_cast
      refine Valuation.map_sum_le w fun I _ => ?_
      rw [Valuation.map_mul, Valuation.map_pow]
      have h1 : w ((PBasisAndFrobeniusFiniteness.pMonomial p t I : R) : Ω) ≤ 1 := hw _ (PBasisAndFrobeniusFiniteness.pMonomial p t I).2
      have h2 : w (b I : Ω) ^ p ≤ c ^ (k + 1 + 1) := by
        calc w (b I : Ω) ^ p ≤ (c ^ (k + 1)) ^ p := pow_le_pow_left₀ (by positivity) (ih (b I) (hb0 I)) _
          _ = c ^ ((k + 1) * p) := by rw [← pow_mul]
          _ ≤ c ^ (k + 1 + 1) := pow_le_pow_of_le_one (by positivity) hc1 (by nlinarith [hp.out.two_le])
      calc w ((PBasisAndFrobeniusFiniteness.pMonomial p t I : R) : Ω) * w (b I : Ω) ^ p ≤ 1 * c ^ (k + 1 + 1) := mul_le_mul' h1 h2
        _ = _ := one_mul _
  intro g hg
  by_contra hne
  have hpos : 0 < w (g : Ω) := (Valuation.pos_iff w).2 (by
    intro h; exact hne (Subtype.ext h))
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hpos hc
  have := claim k g hg
  have : c ^ (k + 1) ≤ c ^ k := pow_le_pow_of_le_one (by positivity) hc1 (Nat.le_succ k)
  exact absurd (lt_of_le_of_lt (this.trans' (claim k g hg)) hk) (lt_irrefl _)

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AbsoluteCoordinatePBasis

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AbsoluteCoordinatePBasis

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeNextChart Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.PMonomialSpan Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeFieldConditions

variable {p : ℕ} [hp : Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}

theorem hasPDegree_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) {n : ℕ}
    (h : PBasisAndFrobeniusFiniteness.HasPDegree p R n) : PBasisAndFrobeniusFiniteness.HasPDegree p S n := by
  obtain ⟨t, ht⟩ := h
  have key : ∀ a : (Fin n → Fin p) → R,
      e (∑ I, PBasisAndFrobeniusFiniteness.pMonomial p t I * a I ^ p) = ∑ I, PBasisAndFrobeniusFiniteness.pMonomial p (e ∘ t) I * e (a I) ^ p := by
    intro a; simp [PBasisAndFrobeniusFiniteness.pMonomial]
  refine ⟨e ∘ t, fun f => ?_⟩
  obtain ⟨a, ha, hu⟩ := ht (e.symm f)
  refine ⟨fun I => e (a I), by show f = _; rw [← key, ← ha, e.apply_symm_apply], fun b hb => ?_⟩
  have := hu (fun I => e.symm (b I)) (e.injective (by rw [key]; simpa using hb))
  funext I; rw [← this]; simp

theorem absoluteCoords_mem_ambientSubring {κ : Subfield Ω} {l : IntermediateField κ Ω} (S : CoordinateChart p w κ l)
    (i : Fin (Desingularization.rationalRank (Desingularization.restrict w l) + S.c + S.s)) : S.absoluteCoords p w i ∈ S.ambientSubring := by
  refine Fin.addCases (fun i => ?_) (fun k => ?_) i
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) i
    · simp only [CoordinateChart.absoluteCoords, Fin.append_left, CoordinateChart.boundary]; exact coe_localization_mem_ambientSubring S _
    · simp only [CoordinateChart.absoluteCoords, Fin.append_left, Fin.append_right]; exact coe_localization_mem_ambientSubring S _
  · simp only [CoordinateChart.absoluteCoords, Fin.append_right]; exact coe_localization_mem_ambientSubring S _

theorem linearIndependent_pMonomial_absoluteCoords {κ : Subfield Ω} {l : IntermediateField κ Ω} (S : CoordinateChart p w κ l)
    (hCP : IsCoordPBasis p w S) :
    LinearIndependent (frobeniusImage p l.toSubfield) (pMonomial (p := p) (S.absoluteCoords p w)) := by
  classical
  obtain ⟨_, _, hfr, _⟩ := S.regm
  rw [Fintype.linearIndependent_iff]
  intro c hc I
  have hb : ∀ J, ∃ y ∈ l.toSubfield, y ^ p = (c J : Ω) := fun J => mem_frobeniusImage.1 (c J).2
  choose b hbl hbp using hb
  let bl : (Fin (Desingularization.rationalRank (Desingularization.restrict w l) + S.c + S.s) → Fin p) → l := fun J => ⟨b J, hbl J⟩
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors S.S) Finset.univ bl
  have hd' : ∀ J, ∃ s : S.S, ((s : l) : Ω) = ((d : S.S) : l) * b J := by
    intro J
    obtain ⟨s, hs⟩ := hd J (Finset.mem_univ _)
    refine ⟨s, ?_⟩
    have := congrArg (fun x : l => (x : Ω)) hs
    simpa [Algebra.smul_def, bl] using this
  choose s hs using hd'
  set D : Ω := (((d : S.S) : l) : Ω) with hDdef
  have hD0 : D ≠ 0 := by
    intro h
    apply nonZeroDivisors.ne_zero d.2
    have h1 : ((d : S.S) : l) = 0 := Subtype.ext h
    exact Subtype.ext h1
  have hsum : ∑ J, PBasisAndFrobeniusFiniteness.pMonomial p (S.absoluteCoords p w) J * (D * b J) ^ p = 0 := by
    have h0 : ∑ J, (c J : Ω) * pMonomial (p := p) (S.absoluteCoords p w) J = 0 := by simpa [subfield_smul_eq_mul] using hc
    calc _ = D ^ p * ∑ J, (c J : Ω) * pMonomial (p := p) (S.absoluteCoords p w) J := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun J _ => ?_
            rw [← hbp J, mul_pow]; simp only [pMonomial]; ring
      _ = 0 := by rw [h0, mul_zero]
  have h0 := hCP.2 (fun J => D * b J) (fun J => by rw [← hs J]; exact coe_localization_mem_ambientSubring S _) hsum I
  have hbI : b I = 0 := (mul_eq_zero.1 h0).resolve_left hD0
  apply Subtype.ext
  rw [← hbp I, hbI, zero_pow hp.out.ne_zero]
  rfl

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AbsoluteCoordinatePBasis

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AbsoluteCoordinatePBasis

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeNextChart Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.PMonomialSpan Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeFieldConditions

variable (p : ℕ) [hp : Fact p.Prime]

set_option maxHeartbeats 800000 in
theorem fieldConditions_hold : FieldConditionsForAllStates.{u} p := by
  intro Ω _ _ _ w hΩ κ₀ K₀ n r₀ d₀ ψ hψ hMonomialChartUniformization hK σ j a rc hH
  classical
  have hC : ExchangeStepData p w σ j a rc := hH.2.2.1.1.1
  have hE : ∀ g : rc.Sp.ambientSubring, w (rc.sig g - (g : Ω)) ≤ w rc.δ₀ := hH.2.2.2.2
  have hδ := valuation_exchangeIncrement_lt_one σ j a rc hC
  have hTay : TaylorExpansionHasse σ.toUniformizationState rc := taylorExpansionHasse_of_stepHypotheses Ω w hΩ κ₀ K₀ n r₀ d₀ ψ hψ hMonomialChartUniformization hK σ j a rc hH
  have hCP := Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.chartCoordsArePBasis p Ω w σ.κ σ.l σ.ffin σ.vff rc.Sp
  let tS : Fin (Desingularization.rationalRank (Desingularization.restrict w σ.l) + rc.Sp.c + rc.Sp.s) → rc.Sp.ambientSubring :=
    fun i => ⟨rc.Sp.absoluteCoords p w i, absoluteCoords_mem_ambientSubring rc.Sp i⟩
  have hS : PBasisAndFrobeniusFiniteness.PSpansWithin p (rc.Sp.ambientSubring : Set Ω) (fun i => (tS i : Ω)) := hCP.1
  set L0 : Subfield Ω := Subfield.closure (Set.range rc.sig) with hL0
  obtain ⟨j0, hj0N, hL0p⟩ := exists_hasPDegree_le_of_span L0 (fun i => rc.sig (tS i))
    (fun i => Subfield.subset_closure ⟨_, rfl⟩) (mem_span_pMonomial_map_of_pSpansWithin rc.Sp.ambientSubring rc.sig tS hS)
  have hC' := hC
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, ha', _, _, hsig, hT1, _, _⟩ := hC'
  have hTq : shiftedCoord σ.toUniformizationState rc ^ p ^ rc.j = rc.sig ⟨_, ha'⟩ :=
    ExchangeStepMonomialClosure.valuationHasSum_unique w hT1 (hsig ⟨_, ha'⟩)
  have hT1int : IsIntegral L0 (shiftedCoord σ.toUniformizationState rc) := by
    have hmem : rc.sig ⟨_, ha'⟩ ∈ L0 := Subfield.subset_closure ⟨_, rfl⟩
    refine IsIntegral.of_pow (n := p ^ rc.j) (pow_pos hp.out.pos _) ?_
    rw [hTq]
    exact isIntegral_algebraMap (x := (⟨_, hmem⟩ : L0))
  set E : IntermediateField L0 Ω := IntermediateField.adjoin L0 {shiftedCoord σ.toUniformizationState rc} with hEdef
  haveI : FiniteDimensional L0 E := IntermediateField.adjoin.finiteDimensional hT1int
  have hL0l : L0 ≤ (imageAdjoinField σ.toUniformizationState rc).toSubfield :=
    Subfield.closure_le.2 (by rintro _ ⟨g, rfl⟩; exact substitution_mem_imageAdjoinField _ rc g)
  have hEl : E.toSubfield = (imageAdjoinField σ.toUniformizationState rc).toSubfield := by
    have hImageAdjoinEqClosure : (imageAdjoinField σ.toUniformizationState rc).toSubfield = Subfield.closure
        (Set.range (algebraMap (groundImage σ.toUniformizationState rc) Ω) ∪ (Set.range rc.sig ∪ {shiftedCoord σ.toUniformizationState rc})) := by
      unfold imageAdjoinField; exact IntermediateField.adjoin_toSubfield _ _
    have hEeq : E.toSubfield = Subfield.closure (Set.range (algebraMap L0 Ω) ∪ {shiftedCoord σ.toUniformizationState rc}) :=
      IntermediateField.adjoin_toSubfield _ _
    rw [hImageAdjoinEqClosure, hEeq]
    apply le_antisymm
    · rw [Subfield.closure_le]
      rintro x (⟨y, rfl⟩ | hx)
      · have hmono : L0 ≤ Subfield.closure
            (Set.range (algebraMap (groundImage σ.toUniformizationState rc) Ω) ∪ (Set.range rc.sig ∪ {shiftedCoord σ.toUniformizationState rc})) :=
          Subfield.closure_mono (fun z hz => Or.inr (Or.inl hz))
        exact hmono y.2
      · exact Subfield.subset_closure (Or.inr (Or.inr hx))
    · rw [Subfield.closure_le]
      have hL0E : ∀ z ∈ L0, z ∈ Subfield.closure (Set.range (algebraMap L0 Ω) ∪ {shiftedCoord σ.toUniformizationState rc}) :=
        fun z hz => Subfield.subset_closure (Or.inl ⟨⟨z, hz⟩, rfl⟩)
      rintro x (⟨y, rfl⟩ | ⟨g, rfl⟩ | hx)
      · obtain ⟨g, -, hg⟩ := (mem_groundImage_iff σ.toUniformizationState rc y).1 y.2
        have : algebraMap (groundImage σ.toUniformizationState rc) Ω y = rc.sig g := hg.symm
        rw [this]
        exact hL0E _ (Subfield.subset_closure ⟨g, rfl⟩)
      · exact hL0E _ (Subfield.subset_closure ⟨g, rfl⟩)
      · exact Subfield.subset_closure (Or.inr hx)
  haveI : CharP L0 p := L0.subtype.charP L0.subtype.injective p
  haveI : CharP E p := (algebraMap E Ω).charP (algebraMap E Ω).injective p
  have hEp : PBasisAndFrobeniusFiniteness.HasPDegree p E j0 := Desingularization.LogResolution.PBasisDegree.PDegree.hasPDegree_of_finiteDimensional p (K := L0) (M := E) j0 hL0p
  have hback : ∀ z : Ω, z ∈ (imageAdjoinField σ.toUniformizationState rc).toSubfield → z ∈ E := fun z hz => by
    rw [← hEl] at hz
    exact (IntermediateField.mem_toSubfield _ _).1 hz
  let ee : E ≃+* (imageAdjoinField σ.toUniformizationState rc).toSubfield :=
    { toFun := fun x => ⟨x, by rw [← hEl]; exact (IntermediateField.mem_toSubfield _ _).2 x.2⟩
      invFun := fun x => ⟨x, hback _ x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  have hImageAdjoinPDegree : PBasisAndFrobeniusFiniteness.HasPDegree p (imageAdjoinField σ.toUniformizationState rc).toSubfield j0 := hasPDegree_of_ringEquiv ee hEp
  have hfl : Algebra.EssFiniteType σ.κ σ.l := σ.vff.1
  obtain ⟨e, he⟩ := (Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisProperties.hasUniquePDegreeOfFrobeniusFinite p σ.κ σ.ffin).1
  obtain ⟨d, hd⟩ := Desingularization.LogResolution.Henselization.AbhyankarIndependence.exists_trdeg_eq_nat σ.l
  have hl : PBasisAndFrobeniusFiniteness.HasPDegree p σ.l (e + d) := Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisProperties.pDegreeAddTrdeg p σ.κ σ.l e d he hd
  have hFp : ∀ K0 : Subfield Ω, (K0 : Set Ω) = K₀ → PBasisAndFrobeniusFiniteness.HasPDegree p (valuationClosure w K0) (e + d + 1) := by
    intro K0 hK0
    set F := valuationClosure w K0
    have hmemF : ∀ x : Ω, (∀ ε : ℝ≥0, 0 < ε → ∃ c ∈ K₀, w (x - c) < ε) → x ∈ F := fun x hx =>
      (mem_valuationClosure w).2 fun ε hε => by
        obtain ⟨c, hc, h⟩ := hx ε hε
        exact ⟨c, by rw [← SetLike.mem_coe, hK0]; exact hc, h⟩
    have hlF : σ.l.toSubfield ≤ F := fun x hx => hmemF x fun ε hε => σ.inF x hx ε hε
    have hUF : σ.U ∈ F := hmemF _ σ.Uin
    set K : IntermediateField σ.κ Ω := σ.l ⊔ σ.κ⟮σ.U⟯
    let FI : IntermediateField σ.κ Ω := F.toIntermediateField fun x => hlF (σ.l.algebraMap_mem x)
    have hKF : K ≤ FI := sup_le (fun x hx => hlF hx) (IntermediateField.adjoin_simple_le_iff.2 hUF)
    have hFK : ∀ x ∈ F, ∀ ε : ℝ≥0, 0 < ε → ∃ g ∈ K, w (x - g) < ε := by
      intro x hx ε hε
      obtain ⟨c, hc, h1⟩ := (mem_valuationClosure w).1 hx (ε / 2) (half_pos hε)
      have hc' : c ∈ K₀ := by rw [← hK0]; exact hc
      obtain ⟨g, hg, h2⟩ := σ.dense c hc' (ε / 2) (half_pos hε)
      refine ⟨g, hg, ?_⟩
      rw [show x - g = (x - c) + (c - g) by ring]
      exact lt_of_le_of_lt (w.map_add _ _) (max_lt (h1.trans (half_lt_self hε)) (h2.trans (half_lt_self hε)))
    have hfK : Algebra.EssFiniteType σ.κ K := Desingularization.LogResolution.LocalUniformizationCharts.HenselizationInvariance.essFiniteType_sup σ.vff.1 σ.U
    have hKd : Algebra.trdeg σ.κ K = (d + 1 : ℕ) := by
      rw [Desingularization.LogResolution.LocalMonomialization.trdeg_sup_adjoin_of_transcendental σ.Utr, hd]; norm_cast
    have hKp : PBasisAndFrobeniusFiniteness.HasPDegree p K (e + (d + 1)) := Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisProperties.pDegreeAddTrdeg p σ.κ K e (d + 1) he hKd
    obtain ⟨m', hm'le, hm'⟩ := Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.pDegreeLeOfDense_of_prime p Ω w hΩ K.toSubfield F (fun x hx => hKF hx)
      (isClosedForValuation_valuationClosure w K0) (fun x hx ε hε => hFK x hx ε hε) (e + (d + 1)) hKp
    have hle := GaussNormRoots.le_of_hasPDegree_of_dense w K.toSubfield F (fun x hx => hKF hx) (fun x hx ε hε => hFK x hx ε hε)
      σ.thickU hKp hm'
    have hm : m' = e + d + 1 := by omega
    rw [← hm]; exact hm'
  have hNle : Desingularization.rationalRank (Desingularization.restrict w σ.l) + rc.Sp.c + rc.Sp.s ≤ e + d := by
    obtain ⟨t', ht'⟩ := hl
    have hsp := (linearIndependent_pMonomial_and_spans_of_isPBasis σ.l.toSubfield t' ht').2
    have hi := linearIndependent_pMonomial_absoluteCoords rc.Sp hCP
    have hmon : ∀ I, pMonomial (p := p) (rc.Sp.absoluteCoords p w) I ∈ σ.l.toSubfield := fun I =>
      prod_mem fun i _ => pow_mem (mem_of_mem_ambientSubring rc.Sp (absoluteCoords_mem_ambientSubring rc.Sp i)) _
    have hc := (card_le_of_linearIndependent_of_mem_span (frobeniusImage p σ.l.toSubfield) _ _ hi (fun I => hsp _ (hmon I))).1
    simp only [Fintype.card_fun, Fintype.card_fin] at hc
    exact (Nat.pow_le_pow_iff_right hp.out.one_lt).1 hc
  have hSuccIndexEqBound : ∀ K0 : Subfield Ω, (K0 : Set Ω) = K₀ → j0 + 1 ≤ e + d + 1 → j0 + 1 = e + d + 1 := by
    intro F hF hle
    have hD := dense_adjoin_nextCoord_of_taylorExpansionHasse σ j a rc hC hTay
    have hn := hFp F hF
    subst hF
    set L : IntermediateField (groundImage σ.toUniformizationState rc) Ω :=
      imageAdjoinField σ.toUniformizationState rc ⊔ (groundImage σ.toUniformizationState rc)⟮nextCoord σ.toUniformizationState rc⟯ with hL
    have hl : ∀ x ∈ σ.l, x ∈ valuationClosure w F := fun x hx => (mem_valuationClosure w).2 (σ.inF x hx)
    have hU : σ.U ∈ valuationClosure w F := (mem_valuationClosure w).2 σ.Uin
    have hl34 := imageAdjoinField_subset_valuationClosure hΩ F σ j a rc hC hl hU
    have hU34 := nextCoord_mem_valuationClosure hΩ F σ j a rc hC hl hU
    set C : Subfield Ω := Subfield.closure (((imageAdjoinField σ.toUniformizationState rc).toSubfield : Set Ω) ∪ {nextCoord σ.toUniformizationState rc})
      with hCdef
    have hkC : ∀ x : groundImage σ.toUniformizationState rc, algebraMap (groundImage σ.toUniformizationState rc) Ω x ∈ C := fun x =>
      Subfield.subset_closure (Or.inl (IntermediateField.algebraMap_mem _ x))
    have hLC : L ≤ C.toIntermediateField hkC :=
      sup_le (fun x hx => Subfield.subset_closure (Or.inl hx))
        (IntermediateField.adjoin_simple_le_iff.2 (Subfield.subset_closure (Or.inr rfl)))
    have hFC : ∀ x ∈ F, x ∈ valuationClosure w C := fun x hx => by
      rw [mem_valuationClosure]
      intro ε hε
      obtain ⟨b, hb, hxb⟩ := hD x hx ε hε
      exact ⟨b, hLC hb, hxb⟩
    have hdense : ThickLocalUniformization.InValuationClosure w ((valuationClosure w F : Subfield Ω) : Set Ω) (C : Set Ω) := fun x hx =>
      (mem_valuationClosure w).1 (mem_valuationClosure_trans F C hFC x hx)
    have hlF : (imageAdjoinField σ.toUniformizationState rc).toSubfield ≤ valuationClosure w F := fun x hx => hl34 x hx
    exact (Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.pDegreeEqAndTranscendentalOfDense_of_prime p Ω w hΩ (imageAdjoinField σ.toUniformizationState rc).toSubfield (valuationClosure w F) (nextCoord σ.toUniformizationState rc)
      (e + d + 1) j0 hlF hU34 (isClosedForValuation_valuationClosure w F) hdense hn hImageAdjoinPDegree hle).1
  obtain ⟨K0, hK0⟩ := hK
  have hj0 : j0 = e + d := by
    have := hSuccIndexEqBound K0 hK0 (by omega)
    omega
  have hind : LinearIndependent (frobeniusImage p L0) (pMonomial (p := p) (fun i => rc.sig (tS i))) := by
    obtain ⟨tL, htL⟩ := hL0p
    have hx := linearIndependent_pMonomial_and_spans_of_isPBasis L0 tL htL
    have hmon : ∀ I, pMonomial (p := p) (fun i => (tL i : Ω)) I ∈ L0 := fun I =>
      prod_mem fun i _ => pow_mem (tL i).2 _
    refine linearIndependent_of_card_le_of_mem_span (frobeniusImage p L0) _ _ hx.1 (fun I => mem_span_pMonomial_map_of_pSpansWithin rc.Sp.ambientSubring rc.sig tS hS _ (hmon I)) ?_
    simp only [Fintype.card_fun, Fintype.card_fin]
    exact Nat.pow_le_pow_right hp.out.pos (by omega)
  have hinj : Function.Injective rc.sig :=
    injective_of_linearIndependent_pMonomial w rc.Sp.ambientSubring (fun x hx => valuation_le_one_of_mem_ambientSubring rc.Sp hx) rc.sig tS hS hind (w rc.δ₀) hδ hE
  have hvff := isRankOneFunctionFieldValuation_of_injective σ j a rc hH.2.2.1.1 hH.2.2.1.2 hE hinj
  haveI : Algebra.EssFiniteType (groundImage σ.toUniformizationState rc) (imageAdjoinField σ.toUniformizationState rc) := hvff.1
  haveI : CharP (groundImage σ.toUniformizationState rc) p :=
    (groundImage σ.toUniformizationState rc).subtype.charP (groundImage σ.toUniformizationState rc).subtype.injective p
  haveI : CharP (imageAdjoinField σ.toUniformizationState rc) p :=
    (algebraMap (imageAdjoinField σ.toUniformizationState rc) Ω).charP (algebraMap (imageAdjoinField σ.toUniformizationState rc) Ω).injective p
  have hke : PBasisAndFrobeniusFiniteness.HasPDegree p (groundImage σ.toUniformizationState rc) e :=
    hasPDegree_of_ringEquiv (groundHom σ.toUniformizationState rc).rangeRestrictFieldEquiv he
  obtain ⟨d', hd'⟩ := Desingularization.LogResolution.Henselization.AbhyankarIndependence.exists_trdeg_eq_nat (imageAdjoinField σ.toUniformizationState rc)
  have h1 : PBasisAndFrobeniusFiniteness.HasPDegree p (imageAdjoinField σ.toUniformizationState rc) (e + d') :=
    Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisProperties.pDegreeAddTrdeg p _ _ e d' hke hd'
  have h2 : PBasisAndFrobeniusFiniteness.HasPDegree p (imageAdjoinField σ.toUniformizationState rc) (e + d) := hj0 ▸ hImageAdjoinPDegree
  have heq := (Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisProperties.hasUniquePDegreeOfFrobeniusFinite p (imageAdjoinField σ.toUniformizationState rc)
    (Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisProperties.frobeniusFiniteOfHasPDegree p _ _ h1)).2 _ _ h1 h2
  refine ⟨fun F hF => ⟨e + d + 1, j0, hFp F hF, hImageAdjoinPDegree, by omega⟩, ?_, hinj⟩
  have hdd : d' = d := by omega
  rw [hd', hdd]
  have htr := σ.trdeg
  rw [hd] at htr
  exact htr

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AbsoluteCoordinatePBasis

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AbsoluteCoordinatePBasis

variable (p : ℕ) [Fact p.Prime]

theorem fieldConditions_and_taylor_hold : Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeNextChart.HasNextFieldInvariantsOfStepHypotheses.{u} p := Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeFieldConditions.fieldProperties_of_fieldConditions (fieldConditions_hold p)

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AbsoluteCoordinatePBasis
