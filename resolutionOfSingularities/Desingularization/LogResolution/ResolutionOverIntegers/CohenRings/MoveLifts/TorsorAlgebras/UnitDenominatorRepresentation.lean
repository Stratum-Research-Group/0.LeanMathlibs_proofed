import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.TorsorCoordinatesOnCommonLocalization
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.CommonLocalization

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HomogeneousOutside Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.LocalizedDoubleChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots)
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (torusWeight extendWeight adjoinInverse)

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
  {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [Field kb] {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ} {KV : Type u} [Field KV] [Algebra Λ KV] {j : ℕ} {FV : EquivariantBoundaryVariety Λ KV j}
  {TD : TiltProductData Vp Λ kb red KV t j FV} {ek : IsSurjectiveReductionWithKernel p red t}
  {C₁ C₂ : TiltChart TD ek} {R : Subalgebra kb TD.Kb} {T : R}

abbrev ChartVariables (C : TiltChart TD ek) : Type := {i // i ∈ C.P.I} ⊕ {i // i ∉ C.P.I} ⊕ Fin C.P.e

def chartVariableValue (C : TiltChart TD ek) : ChartVariables C → TD.Kh :=
  Sum.elim (fun i => ((C.P.lam i.1 : C.D.R) : TD.Kh)) (Sum.elim (fun i => TD.coord i.1) (fun k => ((C.P.phi k : C.D.R) : TD.Kh)))

theorem chartValue_mem_affineRing (C : TiltChart TD ek) (v : ChartVariables C) : chartVariableValue C v ∈ C.D.R := by
  rcases v with i | i | k
  · exact (C.P.lam i.1).2
  · obtain ⟨x, hx, -⟩ := C.P.unitX i.1 i.2
    simp only [chartVariableValue, Sum.elim_inl, Sum.elim_inr]
    rw [← hx]
    exact x.2
  · exact (C.P.phi k).2

noncomputable def chartSubalgebraEmbedding (C : TiltChart TD ek) (hle : C.D.R ≤ commonLocalization C₁ C₂) : C.zc.A →+* commonLocalization C₁ C₂ :=
  (TD.ι.toRingHom.comp C.zc.A.val.toRingHom).codRestrict (commonLocalization C₁ C₂) (fun a => hle (embedding_mem_affineRing C a))

noncomputable def evalChartVariables (C : TiltChart TD ek) (hle : C.D.R ≤ commonLocalization C₁ C₂) : MvPolynomial (ChartVariables C) C.zc.A →+* commonLocalization C₁ C₂ :=
  MvPolynomial.eval₂Hom (chartSubalgebraEmbedding C hle) (fun v => ⟨chartVariableValue C v, hle (chartValue_mem_affineRing C v)⟩)

theorem coe_evalPolynomial (C : TiltChart TD ek) (hle : C.D.R ≤ commonLocalization C₁ C₂) (P : MvPolynomial (ChartVariables C) C.zc.A) :
    ((evalChartVariables C hle P : commonLocalization C₁ C₂) : TD.Kh) =
      MvPolynomial.eval₂ TD.ι.toRingHom (chartVariableValue C) (MvPolynomial.map C.zc.A.val.toRingHom P) := by
  rw [MvPolynomial.eval₂_map, evalChartVariables, MvPolynomial.coe_eval₂Hom]
  exact MvPolynomial.eval₂_comp_left (commonLocalization C₁ C₂).val.toRingHom _ _ P

theorem evalPolynomial_C (C : TiltChart TD ek) (hle : C.D.R ≤ commonLocalization C₁ C₂) (a : C.zc.A) :
    ((evalChartVariables C hle (MvPolynomial.C a) : commonLocalization C₁ C₂) : TD.Kh) = TD.ι (a : KV) := by
  simp [evalChartVariables, chartSubalgebraEmbedding]

theorem evalPolynomial_X (C : TiltChart TD ek) (hle : C.D.R ≤ commonLocalization C₁ C₂) (v : ChartVariables C) :
    ((evalChartVariables C hle (MvPolynomial.X v) : commonLocalization C₁ C₂) : TD.Kh) = chartVariableValue C v := by
  simp [evalChartVariables]

def HasUnitDenominatorRep (H : TwoChartsAtPoint C₁ C₂ R T) (C : TiltChart TD ek) (hle : C.D.R ≤ commonLocalization C₁ C₂) (y : TD.Kh) : Prop :=
  ∃ P Q : MvPolynomial (ChartVariables C) C.zc.A, IsUnit (awayProductToQuotient H (evalChartVariables C hle P)) ∧
    ((evalChartVariables C hle P : commonLocalization C₁ C₂) : TD.Kh) * y = evalChartVariables C hle Q

theorem HasUnitDenominatorRep.add {H : TwoChartsAtPoint C₁ C₂ R T} {C : TiltChart TD ek} {hle : C.D.R ≤ commonLocalization C₁ C₂} {y y' : TD.Kh}
    (h : HasUnitDenominatorRep H C hle y) (h' : HasUnitDenominatorRep H C hle y') : HasUnitDenominatorRep H C hle (y + y') := by
  obtain ⟨P, Q, hu, e⟩ := h
  obtain ⟨P', Q', hu', e'⟩ := h'
  refine ⟨P * P', P' * Q + P * Q', by rw [map_mul, map_mul]; exact hu.mul hu', ?_⟩
  simp only [map_mul, map_add, MulMemClass.coe_mul, AddMemClass.coe_add]
  rw [← e, ← e']
  ring

theorem HasUnitDenominatorRep.mul {H : TwoChartsAtPoint C₁ C₂ R T} {C : TiltChart TD ek} {hle : C.D.R ≤ commonLocalization C₁ C₂} {y y' : TD.Kh}
    (h : HasUnitDenominatorRep H C hle y) (h' : HasUnitDenominatorRep H C hle y') : HasUnitDenominatorRep H C hle (y * y') := by
  obtain ⟨P, Q, hu, e⟩ := h
  obtain ⟨P', Q', hu', e'⟩ := h'
  refine ⟨P * P', Q * Q', by rw [map_mul, map_mul]; exact hu.mul hu', ?_⟩
  simp only [map_mul, MulMemClass.coe_mul]
  rw [← e, ← e']
  ring

theorem HasUnitDenominatorRep.eval {H : TwoChartsAtPoint C₁ C₂ R T} {C : TiltChart TD ek} {hle : C.D.R ≤ commonLocalization C₁ C₂} (Q : MvPolynomial (ChartVariables C) C.zc.A) :
    HasUnitDenominatorRep H C hle (evalChartVariables C hle Q) :=
  ⟨1, Q, by rw [map_one, map_one]; exact isUnit_one, by rw [map_one, OneMemClass.coe_one, one_mul]⟩

theorem HasUnitDenominatorRep.inv_eval {H : TwoChartsAtPoint C₁ C₂ R T} {C : TiltChart TD ek} {hle : C.D.R ≤ commonLocalization C₁ C₂} (P : MvPolynomial (ChartVariables C) C.zc.A)
    (hu : IsUnit (awayProductToQuotient H (evalChartVariables C hle P))) (h0 : ((evalChartVariables C hle P : commonLocalization C₁ C₂) : TD.Kh) ≠ 0) :
    HasUnitDenominatorRep H C hle ((evalChartVariables C hle P : commonLocalization C₁ C₂) : TD.Kh)⁻¹ :=
  ⟨P, 1, hu, by rw [mul_inv_cancel₀ h0, map_one, OneMemClass.coe_one]⟩

theorem isUnit_inclusion {C : TiltChart TD ek} (hle : C.D.R ≤ commonLocalization C₁ C₂) {x : C.D.R} (hx : IsUnit x) :
    IsUnit (Subalgebra.inclusion hle x) := hx.map _

theorem evalPolynomial_X_eq_mk (C : TiltChart TD ek) (hle : C.D.R ≤ commonLocalization C₁ C₂) (v : ChartVariables C) :
    evalChartVariables C hle (MvPolynomial.X v) = ⟨chartVariableValue C v, hle (chartValue_mem_affineRing C v)⟩ := by
  simp [evalChartVariables]

theorem representable_of_mem_baseSet (H : TwoChartsAtPoint C₁ C₂ R T) (C : TiltChart TD ek) (hle : C.D.R ≤ commonLocalization C₁ C₂) :
    ∀ y ∈ C.P.B₀, HasUnitDenominatorRep H C hle y := by
  intro y hy
  rw [C.P.hB₀] at hy
  induction hy using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ((⟨a, -, rfl⟩ | ⟨i, hi, rfl | rfl⟩) | ⟨i, hi, rfl | rfl⟩) | ⟨k, rfl⟩
    · have := HasUnitDenominatorRep.eval (H := H) (hle := hle) (MvPolynomial.C a)
      rwa [evalPolynomial_C] at this
    · have := HasUnitDenominatorRep.eval (H := H) (hle := hle) (MvPolynomial.X (Sum.inl ⟨i, hi⟩))
      rwa [evalPolynomial_X] at this
    · have hu : IsUnit (awayProductToQuotient H (evalChartVariables C hle (MvPolynomial.X (Sum.inl ⟨i, hi⟩)))) := by
        rw [evalPolynomial_X_eq_mk]
        exact (isUnit_inclusion hle (C.P.hlam i hi).1).map _
      have h0 : ((evalChartVariables C hle (MvPolynomial.X (Sum.inl ⟨i, hi⟩)) : commonLocalization C₁ C₂) : TD.Kh) ≠ 0 := by
        rw [evalPolynomial_X]
        intro h0
        have := (C.P.hlam i hi).1.map C.D.R.val
        simp [chartVariableValue] at h0
        simp [h0] at this
      have := HasUnitDenominatorRep.inv_eval _ hu h0
      rwa [evalPolynomial_X] at this
    · have := HasUnitDenominatorRep.eval (H := H) (hle := hle) (MvPolynomial.X (Sum.inr (Sum.inl ⟨i, hi⟩)))
      rwa [evalPolynomial_X] at this
    · obtain ⟨x, hx, hxu⟩ := C.P.unitX i hi
      have hv : chartVariableValue C (Sum.inr (Sum.inl ⟨i, hi⟩)) = (x : TD.Kh) := by simp [chartVariableValue, hx]
      have hu : IsUnit (awayProductToQuotient H (evalChartVariables C hle (MvPolynomial.X (Sum.inr (Sum.inl ⟨i, hi⟩))))) := by
        rw [evalPolynomial_X_eq_mk]
        have e : (⟨chartVariableValue C (Sum.inr (Sum.inl ⟨i, hi⟩)), hle (chartValue_mem_affineRing C _)⟩ : commonLocalization C₁ C₂) = Subalgebra.inclusion hle x :=
          Subtype.ext hv
        rw [e]
        exact (isUnit_inclusion hle hxu).map _
      have h0 : ((evalChartVariables C hle (MvPolynomial.X (Sum.inr (Sum.inl ⟨i, hi⟩))) : commonLocalization C₁ C₂) : TD.Kh) ≠ 0 := by
        rw [evalPolynomial_X, hv]
        intro h0
        have := hxu.map C.D.R.val
        simp [h0] at this
      have := HasUnitDenominatorRep.inv_eval _ hu h0
      rwa [evalPolynomial_X, hv, hx] at this
    · have := HasUnitDenominatorRep.eval (H := H) (hle := hle) (MvPolynomial.X (Sum.inr (Sum.inr k)))
      rwa [evalPolynomial_X] at this
  | algebraMap r =>
    have := HasUnitDenominatorRep.eval (H := H) (hle := hle) (MvPolynomial.C (algebraMap Λ C.zc.A r))
    rwa [evalPolynomial_C, Subalgebra.coe_algebraMap, AlgHom.commutes] at this
  | add x y _ _ hx hy => exact hx.add hy
  | mul x y _ _ hx hy => exact hx.mul hy

theorem productChart_unit_mem_affineRing (C : TiltChart TD ek) : C.P.h₀ ∈ C.D.R := by
  have : C.P.h₀ ∈ (C.D.R : Subalgebra Λ TD.Kh) := by
    rw [C.P.hR]
    exact Algebra.subset_adjoin (Or.inl C.P.h₀B)
  exact this

theorem productChart_unit_inv_mem_affineRing (C : TiltChart TD ek) : C.P.h₀⁻¹ ∈ C.D.R := by
  have : C.P.h₀⁻¹ ∈ (C.D.R : Subalgebra Λ TD.Kh) := by
    rw [C.P.hR]
    exact Algebra.subset_adjoin (Or.inr rfl)
  exact this

theorem representable_of_mem_affineRing (H : TwoChartsAtPoint C₁ C₂ R T) (C : TiltChart TD ek) (hle : C.D.R ≤ commonLocalization C₁ C₂) :
    ∀ y ∈ C.D.R, HasUnitDenominatorRep H C hle y := by
  intro y hy
  have hy' : y ∈ Algebra.adjoin Λ ((C.P.B₀ : Set TD.Kh) ∪ {C.P.h₀⁻¹}) := by
    rw [← C.P.hR]
    exact hy
  clear hy
  induction hy' using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | hx
    · exact representable_of_mem_baseSet H C hle x hx
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      obtain ⟨P, Q, hu, e⟩ := representable_of_mem_baseSet H C hle _ C.P.h₀B
      have hh : IsUnit (⟨C.P.h₀, hle (productChart_unit_mem_affineRing C)⟩ : commonLocalization C₁ C₂) :=
        isUnit_iff_exists_inv.2 ⟨⟨_, hle (productChart_unit_inv_mem_affineRing C)⟩, Subtype.ext (mul_inv_cancel₀ C.P.h₀ne)⟩
      have eQ : evalChartVariables C hle Q = evalChartVariables C hle P * ⟨C.P.h₀, hle (productChart_unit_mem_affineRing C)⟩ :=
        Subtype.ext (by push_cast; exact e.symm)
      refine ⟨Q, P, by rw [eQ, map_mul]; exact hu.mul (hh.map _), ?_⟩
      rw [← e, mul_assoc, mul_inv_cancel₀ C.P.h₀ne, mul_one]
  | algebraMap r =>
    have := HasUnitDenominatorRep.eval (H := H) (hle := hle) (MvPolynomial.C (algebraMap Λ C.zc.A r))
    rwa [evalPolynomial_C, Subalgebra.coe_algebraMap, AlgHom.commutes] at this
  | add x y _ _ hx hy => exact hx.add hy
  | mul x y _ _ hx hy => exact hx.mul hy

theorem exists_isUnit_coeff_of_isUnit_eval (H : TwoChartsAtPoint C₁ C₂ R T) [IsLocalRing (R ⧸ Ideal.span {T})] (C : TiltChart TD ek)
    (hle : C.D.R ≤ commonLocalization C₁ C₂) (P : MvPolynomial (ChartVariables C) C.zc.A) (hu : IsUnit (awayProductToQuotient H (evalChartVariables C hle P))) :
    ∃ m, IsUnit (awayProductToQuotient H (chartSubalgebraEmbedding C hle (P.coeff m))) := by
  by_contra hne
  push_neg at hne
  apply (IsLocalRing.mem_maximalIdeal _).1 ?_ hu
  have e : awayProductToQuotient H (evalChartVariables C hle P) = MvPolynomial.eval₂Hom ((awayProductToQuotient H).comp (chartSubalgebraEmbedding C hle))
      (fun v => awayProductToQuotient H ⟨chartVariableValue C v, hle (chartValue_mem_affineRing C v)⟩) P := by
    rw [evalChartVariables, ← RingHom.comp_apply, MvPolynomial.comp_eval₂Hom]
  rw [e, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq]
  refine Ideal.sum_mem _ (fun d _ => Ideal.mul_mem_right _ _ ?_)
  exact (IsLocalRing.mem_maximalIdeal _).2 (hne d)

theorem exists_mul_eq_of_embedding_mul_eq_of_isUnit (H : TwoChartsAtPoint C₁ C₂ R T) [IsLocalRing (R ⧸ Ideal.span {T})] (C : TiltChart TD ek)
    (hle : C.D.R ≤ commonLocalization C₁ C₂) (f : KV) (v w : TD.Kh) (hv : v ∈ C.D.R) (hw : w ∈ C.D.R)
    (hu : IsUnit (awayProductToQuotient H ⟨w, hle hw⟩)) (h : TD.ι f * w = v) :
    ∃ s d : C.zc.A, IsUnit (awayProductToQuotient H (chartSubalgebraEmbedding C hle d)) ∧ f * chartElement C.zc d = chartElement C.zc s := by
  obtain ⟨n, hn, d, hd, hd0, rfl⟩ := C.zc.chart.2.1 f
  obtain ⟨Pw, Qw, huw, ew⟩ := representable_of_mem_affineRing H C hle w hw
  obtain ⟨Pv, Qv, huv, ev⟩ := representable_of_mem_affineRing H C hle v hv
  have hι : TD.ι n * w = TD.ι d * v := by
    rw [← h, map_div₀]
    field_simp [(map_ne_zero TD.ι).2 hd0]
  have key : MvPolynomial.C ⟨n, hn⟩ * (Pv * Qw) = MvPolynomial.C ⟨d, hd⟩ * (Pw * Qv) := by
    rw [← sub_eq_zero]
    apply MvPolynomial.map_injective C.zc.A.val.toRingHom Subtype.val_injective
    rw [map_zero]
    apply C.P.indep
    change MvPolynomial.eval₂ _ (chartVariableValue C) _ = 0
    rw [← coe_evalPolynomial C hle, map_sub, map_mul, map_mul, map_mul, map_mul, AddSubgroupClass.coe_sub]
    simp only [MulMemClass.coe_mul, evalPolynomial_C]
    rw [← ew, ← ev]
    linear_combination ((evalChartVariables C hle Pv : commonLocalization C₁ C₂) : TD.Kh) * ((evalChartVariables C hle Pw : commonLocalization C₁ C₂) : TD.Kh) * hι
  have hug : IsUnit (awayProductToQuotient H (evalChartVariables C hle (Pv * Qw))) := by
    have eQ : evalChartVariables C hle Qw = evalChartVariables C hle Pw * ⟨w, hle hw⟩ :=
      Subtype.ext (by push_cast; exact ew.symm)
    rw [map_mul, eQ, map_mul, map_mul]
    exact huv.mul (huw.mul hu)
  obtain ⟨m, hm⟩ := exists_isUnit_coeff_of_isUnit_eval H C hle _ hug
  have hc := congrArg (fun P => ((P.coeff m : C.zc.A) : KV)) key
  simp only [MvPolynomial.coeff_C_mul, MulMemClass.coe_mul] at hc
  refine ⟨(Pw * Qv).coeff m, (Pv * Qw).coeff m, hm, ?_⟩
  unfold chartElement
  field_simp
  linear_combination hc

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.CommonLocalization
