import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ExchangeNextChart
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ValuationClosure
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.NewtonUniqueRootOnDisc
import Desingularization.LogResolution.FFiniteResolution.GroundChange.PBasisMonomial
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.StepCompletionInclusions
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ExchangeStepMonomials
import Desingularization.LogResolution.AbhyankarInequality.IndependentValuesResidues
import Mathlib.FieldTheory.FinTrdeg
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ValuationSummation
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.HasseDerivationChart
open scoped NNReal IntermediateField
open Polynomial

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeFieldConditions

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeNextChart Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.PMonomialSpan

variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}
  {κ₀ : Subfield Ω} {K₀ : Set Ω} {n₀ r₀ d₀ : ℕ} {ψ : Ω}

theorem mem_valuationClosure_of_forall_approx (G : Subfield Ω) {x : Ω} (h : ∀ ε : ℝ≥0, 0 < ε → ∃ g ∈ valuationClosure w G, w (x - g) < ε) :
    x ∈ valuationClosure w G := isClosedForValuation_valuationClosure w G x h

theorem adicCompletion_subset_valuationClosure (G : Subfield Ω) (R : Subring Ω) (hR : (R : Set Ω) ⊆ valuationClosure w G) :
    adicCompletion w R ⊆ valuationClosure w G := by
  intro f ⟨r, _, hr⟩
  apply mem_valuationClosure_of_forall_approx G
  intro ε hε
  obtain ⟨N₀, hN⟩ := hr ε hε
  exact ⟨r N₀, hR (r N₀).2, hN N₀ le_rfl⟩

theorem mem_valuationClosure_of_valuationHasSum (G : Subfield Ω) {a : ℕ → Ω} {s : Ω} (ha : ∀ i, a i ∈ valuationClosure w G) (hs : ValuationHasSum w a s) :
    s ∈ valuationClosure w G := by
  apply mem_valuationClosure_of_forall_approx G
  intro ε hε
  obtain ⟨N, hN⟩ := hs ε hε
  exact ⟨_, sum_mem fun i _ => ha i, hN N le_rfl⟩

theorem valuation_le_one_of_mem_adicCompletion (R : Subring Ω) (hR : ∀ x ∈ R, w x ≤ 1) {f : Ω} (hf : f ∈ adicCompletion w R) : w f ≤ 1 := by
  obtain ⟨r, _, hr⟩ := hf
  obtain ⟨N, hN⟩ := hr 1 one_pos
  have e : f = (f - r N) + r N := by ring
  rw [e]
  exact (w.map_add _ _).trans (max_le (hN N le_rfl).le (hR _ (r N).2))

theorem valuationHasSum_coe (G : Subfield Ω) (a : ℕ → G) (s : G) (h : ValuationHasSum (w.comap G.subtype) a s) :
    ValuationHasSum w (fun i => (a i : Ω)) (s : Ω) := by
  intro ε hε
  obtain ⟨N, hN⟩ := h ε hε
  refine ⟨N, fun M hM => ?_⟩
  have := hN M hM
  rw [Valuation.comap_apply] at this
  simpa using this

theorem isCompleteValuation_valuationClosure (hΩ : ThickLocalUniformization.IsCompleteValuation w) (G : Subfield Ω) :
    ThickLocalUniformization.IsCompleteValuation (w.comap (valuationClosure w G).subtype) := by
  intro x hx
  have hx' : ∀ ε : ℝ≥0, 0 < ε → ∃ N, ∀ m ≥ N, ∀ n ≥ N, w ((x m : Ω) - x n) < ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := hx ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    have := hN m hm n hn
    rw [Valuation.comap_apply] at this
    simpa using this
  obtain ⟨y, hy⟩ := hΩ _ hx'
  have hyG : y ∈ valuationClosure w G := by
    apply mem_valuationClosure_of_forall_approx G
    intro ε hε
    obtain ⟨N, hN⟩ := hy ε hε
    refine ⟨x N, (x N).2, ?_⟩
    rw [← Valuation.map_neg, neg_sub]; exact hN N le_rfl
  refine ⟨⟨y, hyG⟩, fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := hy ε hε
  refine ⟨N, fun n hn => ?_⟩
  rw [Valuation.comap_apply]
  simpa using hN n hn

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeFieldConditions

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeFieldConditions

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeNextChart Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.PMonomialSpan

variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}
  {κ₀ : Subfield Ω} {K₀ : Set Ω} {n₀ r₀ d₀ : ℕ} {ψ : Ω}

theorem mem_of_mem_ambientSubring {κ : Subfield Ω} {l : IntermediateField κ Ω} (S : CoordinateChart p w κ l) {g : Ω} (hg : g ∈ S.ambientSubring) :
    g ∈ l := by
  obtain ⟨x, _, rfl⟩ := (show g ∈ S.S.map l.val from hg)
  exact x.2

theorem exchangeIncrement_mem_valuationClosure (hΩ : ThickLocalUniformization.IsCompleteValuation w) (G : Subfield Ω) (σ : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (j : ℕ) (a : Ω)
    (rc : StepRecord p w σ.toUniformizationState) (hC : ExchangeStepData p w σ j a rc) (hl : ∀ x ∈ σ.l, x ∈ valuationClosure w G) (hU : σ.U ∈ valuationClosure w G) :
    rc.δ₀ ∈ valuationClosure w G := by
  obtain ⟨_, _, _, _, _, _, _, hc, hb, hb0, _, _, hHa, ha', hh, hh0, _, hSa, hlt, hprod⟩ := hC
  have hring : ((rc.Sp.ambientSubring : Subring Ω) : Set Ω) ⊆ valuationClosure w G := fun g hg => hl g (mem_of_mem_ambientSubring rc.Sp hg)
  have hhat := adicCompletion_subset_valuationClosure G _ hring
  have hDin : ∀ i, rc.DDw i ((rc.a - rc.c ^ p ^ rc.j) / rc.b ^ p ^ rc.j) ∈ adicCompletion w rc.Sp.ambientSubring :=
    fun i => hHa.2.2.1 i _ (mem_adicCompletion_of_mem _ ha')
  have hDle : ∀ i, w (rc.DDw i ((rc.a - rc.c ^ p ^ rc.j) / rc.b ^ p ^ rc.j)) ≤ 1 :=
    fun i => valuation_le_one_of_mem_adicCompletion _ (fun x hx => valuation_le_one_of_mem_ambientSubring rc.Sp hx) (hDin i)
  have hT : ((σ.U - rc.c) / rc.b) ^ p ^ rc.j ∈ valuationClosure w G :=
    pow_mem (div_mem (sub_mem hU (hl _ hc)) (hl _ hb)) _
  have hH0 : 0 < w rc.h := by
    rw [pos_iff_ne_zero]; exact (Valuation.ne_zero_iff w).2 hh0
  have hH1 : w rc.h ≤ 1 := by rw [hh]; exact hDle 1
  have hD0 : rc.DDw 0 ((rc.a - rc.c ^ p ^ rc.j) / rc.b ^ p ^ rc.j) = (rc.a - rc.c ^ p ^ rc.j) / rc.b ^ p ^ rc.j :=
    hHa.1 _ (mem_adicCompletion_of_mem _ ha')
  have hsmall : w (rc.DDw 0 ((rc.a - rc.c ^ p ^ rc.j) / rc.b ^ p ^ rc.j) - ((σ.U - rc.c) / rc.b) ^ p ^ rc.j)
      = w rc.δ₀ * w rc.h := by
    rw [hD0, ← Valuation.map_neg, neg_sub, hprod]
  have hsm2 : w rc.δ₀ * w rc.h < w rc.h ^ 2 := by
    rw [_root_.sq]; exact mul_lt_mul_of_pos_right hlt hH0
  obtain ⟨δ, hδH, hδS, -⟩ := newtonUniqueRootOnDisc (valuationClosure w G) (w.comap (valuationClosure w G).subtype) (isCompleteValuation_valuationClosure hΩ G)
    (fun i => ⟨_, hhat (hDin i)⟩) ⟨_, hT⟩ (w rc.h) hH0 hH1
    (by rw [Valuation.comap_apply]; show w (rc.DDw 1 _) = _; rw [← hh])
    (fun i _ => by rw [Valuation.comap_apply]; exact hDle i)
    (by rw [Valuation.comap_apply]; show w (rc.DDw 0 _ - _) < _; rw [hsmall]; exact hsm2)
  have hδH' : w (δ : Ω) * w rc.h = w rc.δ₀ * w rc.h := by
    rw [Valuation.comap_apply] at hδH
    rw [← hsmall]
    exact hδH
  have hδv : w (δ : Ω) = w rc.δ₀ := mul_right_cancel₀ hH0.ne' hδH'
  obtain ⟨_, -, -, huniq⟩ := newtonUniqueRootOnDisc Ω w hΩ
    (fun i => rc.DDw i ((rc.a - rc.c ^ p ^ rc.j) / rc.b ^ p ^ rc.j)) (((σ.U - rc.c) / rc.b) ^ p ^ rc.j) (w rc.h)
    hH0 hH1 (by rw [← hh]) (fun i _ => hDle i) (by rw [hsmall]; exact hsm2)
  have e1 := huniq rc.δ₀ hlt hSa
  have e2 := huniq (δ : Ω) (hδv ▸ hlt) (by
    have := valuationHasSum_coe (valuationClosure w G) _ _ hδS
    simpa using this)
  rw [e1, ← e2]
  exact δ.2

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeFieldConditions

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeFieldConditions

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeNextChart Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.PMonomialSpan

variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}
  {κ₀ : Subfield Ω} {K₀ : Set Ω} {n₀ r₀ d₀ : ℕ} {ψ : Ω}

theorem substitution_mem_valuationClosure (hΩ : ThickLocalUniformization.IsCompleteValuation w) (G : Subfield Ω) (σ : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (j : ℕ) (a : Ω)
    (rc : StepRecord p w σ.toUniformizationState) (hC : ExchangeStepData p w σ j a rc) (hl : ∀ x ∈ σ.l, x ∈ valuationClosure w G) (hU : σ.U ∈ valuationClosure w G)
    (g : rc.Sp.ambientSubring) : rc.sig g ∈ valuationClosure w G := by
  have hδ := exchangeIncrement_mem_valuationClosure hΩ G σ j a rc hC hl hU
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hHa, _, _, _, hS, _⟩ := hC
  have hring : ((rc.Sp.ambientSubring : Subring Ω) : Set Ω) ⊆ valuationClosure w G := fun g hg => hl g (mem_of_mem_ambientSubring rc.Sp hg)
  exact mem_valuationClosure_of_valuationHasSum G (fun i => mul_mem (adicCompletion_subset_valuationClosure G _ hring (hHa.2.2.1 i _ (mem_adicCompletion_of_mem _ g.2)))
    (pow_mem hδ i)) (hS g)

theorem nextCoord_mem_valuationClosure (hΩ : ThickLocalUniformization.IsCompleteValuation w) (G : Subfield Ω) (σ : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (j : ℕ) (a : Ω)
    (rc : StepRecord p w σ.toUniformizationState) (hC : ExchangeStepData p w σ j a rc) (hl : ∀ x ∈ σ.l, x ∈ valuationClosure w G) (hU : σ.U ∈ valuationClosure w G) :
    nextCoord σ.toUniformizationState rc ∈ valuationClosure w G := by
  have h1 := substitution_mem_valuationClosure hΩ G σ j a rc hC hl hU rc.wc
  have h2 : (rc.wc : Ω) ∈ valuationClosure w G := hl _ (mem_of_mem_ambientSubring rc.Sp rc.wc.2)
  unfold nextCoord
  split_ifs
  · exact sub_mem (div_mem h2 h1) (one_mem _)
  · exact sub_mem h2 h1

theorem imageAdjoinField_subset_valuationClosure (hΩ : ThickLocalUniformization.IsCompleteValuation w) (G : Subfield Ω) (σ : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (j : ℕ) (a : Ω)
    (rc : StepRecord p w σ.toUniformizationState) (hC : ExchangeStepData p w σ j a rc) (hl : ∀ x ∈ σ.l, x ∈ valuationClosure w G) (hU : σ.U ∈ valuationClosure w G) :
    ∀ x ∈ imageAdjoinField σ.toUniformizationState rc, x ∈ valuationClosure w G := by
  have hsig := substitution_mem_valuationClosure hΩ G σ j a rc hC hl hU
  have hkap : ∀ x : groundImage σ.toUniformizationState rc, algebraMap (groundImage σ.toUniformizationState rc) Ω x ∈ valuationClosure w G := by
    intro x
    obtain ⟨g, _, hg⟩ := (mem_groundImage_iff σ.toUniformizationState rc x).1 x.2
    show (x : Ω) ∈ valuationClosure w G
    rw [← hg]; exact hsig g
  obtain ⟨_, _, _, _, _, _, _, hc, hb, _⟩ := hC
  let Gi : IntermediateField (groundImage σ.toUniformizationState rc) Ω := (valuationClosure w G).toIntermediateField hkap
  have hle : imageAdjoinField σ.toUniformizationState rc ≤ Gi := by
    unfold imageAdjoinField
    rw [IntermediateField.adjoin_le_iff]
    rintro x (⟨g, rfl⟩ | hx)
    · exact hsig g
    · rw [Set.mem_singleton_iff] at hx
      rw [hx]
      exact div_mem (sub_mem hU (hl _ hc)) (hl _ hb)
  intro x hx
  exact hle hx

theorem imageAdjoinField_inValuationClosure_and_nextCoord_approx (hΩ : ThickLocalUniformization.IsCompleteValuation w) (hK : ∃ F : Subfield Ω, (F : Set Ω) = K₀)
    (σ : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (j : ℕ) (a : Ω) (rc : StepRecord p w σ.toUniformizationState) (hC : ExchangeStepData p w σ j a rc) :
    ThickLocalUniformization.InValuationClosure w ((imageAdjoinField σ.toUniformizationState rc : Set Ω)) K₀ ∧
      (∀ ε : ℝ≥0, 0 < ε → ∃ g ∈ K₀, w (nextCoord σ.toUniformizationState rc - g) < ε) := by
  obtain ⟨F, hF⟩ := hK
  subst hF
  have hl : ∀ x ∈ σ.l, x ∈ valuationClosure w F := fun x hx => (mem_valuationClosure w).2 (σ.inF x hx)
  have hU : σ.U ∈ valuationClosure w F := (mem_valuationClosure w).2 σ.Uin
  exact ⟨fun x hx => (mem_valuationClosure w).1 (imageAdjoinField_subset_valuationClosure hΩ F σ j a rc hC hl hU x hx),
    (mem_valuationClosure w).1 (nextCoord_mem_valuationClosure hΩ F σ j a rc hC hl hU)⟩

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeFieldConditions

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeFieldConditions

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeNextChart Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.PMonomialSpan

variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}
  {κ₀ : Subfield Ω} {K₀ : Set Ω} {n₀ r₀ d₀ : ℕ} {ψ : Ω}

def TaylorExpansionHasse (σ : UniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (rc : StepRecord p w σ) : Prop :=
  ∀ g : rc.Sp.ambientSubring, ∃ e : ℕ → rc.Sp.ambientSubring, (∀ j, (e j : Ω) = rc.DDw j g) ∧
    ValuationHasSum w (fun j => rc.sig (e j) * nextCoord σ rc ^ j) g

theorem substitution_mem_imageAdjoinField (σ : UniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (rc : StepRecord p w σ) (g : rc.Sp.ambientSubring) :
    rc.sig g ∈ imageAdjoinField σ rc :=
  IntermediateField.subset_adjoin _ _ (Or.inl ⟨g, rfl⟩)

theorem shiftedCoord_mem_imageAdjoinField (σ : UniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (rc : StepRecord p w σ) : shiftedCoord σ rc ∈ imageAdjoinField σ rc :=
  IntermediateField.subset_adjoin _ _ (Or.inr rfl)

theorem dense_adjoin_nextCoord_of_taylorExpansionHasse (σ : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (j : ℕ) (a : Ω) (rc : StepRecord p w σ.toUniformizationState)
    (hC : ExchangeStepData p w σ j a rc) (hT : TaylorExpansionHasse σ.toUniformizationState rc) :
    ThickLocalUniformization.InValuationClosure w K₀ ((imageAdjoinField σ.toUniformizationState rc ⊔ (groundImage σ.toUniformizationState rc)⟮nextCoord σ.toUniformizationState rc⟯ :
      IntermediateField (groundImage σ.toUniformizationState rc) Ω) : Set Ω) := by
  obtain ⟨_, _, _, _, _, _, _, hc, hb, hb0, _⟩ := hC
  set L : IntermediateField (groundImage σ.toUniformizationState rc) Ω :=
    imageAdjoinField σ.toUniformizationState rc ⊔ (groundImage σ.toUniformizationState rc)⟮nextCoord σ.toUniformizationState rc⟯ with hL
  let G : Subfield Ω := L.toSubfield
  have hGC : ∀ x ∈ L, x ∈ valuationClosure w G := fun x hx => le_valuationClosure w G hx
  have hsig : ∀ g : rc.Sp.ambientSubring, rc.sig g ∈ L := fun g => le_sup_left (a := imageAdjoinField σ.toUniformizationState rc) (substitution_mem_imageAdjoinField _ rc g)
  have hU' : nextCoord σ.toUniformizationState rc ∈ L :=
    le_sup_right (a := imageAdjoinField σ.toUniformizationState rc) (IntermediateField.mem_adjoin_simple_self _ _)
  have hring : ∀ g : rc.Sp.ambientSubring, (g : Ω) ∈ valuationClosure w G := by
    intro g
    obtain ⟨e, -, hs⟩ := hT g
    exact mem_valuationClosure_of_valuationHasSum G (fun i => hGC _ (mul_mem (hsig (e i)) (pow_mem hU' i))) hs
  have hl : ∀ x ∈ σ.l, x ∈ valuationClosure w G := by
    intro x hx
    obtain ⟨_, _, hfr, -⟩ := rc.Sp.regm
    haveI := hfr
    obtain ⟨A, B, -, hAB⟩ := IsFractionRing.div_surjective (A := rc.Sp.S) (⟨x, hx⟩ : σ.l)
    have hA : (((A : σ.l) : Ω)) ∈ rc.Sp.ambientSubring := Subalgebra.mem_map.2 ⟨A, A.2, rfl⟩
    have hB : (((B : σ.l) : Ω)) ∈ rc.Sp.ambientSubring := Subalgebra.mem_map.2 ⟨B, B.2, rfl⟩
    have e : x = ((A : σ.l) : Ω) / ((B : σ.l) : Ω) := by
      have := congrArg (fun z : σ.l => (z : Ω)) hAB
      simp only at this
      rw [← this]
      push_cast
      rfl
    rw [e]
    exact div_mem (hring ⟨_, hA⟩) (hring ⟨_, hB⟩)
  have hUC : σ.U ∈ valuationClosure w G := by
    have e : σ.U = rc.c + rc.b * shiftedCoord σ.toUniformizationState rc := by
      unfold shiftedCoord; field_simp; ring
    rw [e]
    exact add_mem (hl _ hc) (mul_mem (hl _ hb)
      (hGC _ (le_sup_left (a := imageAdjoinField σ.toUniformizationState rc) (shiftedCoord_mem_imageAdjoinField _ rc))))
  have hκ : ∀ x : σ.κ, algebraMap σ.κ Ω x ∈ valuationClosure w G := fun x =>
    hl _ (IntermediateField.algebraMap_mem σ.l x)
  let Ci : IntermediateField σ.κ Ω := (valuationClosure w G).toIntermediateField hκ
  have hle : σ.l ⊔ σ.κ⟮σ.U⟯ ≤ Ci :=
    sup_le (fun x hx => hl x hx) (IntermediateField.adjoin_simple_le_iff.2 hUC)
  intro k hk ε hε
  have hkC : k ∈ valuationClosure w G := by
    apply mem_valuationClosure_of_forall_approx G
    intro ε' hε'
    obtain ⟨b, hb, hkb⟩ := σ.dense k hk ε' hε'
    exact ⟨b, hle hb, hkb⟩
  obtain ⟨c, hcG, hkc⟩ := (mem_valuationClosure w).1 hkC ε hε
  exact ⟨c, hcG, hkc⟩

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeFieldConditions

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeFieldConditions

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeNextChart Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.PMonomialSpan

variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}
  {κ₀ : Subfield Ω} {K₀ : Set Ω} {n₀ r₀ d₀ : ℕ} {ψ : Ω}

theorem mem_valuationClosure_trans (A B : Subfield Ω) (h : ∀ x ∈ A, x ∈ valuationClosure w B) : ∀ x ∈ valuationClosure w A, x ∈ valuationClosure w B :=
  fun x hx => valuationClosure_le w A (valuationClosure w B) h (isClosedForValuation_valuationClosure w B) hx

theorem mutually_dense_adjoin_nextCoord_adjoin_U (hΩ : ThickLocalUniformization.IsCompleteValuation w) (hK : ∃ F : Subfield Ω, (F : Set Ω) = K₀)
    (σ : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (j : ℕ) (a : Ω) (rc : StepRecord p w σ.toUniformizationState) (hC : ExchangeStepData p w σ j a rc)
    (hT : TaylorExpansionHasse σ.toUniformizationState rc) :
    ThickLocalUniformization.InValuationClosure w ((imageAdjoinField σ.toUniformizationState rc ⊔ (groundImage σ.toUniformizationState rc)⟮nextCoord σ.toUniformizationState rc⟯ :
        IntermediateField (groundImage σ.toUniformizationState rc) Ω) : Set Ω) ((σ.l ⊔ σ.κ⟮σ.U⟯ : IntermediateField σ.κ Ω) : Set Ω) ∧
    ThickLocalUniformization.InValuationClosure w ((σ.l ⊔ σ.κ⟮σ.U⟯ : IntermediateField σ.κ Ω) : Set Ω)
      ((imageAdjoinField σ.toUniformizationState rc ⊔ (groundImage σ.toUniformizationState rc)⟮nextCoord σ.toUniformizationState rc⟯ :
        IntermediateField (groundImage σ.toUniformizationState rc) Ω) : Set Ω) := by
  have hD := dense_adjoin_nextCoord_of_taylorExpansionHasse σ j a rc hC hT
  obtain ⟨F, hF⟩ := hK
  subst hF
  set L : IntermediateField (groundImage σ.toUniformizationState rc) Ω :=
    imageAdjoinField σ.toUniformizationState rc ⊔ (groundImage σ.toUniformizationState rc)⟮nextCoord σ.toUniformizationState rc⟯ with hL
  set M : IntermediateField σ.κ Ω := σ.l ⊔ σ.κ⟮σ.U⟯ with hM
  have hl : ∀ x ∈ σ.l, x ∈ valuationClosure w F := fun x hx => (mem_valuationClosure w).2 (σ.inF x hx)
  have hU : σ.U ∈ valuationClosure w F := (mem_valuationClosure w).2 σ.Uin
  have hl34 := imageAdjoinField_subset_valuationClosure hΩ F σ j a rc hC hl hU
  have hU34 := nextCoord_mem_valuationClosure hΩ F σ j a rc hC hl hU
  have hkap : ∀ x : groundImage σ.toUniformizationState rc, algebraMap (groundImage σ.toUniformizationState rc) Ω x ∈ valuationClosure w F := fun x =>
    hl34 _ (IntermediateField.algebraMap_mem _ x)
  have hLF : ∀ x ∈ L, x ∈ valuationClosure w F := by
    have : L ≤ (valuationClosure w F).toIntermediateField hkap :=
      sup_le (fun x hx => hl34 x hx) (IntermediateField.adjoin_simple_le_iff.2 hU34)
    exact fun x hx => this hx
  have hκ : ∀ x : σ.κ, algebraMap σ.κ Ω x ∈ valuationClosure w F := fun x => hl _ (IntermediateField.algebraMap_mem σ.l x)
  have hMF : ∀ x ∈ M, x ∈ valuationClosure w F := by
    have : M ≤ (valuationClosure w F).toIntermediateField hκ :=
      sup_le (fun x hx => hl x hx) (IntermediateField.adjoin_simple_le_iff.2 hU)
    exact fun x hx => this hx
  have hMemValuationClosure : ∀ x ∈ F, x ∈ valuationClosure w M.toSubfield := fun x hx => (mem_valuationClosure w).2 (σ.dense x hx)
  have hFL : ∀ x ∈ F, x ∈ valuationClosure w L.toSubfield := fun x hx => (mem_valuationClosure w).2 (hD x hx)
  constructor
  · intro x hx
    exact (mem_valuationClosure w).1 (mem_valuationClosure_trans F M.toSubfield hMemValuationClosure x (hLF x hx))
  · intro x hx
    exact (mem_valuationClosure w).1 (mem_valuationClosure_trans F L.toSubfield hFL x (hMF x hx))

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeFieldConditions

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeFieldConditions

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeNextChart Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.PMonomialSpan

variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}
  {κ₀ : Subfield Ω} {K₀ : Set Ω} {n₀ r₀ d₀ : ℕ} {ψ : Ω}

theorem rationalRank_residueTrdeg_sup_nextCoord (hΩ : ThickLocalUniformization.IsCompleteValuation w) (hK : ∃ F : Subfield Ω, (F : Set Ω) = K₀)
    (σ : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (j : ℕ) (a : Ω) (rc : StepRecord p w σ.toUniformizationState) (hC : ExchangeStepData p w σ j a rc)
    (hE : ∀ g : rc.Sp.ambientSubring, w (rc.sig g - (g : Ω)) ≤ w rc.δ₀) (hT : TaylorExpansionHasse σ.toUniformizationState rc) :
    Desingularization.rationalRank (Desingularization.restrict w (imageAdjoinField σ.toUniformizationState rc ⊔ (groundImage σ.toUniformizationState rc)⟮nextCoord σ.toUniformizationState rc⟯)) = r₀ ∧
    Desingularization.residueTrdeg (groundImage σ.toUniformizationState rc) (Desingularization.restrict w (imageAdjoinField σ.toUniformizationState rc ⊔ (groundImage σ.toUniformizationState rc)⟮nextCoord σ.toUniformizationState rc⟯)) = d₀ := by
  obtain ⟨h12, h21⟩ := mutually_dense_adjoin_nextCoord_adjoin_U hΩ hK σ j a rc hC hT
  have hδ := valuation_exchangeIncrement_lt_one σ j a rc hC
  refine ⟨(Desingularization.LogResolution.FFiniteRings.GroundFieldChange.rationalRank_eq_of_inValuationClosure w h12 h21).trans σ.rrU, ?_⟩
  let e : σ.κ ≃+* groundImage σ.toUniformizationState rc := (groundHom σ.toUniformizationState rc).rangeRestrictFieldEquiv
  have he : ∀ g : σ.κ, ((e g : groundImage σ.toUniformizationState rc) : Ω) = groundHom σ.toUniformizationState rc g := fun _ => rfl
  have hclose : ∀ g : σ.κ, w ((g : Ω) - groundHom σ.toUniformizationState rc g) < 1 := by
    intro g
    rw [Valuation.map_sub_swap]
    exact lt_of_le_of_lt (hE _) hδ
  have hkap1 : ∀ c : groundImage σ.toUniformizationState rc, w (c : Ω) ≤ 1 := by
    intro c
    by_cases hc : (c : Ω) = 0
    · rw [hc, map_zero]; exact zero_le
    · exact (isTriviallyValued_groundImage σ.toUniformizationState rc hE hδ c hc).le
  have hκ1 : ∀ c : σ.κ, w (c : Ω) ≤ 1 := by
    intro c
    by_cases hc : (c : Ω) = 0
    · rw [hc, map_zero]; exact zero_le
    · exact (σ.triv c hc).le
  have s1 := Desingularization.LogResolution.FFiniteRings.GroundFieldChange.residueTrdeg_set_subset_of_inValuationClosure w (e : σ.κ →+* groundImage σ.toUniformizationState rc)
    (fun g => by rw [RingHom.coe_coe, he]; exact hclose g) hkap1 h12
  have s2 := Desingularization.LogResolution.FFiniteRings.GroundFieldChange.residueTrdeg_set_subset_of_inValuationClosure w (e.symm : groundImage σ.toUniformizationState rc →+* σ.κ)
    (fun c => by
      rw [RingHom.coe_coe]
      have hc : (c : Ω) = groundHom σ.toUniformizationState rc (e.symm c) := by
        rw [← he, RingEquiv.apply_symm_apply]
      rw [hc, ← Valuation.map_sub_swap]
      exact hclose _) hκ1 h21
  have hdd := σ.ddU
  unfold Desingularization.residueTrdeg at hdd ⊢
  rw [Set.Subset.antisymm s1 s2]
  exact hdd

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeFieldConditions

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeFieldConditions

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeNextChart Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.PMonomialSpan

variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}
  {κ₀ : Subfield Ω} {K₀ : Set Ω} {n₀ r₀ d₀ : ℕ} {ψ : Ω}

theorem mem_nextRing_of_mem_ambientSubring (σ : UniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (rc : StepRecord p w σ) (ch : CoordinateChart p w (groundImage σ rc) (imageAdjoinField σ rc))
    {f : Ω} (hf : f ∈ ch.ambientSubring) : f ∈ nextRing σ rc ch :=
  Subring.subset_closure ⟨f, (le_sup_left : ch.S.map (imageAdjoinField σ rc).val ≤ ch.S.map (imageAdjoinField σ rc).val ⊔
    Algebra.adjoin (groundImage σ rc) {nextCoord σ rc}) hf, 1, Subalgebra.one_mem _, map_one w, (div_one f).symm⟩

theorem nextCoord_mem_nextRing (σ : UniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (rc : StepRecord p w σ) (ch : CoordinateChart p w (groundImage σ rc) (imageAdjoinField σ rc)) :
    nextCoord σ rc ∈ nextRing σ rc ch :=
  Subring.subset_closure ⟨nextCoord σ rc, (le_sup_right : Algebra.adjoin (groundImage σ rc) {nextCoord σ rc} ≤
    ch.S.map (imageAdjoinField σ rc).val ⊔ Algebra.adjoin (groundImage σ rc) {nextCoord σ rc}) (Algebra.subset_adjoin rfl),
    1, Subalgebra.one_mem _, map_one w, (div_one _).symm⟩

theorem ambientSubring_subset_adicCompletion_nextRing (σ : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (j : ℕ) (a : Ω) (rc : StepRecord p w σ.toUniformizationState)
    (hC : ExchangeStepData p w σ j a rc) (hT : TaylorExpansionHasse σ.toUniformizationState rc) (ch : CoordinateChart p w (groundImage σ.toUniformizationState rc) (imageAdjoinField σ.toUniformizationState rc))
    (hCh : IsNextChart σ.toUniformizationState rc ch) : (rc.Sp.ambientSubring : Set Ω) ⊆ adicCompletion w (nextRing σ.toUniformizationState rc ch) := by
  intro g hg
  obtain ⟨e, -, hs⟩ := hT ⟨g, hg⟩
  have hU1 := valuation_nextCoord_lt_one σ j a rc hC
  let Uel : nextRing σ.toUniformizationState rc ch := ⟨_, nextCoord_mem_nextRing σ.toUniformizationState rc ch⟩
  let S : ℕ → nextRing σ.toUniformizationState rc ch := fun i => ⟨_, mem_nextRing_of_mem_ambientSubring σ.toUniformizationState rc ch (hCh.1 ⟨e i, rfl⟩)⟩
  let r : ℕ → nextRing σ.toUniformizationState rc ch := fun N => ∑ i ∈ Finset.range N, S i * Uel ^ i
  have hr : ∀ N, ((r N : nextRing σ.toUniformizationState rc ch) : Ω) = ∑ i ∈ Finset.range N, rc.sig (e i) * nextCoord σ.toUniformizationState rc ^ i := by
    intro N
    simp only [r, S, Uel]
    push_cast
    rfl
  have hUI : Uel ∈ Ideal.span {x : nextRing σ.toUniformizationState rc ch | w (x : Ω) < 1} := Ideal.subset_span hU1
  refine ⟨r, fun N => ?_, fun ε hε => ?_⟩
  · have : r (N + 1) - r N = S N * Uel ^ N := by
      simp only [r]
      rw [Finset.sum_range_succ, add_sub_cancel_left]
    rw [this]
    exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow hUI N)
  · obtain ⟨N, hN⟩ := hs ε hε
    exact ⟨N, fun M hM => by rw [hr]; exact hN M hM⟩

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeFieldConditions

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeFieldConditions

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeNextChart

variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}
  {κ₀ : Subfield Ω} {K₀ : Set Ω} {n₀ r₀ d₀ : ℕ} {ψ : Ω}

theorem imageAdjoinField_fg (σ : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (j : ℕ) (a : Ω) (rc : StepRecord p w σ.toUniformizationState)
    (hC : ExchangeStepData p w σ j a rc) (hE : ∀ g : rc.Sp.ambientSubring, w (rc.sig g - (g : Ω)) ≤ w rc.δ₀) :
    (imageAdjoinField σ.toUniformizationState rc).FG := by
  have hδ := valuation_exchangeIncrement_lt_one σ j a rc hC
  obtain ⟨s, hs⟩ := rc.Sp.fg
  refine ⟨twistedGenerators σ.toUniformizationState rc s, le_antisymm ?_ ?_⟩
  · rw [IntermediateField.adjoin_le_iff]
    intro x hx
    simp only [twistedGenerators, Finset.coe_union, Finset.coe_image, Finset.coe_singleton, Set.mem_union, Set.mem_image,
      Set.mem_singleton_iff] at hx
    rcases hx with ⟨y, -, rfl⟩ | rfl
    · split_ifs with h
      · exact substitution_mem_imageAdjoinField _ rc _
      · exact zero_mem _
    · exact shiftedCoord_mem_imageAdjoinField _ rc
  · unfold imageAdjoinField
    rw [IntermediateField.adjoin_le_iff]
    have hA : ∀ g : rc.Sp.ambientSubring, (g : Ω) ∈ (rc.Sp.B.map σ.l.val : Subalgebra σ.κ Ω) →
        rc.sig g ∈ IntermediateField.adjoin (groundImage σ.toUniformizationState rc) (twistedGenerators σ.toUniformizationState rc s : Set Ω) :=
      fun g hg => IntermediateField.algebra_adjoin_le_adjoin _ _ (substitution_mem_twistedGeneratedAlgebra σ.toUniformizationState rc s hs g hg)
    rintro x (⟨g, rfl⟩ | hx)
    · obtain ⟨X, Z, hX, hZ, -, he⟩ := exists_substitution_eq_div σ.toUniformizationState rc hE hδ g
      rw [he]
      exact div_mem (hA X hX) (hA Z hZ)
    · rw [Set.mem_singleton_iff] at hx
      rw [hx]
      apply IntermediateField.subset_adjoin
      simp [twistedGenerators]

theorem isRankOneFunctionFieldValuation_of_injective (σ : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (j : ℕ) (a : Ω) (rc : StepRecord p w σ.toUniformizationState)
    (hC : ExchangeStepDataWithRecord p w σ j a rc) (hL : RecordHasMonomialFrobeniusExpansion p w σ rc)
    (hE : ∀ g : rc.Sp.ambientSubring, w (rc.sig g - (g : Ω)) ≤ w rc.δ₀) (hinj : Function.Injective rc.sig) :
    Desingularization.IsRankOneFunctionFieldValuation (groundImage σ.toUniformizationState rc) (Desingularization.restrict w (imageAdjoinField σ.toUniformizationState rc)) := by
  have hδ := valuation_exchangeIncrement_lt_one σ j a rc hC.1
  refine ⟨IntermediateField.essFiniteType_iff.2 (imageAdjoinField_fg σ j a rc hC.1 hE), ?_, ?_⟩
  · intro c hc
    have hc' : (c : Ω) ≠ 0 := fun h => hc (Subtype.ext h)
    exact isTriviallyValued_groundImage σ.toUniformizationState rc hE hδ c hc'
  · obtain ⟨hcS, hbS, -⟩ := hL
    obtain ⟨⟨_, _, _, _, _, _, _, _, _, hb0, hwb, _⟩, hcc, -, -⟩ := hC
    have hb1 : w rc.b < 1 := by
      rw [hwb]
      by_cases hc0 : rc.c = 0
      · rw [hc0, sub_zero]; exact σ.hU
      · exact lt_of_lt_of_le (hcc hc0) (valuation_le_one_of_mem_ambientSubring rc.Sp hcS)
    let bb : rc.Sp.ambientSubring := ⟨rc.b, hbS⟩
    have hsb0 : rc.sig bb ≠ 0 := by
      intro h
      apply hb0
      have : bb = 0 := hinj (by rw [h, map_zero])
      exact congrArg Subtype.val this
    have hsb1 : w (rc.sig bb) < 1 := by
      have e : rc.sig bb = (rc.sig bb - (bb : Ω)) + (bb : Ω) := by ring
      rw [e]
      exact lt_of_le_of_lt (w.map_add _ _) (max_lt (lt_of_le_of_lt (hE bb) hδ) hb1)
    refine ⟨⟨rc.sig bb, substitution_mem_imageAdjoinField _ rc bb⟩, ?_, ?_⟩
    · show w (rc.sig bb) ≠ 0
      exact (Valuation.ne_zero_iff w).2 hsb0
    · show w (rc.sig bb) ≠ 1
      exact hsb1.ne

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeFieldConditions

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeFieldConditions

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeNextChart Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.PMonomialSpan

variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}
  {κ₀ : Subfield Ω} {K₀ : Set Ω} {n₀ r₀ d₀ : ℕ} {ψ : Ω}

theorem bddAbove_multiplicativelyIndependentValues_card (κ : Subfield Ω) (L : IntermediateField κ Ω) (hv : Desingularization.IsRankOneFunctionFieldValuation κ (Desingularization.restrict w L)) :
    BddAbove {m | ∃ x : Fin m → L, Desingularization.MultiplicativelyIndependentValues (Desingularization.restrict w L) x} := by
  haveI : Algebra.EssFiniteType κ L := hv.1
  obtain ⟨N, hN⟩ := Cardinal.lt_aleph0.1 (trdeg_lt_aleph0 κ L)
  refine ⟨N, ?_⟩
  rintro m ⟨x, hx⟩
  have hai := Desingularization.LogResolution.Henselization.AbhyankarIndependence.algebraicIndependent_sum_elim (k := κ) hx (Desingularization.LogResolution.Henselization.AbhyankarIndependence.algebraicIndependentResidues_of_fin_zero hv.2.1 Fin.elim0)
  have := hai.lift_cardinalMk_le_trdeg
  rw [hN] at this
  simpa using this

theorem valuation_substitution_boundary (σ : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (j : ℕ) (a : Ω) (rc : StepRecord p w σ.toUniformizationState)
    (hC : ExchangeStepData p w σ j a rc) (i : Fin (Desingularization.rationalRank (Desingularization.restrict w σ.l))) :
    w (rc.sig ⟨rc.Sp.boundary p w i, Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeStepMonomialClosure.boundary_mem_ambientSubring rc.Sp i⟩) = w (rc.Sp.boundary p w i) := by
  have hδ := valuation_exchangeIncrement_lt_one σ j a rc hC
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hHa, _, _, _, hS, _⟩ := hC
  by_cases h : rc.Sp.boundary p w i = (rc.wc : Ω)
  · have hl : rc.wlog = true := by
      rcases hHa.2.2.2.1 with ⟨hl, _⟩ | ⟨_, ⟨k, hk⟩ | ⟨k, hk⟩⟩
      · exact hl
      · exact absurd (h.trans hk) (Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.StepCompletionInclusions.boundary_ne_param rc.Sp i k)
      · exact absurd (h.trans hk) (Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.StepCompletionInclusions.boundary_ne_residueCoord rc.Sp i k)
    have e : (⟨rc.Sp.boundary p w i, Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeStepMonomialClosure.boundary_mem_ambientSubring rc.Sp i⟩ : rc.Sp.ambientSubring) = rc.wc := Subtype.ext h
    rw [e, substitution_exchangeCoord_eq σ.toUniformizationState rc hHa hS, hl, if_pos rfl, h]
    have h1 : w (1 + rc.δ₀) = 1 := by
      rw [add_comm, Valuation.map_add_eq_of_lt_right w (by rw [map_one]; exact hδ), map_one]
    rw [show (rc.wc : Ω) + (rc.wc : Ω) * rc.δ₀ = (rc.wc : Ω) * (1 + rc.δ₀) by ring, map_mul, h1, mul_one]
  · have := eq_sum_range_of_valuationHasSum 1 (fun k hk => by
      rw [hHa.2.2.2.2.1 k hk _ h (Or.inl ⟨i, rfl⟩), zero_mul]) (hS ⟨rc.Sp.boundary p w i, Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeStepMonomialClosure.boundary_mem_ambientSubring rc.Sp i⟩)
    rw [this, Finset.sum_range_one, pow_zero, mul_one, hHa.1 _ (mem_adicCompletion_of_mem _ (Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeStepMonomialClosure.boundary_mem_ambientSubring rc.Sp i))]

theorem rationalRank_imageAdjoinField (hΩ : ThickLocalUniformization.IsCompleteValuation w) (hK : ∃ F : Subfield Ω, (F : Set Ω) = K₀)
    (σ : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (j : ℕ) (a : Ω) (rc : StepRecord p w σ.toUniformizationState) (hC : ExchangeStepData p w σ j a rc) :
    Desingularization.rationalRank (Desingularization.restrict w (imageAdjoinField σ.toUniformizationState rc)) = r₀ := by
  have hval := valuation_substitution_boundary σ j a rc hC
  obtain ⟨F, hF⟩ := hK
  subst hF
  set M : IntermediateField σ.κ Ω := σ.l ⊔ σ.κ⟮σ.U⟯ with hM
  have hvM : Desingularization.IsRankOneFunctionFieldValuation σ.κ (Desingularization.restrict w M) := Desingularization.LogResolution.FFiniteRings.GroundFieldChange.isRankOneFunctionFieldValuation_sup_adjoin w σ.κ σ.l σ.U σ.vff
  have hbM := bddAbove_multiplicativelyIndependentValues_card σ.κ M hvM
  have hl : ∀ x ∈ σ.l, x ∈ valuationClosure w F := fun x hx => (mem_valuationClosure w).2 (σ.inF x hx)
  have hU : σ.U ∈ valuationClosure w F := (mem_valuationClosure w).2 σ.Uin
  have hl34 := imageAdjoinField_subset_valuationClosure hΩ F σ j a rc hC hl hU
  have hMemValuationClosure : ∀ x ∈ F, x ∈ valuationClosure w M.toSubfield := fun x hx => (mem_valuationClosure w).2 (σ.dense x hx)
  have hd : ThickLocalUniformization.InValuationClosure w ((imageAdjoinField σ.toUniformizationState rc : IntermediateField (groundImage σ.toUniformizationState rc) Ω) : Set Ω)
      (M : Set Ω) := fun x hx => (mem_valuationClosure w).1 (mem_valuationClosure_trans F M.toSubfield hMemValuationClosure x (hl34 x hx))
  have hsub : {m | ∃ x : Fin m → imageAdjoinField σ.toUniformizationState rc, Desingularization.MultiplicativelyIndependentValues (Desingularization.restrict w (imageAdjoinField σ.toUniformizationState rc)) x} ⊆
      {m | ∃ x : Fin m → M, Desingularization.MultiplicativelyIndependentValues (Desingularization.restrict w M) x} := by
    rintro m ⟨x, hx⟩
    exact Desingularization.LogResolution.FFiniteRings.GroundFieldChange.exists_multiplicativelyIndependentValues_of_inValuationClosure w hd x hx
  have hch := rc.Sp.chart.2.1
  have hmem : Desingularization.rationalRank (Desingularization.restrict w σ.l) ∈
      {m | ∃ x : Fin m → imageAdjoinField σ.toUniformizationState rc, Desingularization.MultiplicativelyIndependentValues (Desingularization.restrict w (imageAdjoinField σ.toUniformizationState rc)) x} := by
    refine ⟨fun i => ⟨rc.sig ⟨rc.Sp.boundary p w i, Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeStepMonomialClosure.boundary_mem_ambientSubring rc.Sp i⟩, substitution_mem_imageAdjoinField _ rc _⟩, ?_, ?_⟩
    · intro i h0
      have h1 := hch.1 i
      apply h1
      have : w (rc.Sp.boundary p w i) = 0 := by
        rw [← hval i]
        have := congrArg (fun z : imageAdjoinField σ.toUniformizationState rc => w (z : Ω)) h0
        simpa using this
      have h2 : rc.Sp.boundary p w i = 0 := (map_eq_zero w).1 this
      exact Subtype.ext h2
    · intro e he
      apply hch.2 e
      have : ∀ i, Desingularization.restrict w σ.l ((rc.Sp.x i : rc.Sp.S) : σ.l) =
          Desingularization.restrict w (imageAdjoinField σ.toUniformizationState rc) ⟨rc.sig ⟨rc.Sp.boundary p w i, Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeStepMonomialClosure.boundary_mem_ambientSubring rc.Sp i⟩, substitution_mem_imageAdjoinField _ rc _⟩ :=
        fun i => (hval i).symm
      simpa only [this] using he
  have hrr := σ.rr
  have hrrU := σ.rrU
  have hmem' : r₀ ∈ {m | ∃ x : Fin m → imageAdjoinField σ.toUniformizationState rc, Desingularization.MultiplicativelyIndependentValues (Desingularization.restrict w (imageAdjoinField σ.toUniformizationState rc)) x} :=
    (congrArg (fun n => n ∈ {m | ∃ x : Fin m → imageAdjoinField σ.toUniformizationState rc, Desingularization.MultiplicativelyIndependentValues (Desingularization.restrict w (imageAdjoinField σ.toUniformizationState rc)) x}) hrr).mp hmem
  unfold Desingularization.rationalRank at hrrU ⊢
  exact le_antisymm (csSup_le ⟨_, hmem'⟩ fun m hm => (le_csSup hbM (hsub hm)).trans_eq hrrU)
    (le_csSup (hbM.mono hsub) hmem')

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeFieldConditions

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeFieldConditions

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeNextChart Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.PMonomialSpan

variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}
  {κ₀ : Subfield Ω} {K₀ : Set Ω} {n₀ r₀ d₀ : ℕ} {ψ : Ω}

theorem algebraicIndependentResidues_of_close {k₁ k₂ : Subfield Ω} {K₁ : IntermediateField k₁ Ω} {K₂ : IntermediateField k₂ Ω}
    (j : k₂ →+* k₁) (hj : ∀ c : k₂, w ((c : Ω) - j c) < 1) (h1 : ∀ c : k₁, w (c : Ω) ≤ 1)
    {m : ℕ} (W : Fin m → K₁) (hW : Desingularization.AlgebraicIndependentResidues k₁ (Desingularization.restrict w K₁) W) (z : Fin m → Ω) (hz : ∀ i, z i ∈ K₂)
    (hzl : ∀ i, w ((W i : Ω) - z i) < 1) : Desingularization.AlgebraicIndependentResidues k₂ (Desingularization.restrict w K₂) (fun i => (⟨z i, hz i⟩ : K₂)) := by
  have hW1 : ∀ i, w (W i : Ω) = 1 := by
    intro i
    have := hW (MvPolynomial.X i) (MvPolynomial.X_ne_zero i)
    simpa [Desingularization.restrict] using this
  have hz1 : ∀ i, w (z i) = 1 := by
    intro i
    have := hzl i
    rw [← neg_sub, Valuation.map_neg, ← hW1 i] at this
    rw [Valuation.map_eq_of_sub_lt w this, hW1 i]
  intro Q hQ
  have hP : MvPolynomial.map j Q ≠ 0 := by
    intro h
    apply hQ
    exact MvPolynomial.map_injective j j.injective (by rw [h, map_zero])
  have hv := hW _ hP
  simp only [Desingularization.restrict, Valuation.comap_apply, IntermediateField.algebraMap_apply] at hv ⊢
  rw [Desingularization.LogResolution.FFiniteRings.GroundFieldChange.coe_aeval_eq_sum] at hv ⊢
  rw [MvPolynomial.support_map_of_injective _ j.injective] at hv
  simp only [MvPolynomial.coeff_map] at hv
  rw [← hv]
  apply Valuation.map_eq_of_sub_lt
  rw [hv, ← Finset.sum_sub_distrib]
  refine Valuation.map_sum_lt w one_ne_zero (fun d _ => ?_)
  have e : ((MvPolynomial.coeff d Q : k₂) : Ω) * ∏ i, z i ^ d i - (j (MvPolynomial.coeff d Q) : Ω) * ∏ i, (W i : Ω) ^ d i
      = (((MvPolynomial.coeff d Q : k₂) : Ω) - j (MvPolynomial.coeff d Q)) * ∏ i, z i ^ d i
        + (j (MvPolynomial.coeff d Q) : Ω) * (∏ i, z i ^ d i - ∏ i, (W i : Ω) ^ d i) := by ring
  simp only [] at e ⊢
  rw [e]
  refine lt_of_le_of_lt (w.map_add _ _) (max_lt ?_ ?_)
  · rw [map_mul, map_prod]
    simp only [map_pow, hz1, one_pow, Finset.prod_const_one, mul_one]
    exact hj _
  · rw [map_mul]
    refine lt_of_le_of_lt (mul_le_of_le_one_left (by positivity) (h1 _)) ?_
    exact Desingularization.LogResolution.FFiniteRings.GroundFieldChange.valuation_prod_pow_sub_prod_pow_lt_one w _ _ (fun i => (hz1 i).le) (fun i => (hW1 i).le)
      (fun i => by rw [← neg_sub, Valuation.map_neg]; exact hzl i) _

theorem bddAbove_algebraicIndependentResidues_card (κ : Subfield Ω) (L : IntermediateField κ Ω) (hv : Desingularization.IsRankOneFunctionFieldValuation κ (Desingularization.restrict w L)) :
    BddAbove {m | ∃ W : Fin m → L, Desingularization.AlgebraicIndependentResidues κ (Desingularization.restrict w L) W} := by
  haveI : Algebra.EssFiniteType κ L := hv.1
  obtain ⟨N, hN⟩ := Cardinal.lt_aleph0.1 (trdeg_lt_aleph0 κ L)
  refine ⟨N, ?_⟩
  rintro m ⟨W, hW⟩
  have hai := Desingularization.LogResolution.Henselization.AbhyankarIndependence.algebraicIndependent_sum_elim (k := κ) (Desingularization.LogResolution.Henselization.AbhyankarIndependence.multiplicativelyIndependentValues_of_fin_zero (v := Desingularization.restrict w L) Fin.elim0) hW
  have := hai.lift_cardinalMk_le_trdeg
  rw [hN] at this
  simpa using this

theorem residueTrdeg_imageAdjoinField (hΩ : ThickLocalUniformization.IsCompleteValuation w) (hK : ∃ F : Subfield Ω, (F : Set Ω) = K₀)
    (σ : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (j : ℕ) (a : Ω) (rc : StepRecord p w σ.toUniformizationState) (hC : ExchangeStepData p w σ j a rc)
    (hE : ∀ g : rc.Sp.ambientSubring, w (rc.sig g - (g : Ω)) ≤ w rc.δ₀) :
    Desingularization.residueTrdeg (groundImage σ.toUniformizationState rc) (Desingularization.restrict w (imageAdjoinField σ.toUniformizationState rc)) = d₀ := by
  have hδ := valuation_exchangeIncrement_lt_one σ j a rc hC
  obtain ⟨F, hF⟩ := hK
  subst hF
  set M : IntermediateField σ.κ Ω := σ.l ⊔ σ.κ⟮σ.U⟯ with hM
  have hvM : Desingularization.IsRankOneFunctionFieldValuation σ.κ (Desingularization.restrict w M) := Desingularization.LogResolution.FFiniteRings.GroundFieldChange.isRankOneFunctionFieldValuation_sup_adjoin w σ.κ σ.l σ.U σ.vff
  have hbM := bddAbove_algebraicIndependentResidues_card σ.κ M hvM
  have hl : ∀ x ∈ σ.l, x ∈ valuationClosure w F := fun x hx => (mem_valuationClosure w).2 (σ.inF x hx)
  have hU : σ.U ∈ valuationClosure w F := (mem_valuationClosure w).2 σ.Uin
  have hl34 := imageAdjoinField_subset_valuationClosure hΩ F σ j a rc hC hl hU
  have hMemValuationClosure : ∀ x ∈ F, x ∈ valuationClosure w M.toSubfield := fun x hx => (mem_valuationClosure w).2 (σ.dense x hx)
  have hd : ThickLocalUniformization.InValuationClosure w ((imageAdjoinField σ.toUniformizationState rc : IntermediateField (groundImage σ.toUniformizationState rc) Ω) : Set Ω)
      (M : Set Ω) := fun x hx => (mem_valuationClosure w).1 (mem_valuationClosure_trans F M.toSubfield hMemValuationClosure x (hl34 x hx))
  let e : σ.κ ≃+* groundImage σ.toUniformizationState rc := (groundHom σ.toUniformizationState rc).rangeRestrictFieldEquiv
  have he : ∀ g : σ.κ, ((e g : groundImage σ.toUniformizationState rc) : Ω) = groundHom σ.toUniformizationState rc g := fun _ => rfl
  have hclose : ∀ g : σ.κ, w ((g : Ω) - groundHom σ.toUniformizationState rc g) < 1 := by
    intro g
    rw [Valuation.map_sub_swap]
    exact lt_of_le_of_lt (hE _) hδ
  have hkap1 : ∀ c : groundImage σ.toUniformizationState rc, w (c : Ω) ≤ 1 := by
    intro c
    by_cases hc : (c : Ω) = 0
    · rw [hc, map_zero]; exact zero_le
    · exact (isTriviallyValued_groundImage σ.toUniformizationState rc hE hδ c hc).le
  have hκ1 : ∀ c : σ.κ, w (c : Ω) ≤ 1 := by
    intro c
    by_cases hc : (c : Ω) = 0
    · rw [hc, map_zero]; exact zero_le
    · exact (σ.triv c hc).le
  have hsub := Desingularization.LogResolution.FFiniteRings.GroundFieldChange.residueTrdeg_set_subset_of_inValuationClosure w (K₂ := M) (e : σ.κ →+* groundImage σ.toUniformizationState rc)
    (fun g => by rw [RingHom.coe_coe, he]; exact hclose g) hkap1 hd
  have hj2 : ∀ c : groundImage σ.toUniformizationState rc, w ((c : Ω) - (e.symm c : Ω)) < 1 := by
    intro c
    have hc : (c : Ω) = groundHom σ.toUniformizationState rc (e.symm c) := by
      rw [← he, RingEquiv.apply_symm_apply]
    rw [hc, ← Valuation.map_sub_swap]
    exact hclose _
  obtain ⟨W, hW⟩ := rc.Sp.chart.2.2
  have hmem : Desingularization.residueTrdeg σ.κ (Desingularization.restrict w σ.l) ∈
      {m | ∃ W : Fin m → imageAdjoinField σ.toUniformizationState rc, Desingularization.AlgebraicIndependentResidues (groundImage σ.toUniformizationState rc) (Desingularization.restrict w (imageAdjoinField σ.toUniformizationState rc)) W} := by
    refine ⟨_, algebraicIndependentResidues_of_close (K₁ := σ.l) (e.symm : groundImage σ.toUniformizationState rc →+* σ.κ)
      (fun c => by rw [RingHom.coe_coe]; exact hj2 c) hκ1 _ hW
      (fun i => rc.sig ⟨(((W i : rc.Sp.S) : σ.l) : Ω), Subalgebra.mem_map.2 ⟨_, (W i).2, rfl⟩⟩)
      (fun i => substitution_mem_imageAdjoinField _ rc _) (fun i => ?_)⟩
    rw [Valuation.map_sub_swap]
    exact lt_of_le_of_lt (hE _) hδ
  have hdd := σ.dd
  have hddU := σ.ddU
  have hmem' : d₀ ∈
      {m | ∃ W : Fin m → imageAdjoinField σ.toUniformizationState rc, Desingularization.AlgebraicIndependentResidues (groundImage σ.toUniformizationState rc) (Desingularization.restrict w (imageAdjoinField σ.toUniformizationState rc)) W} :=
    (congrArg (fun n => n ∈ {m | ∃ W : Fin m → imageAdjoinField σ.toUniformizationState rc,
      Desingularization.AlgebraicIndependentResidues (groundImage σ.toUniformizationState rc) (Desingularization.restrict w (imageAdjoinField σ.toUniformizationState rc)) W}) hdd).mp hmem
  unfold Desingularization.residueTrdeg at hddU ⊢
  exact le_antisymm (csSup_le ⟨_, hmem'⟩ fun m hm => (le_csSup hbM (hsub hm)).trans_eq hddU)
    (le_csSup (hbM.mono hsub) hmem')

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeFieldConditions

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeFieldConditions

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeNextChart Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ValuationSummation Finset

variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}
  {κ₀ : Subfield Ω} {K₀ : Set Ω} {n₀ r₀ d₀ : ℕ} {ψ : Ω}

theorem taylorExpansionHasse_of_isCoordPBasis (hΩ : ThickLocalUniformization.IsCompleteValuation w) (σ : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (j : ℕ) (a : Ω)
    (rc : StepRecord p w σ.toUniformizationState) (hC : ExchangeStepData p w σ j a rc) (hX : HassePreservingTwistNearId p w σ rc)
    (hCP : IsCoordPBasis p w rc.Sp) : TaylorExpansionHasse σ.toUniformizationState rc := by
  have hδ := valuation_exchangeIncrement_lt_one σ j a rc hC
  have hU1 := valuation_nextCoord_lt_one σ j a rc hC
  obtain ⟨hpres, hE⟩ := hX
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hHa, _, _, _, hS, _⟩ := hC
  have hsw := substitution_exchangeCoord_eq σ.toUniformizationState rc hHa hS
  set U := nextCoord σ.toUniformizationState rc with hUdef
  have hhat : ∀ g ∈ rc.Sp.ambientSubring, g ∈ adicCompletion w rc.Sp.ambientSubring := fun g hg => mem_adicCompletion_of_mem _ hg
  let D' : ℕ → rc.Sp.ambientSubring → Ω := fun i g => rc.sig ⟨rc.DDw i g, hpres i g g.2⟩
  have hterm : ∀ g : rc.Sp.ambientSubring, ∀ i, w (D' i g * U ^ i) ≤ (w U) ^ i := by
    intro g i
    rw [w.map_mul, w.map_pow]
    exact mul_le_of_le_one_left zero_le (valuation_substitution_le_one σ.toUniformizationState rc hE hδ _)
  have hex : ∀ g : rc.Sp.ambientSubring, ∃ s, ValuationHasSum w (fun i => D' i g * U ^ i) s :=
    fun g => exists_valuationHasSum_of_le_geometric (b := fun i => D' i g * U ^ i) (r := w U) w hΩ hU1 (hterm g)
  choose τf hτ using hex
  have hadd : ∀ f g : rc.Sp.ambientSubring, τf (f + g) = τf f + τf g := by
    intro f g
    have e : (fun i => D' i (f + g) * U ^ i) = fun i => D' i f * U ^ i + D' i g * U ^ i := by
      funext i
      have : (⟨rc.DDw i ((f + g : rc.Sp.ambientSubring) : Ω), hpres i _ (f + g).2⟩ : rc.Sp.ambientSubring) =
          ⟨rc.DDw i f, hpres i f f.2⟩ + ⟨rc.DDw i g, hpres i g g.2⟩ :=
        Subtype.ext (by
          show rc.DDw i ((f + g : rc.Sp.ambientSubring) : Ω) = _
          rw [Subring.coe_add, (hHa.2.1 i _ (hhat _ f.2) _ (hhat _ g.2)).1]; rfl)
      simp only [D']
      rw [this, map_add, add_mul]
    have h := hτ (f + g)
    rw [e] at h
    exact valuationHasSum_unique w h (valuationHasSum_add w (hτ f) (hτ g))
  have hmul : ∀ f g : rc.Sp.ambientSubring, τf (f * g) = τf f * τf g := by
    intro f g
    have e : (fun i => D' i (f * g) * U ^ i) =
        fun j => ∑ i ∈ range (j + 1), (D' i f * U ^ i) * (D' (j - i) g * U ^ (j - i)) := by
      funext j
      have : (⟨rc.DDw j ((f * g : rc.Sp.ambientSubring) : Ω), hpres j _ (f * g).2⟩ : rc.Sp.ambientSubring) =
          ∑ i ∈ range (j + 1), (⟨rc.DDw i f, hpres i f f.2⟩ : rc.Sp.ambientSubring) * ⟨rc.DDw (j - i) g, hpres (j - i) g g.2⟩ :=
        Subtype.ext (by
          show rc.DDw j ((f * g : rc.Sp.ambientSubring) : Ω) = _
          rw [Subring.coe_mul, (hHa.2.1 j _ (hhat _ f.2) _ (hhat _ g.2)).2, AddSubmonoidClass.coe_finsetSum]
          rfl)
      simp only [D']
      rw [this, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun i hi => ?_)
      have hij : i ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      have hp : U ^ j = U ^ i * U ^ (j - i) := by rw [← pow_add, Nat.add_sub_cancel' hij]
      rw [hp, map_mul]; ring
    have h := hτ (f * g)
    rw [e] at h
    exact valuationHasSum_unique w h (valuationHasSum_cauchyProduct_mul (a := fun i => D' i f * U ^ i)
      (b := fun i => D' i g * U ^ i) (r := w U) w hU1 (hterm f) (hterm g) (hτ f) (hτ g))
  set r : ℝ≥0 := max (w rc.δ₀) (w U) with hr
  have hr1 : r < 1 := max_lt hδ hU1
  have hsub : ∀ g : rc.Sp.ambientSubring, w (τf g - g) ≤ r := by
    intro g
    have hg0 : ValuationHasSum w (fun i => if i = 0 then rc.sig g else 0) (rc.sig g) := by
      intro ε hε
      refine ⟨1, fun M hM => ?_⟩
      have h0M : 0 ∈ range M := Finset.mem_range.2 (by omega)
      rw [Finset.sum_ite_eq' (range M) 0 (fun _ => rc.sig g), if_pos h0M, sub_self, map_zero]
      exact hε
    have h1 : w (τf g - rc.sig g) ≤ w U := by
      refine valuation_le_of_valuationHasSum w (valuationHasSum_sub w (hτ g) hg0) (fun i => ?_)
      by_cases hi : i = 0
      · subst hi
        simp only [if_true, pow_zero, mul_one, D']
        have : (⟨rc.DDw 0 g, hpres 0 g g.2⟩ : rc.Sp.ambientSubring) = g := Subtype.ext (hHa.1 _ (hhat _ g.2))
        rw [this, sub_self, map_zero]
        exact zero_le
      · rw [if_neg hi, sub_zero]
        exact le_trans (hterm g i) (pow_le_of_le_one zero_le hU1.le hi)
    have e : τf g - g = (τf g - rc.sig g) + (rc.sig g - g) := by ring
    rw [e]
    exact (w.map_add _ _).trans ((max_le_max h1 (hE g)).trans_eq (max_comm _ _))
  have hzero : τf 0 = 0 := by
    have h := hadd 0 0
    rw [add_zero] at h
    linear_combination -h
  have hone : τf 1 = 1 := by
    have h := hmul 1 1
    rw [mul_one] at h
    have hne : τf 1 ≠ 0 := by
      intro h'
      have h2 := hsub 1
      rw [h', zero_sub, Valuation.map_neg, Subring.coe_one, map_one] at h2
      exact absurd hr1 (not_lt.2 h2)
    exact mul_left_cancel₀ hne (by rw [mul_one]; exact h.symm)
  let T : rc.Sp.ambientSubring →+* Ω :=
    { toFun := τf, map_one' := hone, map_mul' := hmul, map_zero' := hzero, map_add' := hadd }
  have hcoord : ∀ k, rc.Sp.absoluteCoords p w k ∈ rc.Sp.ambientSubring ∧ ((∃ i, rc.Sp.absoluteCoords p w k = rc.Sp.boundary p w i) ∨
      (∃ i, rc.Sp.absoluteCoords p w k = ((rc.Sp.y i : rc.Sp.S) : Ω)) ∨ (∃ i, rc.Sp.absoluteCoords p w k = ((rc.Sp.W i : rc.Sp.S) : Ω))) := by
    intro k
    unfold CoordinateChart.absoluteCoords
    refine Fin.addCases (fun k1 => ?_) (fun k2 => ?_) k
    · rw [Fin.append_left]
      refine Fin.addCases (fun i => ?_) (fun i => ?_) k1
      · rw [Fin.append_left]; exact ⟨Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeStepMonomialClosure.boundary_mem_ambientSubring rc.Sp i, Or.inl ⟨i, rfl⟩⟩
      · rw [Fin.append_right]; exact ⟨Subalgebra.mem_map.2 ⟨_, (rc.Sp.y i).2, rfl⟩, Or.inr (Or.inl ⟨i, rfl⟩)⟩
    · rw [Fin.append_right]; exact ⟨Subalgebra.mem_map.2 ⟨_, (rc.Sp.W k2).2, rfl⟩, Or.inr (Or.inr ⟨k2, rfl⟩)⟩
  have hfix : ∀ k, τf ⟨rc.Sp.absoluteCoords p w k, (hcoord k).1⟩ = rc.Sp.absoluteCoords p w k := by
    intro k
    by_cases ht : rc.Sp.absoluteCoords p w k = (rc.wc : Ω)
    · have e : (⟨rc.Sp.absoluteCoords p w k, (hcoord k).1⟩ : rc.Sp.ambientSubring) = rc.wc := Subtype.ext ht
      rw [e, ht]
      have h2 := eq_sum_range_of_valuationHasSum 2 (fun i hi => by
        show rc.sig ⟨rc.DDw i rc.wc, _⟩ * U ^ i = 0
        have : (⟨rc.DDw i rc.wc, hpres i _ rc.wc.2⟩ : rc.Sp.ambientSubring) = 0 := Subtype.ext (hHa.2.2.2.2.2.2 i hi)
        rw [this, map_zero, zero_mul]) (hτ rc.wc)
      rw [h2, Finset.sum_range_succ, Finset.sum_range_one]
      show rc.sig ⟨rc.DDw 0 rc.wc, _⟩ * U ^ 0 + rc.sig ⟨rc.DDw 1 rc.wc, _⟩ * U ^ 1 = _
      have e0 : (⟨rc.DDw 0 rc.wc, hpres 0 _ rc.wc.2⟩ : rc.Sp.ambientSubring) = rc.wc := Subtype.ext (hHa.1 _ (hhat _ rc.wc.2))
      rw [e0, pow_zero, mul_one, pow_one, hUdef]
      unfold nextCoord
      cases hl : rc.wlog
      · have e1 : (⟨rc.DDw 1 rc.wc, hpres 1 _ rc.wc.2⟩ : rc.Sp.ambientSubring) = 1 := Subtype.ext (by
          show rc.DDw 1 (rc.wc : Ω) = 1
          rw [hHa.2.2.2.2.2.1, hl]; rfl)
        rw [e1, map_one]
        simp only [Bool.false_eq_true, if_false]
        ring
      · have e1 : (⟨rc.DDw 1 rc.wc, hpres 1 _ rc.wc.2⟩ : rc.Sp.ambientSubring) = rc.wc := Subtype.ext (by
          show rc.DDw 1 (rc.wc : Ω) = rc.wc
          rw [hHa.2.2.2.2.2.1, hl]; rfl)
        rw [e1]
        simp only [if_true]
        have hw0 : (rc.wc : Ω) ≠ 0 := by
          rcases hHa.2.2.2.1 with ⟨_, i, hi⟩ | ⟨hf, _⟩
          · rw [hi]; exact fun h => rc.Sp.chart.2.1.1 i (Subtype.ext h)
          · rw [hl] at hf; exact absurd hf (by decide)
        have hs0 : rc.sig rc.wc ≠ 0 := by
          rw [hsw, hl, if_pos rfl]
          have h1 : w (1 + rc.δ₀) = 1 := by
            rw [add_comm, Valuation.map_add_eq_of_lt_right w (by rw [map_one]; exact hδ), map_one]
          have h10 : (1 + rc.δ₀) ≠ 0 := by intro h; rw [h, map_zero] at h1; exact zero_ne_one h1
          rw [show (rc.wc : Ω) + (rc.wc : Ω) * rc.δ₀ = (rc.wc : Ω) * (1 + rc.δ₀) by ring]
          exact mul_ne_zero hw0 h10
        field_simp
        ring
    · have hkill : ∀ i, 1 ≤ i → rc.DDw i (rc.Sp.absoluteCoords p w k) = 0 :=
        fun i hi => hHa.2.2.2.2.1 i hi _ ht (hcoord k).2
      have h1 := eq_sum_range_of_valuationHasSum 1 (fun i hi => by
        show rc.sig ⟨rc.DDw i (rc.Sp.absoluteCoords p w k), _⟩ * U ^ i = 0
        have : (⟨rc.DDw i (rc.Sp.absoluteCoords p w k), hpres i _ (hcoord k).1⟩ : rc.Sp.ambientSubring) = 0 := Subtype.ext (hkill i hi)
        rw [this, map_zero, zero_mul]) (hτ ⟨rc.Sp.absoluteCoords p w k, (hcoord k).1⟩)
      have h1' := eq_sum_range_of_valuationHasSum 1 (fun i hi => by
        show rc.DDw i (rc.Sp.absoluteCoords p w k) * rc.δ₀ ^ i = 0
        rw [hkill i hi, zero_mul]) (hS ⟨rc.Sp.absoluteCoords p w k, (hcoord k).1⟩)
      rw [h1, Finset.sum_range_one, pow_zero, mul_one]
      show rc.sig ⟨rc.DDw 0 (rc.Sp.absoluteCoords p w k), _⟩ = _
      have e0 : (⟨rc.DDw 0 (rc.Sp.absoluteCoords p w k), hpres 0 _ (hcoord k).1⟩ : rc.Sp.ambientSubring) =
          ⟨rc.Sp.absoluteCoords p w k, (hcoord k).1⟩ := Subtype.ext (hHa.1 _ (hhat _ (hcoord k).1))
      rw [e0, h1', Finset.sum_range_one, pow_zero, mul_one, hHa.1 _ (hhat _ (hcoord k).1)]
  have hstep : ∀ n : ℕ, ∀ g : rc.Sp.ambientSubring, w (τf g - g) ≤ r ^ (p ^ n) := by
    intro n
    induction n with
    | zero => intro g; simpa using hsub g
    | succ n ih =>
      intro g
      obtain ⟨A, hA, hg⟩ := hCP.1 g g.2
      have hgR : g = ∑ I, (∏ i, (⟨rc.Sp.absoluteCoords p w i, (hcoord i).1⟩ : rc.Sp.ambientSubring) ^ (I i : ℕ)) *
          (⟨A I, hA I⟩ : rc.Sp.ambientSubring) ^ p := Subtype.ext (by
        rw [hg]; push_cast; rfl)
      have hTg : τf g = ∑ I, PBasisAndFrobeniusFiniteness.pMonomial p (rc.Sp.absoluteCoords p w) I * (τf ⟨A I, hA I⟩) ^ p := by
        have : τf g = T g := rfl
        rw [this, hgR, map_sum]
        refine Finset.sum_congr rfl (fun I _ => ?_)
        rw [map_mul, map_pow, map_prod]
        simp only [map_pow]
        unfold PBasisAndFrobeniusFiniteness.pMonomial
        congr 1
        refine Finset.prod_congr rfl (fun i _ => ?_)
        show τf _ ^ _ = _
        rw [hfix i]
      have hdiff : τf g - g = ∑ I, PBasisAndFrobeniusFiniteness.pMonomial p (rc.Sp.absoluteCoords p w) I * (τf ⟨A I, hA I⟩ - A I) ^ p := by
        rw [hTg]
        conv_lhs => rw [show (g : Ω) = _ from hg]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun I _ => ?_)
        rw [sub_pow_char, mul_sub]
      rw [hdiff]
      refine w.map_sum_le (fun I _ => ?_)
      rw [map_mul, map_pow]
      have hm : w (PBasisAndFrobeniusFiniteness.pMonomial p (rc.Sp.absoluteCoords p w) I) ≤ 1 := by
        unfold PBasisAndFrobeniusFiniteness.pMonomial
        rw [map_prod]
        exact Finset.prod_le_one₀ (fun _ _ => zero_le) (fun i _ => by
          rw [map_pow]; exact pow_le_one₀ zero_le (valuation_le_one_of_mem_ambientSubring rc.Sp (hcoord i).1))
      have hb : w (τf ⟨A I, hA I⟩ - A I) ^ p ≤ r ^ (p ^ (n + 1)) := by
        rw [pow_succ, pow_mul]
        exact pow_le_pow_left₀ zero_le (ih _) p
      exact (mul_le_of_le_one_left zero_le hm).trans hb
  have hfin : ∀ g : rc.Sp.ambientSubring, τf g = g := by
    intro g
    by_contra hne
    have hpos : 0 < w (τf g - g) := by
      rw [pos_iff_ne_zero]; exact (Valuation.ne_zero_iff w).2 (sub_ne_zero.2 hne)
    obtain ⟨N, hN⟩ := NNReal.exists_pow_lt_of_lt_one hpos hr1
    have h1 := hstep N g
    have h2 : r ^ (p ^ N) ≤ r ^ N :=
      pow_le_pow_of_le_one zero_le hr1.le (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
    exact absurd (lt_of_le_of_lt (h1.trans h2) hN) (lt_irrefl _)
  intro g
  refine ⟨fun j => ⟨rc.DDw j g, hpres j g g.2⟩, fun j => rfl, ?_⟩
  have := hτ g
  rw [hfin g] at this
  exact this

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeFieldConditions

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeFieldConditions

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeNextChart Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.PMonomialSpan

variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}
  {κ₀ : Subfield Ω} {K₀ : Set Ω} {n₀ r₀ d₀ : ℕ} {ψ : Ω}

def PDegreeDrops (σ : UniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (rc : StepRecord p w σ) : Prop :=
  ∀ F : Subfield Ω, (F : Set Ω) = K₀ → ∃ n m : ℕ, PBasisAndFrobeniusFiniteness.HasPDegree p (valuationClosure w F) n ∧
    PBasisAndFrobeniusFiniteness.HasPDegree p (imageAdjoinField σ rc).toSubfield m ∧ m + 1 ≤ n

theorem isThick_and_transcendental_of_pDegreeDrops (hΩ : ThickLocalUniformization.IsCompleteValuation w) (hK : ∃ F : Subfield Ω, (F : Set Ω) = K₀)
    (σ : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (j : ℕ) (a : Ω) (rc : StepRecord p w σ.toUniformizationState) (hC : ExchangeStepData p w σ j a rc)
    (hT : TaylorExpansionHasse σ.toUniformizationState rc) (hPDegreeDrops : PDegreeDrops σ.toUniformizationState rc) :
    ThickLocalUniformization.IsThick p (Desingularization.restrict w (imageAdjoinField σ.toUniformizationState rc)) ∧
    ThickLocalUniformization.IsThick p (Desingularization.restrict w (imageAdjoinField σ.toUniformizationState rc ⊔ (groundImage σ.toUniformizationState rc)⟮nextCoord σ.toUniformizationState rc⟯)) ∧
    Transcendental (imageAdjoinField σ.toUniformizationState rc) (nextCoord σ.toUniformizationState rc) := by
  have hD := dense_adjoin_nextCoord_of_taylorExpansionHasse σ j a rc hC hT
  obtain ⟨F, hF⟩ := hK
  obtain ⟨n, m, hn, hm, hmn⟩ := hPDegreeDrops F hF
  subst hF
  set L : IntermediateField (groundImage σ.toUniformizationState rc) Ω :=
    imageAdjoinField σ.toUniformizationState rc ⊔ (groundImage σ.toUniformizationState rc)⟮nextCoord σ.toUniformizationState rc⟯ with hL
  have hl : ∀ x ∈ σ.l, x ∈ valuationClosure w F := fun x hx => (mem_valuationClosure w).2 (σ.inF x hx)
  have hU : σ.U ∈ valuationClosure w F := (mem_valuationClosure w).2 σ.Uin
  have hl34 := imageAdjoinField_subset_valuationClosure hΩ F σ j a rc hC hl hU
  have hU34 := nextCoord_mem_valuationClosure hΩ F σ j a rc hC hl hU
  set C : Subfield Ω := Subfield.closure (((imageAdjoinField σ.toUniformizationState rc).toSubfield : Set Ω) ∪ {nextCoord σ.toUniformizationState rc}) with hCdef
  have hkC : ∀ x : groundImage σ.toUniformizationState rc, algebraMap (groundImage σ.toUniformizationState rc) Ω x ∈ C := fun x =>
    Subfield.subset_closure (Or.inl (IntermediateField.algebraMap_mem _ x))
  have hLC : L ≤ C.toIntermediateField hkC :=
    sup_le (fun x hx => Subfield.subset_closure (Or.inl hx))
      (IntermediateField.adjoin_simple_le_iff.2 (Subfield.subset_closure (Or.inr rfl)))
  have hCL : C = L.toSubfield := by
    refine le_antisymm ?_ (fun x hx => hLC hx)
    rw [hCdef, Subfield.closure_le]
    rintro x (hx | hx)
    · exact (le_sup_left : imageAdjoinField σ.toUniformizationState rc ≤ L) hx
    · rw [Set.mem_singleton_iff] at hx
      rw [hx]
      exact (le_sup_right : (groundImage σ.toUniformizationState rc)⟮nextCoord σ.toUniformizationState rc⟯ ≤ L)
        (IntermediateField.mem_adjoin_simple_self _ _)
  have hFC : ∀ x ∈ F, x ∈ valuationClosure w C := fun x hx => by
    rw [mem_valuationClosure]
    intro ε hε
    obtain ⟨b, hb, hxb⟩ := hD x hx ε hε
    exact ⟨b, hLC hb, hxb⟩
  have hdense : ThickLocalUniformization.InValuationClosure w ((valuationClosure w F : Subfield Ω) : Set Ω) (C : Set Ω) := fun x hx =>
    (mem_valuationClosure w).1 (mem_valuationClosure_trans F C hFC x hx)
  have hlF : (imageAdjoinField σ.toUniformizationState rc).toSubfield ≤ valuationClosure w F := fun x hx => hl34 x hx
  have hb := Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.pDegreeEqAndTranscendentalOfDense_of_prime p Ω w hΩ (imageAdjoinField σ.toUniformizationState rc).toSubfield (valuationClosure w F) (nextCoord σ.toUniformizationState rc) n m
    hlF hU34 (isClosedForValuation_valuationClosure w F) hdense hn hm hmn
  have hc := Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.thickOfDenseAdjoin_of_prime p Ω w hΩ (imageAdjoinField σ.toUniformizationState rc).toSubfield (valuationClosure w F) (nextCoord σ.toUniformizationState rc) n m
    hlF hU34 (isClosedForValuation_valuationClosure w F) hdense hn hm hb.1
  rw [← hCdef, hCL] at hc
  refine ⟨hc.1, hc.2, ?_⟩
  rintro ⟨q, hq0, hqU⟩
  apply hb.2 (q.map (algebraMap (imageAdjoinField σ.toUniformizationState rc) Ω))
  · exact (Polynomial.map_ne_zero_iff (algebraMap (imageAdjoinField σ.toUniformizationState rc) Ω).injective).2 hq0
  · intro i ε hε
    refine ⟨((q.coeff i : imageAdjoinField σ.toUniformizationState rc) : Ω), (q.coeff i).2, ?_⟩
    rw [Polynomial.coeff_map]
    simpa using hε
  · rw [Polynomial.eval_map, ← Polynomial.aeval_def]
    exact hqU

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeFieldConditions

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeFieldConditions

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeNextChart

variable (p : ℕ) [Fact p.Prime]

def TaylorExpansionHasseOfStepHypotheses : Prop :=
  ForallStateContextOfSubfield.{u} p fun Ω _ _ w κ₀ K₀ n r₀ d₀ ψ => ∀ (σ : ThickUniformizationState p w κ₀ K₀ (n + 1) r₀ d₀ ψ) (j : ℕ) (a : Ω)
    (rc : StepRecord p w σ.toUniformizationState), StepHypotheses σ j a rc → TaylorExpansionHasse σ.toUniformizationState rc

def FieldConditions {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0} {κ₀ : Subfield Ω} {K₀ : Set Ω}
    {n₀ r₀ d₀ : ℕ} {ψ : Ω} (σ : UniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (rc : StepRecord p w σ) : Prop :=
  PDegreeDrops σ rc ∧ Algebra.trdeg (groundImage σ rc) (imageAdjoinField σ rc) + 1 = (n₀ : Cardinal) ∧ Function.Injective rc.sig

def FieldConditionsForAllStates : Prop :=
  ForallStateContextOfSubfield.{u} p fun Ω _ _ w κ₀ K₀ n r₀ d₀ ψ => ∀ (σ : ThickUniformizationState p w κ₀ K₀ (n + 1) r₀ d₀ ψ) (j : ℕ) (a : Ω)
    (rc : StepRecord p w σ.toUniformizationState), StepHypotheses σ j a rc → FieldConditions p σ.toUniformizationState rc

def ReexpansionPotentialMulPowLe : Prop :=
  ForallStateContextOfSubfield.{u} p fun Ω _ _ w κ₀ K₀ n r₀ d₀ ψ => ∀ (σ : ThickUniformizationState p w κ₀ K₀ (n + 1) r₀ d₀ ψ) (j : ℕ) (a : Ω)
    (rc : StepRecord p w σ.toUniformizationState), StepHypotheses σ j a rc → HasNextFieldInvariants σ.toUniformizationState rc →
    ∀ ch : CoordinateChart p w (groundImage σ.toUniformizationState rc) (imageAdjoinField σ.toUniformizationState rc), IsNextChart σ.toUniformizationState rc ch →
    ∃ Ψ' : ℕ → Ω, (∀ i, Ψ' i ∈ adicCompletion w ch.ambientSubring) ∧ ValuationHasSum w (fun i => Ψ' i * nextCoord σ.toUniformizationState rc ^ i) ψ ∧
      potential w (imageAdjoinField σ.toUniformizationState rc : Set Ω) (nextCoord σ.toUniformizationState rc) Ψ' * (p ^ j : ℕ) ≤ σ.potential

variable {p}

theorem hasNextFieldInvariants_of_taylorExpansionHasse (hT : TaylorExpansionHasseOfStepHypotheses.{u} p) (hR : FieldConditionsForAllStates.{u} p) : HasNextFieldInvariantsOfStepHypotheses.{u} p := by
  intro Ω _ _ _ w hΩ κ₀ K₀ n r₀ d₀ ψ hψ hMonomialChartUniformization hK σ j a rc hH
  have hC : ExchangeStepData p w σ j a rc := hH.2.2.1.1.1
  have hE : ∀ g : rc.Sp.ambientSubring, w (rc.sig g - (g : Ω)) ≤ w rc.δ₀ := hH.2.2.2.2
  have hTay := hT Ω w hΩ κ₀ K₀ n r₀ d₀ ψ hψ hMonomialChartUniformization hK σ j a rc hH
  obtain ⟨hPDegreeDrops, htr, hinj⟩ := hR Ω w hΩ κ₀ K₀ n r₀ d₀ ψ hψ hMonomialChartUniformization hK σ j a rc hH
  obtain ⟨hth, hthU, htrans⟩ := isThick_and_transcendental_of_pDegreeDrops hΩ hK σ j a rc hC hTay hPDegreeDrops
  have hvff := isRankOneFunctionFieldValuation_of_injective σ j a rc hH.2.2.1.1 hH.2.2.1.2 hE hinj
  obtain ⟨hin, hUin⟩ := imageAdjoinField_inValuationClosure_and_nextCoord_approx hΩ hK σ j a rc hC
  obtain ⟨hrrU, hddU⟩ := rationalRank_residueTrdeg_sup_nextCoord hΩ hK σ j a rc hC hE hTay
  exact ⟨hvff, hth, htr, hin, rationalRank_imageAdjoinField hΩ hK σ j a rc hC, residueTrdeg_imageAdjoinField hΩ hK σ j a rc hC hE, hUin,
    dense_adjoin_nextCoord_of_taylorExpansionHasse σ j a rc hC hTay, hthU, hrrU, hddU, htrans, hinj⟩

theorem expansionInNextCoord_of_taylorExpansionHasse (hT : TaylorExpansionHasseOfStepHypotheses.{u} p) (hR : ReexpansionPotentialMulPowLe.{u} p) : ExpansionInNextCoord.{u} p := by
  intro Ω _ _ _ w hΩ κ₀ K₀ n r₀ d₀ ψ hψ hMonomialChartUniformization hK σ j a rc hH hF ch hCh
  have hC : ExchangeStepData p w σ j a rc := hH.2.2.1.1.1
  have hTay := hT Ω w hΩ κ₀ K₀ n r₀ d₀ ψ hψ hMonomialChartUniformization hK σ j a rc hH
  exact ⟨ambientSubring_subset_adicCompletion_nextRing σ j a rc hC hTay ch hCh, hR Ω w hΩ κ₀ K₀ n r₀ d₀ ψ hψ hMonomialChartUniformization hK σ j a rc hH hF ch hCh⟩

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeFieldConditions

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeFieldConditions

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeNextChart

variable {p : ℕ} [Fact p.Prime]

theorem taylorExpansionHasse_of_stepHypotheses : TaylorExpansionHasseOfStepHypotheses.{u} p := by
  intro Ω _ _ _ w hΩ κ₀ K₀ n r₀ d₀ ψ hψ hMonomialChartUniformization hK σ j a rc hH
  exact taylorExpansionHasse_of_isCoordPBasis hΩ σ j a rc hH.2.2.1.1.1 hH.2.2.2
    (Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.chartCoordsArePBasis p Ω w σ.κ σ.l σ.ffin σ.vff rc.Sp)

theorem fieldProperties_of_fieldConditions (hR : FieldConditionsForAllStates.{u} p) : HasNextFieldInvariantsOfStepHypotheses.{u} p := hasNextFieldInvariants_of_taylorExpansionHasse taylorExpansionHasse_of_stepHypotheses hR

theorem expansionInNextCoord_of_reexpansionPotentialMulPowLe (hR : ReexpansionPotentialMulPowLe.{u} p) : ExpansionInNextCoord.{u} p := expansionInNextCoord_of_taylorExpansionHasse taylorExpansionHasse_of_stepHypotheses hR

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeFieldConditions
