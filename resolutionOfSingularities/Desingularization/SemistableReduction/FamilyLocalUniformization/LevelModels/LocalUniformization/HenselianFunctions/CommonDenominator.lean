import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HenselianFunctions.AutStableHenselization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.GaussTupleNormBounds
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.GaussTupleAppend
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace BallDynamics
namespace CompatibleIsometry
open Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω}
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.GaussTupleNorms

theorem exists_productChartRing_point_of_isometric (C : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationChart (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) L) {N : ℕ} {a : Fin N → Ω} (hGa : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) L.val a 1)
    (Q : C.R →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω) (hQ : ∀ f : C.R, ‖Q f‖ = ‖(f : Ω)‖) (M : IntermediateField k Ω) (hQM : ∀ f, Q f ∈ M)
    {b : Fin N → Ω} (hb : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) M.val b 1) :
    ∃ π : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing C a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω, (∀ f : C.R, π (Subalgebra.inclusion (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.chart_ring_le_productChartRing C a) f) = Q f) ∧
      (∀ l (f : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing C a), (f : Ω) = a l → π f = b l) ∧
      ∀ f : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing C a, ‖π f‖ ≤ 1 ∧ (‖(f : Ω)‖ < 1 → ‖π f‖ < 1) := by
  classical
  set B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω := C.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (Set.range a) with hBdef
  have hRL : ∀ f ∈ C.R, f ∈ L := fun f hf => Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.mem_of_mem_chart_ring C hf
  have hb1 : ∀ i, ‖b i‖ = 1 := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.GaussTupleNorms.norm_eq_one_of_isGaussTuple hb
  have ha1 : ∀ i, ‖a i‖ = 1 := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.GaussTupleNorms.norm_eq_one_of_isGaussTuple hGa
  have hR1 : ∀ f : C.R, ‖(f : Ω)‖ ≤ 1 := fun f => Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.FlowRingFormIffBallForm.norm_le_one_of_mem_ring C f.2
  have hQ1 : ∀ f : C.R, ‖Q f‖ ≤ 1 := fun f => (hQ f).trans_le (hR1 f)
  let φ := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.pointOnAdjoin C.R hRL hGa Q b
  have key : ∀ p : MvPolynomial (Fin N) C.R, ‖eval₂ (Q : C.R →+* Ω) b p‖ ≤ 1 ∧
      (‖Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.evalAtTuple C.R a p‖ < 1 → ‖eval₂ (Q : C.R →+* Ω) b p‖ < 1) ∧
      (‖Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.evalAtTuple C.R a p‖ = 1 → ‖eval₂ (Q : C.R →+* Ω) b p‖ = 1) := by
    intro p
    have hle := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.GaussTupleNorms.norm_eval₂_le_one_of_norm_coeff_le_one hb1 (Q : C.R →+* Ω) p fun d => hQ1 _
    have hc : ∀ d, ‖((p.coeff d : C.R) : Ω)‖ ≤ ‖Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.evalAtTuple C.R a p‖ := fun d => by
      have h := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.nnnorm_coeff_le_nnnorm_eval₂_of_isGaussTuple C.R hRL hGa p d
      rw [← Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.evalAtTuple_apply] at h
      exact_mod_cast h
    refine ⟨hle, fun hlt => Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.GaussTupleNorms.norm_eval₂_lt_one_of_norm_coeff_lt_one hb1 _ p fun d => (hQ _).trans_lt ((hc d).trans_lt hlt), fun he => ?_⟩
    refine le_antisymm hle ?_
    by_cases hd : ∃ d, ‖((p.coeff d : C.R) : Ω)‖ = 1
    · obtain ⟨d, hd⟩ := hd
      have := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.GaussTupleNorms.norm_coeff_le_norm_eval₂_of_isGaussTuple C.R M hb Q hQM p d
      rw [(hQ _).trans hd] at this
      exact this
    · simp only [not_exists] at hd
      have : ‖Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.evalAtTuple C.R a p‖ < 1 := by
        rw [Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.evalAtTuple_apply]
        exact Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.GaussTupleNorms.norm_eval₂_lt_one_of_norm_coeff_lt_one ha1 _ p fun d => lt_of_le_of_ne (hR1 _) (hd d)
      exact absurd he this.ne
  have hφB : ∀ g : B, ‖φ g‖ ≤ 1 ∧ (‖(g : Ω)‖ < 1 → ‖φ g‖ < 1) ∧ (‖(g : Ω)‖ = 1 → ‖φ g‖ = 1) := by
    intro g
    obtain ⟨p, hp⟩ := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.exists_mvPolynomial_eq_eval₂_of_mem_sup_adjoin C.R a g.2
    rw [Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.pointOnAdjoin_eq_eval₂_of_eq_evalAtTuple C.R hRL hGa Q b g p hp, hp]
    exact key p
  have hφ0 : ∀ h : B, ‖(h : Ω)‖₊ = 1 → φ h ≠ 0 := by
    intro h h1 e
    have h1' : ‖(h : Ω)‖ = 1 := by
      have := congrArg (fun t : ℝ≥0 => (t : ℝ)) h1; simpa using this
    have := (hφB h).2.2 h1'
    rw [e, norm_zero] at this; exact zero_ne_one this
  obtain ⟨φ', hφ'⟩ := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.exists_extend_to_centerSubalgebra B φ hφ0
  have haB : ∀ i, a i ∈ B := fun i =>
    (show Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (Set.range a) ≤ B from le_sup_right) (Algebra.subset_adjoin ⟨i, rfl⟩)
  refine ⟨φ', fun f => ?_, fun l f hf => ?_, fun f => ?_⟩
  · have e : Subalgebra.inclusion (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.chart_ring_le_productChartRing C a) f =
        Subalgebra.inclusion (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.le_centerSubalgebra B) ⟨f, (show C.R ≤ B from le_sup_left) f.2⟩ := rfl
    rw [e, hφ', Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.pointOnAdjoin_eq_eval₂_of_eq_evalAtTuple C.R hRL hGa Q b _ (MvPolynomial.C f) (by simp [Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.evalAtTuple_apply])]
    simp
  · have e : f = Subalgebra.inclusion (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.le_centerSubalgebra B) ⟨a l, haB l⟩ := Subtype.ext hf
    rw [e, hφ', Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.pointOnAdjoin_eq_eval₂_of_eq_evalAtTuple C.R hRL hGa Q b _ (MvPolynomial.X l) (by simp [Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.evalAtTuple_apply]), eval₂_X]
  · have hf2 : (f : Ω) ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.localizationAtCenter (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) B := f.2
    obtain ⟨g, hg, h, hh, h1, hf⟩ := hf2
    have h1' : ‖h‖ = 1 := by
      have h2 : ‖h‖₊ = 1 := h1
      have := congrArg (fun t : ℝ≥0 => (t : ℝ)) h2; simpa using this
    have h0 : h ≠ 0 := by rintro rfl; simp at h1'
    have e : f * Subalgebra.inclusion (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.le_centerSubalgebra B) ⟨h, hh⟩ = Subalgebra.inclusion (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.le_centerSubalgebra B) ⟨g, hg⟩ :=
      Subtype.ext (by
        change (f : Ω) * h = g
        rw [hf, div_mul_cancel₀ _ h0])
    have e2 := congrArg φ' e
    rw [map_mul, hφ', hφ'] at e2
    have hn := (hφB ⟨h, hh⟩).2.2 h1'
    have hfn : ‖φ' f‖ = ‖φ ⟨g, hg⟩‖ := by
      have := congrArg norm e2
      rw [norm_mul, hn, mul_one] at this
      exact this
    rw [hfn]
    refine ⟨(hφB ⟨g, hg⟩).1, fun hlt => (hφB ⟨g, hg⟩).2.1 ?_⟩
    rw [hf, norm_div, h1', div_one] at hlt
    exact hlt

theorem exists_common_denominator {A : Type u} [CommRing A] (ev : A →+* Ω) (F : Set Ω)
    (hfr : ∀ f ∈ F, ∃ g h, ev h ≠ 0 ∧ f = ev g / ev h) {ι : Type*} (S : Finset ι) (c : ι → Ω)
    (hc : ∀ i ∈ S, c i ∈ F) : ∃ h, ev h ≠ 0 ∧ ∀ i ∈ S, ∃ g, c i * ev h = ev g := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, by simp, by simp⟩
  | insert i S hi ih =>
    obtain ⟨h, hh, H⟩ := ih fun l hl => hc l (Finset.mem_insert_of_mem hl)
    obtain ⟨g₀, h₀, hh₀, e⟩ := hfr _ (hc i (Finset.mem_insert_self _ _))
    refine ⟨h * h₀, by simp [hh, hh₀], fun l hl => ?_⟩
    rcases Finset.mem_insert.1 hl with rfl | hl
    · refine ⟨g₀ * h, ?_⟩
      rw [e, map_mul, map_mul]
      field_simp
    · obtain ⟨g, hg⟩ := H l hl
      exact ⟨g * h₀, by rw [map_mul, map_mul, ← mul_assoc, hg]⟩

theorem isGaussTuple_of_ring {A : Type u} [CommRing A] (ev : A →+* Ω) (F : IntermediateField k Ω)
    (hfr : ∀ f ∈ F, ∃ g h, ev h ≠ 0 ∧ f = ev g / ev h) {e : ℕ} (x : Fin e → Ω) (hx : ∀ i, ‖x i‖ ≤ 1)
    (hG : ∀ (q : MvPolynomial (Fin e) A) d, ‖ev (q.coeff d)‖ ≤ ‖eval₂ ev x q‖) :
    Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) F.val x 1 := by
  classical
  refine ⟨fun i => ?_, fun p d => ?_⟩
  · have h1 := hG (X i) (Finsupp.single i 1)
    rw [coeff_X, eval₂_X, if_pos rfl, map_one, norm_one] at h1
    have h2 : ‖x i‖ = 1 := le_antisymm (hx i) h1
    show ‖x i‖₊ = 1
    exact NNReal.eq (by simpa using h2)
  · simp only [Pi.one_apply, one_pow, Finset.prod_const_one, mul_one]
    obtain ⟨h, hh, H⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.exists_common_denominator ev (F : Set Ω) hfr p.support (fun d => ((p.coeff d : F) : Ω))
      (fun d _ => (p.coeff d).2)
    choose! g hg using H
    set q : MvPolynomial (Fin e) A := ∑ d ∈ p.support, monomial d (g d) with hqd
    have hq : ∀ d, ev (q.coeff d) = ((p.coeff d : F) : Ω) * ev h := by
      intro d
      by_cases hd : d ∈ p.support
      · rw [hg d hd]
        simp [hqd, coeff_sum, coeff_monomial, hd]
      · have h0 : p.coeff d = 0 := notMem_support_iff.1 hd
        simp [hqd, coeff_sum, coeff_monomial, hd, h0]
    have he : eval₂ ev x q = eval₂ (F.val : F →+* Ω) x p * ev h := by
      rw [eval₂_eq' (F.val : F →+* Ω) x p, Finset.sum_mul]
      simp only [hqd, eval₂_sum, eval₂_monomial, Finsupp.prod_pow]
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [← hg d hd]
      simp only [RingHom.coe_coe, coe_val]
      ring
    have h3 := hG q d
    rw [hq, he, norm_mul, norm_mul] at h3
    have h4 := le_of_mul_le_mul_right h3 (norm_pos_iff.2 hh)
    show ‖((p.coeff d : F) : Ω)‖₊ ≤ ‖eval₂ (F.val : F →+* Ω) x p‖₊
    exact_mod_cast h4

theorem isGaussTuple_map_of_isometry (F : IntermediateField k Ω) {N : ℕ} {x : Fin N → Ω} {r : Fin N → ℝ≥0}
    (hG : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) F.val x r) (j : Ω ≃ₐ[k] Ω) (hj : ∀ z, ‖j z‖ = ‖z‖) :
    Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (F.map (j : Ω →ₐ[k] Ω)).val (fun i => j (x i)) r := by
  have hw : ∀ z, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω (j z) = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω z := fun z => by
    show ‖j z‖₊ = ‖z‖₊
    exact NNReal.coe_injective (by simpa using hj z)
  refine ⟨fun i => by rw [hw]; exact hG.1 i, fun p d => ?_⟩
  let e : F ≃ₐ[k] F.map (j : Ω →ₐ[k] Ω) := IntermediateField.equivMap F (j : Ω →ₐ[k] Ω)
  have h := hG.2 (MvPolynomial.map (e.symm : F.map (j : Ω →ₐ[k] Ω) →+* F) p) d
  rw [MvPolynomial.coeff_map, MvPolynomial.eval₂_map] at h
  have e1 : ∀ y : F.map (j : Ω →ₐ[k] Ω), (y : Ω) = j ((e.symm y : F) : Ω) := fun y => by
    conv_lhs => rw [← e.apply_symm_apply y]
    rfl
  have e2 : MvPolynomial.eval₂ ((F.map (j : Ω →ₐ[k] Ω)).val : F.map (j : Ω →ₐ[k] Ω) →+* Ω) (fun i => j (x i)) p =
      j (MvPolynomial.eval₂ ((F.val : F →+* Ω).comp (e.symm : F.map (j : Ω →ₐ[k] Ω) →+* F)) x p) := by
    have h4 : ((F.map (j : Ω →ₐ[k] Ω)).val : F.map (j : Ω →ₐ[k] Ω) →+* Ω) =
        ((j : Ω →ₐ[k] Ω) : Ω →+* Ω).comp ((F.val : F →+* Ω).comp (e.symm : F.map (j : Ω →ₐ[k] Ω) →+* F)) :=
      RingHom.ext fun y => e1 y
    rw [h4]
    exact (MvPolynomial.eval₂_comp_left _ _ _ _).symm
  rw [e2, hw]
  have e3 : (F.map (j : Ω →ₐ[k] Ω)).val (p.coeff d) = j (F.val (e.symm (p.coeff d))) := e1 _
  rw [e3, hw]
  exact h

theorem exists_eq_div_of_le_adjoin_range {A : Type u} [CommRing A] [Algebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) A] (ev : A →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω)
    (F : IntermediateField k Ω) (hF : F ≤ IntermediateField.adjoin k (Set.range ev)) :
    ∀ f ∈ F, ∃ g h, (ev : A →+* Ω) h ≠ 0 ∧ f = (ev : A →+* Ω) g / (ev : A →+* Ω) h := by
  intro f hf
  have hf' : f ∈ IntermediateField.adjoin k ((ev.range : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω) : Set Ω) := by
    rw [AlgHom.coe_range]; exact hF hf
  obtain ⟨_, ⟨g, rfl⟩, _, ⟨h, rfl⟩, rfl⟩ := Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationLeOneSubalgebra.mem_adjoin_iff_exists_div.1 hf'
  by_cases h0 : ev h = 0
  · exact ⟨0, 1, by simp, by simp [h0]⟩
  · exact ⟨g, h, h0, rfl⟩

theorem adjoinParams_algHom_mem {F : IntermediateField k Ω} {m : ℕ} {b : Fin m → Ω} (φ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams F b →ₐ[k] Ω)
    (M : IntermediateField k Ω) (hF : ∀ (f : F) (f' : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams F b), (f : Ω) = f' → φ f' ∈ M)
    (hb : ∀ i (f' : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams F b), (f' : Ω) = b i → φ f' ∈ M) : ∀ x, φ x ∈ M := by
  have key : ∀ x (hx : x ∈ IntermediateField.adjoin F (Set.range b)) (h' : x ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams F b), φ ⟨x, h'⟩ ∈ M := by
    intro x hx
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx =>
      intro h'; obtain ⟨i, rfl⟩ := hx
      exact hb i _ rfl
    | algebraMap x =>
      intro h'; exact hF x _ rfl
    | add x y hx hy ihx ihy =>
      intro h'
      have e : (⟨x + y, h'⟩ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams F b) = ⟨x, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.mem_adjoinParams_iff.2 hx⟩ + ⟨y, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.mem_adjoinParams_iff.2 hy⟩ := rfl
      rw [e, map_add]; exact add_mem (ihx _) (ihy _)
    | inv x hx ih =>
      intro h'
      have e : (⟨x⁻¹, h'⟩ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams F b) = (⟨x, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.mem_adjoinParams_iff.2 hx⟩ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams F b)⁻¹ := rfl
      rw [e, map_inv₀]; exact inv_mem (ih _)
    | mul x y hx hy ihx ihy =>
      intro h'
      have e : (⟨x * y, h'⟩ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams F b) = ⟨x, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.mem_adjoinParams_iff.2 hx⟩ * ⟨y, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.mem_adjoinParams_iff.2 hy⟩ := rfl
      rw [e, map_mul]; exact mul_mem (ihx _) (ihy _)
  intro x
  exact key x (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.mem_adjoinParams_iff.1 x.2) x.2

end
end CompatibleIsometry
end BallDynamics
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases
