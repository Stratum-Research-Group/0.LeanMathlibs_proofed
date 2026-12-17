import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HahnSeriesFields.BoundaryParameterPreimage
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.GaussTupleAlgebraicIndependence
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.FieldTheory.AlgebraicClosure
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases
namespace SecondChartPoints
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem isIntegral_of_ringHom_comm {A B : Type u} [CommRing A] [CommRing B] [Algebra A Ω] [Algebra B Ω] (φ : A →+* B)
    (hφ : ∀ x, algebraMap B Ω (φ x) = algebraMap A Ω x) {g : Ω} (hg : IsIntegral A g) : IsIntegral B g := by
  obtain ⟨p, hp, hev⟩ := hg
  refine ⟨p.map φ, hp.map φ, ?_⟩
  rw [Polynomial.eval₂_map]
  have e : (algebraMap B Ω).comp φ = algebraMap A Ω := RingHom.ext hφ
  rw [e]
  exact hev

theorem mem_algebraicClosure_of_mem_localHenselization {L : IntermediateField k Ω} (C : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationChart (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) L) {g : Ω} (hg : g ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.localHenselization (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) C.R) :
    g ∈ algebraicClosure L Ω := by
  obtain ⟨G, θ₀, θ, hmon, hcoef, -, hroot, -, -, hgc⟩ := hg
  set M : IntermediateField k Ω := (algebraicClosure L Ω).restrictScalars k with hM
  have hLM : ∀ x ∈ L, x ∈ M := fun x hx => by
    show x ∈ algebraicClosure L Ω
    rw [mem_algebraicClosure_iff]
    exact isAlgebraic_algebraMap (⟨x, hx⟩ : L)
  have hcen : ∀ x ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.localizationAtCenter (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) C.R, x ∈ L := by
    rintro _ ⟨p, hp, q, hq, -, rfl⟩
    exact div_mem (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.mem_of_mem_chart_ring C hp) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.mem_of_mem_chart_ring C hq)
  have hθ : θ ∈ M := by
    show θ ∈ algebraicClosure L Ω
    rw [mem_algebraicClosure_iff, isAlgebraic_iff_isIntegral]
    have hl : G ∈ Polynomial.lifts (algebraMap L Ω) := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro i
      exact ⟨⟨G.coeff i, hcen _ (hcoef i)⟩, rfl⟩
    obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_degree_eq_and_monic hl hmon
    refine ⟨q, hqm, ?_⟩
    rw [Polynomial.eval₂_eq_eval_map, hq, hroot]
  have hsup : C.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) {θ} ≤ M.toSubalgebra.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) := by
    refine sup_le (fun x hx => hLM x (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.mem_of_mem_chart_ring C hx)) ?_
    rw [Algebra.adjoin_le_iff, Set.singleton_subset_iff]
    exact hθ
  obtain ⟨p, hp, q, hq, -, rfl⟩ := hgc
  exact div_mem (hsup hp) (hsup hq)

theorem mem_algebraicClosure_trans {F L : IntermediateField k Ω} (hLF : ∀ x ∈ L, x ∈ algebraicClosure F Ω) {g : Ω}
    (hg : g ∈ algebraicClosure L Ω) : g ∈ algebraicClosure F Ω := by
  rw [mem_algebraicClosure_iff, isAlgebraic_iff_isIntegral] at hg ⊢
  let A := algebraicClosure F Ω
  let φ : L →+* A :=
    { toFun := fun x => ⟨x, hLF x x.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hA : IsIntegral A g := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.SecondChartPoints.isIntegral_of_ringHom_comm φ (fun _ => rfl) hg
  exact isIntegral_trans (R := F) (A := A) g hA

theorem mem_ring_of_mem_algebraicClosure {L F : IntermediateField k Ω} (C : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationChart (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) L) (hLF : L ≤ F) {N : ℕ} {a : Fin N → Ω}
    (hG : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) F.val a 1) (f : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing C a) (hf : (f : Ω) ∈ algebraicClosure F Ω) : (f : Ω) ∈ C.R := by
  have hGL : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) L.val a 1 := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.isGaussTuple_of_le hLF hG
  let A := algebraicClosure F Ω
  have hE : AlgebraicIndependent A a := (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.BallPointCompatibility.algebraicIndependent_of_isGaussTuple hG).extendScalars A
  obtain ⟨g, hg, h, hh, h1, hfe⟩ := (f.2 : (f : Ω) ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.localizationAtCenter (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (C.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (Set.range a)))
  obtain ⟨G, rfl⟩ := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.exists_mvPolynomial_eq_eval₂_of_mem_sup_adjoin C.R a hg
  obtain ⟨H, rfl⟩ := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.exists_mvPolynomial_eq_eval₂_of_mem_sup_adjoin C.R a hh
  have hRA : ∀ x ∈ C.R, x ∈ A := fun x hx => by
    rw [mem_algebraicClosure_iff]
    exact isAlgebraic_algebraMap (⟨x, hLF (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.mem_of_mem_chart_ring C hx)⟩ : F)
  let ψ : C.R →+* A :=
    { toFun := fun x => ⟨x, hRA x x.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hψ : (algebraMap A Ω).comp ψ = (C.R.val : C.R →+* Ω) := rfl
  let fA : A := ⟨f, hf⟩
  have hh0 : MvPolynomial.eval₂ (C.R.val : C.R →+* Ω) a H ≠ 0 := by
    intro e
    rw [e, map_zero] at h1
    exact zero_ne_one h1
  have hH0 : H ≠ 0 := by
    rintro rfl
    exact hh0 (by simp)
  set P : MvPolynomial (Fin N) A := MvPolynomial.C fA * MvPolynomial.map ψ H - MvPolynomial.map ψ G with hP
  have hP0 : P = 0 := by
    apply hE
    rw [map_zero, hP, map_sub, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_def, MvPolynomial.aeval_def,
      MvPolynomial.eval₂_map, MvPolynomial.eval₂_map, hψ]
    show (f : Ω) * _ - _ = 0
    rw [hfe, div_mul_cancel₀ _ hh0, sub_self]
  obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.1 hH0
  have hc := congrArg (MvPolynomial.coeff d) hP0
  rw [hP, MvPolynomial.coeff_sub, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, MvPolynomial.coeff_map,
    MvPolynomial.coeff_zero_apply, sub_eq_zero] at hc
  have hc' := congrArg (fun z : A => (z : Ω)) hc
  simp only [MulMemClass.coe_mul] at hc'
  have hd' : ((H.coeff d : C.R) : Ω) ≠ 0 := fun e => hd (Subtype.ext e)
  have hfL : (f : Ω) ∈ L := by
    have e : (f : Ω) = ((G.coeff d : C.R) : Ω) / ((H.coeff d : C.R) : Ω) := by
      rw [eq_div_iff hd']
      exact hc'
    rw [e]
    exact div_mem (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.mem_of_mem_chart_ring C (G.coeff d).2) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.mem_of_mem_chart_ring C (H.coeff d).2)
  exact Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.mem_ring_of_mem_productChartRing_of_mem_field C hGL f hfL

end SecondChartPoints
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords
