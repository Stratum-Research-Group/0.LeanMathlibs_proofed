import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.NormLtOneIdeal
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts
namespace LocalHenselianPoints
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem exists_isHenselianFunctionWithResidue_henselRoot [CompleteSpace Ω] {A : Type u} [CommRing A] {I : Ideal A} (GR : A[X]) (t₀ : A)
    (hG : GR.eval t₀ ∈ I) (hJ : ∃ u, u * (derivative GR).eval t₀ - 1 ∈ I) :
    ∃ yf : (A →+* Ω) → Ω, IsHenselianFunctionWithResidue I yf t₀ ∧
      ∀ π, IsAdmissiblePoint I π → ∀ x : Ω, GR.eval₂ π x = 0 → ‖x - π t₀‖ < 1 → yf π = x := by
  classical
  obtain ⟨q, e, hqy, hsol⟩ := IsHenselianFunction.exists_henselSystem_of_fintype (F := Ω) (I := I) (κ := Unit)
    (fun _ => GR.toMvPolynomial ()) (fun _ => t₀)
    (fun _ => by rw [MvPolynomial.aeval_toMvPolynomial, Polynomial.coe_aeval_eq_eval]; exact hG)
    (by
      obtain ⟨u, hu⟩ := hJ
      refine ⟨u, ?_⟩
      rw [Matrix.det_unique]
      change u * MvPolynomial.aeval (fun _ => t₀) (MvPolynomial.pderiv () (GR.toMvPolynomial ())) - 1 ∈ I
      rw [pderiv_toMvPolynomial, MvPolynomial.aeval_toMvPolynomial, Polynomial.coe_aeval_eq_eval]
      exact hu)
  let yf : (A →+* Ω) → Ω := fun π => if hs : ∃ y, q.IsHenselSolution π y then Classical.choose hs (e ()) else 0
  have key : ∀ π, IsAdmissiblePoint I π → ∀ y, q.IsHenselSolution π y → yf π = y (e ()) := by
    intro π hπ y hy
    have hs : ∃ y, q.IsHenselSolution π y := ⟨y, hy⟩
    simp only [yf, dif_pos hs]
    obtain ⟨y', -, hu⟩ := IsHenselianFunction.existsUnique_isHenselSolution q π hπ
    rw [hu _ (Classical.choose_spec hs), hu _ hy]
  refine ⟨yf, ⟨q, MvPolynomial.X (e ()), ?_, fun π hπ y hy => ?_⟩, fun π hπ x hx hxn => ?_⟩
  · rw [MvPolynomial.aeval_X, hqy, sub_self]; exact zero_mem _
  · rw [MvPolynomial.eval₂_X]; exact key π hπ y hy
  · have hy : q.IsHenselSolution π (fun _ => x) := by
      refine (hsol π _).2 ⟨fun _ => ?_, fun _ => ?_⟩
      · have : ((fun _ => x) ∘ e : Unit → Ω) = fun _ => x := rfl
        rw [this, eval₂_toMvPolynomial]; exact hx
      · exact hxn
    exact key π hπ _ hy

variable {K : IntermediateField k Ω}

theorem norm_le_one_of_mem_chart_ring (C : ValuationChart (normValuation Ω) K) : ∀ f ∈ C.R, ‖f‖ ≤ 1 := fun _ hf => normValuation_le_one_iff.1 (C.valuation_le_one hf)

theorem exists_inv_of_norm_eq_one (C : ValuationChart (normValuation Ω) K) (b : C.R) (hb : ‖(b : Ω)‖ = 1) : ∃ u : C.R, u * b = 1 := by
  have h0 : (b : Ω) ≠ 0 := by
    intro h
    rw [h, norm_zero] at hb
    exact zero_ne_one hb
  have hm' : ∀ x ∈ C.R, ‖x‖ = 1 → x⁻¹ ∈ C.R := fun x hx hx1 => by
    rw [← C.centerSubalgebra_ring]
    exact ⟨1, one_mem _, x, hx, normValuation_eq_one_iff.2 hx1, by rw [one_div]⟩
  have hm : (b : Ω)⁻¹ ∈ C.R := hm' _ b.2 hb
  exact ⟨⟨_, hm⟩, Subtype.ext (inv_mul_cancel₀ h0)⟩

theorem exists_aeval_eq_of_mem_sup_adjoin (R : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) (θ : Ω) {x : Ω} (hx : x ∈ R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) {θ}) :
    ∃ P : R[X], aeval θ P = x := by
  have e : Set.range (fun _ : Fin 1 => θ) = {θ} := Set.range_const
  have h1 := (AdjoinedChartRings.mem_adjoin_range_iff_mem_sup_adjoin R (fun _ : Fin 1 => θ) x).2 (by rwa [e])
  rw [e, Algebra.adjoin_singleton_eq_range_aeval] at h1
  obtain ⟨P, hP⟩ := h1
  exact ⟨P, hP⟩

theorem map_aeval_eq_eval₂_comp_inclusion {R S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω} (h : R ≤ S) (π : S →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) (θ : S)
    (hmem : ∀ P : R[X], aeval (θ : Ω) P ∈ S) (P : R[X]) :
    π ⟨aeval (θ : Ω) P, hmem P⟩ = P.eval₂ ((π.comp (Subalgebra.inclusion h) : R →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) : R →+* Ω) (π θ) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    have e : (⟨aeval (θ : Ω) (p + q), hmem _⟩ : S) = ⟨aeval (θ : Ω) p, hmem p⟩ + ⟨aeval (θ : Ω) q, hmem q⟩ :=
      Subtype.ext (by simp)
    rw [e, map_add, hp, hq, eval₂_add]
  | monomial n a =>
    have e : (⟨aeval (θ : Ω) (monomial n a), hmem _⟩ : S) = Subalgebra.inclusion h a * θ ^ n :=
      Subtype.ext (by simp [aeval_monomial])
    rw [e, map_mul, map_pow, eval₂_monomial]
    rfl

end LocalHenselianPoints
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
