import Desingularization.SemistableReduction.StableCharts.HenselianMaps
open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.ExistsChartTowerInvertingActions
open Desingularization.HenselianFunctions.IsHenselianFunction

section
variable {K : Type u} [Field K] (v : Valuation K ℝ≥0)
variable {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F]
variable {B B₀ : Type u} [CommRing B] [CommRing B₀]

theorem isHenselianMap_evalPoint {R : Subring K} (hR : R ≤ v.integer) {J : Ideal B} {κ : B₀ →+* B}
    {Pt : (B →+* F) → (R →+* F)} (hPt : IsHenselianMap J (HenselianExtensionMap.idealValuationLtOne v R hR) κ (RingHom.id R) Pt)
    {e : ℕ} (p : (B →+* F) → Fin e → F) (p₀ : Fin e → B) (hp : ∀ i, Desingularization.HenselianFunctions.IsHenselianFunctionWithResidue J (fun π => p π i) (p₀ i)) :
    IsHenselianMap J (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v R e) κ C (fun π => Desingularization.HenselianFunctions.evalPoint (Pt π) (p π)) := by
  obtain ⟨τ, h1, h2, h3⟩ := hPt
  refine ⟨eval₂Hom τ (fun i => Ideal.Quotient.mk J (p₀ i)), fun b a ha => ?_, fun b hb => ?_, fun c => ?_⟩
  · exact Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_eval₂ Pt τ h1 p p₀ hp b a ha
  · have : Desingularization.HenselianFunctions.maximalIdealMvPolynomial v R e ≤ RingHom.ker (eval₂Hom τ (fun i => Ideal.Quotient.mk J (p₀ i))) :=
      Ideal.span_le.2 (by
        rintro _ ⟨r, hr, rfl⟩
        simp only [SetLike.mem_coe, RingHom.mem_ker, eval₂Hom_C]
        exact h2 r hr)
    exact this hb
  · obtain ⟨c', hc'⟩ := h3 c
    exact ⟨c', by simpa using hc'⟩

theorem isHenselianMap_comp_C (R : Subring K) (hR : R ≤ v.integer) (m : ℕ) :
    IsHenselianMap (F := F) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v R m) (HenselianExtensionMap.idealValuationLtOne v R hR) (C : R →+* MvPolynomial (Fin m) R) (RingHom.id R)
      (fun π => π.comp C) :=
  isHenselianMap_precomp_ringHom C (fun r hr => Ideal.subset_span ⟨r, hr, rfl⟩) (fun c => ⟨c, rfl⟩)

theorem isHenselianMap_comp_inclusion {R R' : Subring K} (hR : R ≤ v.integer) (h : R' ≤ R) {J : Ideal B} {κ : B₀ →+* B}
    {Pt : (B →+* F) → (R →+* F)} (hPt : IsHenselianMap J (HenselianExtensionMap.idealValuationLtOne v R hR) κ (RingHom.id R) Pt) :
    IsHenselianMap J (HenselianExtensionMap.idealValuationLtOne v R' (h.trans hR)) κ (RingHom.id R') (fun π => (Pt π).comp (Subring.inclusion h)) :=
  isHenselianMap_comp hPt (isHenselianMap_precomp_ringHom (Subring.inclusion h) (fun _ hb => hb) (fun c => ⟨Subring.inclusion h c, rfl⟩))

theorem isHenselianFunction_eq_of_eq_at_injective (R : Subring K) (hR : R ≤ v.integer) (hn : IsIntegrallyClosed R) {e : ℕ}
    {f g : (MvPolynomial (Fin e) R →+* F) → F} (hf : Desingularization.HenselianFunctions.IsHenselianFunction (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v R e) f) (hg : Desingularization.HenselianFunctions.IsHenselianFunction (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v R e) g)
    (π₀ : MvPolynomial (Fin e) R →+* F) (hπ₀ : Desingularization.HenselianFunctions.IsAdmissible (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v R e) π₀) (hinj : Function.Injective π₀)
    (h0 : f π₀ = g π₀) : ∀ π, Desingularization.HenselianFunctions.IsAdmissible (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v R e) π → f π = g π := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  have hd : Desingularization.HenselianFunctions.IsHenselianFunction (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v R e) (fun π => f π - g π) :=
    ⟨a + -b, Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_congr (Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_add ha (Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_neg hb)) (fun π _ => by ring)⟩
  have := henselianFunctionIdentityPrinciple_of_closureProperties Desingularization.HenselianFunctions.henselian_function_axioms (MvPolynomial (Fin e) R) F (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v R e) inferInstance
    (HenselianExtensionMap.isIntegrallyClosed_mvPolynomial_fin R e) (HenselianExtensionMap.maximalIdealMvPolynomial_isPrime v R hR e) _ hd π₀ hπ₀ hinj (by rw [h0, sub_self])
  intro π hπ
  exact sub_eq_zero.1 (this π hπ)

end
end Desingularization.SemistableReduction.FormalFlows.ExistsChartTowerInvertingActions
