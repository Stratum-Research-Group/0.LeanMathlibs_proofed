import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.TateAlgebraSeries
import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.TateAlgebraPowerBounded
open MvPowerSeries Filter Topology

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.RelationIdeals
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E] [CompleteSpace E] (K' : Subfield E)

lemma affine_eval_C {R : Type u} [NormedCommRing R] [IsUltrametricDist R] {σ : Type} (φ : ↥K' →+* R)
    (w : σ → R) (c : ↥K') : tateEval φ w (tateCoeff c) = φ c := by
  have := eval_polynomial (φ := φ) (w := w) (MvPolynomial.C c)
  rwa [show tatePolynomial (MvPolynomial.C c) = (tateCoeff c : TateCarrier σ ↥K') from MvPolynomial.eval₂_C _ _ _,
    MvPolynomial.eval₂_C] at this

lemma affine_toRestrictedSeries {N : ℕ} (z : Fin N → E) {ρ : ℝ} {y : E} (h : MemTateAlgebra K' z ρ y) :
    ∃ f : TateCarrier (Fin N) ↥K', ‖f‖ ≤ ρ ∧ tateEval K'.subtype z f = y := by
  obtain ⟨c, hr, hc, rfl⟩ := h
  have h0 : 0 ≤ ρ := (norm_nonneg _).trans (hc 0).2
  let c' : MvPowerSeries (Fin N) ↥K' := fun I => ⟨coeff I c, (hc I).1⟩
  have hcc : ∀ I, coeff I c' = ⟨coeff I c, (hc I).1⟩ := fun I => rfl
  have hr' : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted c' := by
    intro ε hε
    refine (hr ε hε).subset fun I hI => ?_
    simp only [Set.mem_ofPred_eq] at hI ⊢
    rw [hcc] at hI; exact hI
  have hmap : map K'.subtype c' = c := by
    ext I; rw [coeff_map, hcc]; rfl
  refine ⟨mkExtension c' hr', ?_, ?_⟩
  · rw [norm_restrictedSeries, series_mk]
    exact supNorm_le h0 fun I => by rw [hcc]; exact (hc I).2
  · rw [← hmap]; rfl

lemma affine_ofRestrictedSeries {N : ℕ} (z : Fin N → E) {ρ : ℝ} (f : TateCarrier (Fin N) ↥K') (hf : ‖f‖ ≤ ρ) :
    MemTateAlgebra K' z ρ (tateEval K'.subtype z f) := by
  refine ⟨map K'.subtype (series f), ?_, fun I => ⟨?_, ?_⟩, rfl⟩
  · intro ε hε
    refine (isRestricted_series f ε hε).subset fun I hI => ?_
    simp only [Set.mem_ofPred_eq, coeff_map] at hI ⊢
    exact hI
  · rw [coeff_map]; exact (coeff I (series f)).2
  · rw [coeff_map]; exact (coeff_le_norm f I).trans hf

end

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E] [CompleteSpace E] (K' : Subfield E)

lemma affine_comp (hK' : IsClosed (K' : Set E)) {M m : ℕ} (x : Fin M → E) (hx : ∀ a, ‖x a‖ ≤ 1)
    (w : Fin m → E) (fw : Fin m → TateCarrier (Fin M) ↥K') (hfw : ∀ l, ‖fw l‖ ≤ 1)
    (hfw' : ∀ l, tateEval K'.subtype x (fw l) = w l) {ρ : ℝ} {y : E} (h : MemTateAlgebra K' w ρ y) :
    ∃ f : TateCarrier (Fin M) ↥K', ‖f‖ ≤ ρ ∧ tateEval K'.subtype x f = y := by
  have : CompleteSpace ↥K' := hK'.completeSpace_coe
  have hφ : ∀ c : ↥K', ‖K'.subtype c‖ ≤ ‖c‖ := fun c => le_rfl
  have h1 : ‖(1 : E)‖ ≤ 1 := by rw [norm_one]
  obtain ⟨g, hg, rfl⟩ := affine_toRestrictedSeries K' w h
  have hC : ∀ c : ↥K', ‖tateCoeff (σ := Fin M) c‖ ≤ ‖c‖ := fun c => (norm_C c).le
  refine ⟨tateEval tateCoeff fw g, (norm_eval_le hC norm_one_restrictedSeries hfw g).trans hg, ?_⟩
  have := map_eval hC norm_one_restrictedSeries hfw (tateEvalHom hφ h1 hx) (continuous_eval hφ h1 hx) g
  rw [evalHom_apply] at this
  rw [this]
  congr 1
  · ext c; simp [affine_eval_C]
  · funext l; simp [hfw']

lemma affine_mem {M : ℕ} (x : Fin M → E) (hx : ∀ a, ‖x a‖ ≤ 1) (A : Subring E)
    (hA : IsClosed (A : Set E)) (hxA : ∀ a, x a ∈ A) (hKA : ∀ c ∈ K', c ∈ A)
    (f : TateCarrier (Fin M) ↥K') : tateEval K'.subtype x f ∈ A := by
  have h := Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.MinimalTateAlgebra.mem_tateAlgebra_of_inTateAlgebra hx (affine_ofRestrictedSeries K' x f le_rfl)
  have hPW : (Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.MinimalTateAlgebra.powerSeries K' x : Set E) ⊆ A := by
    rintro _ ⟨Q, rfl⟩
    exact MvPolynomial.eval₂_mem (fun I _ => hKA _ (Q.coeff I).2) (fun i => hxA i)
  have := closure_minimal hPW hA
  rw [← Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.MinimalTateAlgebra.coe_tateAlgebra] at this
  exact this h

end

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.RelationIdeals
