import Desingularization.SemistableReduction.InitialFrames.TateAlgebraSeries
import Desingularization.SemistableReduction.OrthonormalFrames.TateClosure
open MvPowerSeries Filter Topology

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.FrameExtension
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AffinoidFrames

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E] [CompleteSpace E] (K' : Subfield E)

lemma tateEval_tateConst_of_subfield {R : Type u} [NormedCommRing R] [IsUltrametricDist R] {σ : Type} (φ : ↥K' →+* R)
    (w : σ → R) (c : ↥K') : tateEval φ w (tateConst c) = φ c := by
  have := tateEval_ofPolynomial (φ := φ) (w := w) (MvPolynomial.C c)
  rwa [show ofPolynomial (MvPolynomial.C c) = (tateConst c : TateAlgebra σ ↥K') from MvPolynomial.eval₂_C _ _ _,
    MvPolynomial.eval₂_C] at this

lemma exists_tateEval_eq_of_memTateAlgebra {N : ℕ} (z : Fin N → E) {ρ : ℝ} {y : E} (h : MemTateAlgebra K' z ρ y) :
    ∃ f : TateAlgebra (Fin N) ↥K', ‖f‖ ≤ ρ ∧ tateEval K'.subtype z f = y := by
  obtain ⟨c, hr, hc, rfl⟩ := h
  have h0 : 0 ≤ ρ := (norm_nonneg _).trans (hc 0).2
  let c' : MvPowerSeries (Fin N) ↥K' := fun I => ⟨coeff I c, (hc I).1⟩
  have hcc : ∀ I, coeff I c' = ⟨coeff I c, (hc I).1⟩ := fun I => rfl
  have hr' : Desingularization.NonarchimedeanAnalysis.IsRestricted c' := by
    intro ε hε
    refine (hr ε hε).subset fun I hI => ?_
    simp only [Set.mem_ofPred_eq] at hI ⊢
    rw [hcc] at hI; exact hI
  have hmap : map K'.subtype c' = c := by
    ext I; rw [coeff_map, hcc]; rfl
  refine ⟨mkOfIsRestr c' hr', ?_, ?_⟩
  · rw [norm_eq_supNorm_toSeries, toSeries_mkOfIsRestr]
    exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le h0 fun I => by rw [hcc]; exact (hc I).2
  · rw [← hmap]; rfl

lemma memTateAlgebra_tateEval {N : ℕ} (z : Fin N → E) {ρ : ℝ} (f : TateAlgebra (Fin N) ↥K') (hf : ‖f‖ ≤ ρ) :
    MemTateAlgebra K' z ρ (tateEval K'.subtype z f) := by
  refine ⟨map K'.subtype (toSeries f), ?_, fun I => ⟨?_, ?_⟩, rfl⟩
  · intro ε hε
    refine (isRestr_toSeries f ε hε).subset fun I hI => ?_
    simp only [Set.mem_ofPred_eq, coeff_map] at hI ⊢
    exact hI
  · rw [coeff_map]; exact (coeff I (toSeries f)).2
  · rw [coeff_map]; exact (norm_coeff_toSeries_le f I).trans hf

end

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E] [CompleteSpace E] (K' : Subfield E)

lemma exists_tateEval_eq_of_memTateAlgebra_comp (hK' : IsClosed (K' : Set E)) {M m : ℕ} (x : Fin M → E) (hx : ∀ a, ‖x a‖ ≤ 1)
    (w : Fin m → E) (fw : Fin m → TateAlgebra (Fin M) ↥K') (hfw : ∀ l, ‖fw l‖ ≤ 1)
    (hfw' : ∀ l, tateEval K'.subtype x (fw l) = w l) {ρ : ℝ} {y : E} (h : MemTateAlgebra K' w ρ y) :
    ∃ f : TateAlgebra (Fin M) ↥K', ‖f‖ ≤ ρ ∧ tateEval K'.subtype x f = y := by
  have : CompleteSpace ↥K' := hK'.completeSpace_coe
  have hφ : ∀ c : ↥K', ‖K'.subtype c‖ ≤ ‖c‖ := fun c => le_rfl
  have h1 : ‖(1 : E)‖ ≤ 1 := by rw [norm_one]
  obtain ⟨g, hg, rfl⟩ := exists_tateEval_eq_of_memTateAlgebra K' w h
  have hC : ∀ c : ↥K', ‖tateConst (σ := Fin M) c‖ ≤ ‖c‖ := fun c => (norm_tateConst c).le
  refine ⟨tateEval tateConst fw g, (norm_tateEval_le hC norm_one_le hfw g).trans hg, ?_⟩
  have := map_tateEval hC norm_one_le hfw (tateEvalRingHom hφ h1 hx) (continuous_tateEval hφ h1 hx) g
  rw [tateEvalRingHom_apply] at this
  rw [this]
  congr 1
  · ext c; simp [tateEval_tateConst_of_subfield]
  · funext l; simp [hfw']

lemma tateEval_mem_subring {M : ℕ} (x : Fin M → E) (hx : ∀ a, ‖x a‖ ≤ 1) (A : Subring E)
    (hA : IsClosed (A : Set E)) (hxA : ∀ a, x a ∈ A) (hKA : ∀ c ∈ K', c ∈ A)
    (f : TateAlgebra (Fin M) ↥K') : tateEval K'.subtype x f ∈ A := by
  have h := Desingularization.SemistableReduction.AffinoidFrames.TateClosure.mem_tateClosure_of_memTateAlgebra hx (memTateAlgebra_tateEval K' x f le_rfl)
  have hPW : (Desingularization.SemistableReduction.AffinoidFrames.TateClosure.polynomialValues K' x : Set E) ⊆ A := by
    rintro _ ⟨Q, rfl⟩
    exact MvPolynomial.eval₂_mem (fun I _ => hKA _ (Q.coeff I).2) (fun i => hxA i)
  have := closure_minimal hPW hA
  rw [← Desingularization.SemistableReduction.AffinoidFrames.TateClosure.coe_tateClosure_eq_closure] at this
  exact this h

end

end Desingularization.SemistableReduction.AffinoidFrames.FrameExtension
