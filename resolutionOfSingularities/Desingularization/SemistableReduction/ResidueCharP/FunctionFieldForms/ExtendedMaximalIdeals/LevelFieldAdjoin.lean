import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.SubfieldClosureDependence
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.DiscreteSubfieldPolynomials
universe u
namespace Desingularization.SemistableReduction.LevelIdeals
open MvPolynomial
variable {kk : Type u} [Field kk]

def levelFieldAdjoin {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K] (L : DiscreteSubfield g) {n : ℕ} (x : Fin n → K) : Subfield K :=
  Subfield.closure (algebraMap g.Eb K '' (L.E : Set g.Eb) ∪ Set.range x)

noncomputable def levelFieldAdjoinMap {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K] (L : DiscreteSubfield g) {n : ℕ} (x : Fin n → K) :
    L.E →+* levelFieldAdjoin L x :=
  ((algebraMap g.Eb K).comp L.E.subtype).codRestrict (levelFieldAdjoin L x)
    (fun c => Subfield.subset_closure (Or.inl ⟨c, c.2, rfl⟩))

theorem nonempty_functionFieldForm_of_ker_eq_span {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K] (L : DiscreteSubfield g) {n r : ℕ} (x : Fin n → K)
    (G : Fin r → MvPolynomial (Fin n) L.E)
    (hG : RingHom.ker (aeval x : MvPolynomial (Fin n) g.Eb →ₐ[g.Eb] K) =
      Ideal.span (Set.range fun j => map (algebraMap L.E g.Eb) (G j)))
    (hfg : letI := (levelFieldAdjoinMap L x).toAlgebra; ∃ s : Finset (levelFieldAdjoin L x), IntermediateField.adjoin L.E (s : Set (levelFieldAdjoin L x)) = ⊤)
    (hgen : ∀ y : K, ∃ (m : ℕ) (c : Fin m → g.Eb) (f : Fin m → levelFieldAdjoin L x),
      y = ∑ i, algebraMap g.Eb K (c i) * (levelFieldAdjoin L x).subtype (f i)) :
    Nonempty (FunctionFieldForm g K) := by
  letI := (levelFieldAdjoinMap L x).toAlgebra
  have hc : ∀ c : L.E, (levelFieldAdjoin L x).subtype (algebraMap L.E (levelFieldAdjoin L x) c) = algebraMap g.Eb K (c : g.Eb) :=
    fun c => rfl
  have hld : ∀ (m : ℕ) (f : Fin m → levelFieldAdjoin L x) (c : Fin m → g.Eb),
      ∑ i, algebraMap g.Eb K (c i) * (levelFieldAdjoin L x).subtype (f i) = 0 → (∃ i, c i ≠ 0) →
      ∃ e : Fin m → g.Eb, (∀ i, e i ∈ L.E) ∧ (∃ i, e i ≠ 0) ∧
        ∑ i, algebraMap g.Eb K (e i) * (levelFieldAdjoin L x).subtype (f i) = 0 := by
    intro m f c hs hc0
    obtain ⟨e, ⟨i, hi⟩, hes⟩ := exists_ne_zero_sum_mul_eq_zero_of_mem_closure_adjoin L.E x G hG (fun i => (f i : K)) (fun i => (f i).2) c hs hc0
    exact ⟨fun i => (e i : g.Eb), fun i => (e i).2, ⟨i, fun h => hi (Subtype.ext h)⟩, hes⟩
  exact ⟨{ toDiscreteSubfieldOver := L, FormField := levelFieldAdjoin L x, incl := (levelFieldAdjoin L x).subtype, compat := hc, fg := hfg, ld := hld, gen := hgen }⟩
end Desingularization.SemistableReduction.LevelIdeals
