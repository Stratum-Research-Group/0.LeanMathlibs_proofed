import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerSplitting.ClosureLinearDependence
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerSplitting.FiniteUniformizedExtension
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerSplitting.MvPolynomialDescent
universe u
namespace Desingularization.SemistableReduction.LevelIdeals.FormsOverSubfield
open MvPolynomial
variable {kk : Type u} [Field kk]

def adjoinRangeSubfield {g : RankOneBase kk} {B : Subfield g.Eb} {K : Type u} [Field K] [Algebra g.Eb K] (L : FiniteUniformizedExtension g B) {n : ℕ} (x : Fin n → K) : Subfield K :=
  Subfield.closure (algebraMap g.Eb K '' (L.E : Set g.Eb) ∪ Set.range x)

noncomputable def toAdjoinRangeSubfield {g : RankOneBase kk} {B : Subfield g.Eb} {K : Type u} [Field K] [Algebra g.Eb K] (L : FiniteUniformizedExtension g B) {n : ℕ} (x : Fin n → K) :
    L.E →+* adjoinRangeSubfield L x :=
  ((algebraMap g.Eb K).comp L.E.subtype).codRestrict (adjoinRangeSubfield L x)
    (fun c => Subfield.subset_closure (Or.inl ⟨c, c.2, rfl⟩))

theorem finiteUniformizedExtensionInField_nonempty_of_generators {g : RankOneBase kk} {B : Subfield g.Eb} {K : Type u} [Field K] [Algebra g.Eb K] (L : FiniteUniformizedExtension g B) {n r : ℕ} (x : Fin n → K)
    (G : Fin r → MvPolynomial (Fin n) L.E)
    (hG : RingHom.ker (aeval x : MvPolynomial (Fin n) g.Eb →ₐ[g.Eb] K) =
      Ideal.span (Set.range fun j => map (algebraMap L.E g.Eb) (G j)))
    (hfg : letI := (toAdjoinRangeSubfield L x).toAlgebra; ∃ s : Finset (adjoinRangeSubfield L x), IntermediateField.adjoin L.E (s : Set (adjoinRangeSubfield L x)) = ⊤)
    (hgen : ∀ y : K, ∃ (m : ℕ) (c : Fin m → g.Eb) (f : Fin m → adjoinRangeSubfield L x),
      y = ∑ i, algebraMap g.Eb K (c i) * (adjoinRangeSubfield L x).subtype (f i)) :
    Nonempty (FiniteUniformizedExtensionInField g B K) := by
  letI := (toAdjoinRangeSubfield L x).toAlgebra
  have hc : ∀ c : L.E, (adjoinRangeSubfield L x).subtype (algebraMap L.E (adjoinRangeSubfield L x) c) = algebraMap g.Eb K (c : g.Eb) :=
    fun c => rfl
  have hld : ∀ (m : ℕ) (f : Fin m → adjoinRangeSubfield L x) (c : Fin m → g.Eb),
      ∑ i, algebraMap g.Eb K (c i) * (adjoinRangeSubfield L x).subtype (f i) = 0 → (∃ i, c i ≠ 0) →
      ∃ e : Fin m → g.Eb, (∀ i, e i ∈ L.E) ∧ (∃ i, e i ≠ 0) ∧
        ∑ i, algebraMap g.Eb K (e i) * (adjoinRangeSubfield L x).subtype (f i) = 0 := by
    intro m f c hs hc0
    obtain ⟨e, ⟨i, hi⟩, hes⟩ := exists_linearDependence_over_subfield_of_mem_closure L.E x G hG (fun i => (f i : K)) (fun i => (f i).2) c hs hc0
    exact ⟨fun i => (e i : g.Eb), fun i => (e i).2, ⟨i, fun h => hi (Subtype.ext h)⟩, hes⟩
  exact ⟨{ toDiscreteSubfieldOver := L, FormField := adjoinRangeSubfield L x, incl := (adjoinRangeSubfield L x).subtype, compat := hc, fg := hfg, ld := hld, gen := hgen }⟩
end Desingularization.SemistableReduction.LevelIdeals.FormsOverSubfield
