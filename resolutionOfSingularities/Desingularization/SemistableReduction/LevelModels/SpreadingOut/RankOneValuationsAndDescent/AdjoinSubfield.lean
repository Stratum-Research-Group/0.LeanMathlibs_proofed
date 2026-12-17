import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.ClosureCommonDenominator
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.DiscretelyValuedSubfield
universe u
namespace Desingularization.SemistableReduction.LevelSubrings
open MvPolynomial
variable {kk : Type u} [Field kk]

def adjoinSubfield {g : ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K] (L : DiscretelyValuedSubfield g) {n : ℕ} (x : Fin n → K) : Subfield K :=
  Subfield.closure (algebraMap g.Eb K '' (L.E : Set g.Eb) ∪ Set.range x)

noncomputable def baseFieldToAdjoin {g : ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K] (L : DiscretelyValuedSubfield g) {n : ℕ} (x : Fin n → K) :
    kk →+* adjoinSubfield L x :=
  ((algebraMap g.Eb K).comp (algebraMap kk g.Eb)).codRestrict (adjoinSubfield L x)
    (fun c => Subfield.subset_closure (Or.inl ⟨_, L.E.algebraMap_mem c, rfl⟩))

theorem nonempty_functionFieldForm_of_ker_eq_span {g : ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K] (L : DiscretelyValuedSubfield g) {n r : ℕ} (x : Fin n → K)
    (G : Fin r → MvPolynomial (Fin n) L.E)
    (hG : RingHom.ker (aeval x : MvPolynomial (Fin n) g.Eb →ₐ[g.Eb] K) =
      Ideal.span (Set.range fun j => map (algebraMap L.E g.Eb) (G j)))
    (hfg : letI := (baseFieldToAdjoin L x).toAlgebra; ∃ s : Finset (adjoinSubfield L x), IntermediateField.adjoin kk (s : Set (adjoinSubfield L x)) = ⊤)
    (hgen : ∀ y : K, ∃ (m : ℕ) (c : Fin m → g.Eb) (f : Fin m → adjoinSubfield L x),
      y = ∑ i, algebraMap g.Eb K (c i) * (adjoinSubfield L x).subtype (f i)) :
    Nonempty (FunctionFieldForm g K) := by
  letI := (baseFieldToAdjoin L x).toAlgebra
  have hc : ∀ c : kk, (adjoinSubfield L x).subtype (algebraMap kk (adjoinSubfield L x) c) = algebraMap g.Eb K (algebraMap kk g.Eb c) :=
    fun c => rfl
  have hb : ∀ z ∈ L.E, ∃ y : adjoinSubfield L x, (adjoinSubfield L x).subtype y = algebraMap g.Eb K z :=
    fun z hz => ⟨⟨_, Subfield.subset_closure (Or.inl ⟨z, hz, rfl⟩)⟩, rfl⟩
  have hld : ∀ (m : ℕ) (f : Fin m → adjoinSubfield L x) (c : Fin m → g.Eb),
      ∑ i, algebraMap g.Eb K (c i) * (adjoinSubfield L x).subtype (f i) = 0 → (∃ i, c i ≠ 0) →
      ∃ e : Fin m → g.Eb, (∀ i, e i ∈ L.E) ∧ (∃ i, e i ≠ 0) ∧
        ∑ i, algebraMap g.Eb K (e i) * (adjoinSubfield L x).subtype (f i) = 0 := by
    intro m f c hs hc0
    obtain ⟨e, ⟨i, hi⟩, hes⟩ := exists_subfield_relation_of_mem_closure L.E x G hG (fun i => (f i : K)) (fun i => (f i).2) c hs hc0
    exact ⟨fun i => (e i : g.Eb), fun i => (e i).2, ⟨i, fun h => hi (Subtype.ext h)⟩, hes⟩
  exact ⟨{ toDiscretelyValuedSubfield := L, formField := adjoinSubfield L x, incl := (adjoinSubfield L x).subtype, compat := hc, base := hb, fg := hfg, ld := hld, gen := hgen }⟩
end Desingularization.SemistableReduction.LevelSubrings
