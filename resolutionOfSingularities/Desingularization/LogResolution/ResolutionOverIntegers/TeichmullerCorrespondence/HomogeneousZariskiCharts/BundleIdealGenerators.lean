import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.FiberPolynomialEvaluation
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.WeightedHomogeneousJacobian
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SymmetricAlgebraGrading
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension MvPolynomial
universe u

section
variable {Λ : Type u} [CommRing Λ] {r N₀ m' : ℕ} {M : Type} [AddCommGroup M]

def extendedWeights (w₀ : Fin r ⊕ Fin N₀ → M) (d : Fin m' → M) : Fin r ⊕ Fin (N₀ + m') → M :=
  Sum.elim (fun i => w₀ (Sum.inl i)) (fun v => Fin.addCases (fun y => w₀ (Sum.inr y)) d v)

theorem extendedWeights_comp_sum_map (w₀ : Fin r ⊕ Fin N₀ → M) (d : Fin m' → M) :
    extendedWeights w₀ d ∘ Sum.map id (Fin.castAdd m') = w₀ := by
  funext v
  rcases v with i | y <;> simp [extendedWeights]

theorem isWeightedHomogeneous_symInclusion (w₀ : Fin r ⊕ Fin N₀ → M) (d : Fin m' → M) {P : PresentationRing Λ r N₀} {e : M}
    (h : IsWeightedHomogeneous w₀ P e) : IsWeightedHomogeneous (extendedWeights w₀ d) (symInclusion (m' := m') P) e :=
  isWeightedHomogeneous_rename _ _ (by rwa [extendedWeights_comp_sum_map])

theorem isWeightedHomogeneous_symVar (w₀ : Fin r ⊕ Fin N₀ → M) (d : Fin m' → M) (i : Fin m') :
    IsWeightedHomogeneous (extendedWeights w₀ d) (symVar (Λ := Λ) (r := r) (N₀ := N₀) i) (d i) := by
  have h := isWeightedHomogeneous_X Λ (extendedWeights w₀ d) (Sum.inr (Fin.natAdd N₀ i))
  simp only [extendedWeights, Sum.elim_inr, Fin.addCases_right] at h
  exact h

theorem symInclusion_monomialX (α : Fin r → ℕ) :
    symInclusion (Λ := Λ) (r := r) (N₀ := N₀) (m' := m') (monomialX α) = monomialX α := by
  simp [monomialX, symInclusion]

theorem symInclusion_natCast (p : ℕ) :
    symInclusion (Λ := Λ) (r := r) (N₀ := N₀) (m' := m') (p : PresentationRing Λ r N₀) = (p : PresentationRing Λ r (N₀ + m')) :=
  map_natCast _ p

noncomputable def bundleIdealGenerators (G₀ : Set (PresentationRing Λ r N₀)) (E : Matrix (Fin m') (Fin m') (PresentationRing Λ r N₀)) :
    Set (PresentationRing Λ r (N₀ + m')) :=
  symInclusion (m' := m') '' G₀ ∪ Set.range fun i : Fin m' => symVar i - ∑ j, symInclusion (m' := m') (E j i) * symVar j

theorem symmetricAlgebraIdeal_span_eq_span_bundleIdealGenerators (G₀ : Set (PresentationRing Λ r N₀)) (E : Matrix (Fin m') (Fin m') (PresentationRing Λ r N₀)) :
    symmetricAlgebraIdeal (Ideal.span G₀) E = Ideal.span (bundleIdealGenerators G₀ E) := by
  rw [symmetricAlgebraIdeal, bundleIdealGenerators, Ideal.map_span, Ideal.span_union]

theorem isWeightedHomogeneous_of_mem_bundleIdealGenerators (w₀ : Fin r ⊕ Fin N₀ → M) (d : Fin m' → M) (G₀ : Set (PresentationRing Λ r N₀))
    (E : Matrix (Fin m') (Fin m') (PresentationRing Λ r N₀)) (hG : ∀ g ∈ G₀, ∃ e, IsWeightedHomogeneous w₀ g e)
    (hE : ∀ i j, IsWeightedHomogeneous w₀ (E i j) (d j - d i)) :
    ∀ x ∈ bundleIdealGenerators G₀ E, ∃ e, IsWeightedHomogeneous (extendedWeights w₀ d) x e := by
  rintro x (⟨g, hg, rfl⟩ | ⟨i, rfl⟩)
  · obtain ⟨e, he⟩ := hG g hg
    exact ⟨e, isWeightedHomogeneous_symInclusion w₀ d he⟩
  · refine ⟨d i, (isWeightedHomogeneous_symVar w₀ d i).sub (IsWeightedHomogeneous.sum _ _ _ fun j _ => ?_)⟩
    have h := (isWeightedHomogeneous_symInclusion (m' := m') w₀ d (hE j i)).mul
      (isWeightedHomogeneous_symVar (Λ := Λ) (r := r) (N₀ := N₀) w₀ d j)
    rwa [sub_add_cancel] at h

theorem isWeightedHomogeneous_symGenerator (w₀ : Fin r ⊕ Fin N₀ → M) (d : Fin m' → M) (n : Fin m' → PresentationRing Λ r N₀)
    (E : Matrix (Fin m') (Fin m') (PresentationRing Λ r N₀)) (hn : ∀ i, IsWeightedHomogeneous w₀ (n i) (d i))
    (hE : ∀ i j, IsWeightedHomogeneous w₀ (E i j) (d j - d i)) (j : Fin m') :
    IsWeightedHomogeneous (extendedWeights w₀ d) (symGenerator n E j) (d j) := by
  refine (IsWeightedHomogeneous.sum _ _ _ fun i _ => ?_).add (isWeightedHomogeneous_symVar w₀ d j)
  have h := (isWeightedHomogeneous_symInclusion (m' := m') w₀ d (hE i j)).mul
    ((isWeightedHomogeneous_symInclusion (m' := m') w₀ d (hn i)).sub (isWeightedHomogeneous_symVar (Λ := Λ) (r := r) (N₀ := N₀) w₀ d i))
  rwa [sub_add_cancel] at h
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SymmetricAlgebraGrading
