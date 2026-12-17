import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ValuationClosure
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.CoefficientFieldConstruction.ValuationClosure
open scoped NNReal IntermediateField

universe u
namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.CoefficientFields
open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.PMonomialSpan

variable {p : ℕ} [hp : Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p]

theorem exists_isPBasis_sup_adjoin_of_isPBasis {κ' : Subfield Ω} (l : IntermediateField κ' Ω) (W : Ω) {n : ℕ} (u : Fin n → l)
    (hu : ThickLocalUniformization.IsPBasis p u) : ∃ (m : ℕ) (τ : Fin m → (l ⊔ κ'⟮W⟯ : IntermediateField κ' Ω)),
      (∀ i, (τ i : Ω) = W ∨ ∃ j, (τ i : Ω) = (u j : Ω)) ∧ ThickLocalUniformization.IsPBasis p τ := by
  classical
  set E := l ⊔ κ'⟮W⟯ with hE
  let F : Subfield Ω := E.toSubfield
  let g : Fin (n + 1) → Ω := Fin.cons W (fun i => (u i : Ω))
  have hWE : W ∈ E := le_sup_right (a := l) (IntermediateField.mem_adjoin_simple_self κ' W)
  have hlE : ∀ x ∈ l, x ∈ E := fun x hx => le_sup_left (b := κ'⟮W⟯) hx
  have hgF : ∀ i, g i ∈ F := fun i => Fin.cases hWE (fun i => hlE _ (u i).2) i
  let C : IntermediateField κ' Ω := { Subfield.closure ((l : Set Ω) ∪ {W}) with
      algebraMap_mem' := fun c => Subfield.subset_closure (Or.inl (l.algebraMap_mem c)) }
  have hEC : E ≤ C := sup_le (fun x hx => Subfield.subset_closure (Or.inl hx))
    ((IntermediateField.adjoin_simple_le_iff).2 (Subfield.subset_closure (Or.inr rfl)))
  have hu' : PBasisAndFrobeniusFiniteness.IsPBasis p (u : Fin n → l.toSubfield) := hu
  have hspan : ∀ f ∈ F, f ∈ Submodule.span (frobeniusImage p F) (Set.range (pMonomial (p := p) g)) := fun f hf =>
    mem_span_pMonomial_cons_of_mem_closure_union (p := p) (frobeniusImage p F) l.toSubfield (fun x hx => pow_mem_frobeniusImage (hlE x hx)) u hu' W (pow_mem_frobeniusImage hWE) f
      (hEC hf)
  obtain ⟨j, -, s, hsg, hind, hspan'⟩ := exists_linearIndependent_pMonomial_subfamily (frobeniusImage p F) (n + 1) g (fun i => pow_mem_frobeniusImage (hgF i))
  have hsF : ∀ i, s i ∈ F := fun i => by obtain ⟨i', h⟩ := hsg i; rw [h]; exact hgF _
  have hs : ∀ i, s i ^ p ∈ frobeniusImage p F := fun i => pow_mem_frobeniusImage (hsF i)
  have hle : Submodule.span (frobeniusImage p F) (Set.range (pMonomial (p := p) g)) ≤
      Submodule.span (frobeniusImage p F) (Set.range (pMonomial (p := p) s)) := by
    rw [Submodule.span_le]
    rintro _ ⟨I, rfl⟩
    have := Subalgebra.prod_mem (monomialSpanSubalgebra (frobeniusImage p F) s hs) (t := Finset.univ) (f := fun i => g i ^ (I i : ℕ))
      (fun i _ => Subalgebra.pow_mem _ ((mem_monomialSpanSubalgebra _ s hs).2 (hspan' i)) _)
    exact (mem_monomialSpanSubalgebra _ s hs).1 this
  have hPB : PBasisAndFrobeniusFiniteness.IsPBasis p (fun i => (⟨s i, hsF i⟩ : F)) := by
    intro f
    have hf := hle (hspan f f.2)
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hf
    choose a haF hac using fun I => mem_frobeniusImage.1 (c I).2
    have hPMonomialExpansion : f = ∑ I, PBasisAndFrobeniusFiniteness.pMonomial p (fun i => (⟨s i, hsF i⟩ : F)) I * (⟨a I, haF I⟩ : F) ^ p := by
      apply Subtype.ext
      rw [← hc]
      simp only [subfield_smul_eq_mul, pMonomial, PBasisAndFrobeniusFiniteness.pMonomial]
      push_cast
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [hac I, mul_comm]
    refine ⟨fun I => ⟨a I, haF I⟩, hPMonomialExpansion, fun b hb => ?_⟩
    have hind' : LinearIndependent (frobeniusImage p F) (pMonomial (p := p) (fun i => ((⟨s i, hsF i⟩ : F) : Ω))) := hind
    exact eq_of_sum_pMonomial_mul_pow_eq F (fun i => ⟨s i, hsF i⟩) hind' (fun I => ⟨a I, haF I⟩) b (hPMonomialExpansion.symm.trans hb)
  refine ⟨j, fun i => ⟨s i, hsF i⟩, fun i => ?_, hPB⟩
  obtain ⟨i', h⟩ := hsg i
  show s i = W ∨ ∃ k, s i = (u k : Ω)
  rw [h]
  refine Fin.cases (Or.inl rfl) (fun k => Or.inr ⟨k, rfl⟩) i'

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.CoefficientFields
