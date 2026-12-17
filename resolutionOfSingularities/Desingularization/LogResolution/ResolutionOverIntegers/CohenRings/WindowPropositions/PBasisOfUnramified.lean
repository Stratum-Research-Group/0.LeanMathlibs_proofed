import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.PBasisDerivations.PBasisKaehlerDifferential
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.GradedFormallyUnramified
universe u
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltFrameReduction
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedTaylorPresentation.PBasisKaehler KaehlerDifferential

variable {R : Type u} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]

theorem finite_kaehlerDifferential_of_isPBasisRing {e : ℕ} (s : Fin e → R) (hs : IsPBasisOfRing p s) :
    Module.Finite R (KaehlerDifferential ℤ R) := by
  obtain ⟨b, -⟩ := exists_basis_kaehlerDifferential_of_isPBasisOfRing p s hs
  exact Module.Finite.of_basis b

omit [Fact p.Prime] [CharP R p] in
theorem span_range_D_eq_top_of_formallyUnramified {σ : Type} (t : σ → R)
    (h : (MvPolynomial.aeval (R := ℤ) t).toRingHom.FormallyUnramified) :
    Submodule.span R (Set.range fun i => D ℤ R (t i)) = ⊤ := by
  let _ : Algebra (MvPolynomial σ ℤ) R := (MvPolynomial.aeval (R := ℤ) t).toRingHom.toAlgebra
  have : Algebra.FormallyUnramified (MvPolynomial σ ℤ) R := h
  set N := Submodule.span R (Set.range fun i => D ℤ R (t i))
  have h1 : ∀ f : MvPolynomial σ ℤ, D ℤ R (algebraMap _ R f) ∈ N := fun f => by
    induction f using MvPolynomial.induction_on with
    | C c =>
      have : algebraMap (MvPolynomial σ ℤ) R (MvPolynomial.C c) = algebraMap ℤ R c :=
        MvPolynomial.aeval_C t c
      rw [this, Derivation.map_algebraMap]; exact N.zero_mem
    | add f g hf hg => rw [map_add, map_add]; exact N.add_mem hf hg
    | mul_X f i hf =>
      have : algebraMap (MvPolynomial σ ℤ) R (MvPolynomial.X i) = t i := MvPolynomial.aeval_X t i
      rw [map_mul, Derivation.leibniz, this]
      exact N.add_mem (N.smul_mem _ (Submodule.subset_span ⟨i, rfl⟩)) (N.smul_mem _ hf)
  have h2 : ∀ ω : KaehlerDifferential ℤ (MvPolynomial σ ℤ),
      map ℤ ℤ (MvPolynomial σ ℤ) R ω ∈ N := fun ω => by
    have hω : ω ∈ Submodule.span (MvPolynomial σ ℤ) (Set.range (D ℤ (MvPolynomial σ ℤ))) := by
      rw [span_range_derivation]; trivial
    induction hω using Submodule.span_induction with
    | mem x hx => obtain ⟨f, rfl⟩ := hx; rw [map_D]; exact h1 f
    | zero => rw [map_zero]; exact N.zero_mem
    | add x y _ _ hx hy => rw [map_add]; exact N.add_mem hx hy
    | smul a x _ hx => rw [map_smul, ← algebraMap_smul R a]; exact N.smul_mem _ hx
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨y, rfl⟩ := (exact_mapBaseChange_map ℤ (MvPolynomial σ ℤ) R x).1 (Subsingleton.elim _ _)
  induction y using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact N.zero_mem
  | tmul r ω => rw [mapBaseChange_tmul]; exact N.smul_mem _ (h2 ω)
  | add x y hx hy => rw [map_add]; exact N.add_mem (hx trivial) (hy trivial)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltFrameReduction
