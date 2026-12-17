import LargeCharacteristic.PBasisExistence
import LargeCharacteristic.Foundations.PBasisFacts

namespace LargeCharacteristic

theorem isPIndependent_of_dualDerivations {p : ℕ} [Fact p.Prime] {K : Type*} [CommRing K]
    [IsReduced K] [CharP K p] {ι : Type*} [DecidableEq ι] (x : ι → K) (δ : ι → K →+ K)
    (hδl : ∀ i a c, δ i (a * c) = a * δ i c + c * δ i a)
    (hδ : ∀ i j, δ i (x j) = if j = i then 1 else 0) : IsPIndependent p x := by
  classical
  intro a hr h0
  set T : Finset ι := a.support.biUnion fun μ => μ.support with hT
  let f : Fin T.card → ι := fun j => (T.equivFin.symm j : ι)
  have hf : Function.Injective f := fun j j' h => T.equivFin.symm.injective (Subtype.ext h)
  let D : Fin T.card → Derivation ℤ K K := fun i =>
    Derivation.mk' (δ (f i)).toIntLinearMap fun u v => by
      show δ (f i) (u * v) = u * δ (f i) v + v * δ (f i) u
      exact hδl (f i) u v
  have hD : ∀ i y, D i y = δ (f i) y := fun _ _ => rfl
  have hdet : Matrix.of (fun i j => D i ((x ∘ f) j)) = 1 := by
    ext i j
    rw [Matrix.of_apply, Function.comp_apply, hD, hδ, Matrix.one_apply]
    by_cases h : j = i
    · subst h; simp
    · rw [if_neg (fun h' => h (hf h')), if_neg (Ne.symm h)]
  have hind : IsPIndependent p (x ∘ f) :=
    PBasis.isPIndependent_of_isUnit_det (x ∘ f) D (by rw [hdet, Matrix.det_one]; exact isUnit_one)
  refine PBasis.eq_zero_of_comp hf hind a (fun μ hμ => ?_) hr h0
  intro i hi
  have hiT : i ∈ T := Finset.mem_biUnion.mpr ⟨μ, hμ, hi⟩
  exact ⟨T.equivFin ⟨i, hiT⟩, by simp [f]⟩

end LargeCharacteristic
