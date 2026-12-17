import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.FullSupportNorm
open scoped BigOperators NNReal
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussExtensionNorms
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions
universe u

variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {s : ℕ}

theorem radiusPow_eq_prod (c : Fin s → ℝ) (d : Fin s →₀ ℕ) : radiusPow c d = ∏ a, c a ^ d a := by
  unfold radiusPow
  exact Finsupp.prod_fintype _ _ (fun _ => pow_zero _)

theorem eval₂Hom_injective_of_isPureTranscendentalBy {i : K →ₐ[k] K'} {v : Fin s → K'} (hV : IsPureTranscendentalBy i v) :
    Function.Injective (MvPolynomial.eval₂Hom (i : K →+* K') v) := by
  let iF : K →+* i.fieldRange := (i : K →+* K').codRestrict i.fieldRange (fun f => ⟨f, rfl⟩)
  have hcomp : (algebraMap i.fieldRange K').comp iF = (i : K →+* K') := RingHom.ext fun _ => rfl
  have hA : Function.Injective (MvPolynomial.aeval v : MvPolynomial (Fin s) i.fieldRange →ₐ[i.fieldRange] K') :=
    algebraicIndependent_iff_injective_aeval.1 hV.1
  have hM : Function.Injective (MvPolynomial.map iF : MvPolynomial (Fin s) K → _) :=
    MvPolynomial.map_injective _ iF.injective
  intro p q hpq
  apply hM
  apply hA
  simp only [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, hcomp]
  simpa using hpq

theorem eval₂_mem_adjoin {i : K →ₐ[k] K'} {v : Fin s → K'} {S : Set K'} (hi : ∀ f, i f ∈ S) (hv : ∀ a, v a ∈ S)
    (p : MvPolynomial (Fin s) K) : MvPolynomial.eval₂ (i : K →+* K') v p ∈ Algebra.adjoin k S := by
  induction p using MvPolynomial.induction_on with
  | C f => simpa using Algebra.subset_adjoin (hi f)
  | add p q hp hq => simpa using add_mem hp hq
  | mul_X p a hp => simpa using mul_mem hp (Algebra.subset_adjoin (hv a))

theorem exists_eq_eval₂_div_of_isPureTranscendentalBy {i : K →ₐ[k] K'} {v : Fin s → K'} (hV : IsPureTranscendentalBy i v) (z : K') :
    ∃ p q : MvPolynomial (Fin s) K, z = MvPolynomial.eval₂ (i : K →+* K') v p / MvPolynomial.eval₂ (i : K →+* K') v q := by
  have hz : z ∈ IntermediateField.adjoin k (Set.range i ∪ Set.range v) := by rw [hV.2]; trivial
  obtain ⟨r, hr, t, ht, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hz
  have key : ∀ x ∈ Algebra.adjoin k (Set.range i ∪ Set.range v), ∃ p : MvPolynomial (Fin s) K,
      MvPolynomial.eval₂ (i : K →+* K') v p = x := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with ⟨f, rfl⟩ | ⟨a, rfl⟩
      · exact ⟨MvPolynomial.C f, by simp⟩
      · exact ⟨MvPolynomial.X a, by simp⟩
    | algebraMap c => exact ⟨MvPolynomial.C (algebraMap k K c), by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨p, rfl⟩ := hx
      obtain ⟨q, rfl⟩ := hy
      exact ⟨p + q, by simp⟩
    | mul x y _ _ hx hy =>
      obtain ⟨p, rfl⟩ := hx
      obtain ⟨q, rfl⟩ := hy
      exact ⟨p * q, by simp⟩
  obtain ⟨p, rfl⟩ := key r hr
  obtain ⟨q, rfl⟩ := key t ht
  exact ⟨p, q, rfl⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussExtensionNorms
