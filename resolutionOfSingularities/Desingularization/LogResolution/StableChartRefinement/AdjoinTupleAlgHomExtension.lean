import Desingularization.LogResolution.StableChartRefinement.FourthChartPointMap
import Desingularization.LogResolution.StableChartRefinement.FinerChartLift
import Desingularization.LogResolution.HahnFieldEmbeddings.GaussTupleAppend
open IntermediateField MvPolynomial Set
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation Desingularization.LogResolution.AdditiveWords.GaussTupleAppend
namespace PushedPoint
variable {k : Type u} {F : Type u} [Field k] [NormedField F] [IsUltrametricDist F] [Algebra k F]

theorem mem_adjoinTuple (L : IntermediateField k F) {m : ℕ} (b : Fin m → F) (i : Fin m) : b i ∈ adjoinTuple L b :=
  (le_sup_right : adjoin k (range b) ≤ adjoinTuple L b) (subset_adjoin _ _ ⟨i, rfl⟩)

theorem exists_extend_algHom_adjoinTuple_of_injective {L : IntermediateField k F} {m : ℕ} {b b' : Fin m → F} (Q₀ : L →ₐ[k] F)
    (h1 : Function.Injective (eval₂Hom (L.val : L →+* F) b))
    (h2 : Function.Injective (eval₂Hom (Q₀ : L →+* F) b')) :
    ∃ Q : adjoinTuple L b →ₐ[k] F, (∀ x : L, Q (IntermediateField.inclusion le_sup_left x) = Q₀ x) ∧
      ∀ i, Q ⟨b i, mem_adjoinTuple L b i⟩ = b' i := by
  classical
  let R := MvPolynomial (Fin m) L
  let ι : R →+* adjoinTuple L b := evalTupleHom le_sup_left (mem_adjoinTuple L b)
  have hι : Function.Injective ι := by
    intro p q hpq
    apply h1
    have e := congrArg (fun z : adjoinTuple L b => (z : F)) hpq
    simp only [ι] at e
    rw [coe_evalTupleHom, coe_evalTupleHom] at e
    exact e
  let φ : FractionRing R →+* adjoinTuple L b := IsFractionRing.lift hι
  have hφ : ∀ p, φ (algebraMap R _ p) = ι p := IsFractionRing.lift_algebraMap hι
  have hsurj : Function.Surjective φ := by
    intro x
    obtain ⟨p, q, rfl⟩ := exists_eq_evalTupleHom_div le_sup_left (mem_adjoinTuple L b) le_rfl x
    exact ⟨algebraMap R _ p / algebraMap R _ q, by rw [map_div₀, hφ, hφ]⟩
  let e : FractionRing R ≃+* adjoinTuple L b := RingEquiv.ofBijective φ ⟨φ.injective, hsurj⟩
  let β : FractionRing R →+* F := IsFractionRing.lift h2
  have hβ : ∀ p, β (algebraMap R _ p) = eval₂ (Q₀ : L →+* F) b' p :=
    IsFractionRing.lift_algebraMap h2
  let Q : adjoinTuple L b →+* F := β.comp e.symm.toRingHom
  have hQ : ∀ p, Q (ι p) = eval₂ (Q₀ : L →+* F) b' p := fun p => by
    have h' : e.symm (ι p) = algebraMap R _ p := by
      apply e.injective
      rw [RingEquiv.apply_symm_apply]
      show ι p = φ (algebraMap R _ p)
      rw [hφ]
    simp only [Q, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, h', hβ]
  have hC : ∀ x : L, Q (IntermediateField.inclusion le_sup_left x) = Q₀ x := fun x => by
    have h' := hQ (MvPolynomial.C x)
    rw [eval₂_C] at h'
    have e1 : ι (MvPolynomial.C x) = IntermediateField.inclusion le_sup_left x := by
      apply Subtype.ext; simp only [ι]; rw [coe_evalTupleHom]; simp
    rw [← e1, h']; rfl
  have hX : ∀ i, Q ⟨b i, mem_adjoinTuple L b i⟩ = b' i := fun i => by
    have h' := hQ (MvPolynomial.X i)
    rw [eval₂_X] at h'
    have e1 : ι (MvPolynomial.X i) = ⟨b i, mem_adjoinTuple L b i⟩ := by
      apply Subtype.ext; simp only [ι]; rw [coe_evalTupleHom]; simp
    rw [← e1, h']
  refine ⟨{ Q with commutes' := fun c => ?_ }, hC, hX⟩
  have h' := hC (algebraMap k L c)
  show Q (algebraMap k _ c) = _
  rw [← AlgHom.commutes Q₀, ← h']; rfl

end PushedPoint
end Desingularization.LogResolution.PushedBall
