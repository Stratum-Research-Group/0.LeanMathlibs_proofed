import Desingularization.NoetherNormalization.BasisDegreeBoundCharP
import Desingularization.SemistableReduction.OrthonormalFrames.TateAlgebraMembership
open Polynomial

universe u

namespace Desingularization.SemistableReduction.AffinoidFrames

open Desingularization.FiniteGeneration.WeightedIntegrality in
theorem normalizationFiniteDegreeBound_of_prime {p : ℕ} [Fact p.Prime] : NormalizationFiniteDegreeBound.{u} p := by
  classical
  intro κ Ω _ _ _ _ m d w e A hF hw hwA heA hspanA
  obtain ⟨r, bb, hbb⟩ := hF
  let K := IntermediateField.adjoin κ (Set.range w)
  have hKA : K ≤ A := IntermediateField.adjoin_le_iff.2 (Set.range_subset_iff.2 hwA)
  let E := IntermediateField.extendScalars hKA
  let wK : Fin m → K := fun i => ⟨w i, IntermediateField.subset_adjoin κ _ ⟨i, rfl⟩⟩
  letI : Algebra (MvPolynomial (Fin m) κ) K := (MvPolynomial.aeval wK).toRingHom.toAlgebra
  have hcoe : ∀ g, ((algebraMap (MvPolynomial (Fin m) κ) K g : K) : Ω) = MvPolynomial.aeval w g := by
    intro g
    change K.val (MvPolynomial.aeval wK g) = _
    rw [MvPolynomial.comp_aeval_apply]; rfl
  haveI : IsFractionRing (MvPolynomial (Fin m) κ) K := by
    let h : FractionRing (MvPolynomial (Fin m) κ) ≃ₐ[MvPolynomial (Fin m) κ] K :=
      AlgEquiv.ofRingEquiv (f := hw.aevalEquivField.toRingEquiv) (fun x => by
        apply Subtype.ext
        change ((hw.aevalEquivField (algebraMap _ _ x) : K) : Ω) = _
        rw [AlgebraicIndependent.aevalEquivField_algebraMap_apply_coe, hcoe])
    exact IsLocalization.isLocalization_of_algEquiv (nonZeroDivisors _) h
  letI : Algebra (MvPolynomial (Fin m) κ) E :=
    ((algebraMap K E).comp (algebraMap (MvPolynomial (Fin m) κ) K)).toAlgebra
  haveI : IsScalarTower (MvPolynomial (Fin m) κ) K E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : FiniteDimensional K E := by
    haveI := FiniteDimensional.span_of_finite K (Set.finite_range e)
    have hle : Subalgebra.toSubmodule E.toSubalgebra ≤ Submodule.span K (Set.range e) :=
      fun x hx => hspanA x hx
    exact Submodule.finiteDimensional_of_le hle
  haveI : CharP K p := charP_of_injective_algebraMap (algebraMap κ K).injective p
  obtain ⟨n, ε, Δ, c0, hΔ, hBasisMulRepr⟩ := Desingularization.FiniteGeneration.WeightedIntegrality.exists_basis_mul_repr_totalDegree_le_of_charP (m := m) bb hbb (K := K) (E := E)
  have hε : ∀ l, ∃ cc : Fin d → K, ∑ i, cc i • e i = ((ε l : E) : Ω) := fun l =>
    (Submodule.mem_span_range_iff_exists_fun K).1 (hspanA _ (ε l).2)
  choose cc hcc using hε
  obtain ⟨D0, hD0⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors (MvPolynomial (Fin m) κ)) (fun x : Fin n × Fin d => cc x.1 x.2)
  choose rr hrr using hD0
  refine ⟨(D0 : MvPolynomial (Fin m) κ) * Δ, c0 + Finset.univ.sup (fun x => (rr x).totalDegree),
    mul_ne_zero (nonZeroDivisors.ne_zero D0.2) hΔ, ?_⟩
  intro a ha N s f hf heq
  let â : E := ⟨a, ha⟩
  have hRE : ∀ g, ((algebraMap (MvPolynomial (Fin m) κ) E g : E) : Ω) = MvPolynomial.aeval w g :=
    fun g => hcoe g
  have hwt : Desingularization.FiniteGeneration.WeightedIntegrality.IsWeightedIntegral (κ := κ) (σ := Fin m) N â := by
    refine ⟨s, f, hf, Subtype.ext ?_⟩
    simp only [IntermediateField.coe_add, IntermediateField.coe_pow, IntermediateField.coe_sum,
      IntermediateField.coe_mul, IntermediateField.coe_zero, hRE]
    exact heq
  choose q hq hqd using hBasisMulRepr N â hwt
  refine ⟨fun i => ∑ l, q l * rr (l, i), fun i => ?_, ?_⟩
  · refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun l _ => ?_)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have h1 := hqd l
    have h2 : (rr (l, i)).totalDegree ≤ Finset.univ.sup (fun x => (rr x).totalDegree) :=
      Finset.le_sup (f := fun x => (rr x).totalDegree) (Finset.mem_univ (l, i))
    omega
  · have hy : ∀ l, MvPolynomial.aeval w (q l) =
        MvPolynomial.aeval w Δ * ((ε.repr â l : K) : Ω) := by
      intro l; rw [← hcoe, hq l, IntermediateField.coe_mul, hcoe]
    have hr : ∀ l i, MvPolynomial.aeval w (rr (l, i)) =
        MvPolynomial.aeval w (D0 : MvPolynomial (Fin m) κ) * ((cc l i : K) : Ω) := by
      intro l i; rw [← hcoe, hrr (l, i), Algebra.smul_def, IntermediateField.coe_mul, hcoe]
    have hcc' : ∀ l, ((ε l : E) : Ω) = ∑ i, ((cc l i : K) : Ω) * e i := by
      intro l; rw [← hcc l]; simp [Algebra.smul_def]
    have ha' : a = ∑ l, ((ε.repr â l : K) : Ω) * ((ε l : E) : Ω) := by
      have := congrArg (fun x : E => (x : Ω)) (ε.sum_repr â)
      simp only [IntermediateField.coe_sum, IntermediateField.coe_smul] at this
      rw [show a = ((â : E) : Ω) from rfl, ← this]
      exact Finset.sum_congr rfl fun l _ => Algebra.smul_def _ _
    rw [ha', map_mul, Finset.mul_sum]
    simp_rw [map_sum, map_mul, hy, hr, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hcc' l, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring

end Desingularization.SemistableReduction.AffinoidFrames
