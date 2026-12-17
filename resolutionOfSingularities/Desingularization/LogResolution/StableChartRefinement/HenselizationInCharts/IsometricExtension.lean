import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.InverseParameter
import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.AutomorphismExpansion
import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.ExtendedTaylorMap
open IntermediateField Filter Topology
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FormalFlows.TranslationAutomorphism
namespace BoundedCoefficients
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω}

theorem nnnorm_eval₂_le_of_isGaussPoint {N : ℕ} {a a' : Fin N → Ω} {Q Q' : L →ₐ[k] Ω} (hG : IsGaussPoint (normValuation Ω) Q a 1) (hG' : IsGaussPoint (normValuation Ω) Q' a' 1)
    (h : ∀ x, ‖Q x‖₊ = ‖Q' x‖₊) (p : MvPolynomial (Fin N) L) :
    ‖MvPolynomial.eval₂ (Q : L →+* Ω) a p‖₊ ≤ ‖MvPolynomial.eval₂ (Q' : L →+* Ω) a' p‖₊ := by
  rw [MvPolynomial.eval₂_eq' (Q : L →+* Ω) a p]
  refine nnnorm_sum_le_of_forall_le _ _ _ fun d _ => ?_
  have h1 : ∀ i, ‖a i‖₊ = 1 := hG.1
  have h2 := hG'.2 p d
  simp only [Pi.one_apply, one_pow, Finset.prod_const_one, mul_one] at h2
  rw [nnnorm_mul, nnnorm_prod]
  simp only [nnnorm_pow, h1, one_pow, Finset.prod_const_one, mul_one]
  exact (h _).le.trans h2

theorem mk_adjoinFamily_lt {c : Cardinal.{u}} (hL : max (Cardinal.mk L) Cardinal.aleph0 < c) {N : ℕ} (a : Fin N → Ω) :
    Cardinal.mk (adjoinFamily L a).toSubfield < c := by
  let F : IntermediateField k Ω := (Subfield.closure ((L : Set Ω) ∪ Set.range a)).toIntermediateField fun x =>
    Subfield.subset_closure (Or.inl (L.algebraMap_mem x))
  have hle : adjoinFamily L a ≤ F := sup_le (fun x hx => Subfield.subset_closure (Or.inl hx))
    (adjoin_le_iff.2 fun x hx => Subfield.subset_closure (Or.inr hx))
  have h1 : Cardinal.mk (adjoinFamily L a).toSubfield ≤ Cardinal.mk (Subfield.closure ((L : Set Ω) ∪ Set.range a)) :=
    Cardinal.mk_le_of_injective (f := fun x => ⟨x.1, hle x.2⟩) fun x y h => Subtype.ext (Subtype.mk.inj h)
  refine (h1.trans (Subfield.cardinalMk_closure_le_max _)).trans_lt (lt_of_le_of_lt ?_ hL)
  refine max_le ((Cardinal.mk_union_le _ _).trans ((Cardinal.add_le_max _ _).trans (max_le (max_le ?_ ?_) ?_))) ?_
  · exact le_max_left _ _
  · exact (Set.finite_range a).lt_aleph0.le.trans (le_max_right _ _)
  · exact le_max_right _ _
  · exact le_max_right _ _

theorem exists_isometric_algEquiv_extending {c : Cardinal.{u}} (hB : IsCardinalSaturated k Ω c) (hL : max (Cardinal.mk L) Cardinal.aleph0 < c) {N : ℕ}
    {a a' : Fin N → Ω} (hG : IsGaussPoint (normValuation Ω) L.val a 1) {φ : L →ₐ[k] Ω} (hφ : ∀ x, ‖φ x‖₊ = ‖(x : Ω)‖₊)
    (hG' : IsGaussPoint (normValuation Ω) φ a' 1) :
    ∃ g : Ω ≃ₐ[k] Ω, (∀ x, ‖g x‖ = ‖x‖) ∧ (∀ f : L, g f = φ f) ∧ ∀ i, g (a i) = a' i := by
  letI := ExpansionCoefficients.mvPolynomialAlgebra (L := L) a
  haveI := ExpansionCoefficients.isFractionRing_adjoinFamily (fun _ => one_pos) hG
  have hn : ∀ p, ‖MvPolynomial.eval₂ (φ : L →+* Ω) a' p‖₊ = ‖((ExpansionCoefficients.evalFamily a p : adjoinFamily L a) : Ω)‖₊ := fun p => by
    rw [ExpansionCoefficients.coe_evalFamily]
    exact le_antisymm (nnnorm_eval₂_le_of_isGaussPoint hG' hG hφ p) (nnnorm_eval₂_le_of_isGaussPoint hG hG' (fun x => (hφ x).symm) p)
  have hinj : Function.Injective (MvPolynomial.eval₂Hom (φ : L →+* Ω) a') := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    have h := hn p
    rw [show MvPolynomial.eval₂ (φ : L →+* Ω) a' p = 0 from hp, nnnorm_zero, eq_comm, nnnorm_eq_zero] at h
    exact ExpansionCoefficients.evalFamily_injective (fun _ => one_pos) hG (by rw [map_zero]; exact Subtype.ext h)
  let ψ : adjoinFamily L a →+* Ω := IsFractionRing.lift hinj
  have hψ : ∀ p, ψ (ExpansionCoefficients.evalFamily a p) = MvPolynomial.eval₂ (φ : L →+* Ω) a' p := fun p =>
    IsFractionRing.lift_algebraMap hinj p
  have hiso : ∀ x : adjoinFamily L a, ‖ψ x‖ = ‖(x : Ω)‖ := fun x => by
    obtain ⟨p, q, -, rfl⟩ := ExpansionCoefficients.exists_eq_evalFamily_div x
    have e1 := congrArg NNReal.toReal (hn p)
    have e2 := congrArg NNReal.toReal (hn q)
    simp only [coe_nnnorm] at e1 e2
    rw [map_div₀, hψ, hψ, norm_div, e1, e2, ← norm_div]; rfl
  obtain ⟨j, hj, hjψ⟩ := hB.extS (adjoinFamily L a).toSubfield (mk_adjoinFamily_lt hL a) ψ hiso
  have hjL : ∀ f : L, j f = φ f := fun f => by
    have h1 := hjψ (ExpansionCoefficients.evalFamily a (MvPolynomial.C f))
    rw [hψ, ExpansionCoefficients.coe_evalFamily] at h1
    simpa using h1
  refine ⟨AlgEquiv.ofRingEquiv (f := j) fun x => ?_, hj, hjL, fun i => ?_⟩
  · have := hjL (algebraMap k L x)
    rw [AlgHom.commutes] at this; exact this
  · have h1 := hjψ (ExpansionCoefficients.evalFamily a (MvPolynomial.X i))
    rw [hψ, ExpansionCoefficients.coe_evalFamily] at h1
    simpa using h1

end BoundedCoefficients
end Desingularization.LogResolution.FormalFlows.TranslationAutomorphism
