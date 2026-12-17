import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BallPointCorrespondenceConditions
import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.LaurentPresentation.LiftAndTwistedEvaluation
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BaseModel
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.PrincipalSubmodules
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.DistinguishedPowerSeries
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.DistinguishedPowerSeriesSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.HomogeneousTerms
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.LaurentLift
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.LaurentPresentation
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.LaurentPresentationSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.PowerSeriesExpansionSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.BallPointOfLocalization
open scoped BigOperators
open NNReal
section
universe u

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {n : ℕ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.apply_C_of_comp_mapQuotientMk (ξ : WittVector p O) (ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O)
    (Ψ : MvPowerSeries (Fin n) (WittVector p O ⧸ Ideal.span {ξ}) →+* (WittVector p O ⧸ Ideal.span {ξ}))
    (hΨ : ∀ g, Ψ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.reduceCoeffs ξ g) = Ideal.Quotient.mk _ (ψ g)) (o : WittVector p O ⧸ Ideal.span {ξ}) :
    Ψ (MvPowerSeries.C o) = o := by
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective o
  have e1 : MvPowerSeries.C (Ideal.Quotient.mk (Ideal.span {ξ}) w) = _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.reduceCoeffs (n := n) ξ (MvPowerSeries.C w) := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.reduceCoeffs, MvPowerSeries.map_C]
  have e2 : ψ (MvPowerSeries.C w) = w := ψ.commutes w
  rw [e1, hΨ, e2]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.apply_X_of_comp_mapQuotientMk (ξ : WittVector p O) (ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O)
    (Ψ : MvPowerSeries (Fin n) (WittVector p O ⧸ Ideal.span {ξ}) →+* (WittVector p O ⧸ Ideal.span {ξ}))
    (hΨ : ∀ g, Ψ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.reduceCoeffs ξ g) = Ideal.Quotient.mk _ (ψ g)) (i : Fin n) :
    Ψ (MvPowerSeries.X i) = Ideal.Quotient.mk _ (ψ (MvPowerSeries.X i)) := by
  rw [← hΨ, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.reduceCoeffs, MvPowerSeries.map_X]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.span_apply_distinguishedPowerSeries {ξ : WittVector p O} {a₀ : O} {u : (WittVector p O)ˣ}
    (hξ : ξ = WittVector.teichmuller p a₀ + (p : WittVector p O) * u)
    (ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O) :
    Ideal.span {ψ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries (p := p) (n := n) a₀ (algebraMap _ _ (-(↑u⁻¹ : WittVector p O))))} = Ideal.span {ξ} := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.distinguishedPowerSeries_eq_algebraMap_inv_mul hξ, ψ.commutes]
  exact Ideal.span_singleton_mul_left_unit u⁻¹.isUnit _
end

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} [Algebra k (WittVector p O)]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.exists_correspondsToBallPoint_fin_zero {P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V k K'} (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued V) (R₁ : Subalgebra k K') (hR₁P : R₁ ≤ P.R)
    (h1 : ∀ f ∈ R₁, P.seminorm f ≤ 1) {a₀ : O} {u : (WittVector p O)ˣ}
    (hξ : P.ξ = WittVector.teichmuller p a₀ + (p : WittVector p O) * u) :
    ∃ ι : R₁ →+* (MvPowerSeries (Fin 0) (WittVector p O) ⧸
      Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries (p := p) (n := 0) a₀ (algebraMap _ _ (-(↑u⁻¹ : WittVector p O)))}),
      ∀ ψ, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.CorrespondsToBallPoint R₁ ι P ψ := by
  obtain ⟨e0, he0⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.exists_ringHom_comp_eq_of_injective (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V P.ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V P.ξ)) (IsFractionRing.injective _ _)
    (P.η.toRingHom.comp (Subalgebra.inclusion hR₁P).toRingHom) (fun r => by
      have := h1 r r.2
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.seminorm_eq_untiltFieldNorm P (hR₁P r.2)] at this
      exact ((hC P.ξ P.dist).2.2.2.2.2.2 _).1 (by exact_mod_cast this))
  refine ⟨(_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.quotientPowerSeriesEquiv (n := 0) hξ).symm.toRingHom.comp ((MvPowerSeries.C (σ := Fin 0)).comp e0), fun ψ => ?_⟩
  refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.span_apply_distinguishedPowerSeries hξ ψ, hR₁P, fun r g hg hQ => ?_⟩
  obtain ⟨Ψ, hΨ⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.exists_ringHom_map_reduceCoeffs_eq_mk (n := 0) P.ξ ψ
  have hred : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.reduceCoeffs P.ξ g = MvPowerSeries.C (e0 r) := by
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.quotientPowerSeriesEquiv_mk hξ, hg]; simp
  rw [← hΨ, hred, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.apply_C_of_comp_mapQuotientMk P.ξ ψ Ψ hΨ, he0]
  rfl

section
variable {P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V k K'} {l : ℕ} (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.LaurentPresentation K P l)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.LaurentPresentation.mk_apply_mul_twistedEval_eq_twistedEval (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued V) (h1 : ∀ x ∈ D.A, P.seminorm x ≤ 1) (θ : D.A →+* MvPowerSeries (Fin l) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V P.ξ))
    (hθ : ∀ a, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.LaurentPresentation.mapPowerSeries P l (θ a) = D.powerSeriesExpansion (D.pre a)) {𝔭 : Ideal D.A}
    (θL : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt D.A 𝔭 →+* MvPowerSeries (Fin l) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V P.ξ))
    (hθL : ∀ (r : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt D.A 𝔭) (a b : D.A), b ∉ 𝔭 → (r : K') = a / b → θL r * θ b = θ a)
    {a₀ : O} {u : (WittVector p O)ˣ} (hξ : P.ξ = WittVector.teichmuller p a₀ + (p : WittVector p O) * u)
    (ψ : MvPowerSeries (Fin l) (WittVector p O) →ₐ[WittVector p O] WittVector p O) (γ : Fin l → (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V P.ξ)ˣ)
    (hγ : ∀ i, algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V P.ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V P.ξ) (Ideal.Quotient.mk _ (ψ (MvPowerSeries.X i))) = (γ i : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V P.ξ) - 1)
    (r : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt D.A 𝔭) (a b : D.A) (hb : b ∉ 𝔭) (hr : (r : K') = a / b) (g : MvPowerSeries (Fin l) (WittVector p O))
    (hg : Ideal.Quotient.mk _ g = (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.quotientPowerSeriesEquiv hξ).symm (θL r)) :
    algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V P.ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V P.ξ) (Ideal.Quotient.mk _ (ψ g)) * D.twistedEval γ b = D.twistedEval γ a := by
  obtain ⟨Ψ, hΨ⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.exists_ringHom_map_reduceCoeffs_eq_mk P.ξ ψ
  set χ := (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V P.ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V P.ξ)).comp Ψ
  have hχC : ∀ o, χ (MvPowerSeries.C o) = algebraMap _ _ o := fun o => by
    simp only [χ, RingHom.comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.apply_C_of_comp_mapQuotientMk P.ξ ψ Ψ hΨ]
  have hχU : ∀ i, χ (1 + MvPowerSeries.X i) = γ i := fun i => by
    simp only [χ, RingHom.comp_apply, map_add, map_one, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.apply_X_of_comp_mapQuotientMk P.ξ ψ Ψ hΨ, hγ]
    ring
  have hred : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.reduceCoeffs P.ξ g = θL r := by rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.quotientPowerSeriesEquiv_mk hξ, hg]; simp
  have h := congrArg χ (hθL r a b hb hr)
  rw [map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.LaurentPresentation.apply_lift_eq_twistedEval D hC h1 θ hθ γ χ hχC hχU, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.LaurentPresentation.apply_lift_eq_twistedEval D hC h1 θ hθ γ χ hχC hχU, ← hred] at h
  rw [← h]
  simp only [χ, RingHom.comp_apply, hΨ]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.LaurentPresentation.correspondsToBallPoint_localizationAt [FaithfulSMul k K'] (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued V) (h1 : ∀ x ∈ D.A, P.seminorm x ≤ 1)
    (θ : D.A →+* MvPowerSeries (Fin l) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V P.ξ))
    (hθ : ∀ a, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.LaurentPresentation.mapPowerSeries P l (θ a) = D.powerSeriesExpansion (D.pre a)) {𝔭 : Ideal D.A} (h𝔭 : 𝔭.IsPrime)
    (θL : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt D.A 𝔭 →+* MvPowerSeries (Fin l) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V P.ξ))
    (hθL : ∀ (r : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt D.A 𝔭) (a b : D.A), b ∉ 𝔭 → (r : K') = a / b → θL r * θ b = θ a)
    {a₀ : O} {u : (WittVector p O)ˣ} (hξ : P.ξ = WittVector.teichmuller p a₀ + (p : WittVector p O) * u)
    (ψ : MvPowerSeries (Fin l) (WittVector p O) →ₐ[WittVector p O] WittVector p O) (γ : Fin l → (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V P.ξ)ˣ)
    (hγ : ∀ i, algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V P.ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V P.ξ) (Ideal.Quotient.mk _ (ψ (MvPowerSeries.X i))) = (γ i : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V P.ξ) - 1)
    (hev : ∀ b : D.A, b ∉ 𝔭 → D.twistedEval γ b ≠ 0)
    (Q : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V k K') (hspan : Ideal.span {P.ξ} = Ideal.span {Q.ξ}) (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V P.ξ →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V Q.ξ)
    (hT : ∀ x, T (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V P.ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V P.ξ) (Ideal.Quotient.mk (Ideal.span {P.ξ}) x)) =
      algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V Q.ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V Q.ξ) (Ideal.Quotient.mk (Ideal.span {Q.ξ}) x))
    (hR : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt D.A 𝔭 ≤ Q.R) (hQA : ∀ (a : D.A) (h : (a : K') ∈ Q.R), Q.η ⟨a, h⟩ = T (D.twistedEval γ a)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.CorrespondsToBallPoint (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt D.A 𝔭) ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.quotientPowerSeriesEquiv hξ).symm.toRingHom.comp θL) Q ψ := by
  haveI := (hC P.ξ P.dist).2.1
  haveI := (hC Q.ξ Q.dist).2.1
  refine ⟨(_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.span_apply_distinguishedPowerSeries hξ ψ).trans hspan, hR, fun r g hg hQ => ?_⟩
  obtain ⟨a, b, hb, hr⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.mem_localizationAt h𝔭).1 r.2
  have hk := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.LaurentPresentation.mk_apply_mul_twistedEval_eq_twistedEval D hC h1 θ hθ θL hθL hξ ψ γ hγ r a b hb hr g hg
  have hk' := congrArg T hk
  rw [map_mul, hT, ← hQA a (hR (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.le_localizationAt _ _ a.2)), ← hQA b (hR (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.le_localizationAt _ _ b.2))] at hk'
  have hb0 : Q.η ⟨b, hR (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.le_localizationAt _ _ b.2)⟩ ≠ 0 := by
    rw [hQA]; exact (map_ne_zero T).2 (hev b hb)
  have hb0' : (b : K') ≠ 0 := by
    intro h0; apply hb0
    have : (⟨b, hR (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.le_localizationAt _ _ b.2)⟩ : Q.R) = 0 := Subtype.ext h0
    rw [this, map_zero]
  have hrb : Q.η ⟨r, hQ⟩ * Q.η ⟨b, hR (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.le_localizationAt _ _ b.2)⟩ = Q.η ⟨a, hR (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.le_localizationAt _ _ a.2)⟩ := by
    rw [← map_mul]; congr 1; exact Subtype.ext (by show (r : K') * b = a; rw [hr, div_mul_cancel₀ _ hb0'])
  exact mul_right_cancel₀ hb0 (hrb.trans hk'.symm)
end
end

end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.BallPointOfLocalization
