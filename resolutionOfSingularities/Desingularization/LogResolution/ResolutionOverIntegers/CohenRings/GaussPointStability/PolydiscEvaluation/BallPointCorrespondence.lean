import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.PolydiscEvaluation.HomogeneousPartSupport
open scoped BigOperators
open NNReal
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.DistinguishedQuotient
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation
universe u

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {n : ℕ}

theorem apply_C_of_comp_mapQuotientMk (ξ : WittVector p O) (ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O)
    (Ψ : MvPowerSeries (Fin n) (WittVector p O ⧸ Ideal.span {ξ}) →+* (WittVector p O ⧸ Ideal.span {ξ}))
    (hΨ : ∀ g, Ψ (mapQuotientMk ξ g) = Ideal.Quotient.mk _ (ψ g)) (o : WittVector p O ⧸ Ideal.span {ξ}) :
    Ψ (MvPowerSeries.C o) = o := by
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective o
  have hC : MvPowerSeries.C (Ideal.Quotient.mk (Ideal.span {ξ}) w) = mapQuotientMk (n := n) ξ (MvPowerSeries.C w) := by
    rw [mapQuotientMk, MvPowerSeries.map_C]
  have hw : ψ (MvPowerSeries.C w) = w := ψ.commutes w
  rw [hC, hΨ, hw]

theorem apply_X_of_comp_mapQuotientMk (ξ : WittVector p O) (ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O)
    (Ψ : MvPowerSeries (Fin n) (WittVector p O ⧸ Ideal.span {ξ}) →+* (WittVector p O ⧸ Ideal.span {ξ}))
    (hΨ : ∀ g, Ψ (mapQuotientMk ξ g) = Ideal.Quotient.mk _ (ψ g)) (i : Fin n) :
    Ψ (MvPowerSeries.X i) = Ideal.Quotient.mk _ (ψ (MvPowerSeries.X i)) := by
  rw [← hΨ, mapQuotientMk, MvPowerSeries.map_X]

theorem span_apply_distinguishedPowerSeries {ξ : WittVector p O} {a₀ : O} {u : (WittVector p O)ˣ}
    (hξ : ξ = WittVector.teichmuller p a₀ + (p : WittVector p O) * u)
    (ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O) :
    Ideal.span {ψ (distinguishedPowerSeries (p := p) (n := n) a₀ (algebraMap _ _ (-(↑u⁻¹ : WittVector p O))))} = Ideal.span {ξ} := by
  rw [distinguishedPowerSeries_eq_algebraMap_mul hξ, ψ.commutes]
  exact Ideal.span_singleton_mul_left_unit u⁻¹.isUnit _
end

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {m : ℕ} {t₀ : Fin m → k}

theorem exists_correspondsToBallPoint_fin_zero {P : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint V k K' t₀} (hC : UntiltFieldIsValued V) (R₁ : Subalgebra k K') (hR₁P : R₁ ≤ P.R)
    (h1 : ∀ f ∈ R₁, P.seminorm f ≤ 1) {a₀ : O} {u : (WittVector p O)ˣ}
    (hξ : P.ξ = WittVector.teichmuller p a₀ + (p : WittVector p O) * u) :
    ∃ ι : R₁ →+* (MvPowerSeries (Fin 0) (WittVector p O) ⧸
      Ideal.span {distinguishedPowerSeries (p := p) (n := 0) a₀ (algebraMap _ _ (-(↑u⁻¹ : WittVector p O)))}),
      ∀ ψ, CorrespondsToBallPoint R₁ ι P ψ := by
  obtain ⟨e0, he0⟩ := exists_ringHom_comp_eq_of_injective (algebraMap (UntiltRing V P.ξ) (UntiltField V P.ξ)) (IsFractionRing.injective _ _)
    (P.η.comp (Subalgebra.inclusion hR₁P).toRingHom) (fun r => by
      have hv := h1 r r.2
      rw [seminorm_eq_untiltFieldNorm_eval P (hR₁P r.2)] at hv
      exact ((hC P.ξ P.dist).2.2.2.2.2.2 _).1 (by exact_mod_cast hv))
  refine ⟨(quotientDistinguishedEquiv (n := 0) hξ).symm.toRingHom.comp ((MvPowerSeries.C (σ := Fin 0)).comp e0), fun ψ => ?_⟩
  refine ⟨span_apply_distinguishedPowerSeries hξ ψ, hR₁P, fun r g hg hQ => ?_⟩
  obtain ⟨Ψ, hΨ⟩ := exists_map_mapQuotientMk_eq (n := 0) P.ξ ψ
  have hred : mapQuotientMk P.ξ g = MvPowerSeries.C (e0 r) := by
    rw [← quotientDistinguishedEquiv_mk hξ, hg]; simp
  rw [← hΨ, hred, apply_C_of_comp_mapQuotientMk P.ξ ψ Ψ hΨ, he0]
  rfl

namespace LaurentPresentationAt
variable {P : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint V k K' t₀} {l : ℕ} (D : LaurentPresentationAt K P l)

theorem mk_apply_mul_twistedEval_eq_twistedEval (hC : UntiltFieldIsValued V) (h1 : ∀ x ∈ D.A, P.seminorm x ≤ 1) (θ : D.A →+* MvPowerSeries (Fin l) (UntiltRing V P.ξ))
    (hθ : ∀ a, mapUntiltField P l (θ a) = D.laurentToPowerSeries (D.pre a)) {𝔭 : Ideal D.A}
    (θL : localizationAt D.A 𝔭 →+* MvPowerSeries (Fin l) (UntiltRing V P.ξ))
    (hθL : ∀ (r : localizationAt D.A 𝔭) (a b : D.A), b ∉ 𝔭 → (r : K') = a / b → θL r * θ b = θ a)
    {a₀ : O} {u : (WittVector p O)ˣ} (hξ : P.ξ = WittVector.teichmuller p a₀ + (p : WittVector p O) * u)
    (ψ : MvPowerSeries (Fin l) (WittVector p O) →ₐ[WittVector p O] WittVector p O) (γ : Fin l → (UntiltField V P.ξ)ˣ)
    (hγ : ∀ i, algebraMap (UntiltRing V P.ξ) (UntiltField V P.ξ) (Ideal.Quotient.mk _ (ψ (MvPowerSeries.X i))) = (γ i : UntiltField V P.ξ) - 1)
    (r : localizationAt D.A 𝔭) (a b : D.A) (hb : b ∉ 𝔭) (hr : (r : K') = a / b) (g : MvPowerSeries (Fin l) (WittVector p O))
    (hg : Ideal.Quotient.mk _ g = (quotientDistinguishedEquiv hξ).symm (θL r)) :
    algebraMap (UntiltRing V P.ξ) (UntiltField V P.ξ) (Ideal.Quotient.mk _ (ψ g)) * D.twistedEval γ b = D.twistedEval γ a := by
  obtain ⟨Ψ, hΨ⟩ := exists_map_mapQuotientMk_eq P.ξ ψ
  set χ := (algebraMap (UntiltRing V P.ξ) (UntiltField V P.ξ)).comp Ψ
  have hχC : ∀ o, χ (MvPowerSeries.C o) = algebraMap _ _ o := fun o => by
    simp only [χ, RingHom.comp_apply, apply_C_of_comp_mapQuotientMk P.ξ ψ Ψ hΨ]
  have hχU : ∀ i, χ (1 + MvPowerSeries.X i) = γ i := fun i => by
    simp only [χ, RingHom.comp_apply, map_add, map_one, apply_X_of_comp_mapQuotientMk P.ξ ψ Ψ hΨ, hγ]
    ring
  have hred : mapQuotientMk P.ξ g = θL r := by rw [← quotientDistinguishedEquiv_mk hξ, hg]; simp
  have h := congrArg χ (hθL r a b hb hr)
  rw [map_mul, apply_lift_eq_twistedEval D hC h1 θ hθ γ χ hχC hχU, apply_lift_eq_twistedEval D hC h1 θ hθ γ χ hχC hχU, ← hred] at h
  rw [← h]
  simp only [χ, RingHom.comp_apply, hΨ]

theorem correspondsToBallPoint_localizationAt [FaithfulSMul k K'] (hC : UntiltFieldIsValued V) (h1 : ∀ x ∈ D.A, P.seminorm x ≤ 1)
    (θ : D.A →+* MvPowerSeries (Fin l) (UntiltRing V P.ξ))
    (hθ : ∀ a, mapUntiltField P l (θ a) = D.laurentToPowerSeries (D.pre a)) {𝔭 : Ideal D.A} (h𝔭 : 𝔭.IsPrime)
    (θL : localizationAt D.A 𝔭 →+* MvPowerSeries (Fin l) (UntiltRing V P.ξ))
    (hθL : ∀ (r : localizationAt D.A 𝔭) (a b : D.A), b ∉ 𝔭 → (r : K') = a / b → θL r * θ b = θ a)
    {a₀ : O} {u : (WittVector p O)ˣ} (hξ : P.ξ = WittVector.teichmuller p a₀ + (p : WittVector p O) * u)
    (ψ : MvPowerSeries (Fin l) (WittVector p O) →ₐ[WittVector p O] WittVector p O) (γ : Fin l → (UntiltField V P.ξ)ˣ)
    (hγ : ∀ i, algebraMap (UntiltRing V P.ξ) (UntiltField V P.ξ) (Ideal.Quotient.mk _ (ψ (MvPowerSeries.X i))) = (γ i : UntiltField V P.ξ) - 1)
    (hev : ∀ b : D.A, b ∉ 𝔭 → D.twistedEval γ b ≠ 0)
    (Q : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint V k K' t₀) (hspan : Ideal.span {P.ξ} = Ideal.span {Q.ξ}) (T : UntiltField V P.ξ →+* UntiltField V Q.ξ)
    (hT : ∀ x, T (algebraMap (UntiltRing V P.ξ) (UntiltField V P.ξ) (Ideal.Quotient.mk (Ideal.span {P.ξ}) x)) =
      algebraMap (UntiltRing V Q.ξ) (UntiltField V Q.ξ) (Ideal.Quotient.mk (Ideal.span {Q.ξ}) x))
    (hR : localizationAt D.A 𝔭 ≤ Q.R) (hQA : ∀ (a : D.A) (h : (a : K') ∈ Q.R), Q.η ⟨a, h⟩ = T (D.twistedEval γ a)) :
    CorrespondsToBallPoint (localizationAt D.A 𝔭) ((quotientDistinguishedEquiv hξ).symm.toRingHom.comp θL) Q ψ := by
  haveI := (hC P.ξ P.dist).2.1
  haveI := (hC Q.ξ Q.dist).2.1
  refine ⟨(span_apply_distinguishedPowerSeries hξ ψ).trans hspan, hR, fun r g hg hQ => ?_⟩
  obtain ⟨a, b, hb, hr⟩ := (mem_localizationAt h𝔭).1 r.2
  have hk := mk_apply_mul_twistedEval_eq_twistedEval D hC h1 θ hθ θL hθL hξ ψ γ hγ r a b hb hr g hg
  have hk' := congrArg T hk
  rw [map_mul, hT, ← hQA a (hR (le_localizationAt _ _ a.2)), ← hQA b (hR (le_localizationAt _ _ b.2))] at hk'
  have hb0 : Q.η ⟨b, hR (le_localizationAt _ _ b.2)⟩ ≠ 0 := by
    rw [hQA]; exact (map_ne_zero T).2 (hev b hb)
  have hb0' : (b : K') ≠ 0 := by
    intro h0; apply hb0
    have hz : (⟨b, hR (le_localizationAt _ _ b.2)⟩ : Q.R) = 0 := Subtype.ext h0
    rw [hz, map_zero]
  have hrb : Q.η ⟨r, hQ⟩ * Q.η ⟨b, hR (le_localizationAt _ _ b.2)⟩ = Q.η ⟨a, hR (le_localizationAt _ _ a.2)⟩ := by
    rw [← map_mul]; congr 1; exact Subtype.ext (by show (r : K') * b = a; rw [hr, div_mul_cancel₀ _ hb0'])
  exact mul_right_cancel₀ hb0 (hrb.trans hk'.symm)
end LaurentPresentationAt
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.DistinguishedQuotient
