import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.PolydiscEvaluation.BasePointLaurentExpansion
open scoped BigOperators
open NNReal
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.ScaledEmbedding
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LaurentGaussNorm Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.TeichmullerMonomialLift
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K'] [FaithfulSMul k K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {F₀ : EquivariantBoundaryVariety k K 0} {N l : ℕ} {X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀ l K'} {m : ℕ} {t : Fin m → k}
  {P : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint V k K' t}

theorem correspondsToBallPoint_localizationAt (hCy : UntiltFieldIsValued V) (S : PolydiscData V F₀ N X' P) (E : K' → LaurentPowerSeries p O S.c.n l) (hE : IsLaurentRepresentation S E)
    (hRaL : S.chartRing ≤ laurentSubalgebra (k := k) S.c X'.v) {𝔭 : Ideal S.chartRing} (hp : 𝔭.IsPrime)
    (th : S.chartRing →+* (MvPowerSeries (Fin (S.c.n + l)) (WittVector p O) ⧸ Ideal.span {scaledDistinguishedPowerSeries S}))
    (hth : ∀ a, th a = Ideal.Quotient.mk _ (laurentExpansion S.c.n l S.ρ (E a)))
    (hthu : ∀ b : S.chartRing, b ∉ 𝔭 → IsUnit (th b))
    (ι : localizationAt S.chartRing 𝔭 →+* (MvPowerSeries (Fin (S.c.n + l)) (WittVector p O) ⧸ Ideal.span {scaledDistinguishedPowerSeries S}))
    (hι : ∀ (r : localizationAt S.chartRing 𝔭) (a b : S.chartRing), b ∉ 𝔭 → (r : K') * b = a → ι r * th b = th a)
    (Q : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint V k K' t) (q : PolydiscPoint p O S.c.n l)
    (hq : IsOpenUnitBallPoint V q.1 q.2.1) (hPolydiscPoint : IsPolydiscPointOf S.c S.J S.tiltUniformizer S.h S.vb X'.v Q q)
    (ψ' : MvPowerSeries (Fin (S.c.n + l)) (WittVector p O) →ₐ[WittVector p O] WittVector p O)
    (hc : ∀ g, ψ' (scaledEmbedding S.c.n l S.ρ g) = q.2.1 g)
    (hγ : ∀ j, Ideal.Quotient.mk (Ideal.span {Q.ξ}) (WittVector.teichmuller p (q.2.2 j : O)) =
      Ideal.Quotient.mk (Ideal.span {Q.ξ}) (ψ' (1 + MvPowerSeries.X (Fin.natAdd S.c.n j)))) :
    CorrespondsToBallPoint (localizationAt S.chartRing 𝔭) ι Q ψ' := by
  have hΦ : ψ' (scaledDistinguishedPowerSeries S) = q.2.1 (distinguishedPowerSeries S.tiltUniformizer S.h) := by rw [scaledDistinguishedPowerSeries, ← scaledEmbedding_distinguishedPowerSeries, hc]
  have hspan : Ideal.span {ψ' (scaledDistinguishedPowerSeries S)} = Ideal.span {Q.ξ} := by rw [hΦ]; exact hPolydiscPoint.1
  have hLQ := laurentSubalgebra_le_support hCy S Q q hq hPolydiscPoint
  have hval := eval_eq_mk_laurentExpansion hCy S E hE hRaL Q q hq hPolydiscPoint ψ' hc hγ
  have hoy : ∀ x y, Ideal.Quotient.mk (Ideal.span {scaledDistinguishedPowerSeries S}) x = Ideal.Quotient.mk _ y →
      Ideal.Quotient.mk (Ideal.span {Q.ξ}) (ψ' x) = Ideal.Quotient.mk _ (ψ' y) := by
    intro x y hxy
    apply Ideal.Quotient.eq.2
    obtain ⟨c, hc'⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq.1 hxy)
    rw [← map_sub, ← hc', map_mul, ← hspan]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  have hcy : ∀ x y, Ideal.Quotient.mk (Ideal.span {scaledDistinguishedPowerSeries S}) x = Ideal.Quotient.mk _ y →
      algebraMap (UntiltRing V Q.ξ) (UntiltField V Q.ξ) (Ideal.Quotient.mk _ (ψ' x)) =
        algebraMap (UntiltRing V Q.ξ) (UntiltField V Q.ξ) (Ideal.Quotient.mk _ (ψ' y)) := fun x y hxy => by rw [hoy x y hxy]
  have hOyU : ∀ b : S.chartRing, b ∉ 𝔭 → ∃ y, Ideal.Quotient.mk (Ideal.span {Q.ξ}) (ψ' (laurentExpansion S.c.n l S.ρ (E b))) * y = 1 := by
    intro b hb
    obtain ⟨u, hu⟩ := hthu b hb
    obtain ⟨g, hg⟩ := Ideal.Quotient.mk_surjective
      ((↑u⁻¹ : MvPowerSeries (Fin (S.c.n + l)) (WittVector p O) ⧸ Ideal.span {scaledDistinguishedPowerSeries S}))
    have h1 : Ideal.Quotient.mk (Ideal.span {scaledDistinguishedPowerSeries S}) (laurentExpansion S.c.n l S.ρ (E b) * g) = Ideal.Quotient.mk _ 1 := by
      rw [map_mul, hg, ← hth, ← hu, Units.mul_inv, map_one]
    have h2 := hoy _ _ h1
    rw [map_mul, map_mul, map_one, map_one] at h2
    exact ⟨_, h2⟩
  have h10 : (1 : O) ≠ 0 := fun h => by
    have := V.v.map_one
    rw [h, map_zero] at this
    exact zero_ne_one this
  have hne : ∀ b : S.chartRing, b ∉ 𝔭 → Q.η ⟨b, hLQ (hRaL b.2)⟩ ≠ 0 := by
    intro b hb
    obtain ⟨y, h2⟩ := hOyU b hb
    rw [hval b]
    apply algebraMap_mk_ne_zero_of_not_mem_span V
    intro hmem
    rw [Ideal.Quotient.eq_zero_iff_mem.2 hmem, zero_mul] at h2
    have h3 : (1 : WittVector p O) ∈ Ideal.span {Q.ξ} := Ideal.Quotient.eq_zero_iff_mem.1 h2.symm
    exact teichmuller_mul_not_mem_span V Q.dist h10 isUnit_one (by simpa using h3)
  have hunitCy : ∀ b : S.chartRing, b ∉ 𝔭 → IsUnit (Q.η ⟨b, hLQ (hRaL b.2)⟩) := by
    intro b hb
    rw [hval b]
    obtain ⟨y, h2⟩ := hOyU b hb
    exact (Units.mkOfMulEqOne _ _ h2).isUnit.map _
  refine ⟨hspan, ?_, ?_⟩
  · rw [localizationAt, Algebra.adjoin_le_iff]
    rintro x (hx | ⟨b, hb, rfl⟩)
    · exact hLQ (hRaL hx)
    · exact inv_mem_support_of_eval_ne_zero Q (hLQ (hRaL b.2)) (hne b hb)
  · intro r g hg hQ
    obtain ⟨a, b, hb, hr⟩ := (NormalizedBlowupLocalization.mem_localizationAt_iff hp).1 r.2
    have hb0 : (b : K') ≠ 0 := (NormalizedBlowupLocalization.isUnitIn_localizationAt hb).2.1
    have hrb : (r : K') * b = a := by rw [hr, div_mul_cancel₀ _ hb0]
    have h1 := hι r a b hb hrb
    rw [← hg, hth, hth, ← map_mul] at h1
    have h2 := hcy _ _ h1
    rw [map_mul, map_mul, map_mul, ← hval a, ← hval b] at h2
    have h3 : Q.η ⟨a, hLQ (hRaL a.2)⟩ = Q.η ⟨r, hQ⟩ * Q.η ⟨b, hLQ (hRaL b.2)⟩ := by
      rw [← map_mul]
      congr 1
      exact Subtype.ext hrb.symm
    rw [h3] at h2
    exact ((hunitCy b hb).mul_left_inj).1 h2.symm
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.ScaledEmbedding
