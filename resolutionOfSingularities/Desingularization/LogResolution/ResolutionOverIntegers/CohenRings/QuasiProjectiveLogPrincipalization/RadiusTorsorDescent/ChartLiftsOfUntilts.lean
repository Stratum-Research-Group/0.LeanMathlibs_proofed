import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.LogLiftFormalExpansion
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ChartLiftBalls
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.MonomialOnTorsorResolution
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution.BallShrinking

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity

section
variable {Λ K K' : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field K'] [Algebra Λ K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → Λ}

theorem exists_isChartLift_comp_logLift {π : IdealSheaf Λ K} {π' : IdealSheaf Λ K'} {U : PointSpace Λ K} {U' : PointSpace Λ K'} (ι : K →ₐ[Λ] K')
    (c : ZariskiChart p π U) (c'' : ZariskiChart p π' U') (L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.LogLift p c.C c''.C) (hA : ∀ a ∈ c.A, ι a ∈ c''.A)
    (hL : ∀ (a : K) (ha : a ∈ c.A) (ha'' : ι a ∈ c''.A) (s : c.S), Ideal.Quotient.mk _ s = c.fch.ι ⟨a, ha⟩ →
      Ideal.Quotient.mk _ (L.Φ s) = c''.fch.ι ⟨ι a, ha''⟩)
    {P : UntiltPoint Vp Λ K' t} {j : c''.S →+* WittVector p O} {τ : Fin c''.n → O}
    (h : IsChartLift c'' (AlgHom.id Λ K') P j τ) : ∃ τ', IsChartLift c ι P (j.comp L.Φ) τ' := by
  obtain ⟨τ', hτ', -⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.FormalExpansionFunctoriality.exists_isLift_comp_toRingHom Vp c.C c''.C L j τ h.2.1
  refine ⟨τ', fun a ha => h.1 _ (hA a ha), hτ', fun a s hs => ?_⟩
  obtain ⟨hm, he⟩ := h.2.2 ⟨ι a, hA a a.2⟩ (L.Φ s) (hL a a.2 (hA a a.2) s hs)
  exact ⟨hm, he⟩

theorem untiltFieldNorm_cast {ξ₁ ξ₂ : WittVector p O} (h : ξ₁ = ξ₂) (z : UntiltField Vp ξ₂) :
    untiltFieldNorm Vp ξ₁ (cast (congrArg (UntiltField Vp) h.symm) z) = untiltFieldNorm Vp ξ₂ z := by
  subst h
  rfl

theorem cast_algebraMap_untiltRing_mk {a b : WittVector p O} (h : a = b) (w : WittVector p O) :
    cast (congrArg (UntiltField Vp) h.symm) (algebraMap (UntiltRing Vp b) (UntiltField Vp b) (Ideal.Quotient.mk _ w)) =
      algebraMap (UntiltRing Vp a) (UntiltField Vp a) (Ideal.Quotient.mk _ w) := by
  subst h
  rfl

theorem seminorm_eq_of_untiltRestrictsTo {ι : K →ₐ[Λ] K'} {P' : UntiltPoint Vp Λ K' t} {P : UntiltPoint Vp Λ K t} (h : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.UntiltRestrictsTo ι P' P)
    (f : K) : P.seminorm f = P'.seminorm (ι f) := by
  obtain ⟨e, hR, hη⟩ := h
  unfold UntiltPoint.seminorm
  by_cases hf : f ∈ P.R
  · have hf' : ι f ∈ P'.R := by rw [hR] at hf; exact hf
    rw [dif_pos hf, dif_pos hf', hη f hf hf', untiltFieldNorm_cast e]
  · have hf' : ι f ∉ P'.R := by rw [hR] at hf; exact hf
    rw [dif_neg hf, dif_neg hf']

theorem isChartLift_of_untiltRestrictsTo {π : IdealSheaf Λ K} {U : PointSpace Λ K} (ι : K →ₐ[Λ] K') (c : ZariskiChart p π U) {P' : UntiltPoint Vp Λ K' t}
    {P : UntiltPoint Vp Λ K t} {j : c.S →+* WittVector p O} {τ : Fin c.n → O} (h : IsChartLift c ι P' j τ)
    (hr : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.UntiltRestrictsTo ι P' P) : IsChartLift c (AlgHom.id Λ K) P j τ := by
  obtain ⟨h1, h2, h3⟩ := h
  have hv := seminorm_eq_of_untiltRestrictsTo hr
  obtain ⟨e, hR, hη⟩ := hr
  refine ⟨fun a ha => ?_, h2, fun a s hs => ?_⟩
  · have hm : a ∈ P.R := by rw [hR]; exact (h1 a ha).1
    refine ⟨hm, ?_⟩
    rw [AlgHom.id_apply, hv a]
    exact (h1 a ha).2
  · obtain ⟨hm', he⟩ := h3 a s hs
    have hm : ((a : c.A) : K) ∈ P.R := by rw [hR]; exact hm'
    refine ⟨hm, ?_⟩
    show _ = P.η ⟨(a : K), hm⟩
    rw [hη _ hm hm', ← he, cast_algebraMap_untiltRing_mk e]

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution.BallShrinking
