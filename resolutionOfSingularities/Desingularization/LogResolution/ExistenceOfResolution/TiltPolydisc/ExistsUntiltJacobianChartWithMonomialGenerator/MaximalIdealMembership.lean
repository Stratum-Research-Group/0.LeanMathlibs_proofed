import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.JacobianChartConditions
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.MaximalIdealMembership
section
section
open IsLocalRing
universe u

variable {p : ℕ} {S' : Type u} [CommRing S']

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.mk_not_mem_map {z : Ideal S'} (hpz : (p : S') ∈ z) {s : S'} (hs : s ∉ z) :
    Ideal.Quotient.mk (Ideal.span {(p : S')}) s ∉ z.map (Ideal.Quotient.mk (Ideal.span {(p : S')})) := by
  intro h
  obtain ⟨x, hx, hxs⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp h
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton'] at hxs
  obtain ⟨c, hc⟩ := hxs
  apply hs
  have hsx : s = x - c * p := by rw [hc]; ring
  rw [hsx]
  exact z.sub_mem hx (z.mul_mem_left _ hpz)

variable (z : Ideal S') [(z.map (Ideal.Quotient.mk (Ideal.span {(p : S')}))).IsPrime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.isUnit_of_not_mem (hpz : (p : S') ∈ z) {s : S'} (hs : s ∉ z) : IsUnit (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap (p : S') z s) :=
  IsLocalization.map_units (Localization.AtPrime (z.map (Ideal.Quotient.mk (Ideal.span {(p : S')}))))
    (⟨Ideal.Quotient.mk _ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.mk_not_mem_map hpz hs⟩ : (z.map (Ideal.Quotient.mk (Ideal.span {(p : S')}))).primeCompl)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.exists_fraction_representative (hpz : (p : S') ∈ z) (b : Localization.AtPrime (z.map (Ideal.Quotient.mk (Ideal.span {(p : S')})))) :
    ∃ b₀ s₀ : S', s₀ ∉ z ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap (p : S') z s₀ * b = _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap (p : S') z b₀ := by
  obtain ⟨⟨x, s⟩, rfl⟩ := IsLocalization.mk'_surjective (z.map (Ideal.Quotient.mk (Ideal.span {(p : S')}))).primeCompl b
  obtain ⟨b₀, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨s', hs'⟩ := s
  obtain ⟨s₀, rfl⟩ := Ideal.Quotient.mk_surjective s'
  refine ⟨b₀, s₀, fun h => hs' (Ideal.mem_map_of_mem _ h), ?_⟩
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap
  rw [RingHom.comp_apply, RingHom.comp_apply, mul_comm]
  exact IsLocalization.mk'_spec _ _ _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.exists_mul_mem_span_of_eq_zero {c : S'} (hc : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap (p : S') z c = 0) :
    ∃ θ : S', θ ∉ z ∧ θ * c ∈ Ideal.span {(p : S')} := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap at hc
  rw [RingHom.comp_apply] at hc
  obtain ⟨⟨m, hm⟩, hmc⟩ := (IsLocalization.map_eq_zero_iff
    (z.map (Ideal.Quotient.mk (Ideal.span {(p : S')}))).primeCompl _ _).mp hc
  obtain ⟨θ, rfl⟩ := Ideal.Quotient.mk_surjective m
  refine ⟨θ, fun h => hm (Ideal.mem_map_of_mem _ h), ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul]
  exact hmc

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.char_eq_zero : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap (p : S') z (p : S') = 0 := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap
  rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _), map_zero]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.mem_maximalIdeal_of_mem {s : S'} (hs : s ∈ z) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap (p : S') z s ∈ maximalIdeal (Localization.AtPrime (z.map (Ideal.Quotient.mk (Ideal.span {(p : S')})))) := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap
  rw [RingHom.comp_apply]
  exact (IsLocalization.AtPrime.to_map_mem_maximal_iff _ _ _).mpr (Ideal.mem_map_of_mem _ hs)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.lift_relation_mod_char (hzP : z.IsPrime) (hpz : (p : S') ∈ z) {a b : S'}
    {w : Localization.AtPrime (z.map (Ideal.Quotient.mk (Ideal.span {(p : S')})))}
    (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap (p : S') z a = _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap (p : S') z b * w) :
    ∃ σ ρ : S', σ ∉ z ∧ σ * a - b * ρ ∈ Ideal.span {(p : S')} ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap (p : S') z ρ = _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap (p : S') z σ * w := by
  obtain ⟨ρ₀, σ₀, hσ₀, hw⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.exists_fraction_representative z hpz w
  have h0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap (p : S') z (σ₀ * a - b * ρ₀) = 0 := by
    rw [map_sub, map_mul, map_mul, h, ← hw]; ring
  obtain ⟨θ, hθ, hθc⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.exists_mul_mem_span_of_eq_zero z h0
  refine ⟨θ * σ₀, θ * ρ₀, fun hm => (hzP.mem_or_mem hm).elim hθ hσ₀, ?_, ?_⟩
  · have he : θ * σ₀ * a - b * (θ * ρ₀) = θ * (σ₀ * a - b * ρ₀) := by ring
    rw [he]; exact hθc
  · rw [map_mul, map_mul, ← hw]; ring

end
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.MaximalIdealMembership
