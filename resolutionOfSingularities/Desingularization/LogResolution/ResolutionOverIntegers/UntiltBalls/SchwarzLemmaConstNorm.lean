import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltPropositions
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SchwarzConstantTerm

open NNReal

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem sub_teichmuller_coeff_zero_mem_span (z : WittVector p O) :
    z - WittVector.teichmuller p (z.coeff 0) ∈ Ideal.span {(p : WittVector p O)} := by
  rw [← WittVector.ker_constantCoeff, RingHom.mem_ker, map_sub, WittVector.constantCoeff_apply,
    WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero, sub_self]

theorem apply_distinguishedPowerSeries {n : ℕ}
    (ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O) (π₀ : O)
    (h : MvPowerSeries (Fin n) (WittVector p O)) :
    ψ (distinguishedPowerSeries π₀ h) = (p : WittVector p O) - WittVector.teichmuller p π₀ * ψ h := by
  simp [distinguishedPowerSeries, map_sub, map_mul, AlgHom.commutes]

theorem untiltNorm_neg {V : PerfectCompleteValuation p O} (hN : UntiltNormIsValuation V) {ξ : WittVector p O} (hξ : IsDistinguished V ξ)
    (x : WittVector p O) :
    untiltNorm V ξ (-x) = untiltNorm V ξ x := by
  obtain ⟨-, hmul, -, -, -, -, -, -, -, hunit, -⟩ := hN ξ hξ
  rw [neg_eq_neg_one_mul, hmul, hunit _ isUnit_one.neg, one_mul]

theorem untiltNorm_sub_le {V : PerfectCompleteValuation p O} (hN : UntiltNormIsValuation V) {ξ : WittVector p O}
    (hξ : IsDistinguished V ξ) (x y : WittVector p O) :
    untiltNorm V ξ (x - y) ≤ max (untiltNorm V ξ x) (untiltNorm V ξ y) := by
  obtain ⟨-, -, hadd, -⟩ := hN ξ hξ
  rw [sub_eq_add_neg, ← untiltNorm_neg hN hξ y]
  exact hadd _ _

theorem exists_untiltNorm_sub_teichmuller_lt {V : PerfectCompleteValuation p O} (hN : UntiltNormIsValuation V) {ξ : WittVector p O} (hξ : IsDistinguished V ξ)
    {x : WittVector p O} {c : O}
    (hc : 0 < V.v c) (hx : untiltNorm V ξ x = V.v c) :
    ∃ b : O, V.v b = V.v c ∧ untiltNorm V ξ (x - WittVector.teichmuller p b) < V.v c := by
  obtain ⟨hT, hmul, hadd, -, hzero, hle1, hcong, hdiv, -, -, hp⟩ := hN ξ hξ
  obtain ⟨z, hz⟩ := hdiv x (WittVector.teichmuller p c) (by rw [hT, hx])
  have hxz : untiltNorm V ξ x = V.v c * untiltNorm V ξ z := by
    rw [hcong x (WittVector.teichmuller p c * z) (by simpa using hz), hmul, hT]
  have hz1 : untiltNorm V ξ z = 1 := by
    rw [hx] at hxz
    have := hxz.symm
    rwa [mul_eq_left₀ hc.ne'] at this
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.mp (sub_teichmuller_coeff_zero_mem_span z)
  have hsmall : untiltNorm V ξ (z - WittVector.teichmuller p (z.coeff 0)) < 1 := by
    rw [← hw, hmul]
    calc untiltNorm V ξ w * untiltNorm V ξ (p : WittVector p O) ≤ 1 * untiltNorm V ξ (p : WittVector p O) :=
          mul_le_mul_of_nonneg_right (hle1 w) (by positivity)
      _ < 1 := by rw [one_mul]; exact hp
  have hz0 : V.v (z.coeff 0) = 1 := by
    rw [← hT]
    refine le_antisymm (hle1 _) ?_
    have h1 : untiltNorm V ξ z ≤ max (untiltNorm V ξ (z - WittVector.teichmuller p (z.coeff 0)))
        (untiltNorm V ξ (WittVector.teichmuller p (z.coeff 0))) := by
      simpa using hadd (z - WittVector.teichmuller p (z.coeff 0))
        (WittVector.teichmuller p (z.coeff 0))
    rw [hz1] at h1
    rcases le_max_iff.mp h1 with h | h
    · exact absurd h (not_le.mpr hsmall)
    · exact h
  refine ⟨c * z.coeff 0, by rw [map_mul, hz0, mul_one], ?_⟩
  have hsplit : x - WittVector.teichmuller p (c * z.coeff 0) =
      (x - WittVector.teichmuller p c * z) +
        WittVector.teichmuller p c * (z - WittVector.teichmuller p (z.coeff 0)) := by
    rw [map_mul]; ring
  rw [hsplit]
  calc _ ≤ max (untiltNorm V ξ (x - WittVector.teichmuller p c * z))
        (untiltNorm V ξ (WittVector.teichmuller p c * (z - WittVector.teichmuller p (z.coeff 0)))) :=
          hadd _ _
    _ < V.v c := by
      rw [(hzero _).mpr hz, hmul, hT]
      refine max_lt hc ?_
      calc V.v c * untiltNorm V ξ (z - WittVector.teichmuller p (z.coeff 0)) < V.v c * 1 :=
            mul_lt_mul_of_pos_left hsmall hc
        _ = V.v c := mul_one _

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SchwarzConstantTerm

namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

open NNReal Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SchwarzConstantTerm

universe u'

variable {p : ℕ} [Fact p.Prime] {O : Type u'} [CommRing O] [CharP O p] [PerfectRing O p]

theorem schwarzLemmaConstNorm_of_schwarzLemma {V : PerfectCompleteValuation p O} {n : ℕ} (hN : UntiltNormIsValuation V) (hD : IsDistinguishedSubTeichmuller V)
    (hS : SchwarzLemma V n) : SchwarzLemmaConstNorm V n := by
  intro π₀ h f r c hπ hr hr1 hc hf ε ψ ψ₀ hψ hψ₀ hεr
  have hvc : 0 < V.v c := pos_iff_ne_zero.mpr (fun h0 => hc (V.eq_zero c h0))
  have hdist : ∀ ψ' : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O,
      IsDistinguished V (ψ' (distinguishedPowerSeries π₀ h)) := fun ψ' => by
    rw [apply_distinguishedPowerSeries]; exact hD π₀ _ hπ
  have hrad0 : ballRadius V (0 : Fin n → O) = 0 :=
    le_antisymm (Finset.sup_le fun i _ => by simp) (by positivity)
  have hP : untiltNorm V (ψ₀ (distinguishedPowerSeries π₀ h)) (ψ₀ f) = V.v c := hf 0 ψ₀ hψ₀ (by rw [hrad0]; exact hr)
  obtain ⟨b, hb, hbP⟩ := exists_untiltNorm_sub_teichmuller_lt hN (hdist ψ₀) hvc hP
  refine ⟨b, hb, ?_, hbP⟩
  have hg : ∀ ψ' : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O,
      ψ' (f - algebraMap (WittVector p O) _ (WittVector.teichmuller p b)) =
        ψ' f - WittVector.teichmuller p b := fun ψ' => by
    rw [map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]
  have hbound : ∀ ε' ψ', IsOpenUnitBallPoint V ε' ψ' → ballRadius V ε' < r →
      untiltNorm V (ψ' (distinguishedPowerSeries π₀ h))
        (ψ' (f - algebraMap (WittVector p O) _ (WittVector.teichmuller p b))) ≤ V.v c := by
    intro ε' ψ' h1 h2
    rw [hg]
    refine (untiltNorm_sub_le hN (hdist ψ') _ _).trans ?_
    rw [hf ε' ψ' h1 h2, (hN _ (hdist ψ')).1 b, hb, max_self]
  have key := hS π₀ h _ r (V.v c) hπ hr hr1 hbound ε ψ ψ₀ hψ hψ₀ hεr
  rw [hg, hg] at key
  have h1 : untiltNorm V (ψ₀ (distinguishedPowerSeries π₀ h)) (ψ₀ f - WittVector.teichmuller p b) * r < V.v c * r :=
    mul_lt_mul_of_pos_right hbP hr
  have h2 : V.v c * ballRadius V ε < V.v c * r := mul_lt_mul_of_pos_left hεr hvc
  exact lt_of_mul_lt_mul_right (lt_of_le_of_lt key (max_lt h1 h2)) (by positivity)

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
