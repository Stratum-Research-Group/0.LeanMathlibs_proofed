import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.TorusCoaction.TorusCoactionPredicates
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

namespace TeichmullerTorusLift

theorem prod_teichmuller_zpow {n : ℕ} (gg : Fin n → Oˣ) (u : Fin n → ℤ) :
    ((∏ k, (Units.map (WittVector.teichmuller p : O →* WittVector p O) (gg k)) ^ u k : (WittVector p O)ˣ) :
        WittVector p O) =
      WittVector.teichmuller p ((∏ k, gg k ^ u k : Oˣ) : O) := by
  rw [show (∏ k, (Units.map (WittVector.teichmuller p : O →* WittVector p O) (gg k)) ^ u k) =
      Units.map (WittVector.teichmuller p : O →* WittVector p O) (∏ k, gg k ^ u k) by
        simp [map_prod, map_zpow]]
  rfl

theorem prod_teichmuller_zpow_zero {n : ℕ} (gg : Fin n → Oˣ) :
    ((∏ k, (Units.map (WittVector.teichmuller p : O →* WittVector p O) (gg k)) ^ (0 : Fin n → ℤ) k :
        (WittVector p O)ˣ) : WittVector p O) = 1 := by
  simp

theorem v_units_eq_one (Vp : PerfectCompleteValuation p O) (w : Oˣ) : Vp.v (w : O) = 1 := by
  apply le_antisymm (Vp.le_one _)
  have h1 : Vp.v (w : O) * Vp.v ((w⁻¹ : Oˣ) : O) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  calc (1 : NNReal) = Vp.v (w : O) * Vp.v ((w⁻¹ : Oˣ) : O) := h1.symm
    _ ≤ Vp.v (w : O) := mul_le_of_le_one_right bot_le (Vp.le_one _)

end TeichmullerTorusLift

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.TeichmullerTorusLift in
theorem twistedPointIsChartLift (Vp : PerfectCompleteValuation p O) : TwistedPointIsChartLift Vp := by
  intro Λ K kb Kb _ _ _ _ _ _ mt t n G D 𝒢 hinv hmap P P'' j jc gg hj hjc hP''
  obtain ⟨h, hP⟩ := hP''
  obtain ⟨hR, ⟨τ₀, hτ1, hτ2, hτ3⟩, hdist, hspan, hval⟩ := hj
  obtain ⟨ξ'', dist'', R'', η'', ker'', adm'', bdd''⟩ := P''
  dsimp only at h hP
  subst h
  simp only [cast_eq] at hP
  have hFF : jc (D.C.definingEquation p) = j (D.C.definingEquation p) := by rw [hjc 0 _ 𝒢.equation_mem_zero, prod_teichmuller_zpow_zero, one_mul]
  have hcong : ∀ s s' : D.S, Ideal.Quotient.mk (Ideal.span {D.C.definingEquation p}) s = Ideal.Quotient.mk _ s' →
      Ideal.Quotient.mk (Ideal.span {P.ξ}) (jc s) = Ideal.Quotient.mk _ (jc s') := fun s s' e => by
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq.1 e)
    rw [Ideal.Quotient.eq, ← map_sub, ← hy, map_mul, hFF, ← hspan]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  have hval'' : ∀ x : K, x ∈ (⨆ l, G.pc l ⊓ Subalgebra.toSubmodule D.R) → ∃ (hx : x ∈ D.R) (hx'' : x ∈ R''),
      ∀ s, Ideal.Quotient.mk _ s = D.ι ⟨x, hx⟩ →
        η'' ⟨x, hx''⟩ = algebraMap (UntiltRing Vp P.ξ) (UntiltField Vp P.ξ) (Ideal.Quotient.mk (Ideal.span {P.ξ}) (jc s)) := by
    intro x hx
    induction hx using Submodule.iSup_induction' with
    | mem l x hx =>
      obtain ⟨s', hs', e⟩ := hmap.1 l ⟨x, hx.2⟩ hx.1
      obtain ⟨hx'', hη⟩ := hP l x (hR ⟨x, hx.2⟩) hx.1
      refine ⟨hx.2, hx'', fun s hs => ?_⟩
      rw [hη, hval ⟨x, hx.2⟩ s' e, hcong s s' (hs.trans e.symm), hjc l s' hs', map_mul, map_mul]
    | zero =>
      refine ⟨zero_mem _, zero_mem _, fun s hs => ?_⟩
      rw [hcong s 0 (hs.trans ((map_zero D.ι).trans (map_zero _).symm)), map_zero, map_zero, map_zero]
      exact map_zero η''
    | add x y _ _ ihx ihy =>
      obtain ⟨hx, hx'', ex⟩ := ihx
      obtain ⟨hy, hy'', ey⟩ := ihy
      refine ⟨add_mem hx hy, add_mem hx'' hy'', fun s hs => ?_⟩
      obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (D.ι ⟨x, hx⟩)
      obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (D.ι ⟨y, hy⟩)
      rw [hcong s (a + b) (by rw [hs, map_add, ha, hb, ← map_add]; rfl), map_add, map_add, map_add, ← ex a ha,
        ← ey b hb, ← map_add]; rfl
  have hgd := 𝒢.ht
  set gd := 𝒢.wt
  refine ⟨fun x => (hval'' x (hinv x.2)).2.1, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun i => ((∏ k, gg k ^ gd i k : Oˣ) : O) * τ₀ i, ?_, ?_⟩
    · intro i hi
      obtain ⟨w, hw, hjw⟩ := hτ1 i hi
      refine ⟨w, hw, ?_⟩
      rw [hjc _ _ (hgd i), hjw, prod_teichmuller_zpow, map_mul, mul_assoc]
    · have hv : Vp.v (∏ i, (((∏ k, gg k ^ gd i k : Oˣ) : O) * τ₀ i) ^ D.C.α i) =
          Vp.v (∏ i, τ₀ i ^ D.C.α i) := by
        simp only [mul_pow, Finset.prod_mul_distrib, map_mul, map_prod, map_pow, v_units_eq_one, one_pow,
          Finset.prod_const_one, one_mul]
      refine ⟨fun h0 => hτ2 (Vp.eq_zero _ ?_), ?_⟩
      · rw [← hv, h0, map_zero]
      · rw [hv]; exact hτ3
  · rw [hFF]; exact hdist
  · rw [hFF]; exact hspan
  · intro x s hs
    obtain ⟨_, _, e⟩ := hval'' x (hinv x.2)
    exact e s hs

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts
