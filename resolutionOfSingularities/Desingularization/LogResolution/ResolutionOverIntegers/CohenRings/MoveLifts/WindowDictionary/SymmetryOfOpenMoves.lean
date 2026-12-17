import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.IntegralValueOfExpansion
open MvPowerSeries

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

namespace MovesSymmetric

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {kb K : Type u} [Field kb] [Field K] [Algebra kb K]

section
variable {A : Subalgebra kb K} {q : LocalPresentation kb K} {ζ ζ' : TiltPoint V kb K} (hA : A ≤ ζ.R) (hA' : A ≤ ζ'.R)
    (hco : ∀ f ∈ A, HasCoeffsIn (A : Set K) (q.τ f))
    (hO : ∀ x : A, ∃ c : O, ζ.η ⟨x, hA x.2⟩ = algebraMap O (FractionRing O) c)
    (hO' : ∀ x : A, ∃ c : O, ζ'.η ⟨x, hA' x.2⟩ = algebraMap O (FractionRing O) c)
    {a : Fin q.N → O} {ψ : MvPowerSeries (Fin q.N) O →+* O} (hψ : IsPowerSeriesEval V a ψ)
    (hfwd : ∀ x : A, integralValueHom ζ' hA' hO' x = ψ (MvPowerSeries.map (integralValueHom ζ hA hO) (expansionRingHom A q hco x)))
    {a' : Fin q.N → O} {ψ' : MvPowerSeries (Fin q.N) O →+* O} (hψ' : IsPowerSeriesEval V a' ψ')
include hψ hfwd hψ'

theorem integralValueHom_eq_eval_of_expansion_eq_add_mul_X (x t : A) (k : Fin q.N) (ht : q.τ t = C (t : K))
    (hx : q.τ x = C (x : K) + C (t : K) * X k) (hk : a' k = -a k) :
    integralValueHom ζ hA hO x = ψ' (MvPowerSeries.map (integralValueHom ζ' hA' hO') (expansionRingHom A q hco x)) := by
  have hτx : expansionRingHom A q hco x = C x + C t * X k :=
    eq_of_map_val_eq (by rw [map_val_expansionRingHom, hx, map_add, map_mul, map_C, map_C, map_X]; rfl)
  have hρ't := integralValueHom_eq_eval_of_expansion_eq_C hA hA' hco hO hO' hψ hfwd hψ t ht
  have hτt : expansionRingHom A q hco t = C t := eq_of_map_val_eq (by rw [map_val_expansionRingHom, ht, map_C]; rfl)
  rw [hτt, map_C, hψ.2.1] at hρ't
  have h1 := hfwd x
  rw [hτx, map_add, map_mul, map_C, map_C, map_X, map_add, map_mul, hψ.2.1, hψ.2.1, hψ.1] at h1
  rw [hτx, map_add, map_mul, map_C, map_C, map_X, map_add, map_mul, hψ'.2.1, hψ'.2.1, hψ'.1, h1, ← hρ't, hk]
  ring

theorem integralValueHom_eq_eval_of_expansion_mul_prod_one_add_X (x : A) (u w : Fin q.N → ℕ)
    (hx : q.τ x * ∏ i, (1 + X i) ^ u i = C (x : K) * ∏ i, (1 + X i) ^ w i)
    (haa : ∀ i, (1 + a i) * (1 + a' i) = 1) :
    integralValueHom ζ hA hO x = ψ' (MvPowerSeries.map (integralValueHom ζ' hA' hO') (expansionRingHom A q hco x)) := by
  have hτx : expansionRingHom A q hco x * ∏ i, (1 + X i) ^ u i = C x * ∏ i, (1 + X i) ^ w i :=
    eq_of_map_val_eq (by simp only [map_mul, map_prod, map_pow, map_add, map_one, map_X, map_C, map_val_expansionRingHom]; exact hx)
  have e1 := congrArg (fun F => ψ (MvPowerSeries.map (integralValueHom ζ hA hO) F)) hτx
  have e2 := congrArg (fun F => ψ' (MvPowerSeries.map (integralValueHom ζ' hA' hO') F)) hτx
  simp only [map_mul, map_prod, map_pow, map_add, map_one, map_X, map_C, hψ.1, hψ.2.1, hψ'.1, hψ'.2.1] at e1 e2
  rw [← hfwd x] at e1
  have hU : ∀ v : Fin q.N → ℕ, (∏ i, (1 + a i) ^ v i) * ∏ i, (1 + a' i) ^ v i = 1 := fun v => by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => by rw [← mul_pow, haa i, one_pow]
  set ρ := integralValueHom ζ hA hO
  set ρ' := integralValueHom ζ' hA' hO'
  set L := ψ' (MvPowerSeries.map ρ' (expansionRingHom A q hco x))
  calc ρ x = ρ x * ((∏ i, (1 + a i) ^ w i) * ∏ i, (1 + a' i) ^ w i) := by rw [hU, mul_one]
    _ = ρ' x * (∏ i, (1 + a i) ^ u i) * ∏ i, (1 + a' i) ^ w i := by rw [← mul_assoc, ← e1]
    _ = (ρ' x * ∏ i, (1 + a' i) ^ w i) * ∏ i, (1 + a i) ^ u i := by ring
    _ = L * ((∏ i, (1 + a i) ^ u i) * ∏ i, (1 + a' i) ^ u i) := by rw [← e2]; ring
    _ = L := by rw [hU, mul_one]

end

theorem v_one_add_of_v_lt_one {a : O} (ha : V.v a < 1) : V.v (1 + a) = 1 := by
  refine le_antisymm (V.le_one _) ?_
  have h := Valuation.map_sub V.v (1 + a) a
  rw [add_sub_cancel_right, map_one] at h
  rcases le_max_iff.1 h with h | h
  · exact h
  · exact absurd h (not_le.2 ha)

theorem isOpenMove_symm_of_isMixedTaylorPresentation {A : Subalgebra kb K} {r : ℕ} (Co : MixedCoordinates K r) (hE : MixedCoordsIsPBasisOfChart A Co) {T : K} (hT : T ∈ A)
    {q : LocalPresentation kb K} (hq : IsMixedTaylorPresentation Co T q) {ζ ζ' : TiltPoint V kb K} (hm : IsOpenMove V A q ζ ζ') :
    IsOpenMove V A q ζ' ζ := by
  obtain ⟨hO, hO'⟩ := exists_residueMap_eq_algebraMap_of_isOpenMove hm
  obtain ⟨hA, hA', hco, a, ψ, ha, hψ, hc⟩ := hm
  have hfwd := integralValueHom_eq_eval_map_of_coeff_lift hA hA' hco hO hO' ψ hc
  have ha' : ∀ i, V.v (-a i) < 1 := fun i => by rw [Valuation.map_neg]; exact ha i
  obtain ⟨ψ', hψ'⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GaussNormEqSupOpenMoves.exists_isPowerSeriesEval V (fun i => -a i) ha'
  refine isOpenMove_symm_of_coords_agree hA hA' hco hO hO' a ψ ha hψ hfwd _ ψ' ha' hψ' Co hE ?_
  obtain ⟨hqT, -, e, hX, hθ, hω⟩ := hq
  intro x ⟨jj, hjj⟩
  rcases jj with jx | ja | jb
  · refine integralValueHom_eq_eval_of_expansion_eq_C hA hA' hco hO hO' hψ hfwd hψ' x ?_
    rw [← hjj]; exact hX jx
  · refine integralValueHom_eq_eval_of_expansion_eq_add_mul_X hA hA' hco hO hO' hψ hfwd hψ' x ⟨T, hT⟩ (e (Sum.inl ja)) ?_ ?_ rfl
    · show q.τ T = C T
      have := q.apply_radius; rwa [hqT] at this
    · rw [← hjj]; exact hθ ja
  · refine integralValueHom_eq_eval_of_expansion_eq_add_mul_X hA hA' hco hO hO' hψ hfwd hψ' x 1 (e (Sum.inr jb)) ?_ ?_ rfl
    · show q.τ 1 = C 1
      rw [map_one, map_one]
    · rw [← hjj]; show q.τ (Co.ω jb) = C (Co.ω jb) + C 1 * X (e (Sum.inr jb))
      rw [map_one, one_mul]; exact hω jb

theorem isOpenMove_symm_of_isTorusPresentation {A : Subalgebra kb K} {j r : ℕ} (G : TorusGrading kb K j) (Co : MixedCoordinates K r) (hE : MixedCoordsIsPBasisOfChart A Co)
    (hH : MixedCoordsHomogeneous G Co) {q : LocalPresentation kb K} (hq : IsTorusPresentation G q) {ζ ζ' : TiltPoint V kb K} (hm : IsOpenMove V A q ζ ζ') :
    IsOpenMove V A q ζ' ζ := by
  obtain ⟨hO, hO'⟩ := exists_residueMap_eq_algebraMap_of_isOpenMove hm
  obtain ⟨hA, hA', hco, a, ψ, ha, hψ, hc⟩ := hm
  have hfwd := integralValueHom_eq_eval_map_of_coeff_lift hA hA' hco hO hO' ψ hc
  have hinv : ∀ i, ∃ w : O, (1 + a i) * w = 1 := fun i => by
    obtain ⟨w, hw⟩ := V.dvd_of_le 1 (1 + a i) (by rw [map_one, v_one_add_of_v_lt_one (ha i)])
    exact ⟨w, hw.symm⟩
  choose w hw using hinv
  have ha' : ∀ i, V.v (w i - 1) < 1 := fun i => by
    have e : w i - 1 = -(w i * a i) := by linear_combination hw i
    have hw1 : V.v (w i) = 1 := by
      have := congrArg V.v (hw i); rw [map_mul, map_one, v_one_add_of_v_lt_one (ha i), one_mul] at this; exact this
    rw [e, Valuation.map_neg, map_mul, hw1, one_mul]; exact ha i
  obtain ⟨ψ', hψ'⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GaussNormEqSupOpenMoves.exists_isPowerSeriesEval V (fun i => w i - 1) ha'
  refine isOpenMove_symm_of_coords_agree hA hA' hco hO hO' a ψ ha hψ hfwd _ ψ' ha' hψ' Co hE ?_
  obtain ⟨-, -, h, hτ⟩ := hq
  intro x hx
  obtain ⟨jj, hjj⟩ := hx
  obtain ⟨l, hl⟩ := hH jj
  rw [hjj] at hl
  exact integralValueHom_eq_eval_of_expansion_mul_prod_one_add_X hA hA' hco hO hO' hψ hfwd hψ' x _ _ (hτ l x hl) (fun i => by rw [add_sub_cancel]; exact hw i)

end MovesSymmetric

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
