import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.ExpansionRingHom
open MvPowerSeries

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

namespace MovesSymmetric

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {kb K : Type u} [Field kb] [Field K] [Algebra kb K]

theorem exists_residueMap_eq_algebraMap_of_isOpenMove {A : Subalgebra kb K} {q : LocalPresentation kb K} {ζ ζ' : TiltPoint V kb K} (hm : IsOpenMove V A q ζ ζ') :
    (∀ x : A, ∃ c : O, ζ.η ⟨x, hm.1 x.2⟩ = algebraMap O (FractionRing O) c) ∧
    ∀ x : A, ∃ c : O, ζ'.η ⟨x, hm.2.1 x.2⟩ = algebraMap O (FractionRing O) c := by
  obtain ⟨hA, hA', hco, a, ψ, ha, hψ, hc⟩ := hm
  constructor
  · intro x
    obtain ⟨c, hc1, -⟩ := hc x x.2
    have e0 : coeff 0 (q.τ x) = x := by rw [coeff_zero_eq_constantCoeff_apply]; exact q.id0 x
    refine ⟨coeff 0 c, ?_⟩
    rw [← hc1 0 (hA (hco x x.2 0))]
    congr 1; exact Subtype.ext e0.symm
  · intro x
    obtain ⟨c, -, hc2⟩ := hc x x.2
    exact ⟨ψ c, hc2 _⟩

theorem integralValueHom_eq_eval_map_of_coeff_lift {A : Subalgebra kb K} {q : LocalPresentation kb K} {ζ ζ' : TiltPoint V kb K} (hA : A ≤ ζ.R) (hA' : A ≤ ζ'.R)
    (hco : ∀ f ∈ A, HasCoeffsIn (A : Set K) (q.τ f))
    (hO : ∀ x : A, ∃ c : O, ζ.η ⟨x, hA x.2⟩ = algebraMap O (FractionRing O) c)
    (hO' : ∀ x : A, ∃ c : O, ζ'.η ⟨x, hA' x.2⟩ = algebraMap O (FractionRing O) c)
    (ψ : MvPowerSeries (Fin q.N) O →+* O)
    (hc : ∀ f (_ : f ∈ A), ∃ c : MvPowerSeries (Fin q.N) O,
      (∀ d (hd : coeff d (q.τ f) ∈ ζ.R), ζ.η ⟨coeff d (q.τ f), hd⟩ = algebraMap O (FractionRing O) (coeff d c)) ∧
      ∀ hf' : f ∈ ζ'.R, ζ'.η ⟨f, hf'⟩ = algebraMap O (FractionRing O) (ψ c)) (x : A) :
    integralValueHom ζ' hA' hO' x = ψ (MvPowerSeries.map (integralValueHom ζ hA hO) (expansionRingHom A q hco x)) := by
  obtain ⟨c, hc1, hc2⟩ := hc x x.2
  have hcc : c = MvPowerSeries.map (integralValueHom ζ hA hO) (expansionRingHom A q hco x) := by
    ext d
    rw [coeff_map]
    apply ExistsChartFormOfTiltPoint.inj
    rw [← hc1 d (hA (hco x x.2 d)), ← residueMap_eq_algebraMap_integralValueHom ζ hA hO]
    rfl
  apply ExistsChartFormOfTiltPoint.inj
  rw [← hcc, ← hc2 (hA' x.2), ← residueMap_eq_algebraMap_integralValueHom ζ' hA' hO']

theorem integralValueHom_eq_eval_of_expansion_eq_C {A : Subalgebra kb K} {q : LocalPresentation kb K} {ζ ζ' : TiltPoint V kb K} (hA : A ≤ ζ.R) (hA' : A ≤ ζ'.R)
    (hco : ∀ f ∈ A, HasCoeffsIn (A : Set K) (q.τ f))
    (hO : ∀ x : A, ∃ c : O, ζ.η ⟨x, hA x.2⟩ = algebraMap O (FractionRing O) c)
    (hO' : ∀ x : A, ∃ c : O, ζ'.η ⟨x, hA' x.2⟩ = algebraMap O (FractionRing O) c)
    {a : Fin q.N → O} {ψ : MvPowerSeries (Fin q.N) O →+* O} (hψ : IsPowerSeriesEval V a ψ)
    (hfwd : ∀ x : A, integralValueHom ζ' hA' hO' x = ψ (MvPowerSeries.map (integralValueHom ζ hA hO) (expansionRingHom A q hco x)))
    {a' : Fin q.N → O} {ψ' : MvPowerSeries (Fin q.N) O →+* O} (hψ' : IsPowerSeriesEval V a' ψ')
    (x : A) (hx : q.τ x = C (x : K)) :
    integralValueHom ζ hA hO x = ψ' (MvPowerSeries.map (integralValueHom ζ' hA' hO') (expansionRingHom A q hco x)) := by
  have hτ : expansionRingHom A q hco x = C x := eq_of_map_val_eq (by rw [map_val_expansionRingHom, hx, map_C]; rfl)
  rw [hτ, map_C, hψ'.2.1, hfwd x, hτ, map_C, hψ.2.1]

theorem isOpenMove_symm_of_coords_agree {A : Subalgebra kb K} {q : LocalPresentation kb K} {ζ ζ' : TiltPoint V kb K} (hA : A ≤ ζ.R) (hA' : A ≤ ζ'.R)
    (hco : ∀ f ∈ A, HasCoeffsIn (A : Set K) (q.τ f))
    (hO : ∀ x : A, ∃ c : O, ζ.η ⟨x, hA x.2⟩ = algebraMap O (FractionRing O) c)
    (hO' : ∀ x : A, ∃ c : O, ζ'.η ⟨x, hA' x.2⟩ = algebraMap O (FractionRing O) c)
    (a : Fin q.N → O) (ψ : MvPowerSeries (Fin q.N) O →+* O) (ha : ∀ i, V.v (a i) < 1) (hψ : IsPowerSeriesEval V a ψ)
    (hfwd : ∀ x : A, integralValueHom ζ' hA' hO' x = ψ (MvPowerSeries.map (integralValueHom ζ hA hO) (expansionRingHom A q hco x)))
    (a' : Fin q.N → O) (ψ' : MvPowerSeries (Fin q.N) O →+* O) (ha' : ∀ i, V.v (a' i) < 1)
    (hψ' : IsPowerSeriesEval V a' ψ') {r : ℕ} (Co : MixedCoordinates K r) (hE : MixedCoordsIsPBasisOfChart A Co)
    (hcoord : ∀ x : A, (x : K) ∈ Set.range Co.allCoords →
      integralValueHom ζ hA hO x = ψ' (MvPowerSeries.map (integralValueHom ζ' hA' hO') (expansionRingHom A q hco x))) :
    IsOpenMove V A q ζ' ζ := by
  classical
  set ρ := integralValueHom ζ hA hO with hρ
  set ρ' := integralValueHom ζ' hA' hO' with hρ'
  set τ := expansionRingHom A q hco with hτ
  let Λ : A →+* O := ψ'.comp ((MvPowerSeries.map ρ').comp τ)
  have hΛ : ∀ x, Λ x = ψ' (MvPowerSeries.map ρ' (τ x)) := fun _ => rfl
  set m := Finset.univ.sup fun i => V.v (a i) with hm
  set m' := Finset.univ.sup fun i => V.v (a' i) with hm'
  have hm1 : m < 1 := by rw [hm, Finset.sup_lt_iff (by norm_num)]; intro i _; exact ha i
  have hm1' : m' < 1 := by rw [hm', Finset.sup_lt_iff (by norm_num)]; intro i _; exact ha' i
  have hclose : ∀ e, V.v (ρ e - Λ e) ≤ max m m' := by
    intro e
    have h1 := v_eval_sub_constantCoeff_le_sup a ψ hψ (MvPowerSeries.map ρ (τ e))
    rw [← hfwd e, constantCoeff_map, constantCoeff_expansionRingHom] at h1
    have h2 := v_eval_sub_constantCoeff_le_sup a' ψ' hψ' (MvPowerSeries.map ρ' (τ e))
    rw [constantCoeff_map, constantCoeff_expansionRingHom, ← hΛ] at h2
    have e3 : ρ e - Λ e = -((Λ e - ρ' e) + (ρ' e - ρ e)) := by ring
    rw [e3, Valuation.map_neg]
    exact (Valuation.map_add _ _ _).trans ((max_le_max h2 h1).trans (le_of_eq (max_comm _ _)))
  obtain ⟨hmem, hpb⟩ := hE
  haveI : Nontrivial O := CharP.nontrivial_of_char_ne_one (Fact.out : p.Prime).ne_one
  haveI : CharP kb p := RingHom.charP (ρ.comp (algebraMap kb A)) (RingHom.injective _) p
  haveI : ExpChar kb p := .prime Fact.out
  have hq : ringExpChar kb = p := ringExpChar.eq kb p
  have hμ : max m m' < 1 := max_lt hm1 hm1'
  have step : ∀ n : ℕ, ∀ x, V.v (ρ x - Λ x) ≤ max m m' ^ p ^ n := by
    intro n
    induction n with
    | zero => simpa using hclose
    | succ n ih =>
      intro x
      obtain ⟨c, hc, -⟩ := hpb x
      have ht : ∀ α : Fin (r + (Co.m + Co.e)) → Fin (ringExpChar kb), ρ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NilpotentLifting.monomial (fun i => (⟨Co.finCoords i, hmem i⟩ : A)) α) =
          Λ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NilpotentLifting.monomial (fun i => (⟨Co.finCoords i, hmem i⟩ : A)) α) := fun α => by
        simp only [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NilpotentLifting.monomial, map_prod, map_pow]
        exact Finset.prod_congr rfl fun i _ => congrArg (· ^ _) (hcoord _ ⟨_, rfl⟩)
      rw [hc, map_sum, map_sum, ← Finset.sum_sub_distrib]
      refine Valuation.map_sum_le _ fun α _ => ?_
      have e : ∀ y z : O, y ^ ringExpChar kb - z ^ ringExpChar kb = (y - z) ^ p := fun y z => by
        rw [hq, sub_pow_char]
      rw [map_mul, map_mul, ← ht, ← sub_mul, map_pow, map_pow, e, map_mul, map_pow, pow_succ, pow_mul]
      exact (mul_le_of_le_one_right zero_le (V.le_one _)).trans (pow_le_pow_left₀ zero_le (ih _) p)
  have key : ∀ x, ρ x = Λ x := by
    intro x
    by_contra hne
    have hpos : 0 < V.v (ρ x - Λ x) := pos_iff_ne_zero.2 fun h => hne (sub_eq_zero.1 (V.eq_zero _ h))
    obtain ⟨n, hn⟩ := NNReal.exists_pow_lt_of_lt_one hpos hμ
    exact absurd ((step n x).trans (pow_le_pow_of_le_one zero_le hμ.le
      (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le)) (not_le.2 hn)
  refine ⟨hA', hA, hco, a', ψ', ha', hψ', fun f hf => ⟨MvPowerSeries.map ρ' (τ ⟨f, hf⟩), ?_, ?_⟩⟩
  · intro d hd
    rw [coeff_map, hρ', ← residueMap_eq_algebraMap_integralValueHom ζ' hA' hO']
    rfl
  · intro hf'
    have := residueMap_eq_algebraMap_integralValueHom ζ hA hO ⟨f, hf⟩
    rw [show (⟨f, hf'⟩ : ζ.R) = ⟨((⟨f, hf⟩ : A) : K), hA hf⟩ from rfl, this, ← hρ, key]
    rfl

end MovesSymmetric

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
