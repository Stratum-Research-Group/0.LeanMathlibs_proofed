import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.TiltPointOverBoundaryTube
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.TorusEigenvectors
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.MixedPresentationExistence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.WindowPropositions.RationalMixedCoordinates
open MvPowerSeries
universe u
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusParameterExpansion
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GaussNormEqSupOpenMoves Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GaussNormEqSupOpenMoves (exists_isPowerSeriesEval map_algebraMap_injective)
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O}

def HasValue (Vp : PerfectCompleteValuation p O) {kb K : Type u} [Field kb] [Field K] [Algebra kb K] (ζ : TiltPoint Vp kb K) (f : K) (c : O) :
    Prop := ∃ h : f ∈ ζ.R, ζ.η ⟨f, h⟩ = algebraMap O (FractionRing O) c

theorem residueMap_congr {kb K : Type u} [Field kb] [Field K] [Algebra kb K] (ζ : TiltPoint Vp kb K) {x y : K} (hx : x ∈ ζ.R)
    (hy : y ∈ ζ.R) (h : x = y) : ζ.η ⟨x, hx⟩ = ζ.η ⟨y, hy⟩ := by subst h; rfl

def closedBallIdeal (Vp : PerfectCompleteValuation p O) (ρ : NNReal) : Ideal O where
  carrier := {y | Vp.v y ≤ ρ}
  add_mem' := fun {a b} ha hb => (Vp.v.map_add a b).trans (max_le ha hb)
  zero_mem' := by simp
  smul_mem' := fun c x hx => by
    show Vp.v (c * x) ≤ ρ
    rw [map_mul]; exact (mul_le_of_le_one_left zero_le (Vp.le_one c)).trans hx

theorem ringHom_ext_of_eq_on_coords_of_uniformly_close {kb K : Type u} [Field kb] [Desingularization.LogResolution.FFiniteCharPos kb] [Field K] [Algebra kb K] {A : Subalgebra kb K} {r : ℕ}
    {C : MixedCoordinates K r} (hE : MixedCoordsIsPBasisOfChart A C) (h e : A →+* O) {ρ : NNReal} (hρ : ρ < 1)
    (hc : ∀ a (hm : C.allCoords a ∈ A), h ⟨_, hm⟩ = e ⟨_, hm⟩) (hu : ∀ x, Vp.v (h x - e x) ≤ ρ) : ∀ x, h x = e x := by
  obtain ⟨hm, hpb⟩ := hE
  have := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesReductionMap.isDomain_of_perfectCompleteValuation Vp
  have hq : ringExpChar kb = p := by
    have : CharP kb p := (((h.comp (algebraMap kb A)).charP_iff_charP p).2 inferInstance)
    exact ringExpChar.eq kb p
  have key : ∀ n, ∀ x, h x - e x ∈ closedBallIdeal Vp (ρ ^ (n + 1)) := fun n => by
    induction n with
    | zero => exact fun x => (hu x).trans (by simp)
    | succ n ih =>
      intro x
      obtain ⟨c, hx, -⟩ := hpb x
      rw [hx, map_sum, map_sum, ← Finset.sum_sub_distrib]
      refine Ideal.sum_mem _ fun α _ => ?_
      have e1 : h (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NilpotentLifting.monomial (fun i => (⟨C.finCoords i, hm i⟩ : A)) α) =
          e (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NilpotentLifting.monomial (fun i => (⟨C.finCoords i, hm i⟩ : A)) α) := by
        simp only [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NilpotentLifting.monomial, map_prod, map_pow]
        exact Finset.prod_congr rfl fun i _ => congrArg (· ^ _) (hc _ (hm i))
      rw [map_mul, map_mul, e1, ← sub_mul, map_pow, map_pow]
      refine Ideal.mul_mem_right _ _ ?_
      have e2 : ∀ y z : O, y ^ ringExpChar kb - z ^ ringExpChar kb = (y - z) ^ p := fun y z => by rw [hq, sub_pow_char]
      show Vp.v _ ≤ _
      rw [e2, map_pow]
      refine (pow_le_pow_left₀ zero_le (ih (c α)) p).trans ?_
      rw [← pow_mul]
      exact pow_le_pow_of_le_one zero_le hρ.le (by nlinarith [(Fact.out : p.Prime).two_le])
  intro x
  refine sub_eq_zero.1 (Vp.eq_zero _ ?_)
  by_contra h0
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (pos_iff_ne_zero.2 h0) hρ
  exact absurd ((key n x).trans (pow_le_pow_of_le_one zero_le hρ.le n.le_succ)) (not_le.2 hn)

theorem v_one_add_eq_one_of_v_lt_one {x : O} (hx : Vp.v x < 1) : Vp.v (1 + x) = 1 := by
  refine le_antisymm (le_trans (Vp.v.map_add _ _) (max_le (by rw [map_one]) hx.le)) ?_
  by_contra h
  push Not at h
  have e : (1 : O) = (1 + x) + (-x) := by ring
  have := Vp.v.map_add (1 + x) (-x)
  rw [← e, map_one, Valuation.map_neg] at this
  exact absurd (lt_of_le_of_lt this (max_lt h hx)) (lt_irrefl _)

theorem v_sub_le_max_v_sub (a b c : O) : Vp.v (a - c) ≤ max (Vp.v (a - b)) (Vp.v (b - c)) := by
  have e : a - c = (a - b) + (b - c) := by ring
  rw [e]; exact Vp.v.map_add _ _

theorem exists_eq_mul_valuation_lt_one {d t : O} (h : Vp.v d < Vp.v t) : ∃ c, d = t * c ∧ Vp.v c < 1 := by
  obtain ⟨c, hc⟩ := Vp.dvd_of_le d t h.le
  refine ⟨c, hc, ?_⟩
  rw [hc, map_mul] at h
  by_contra hc'
  push Not at hc'
  exact absurd (lt_of_le_of_lt (le_mul_of_one_le_right zero_le hc') h) (lt_irrefl _)

section
variable {kb K : Type u} [Field kb] [Field K] [Algebra kb K]

theorem map_algebraMap_expansionIn (A : Subalgebra kb K) (q : LocalPresentation kb K) (hco : ∀ f ∈ A, HasCoeffsIn (A : Set K) (q.τ f)) (f : A) :
    MvPowerSeries.map (algebraMap A K) (expansionIn A q hco f) = q.τ f := by
  ext d
  rw [coeff_map]
  exact coeff_expansionIn A q hco f d

theorem eval_map_expansionIn_mul_prod_of_isTorusPres {j : ℕ} (G : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.TorusGrading kb K j) (tor : LocalPresentation kb K) (ht : IsTorusPresentation G tor) (A : Subalgebra kb K)
    (hco : ∀ f ∈ A, HasCoeffsIn (A : Set K) (tor.τ f)) (e : A →+* O) (ψ : MvPowerSeries (Fin tor.N) O →+* O)
    (par : Fin tor.N → O) (hψ : IsPowerSeriesEval Vp par ψ) :
    ∃ h : tor.N = j, ∀ (l : Fin j → ℤ) (f : A), (f : K) ∈ G.pc l →
      ψ (MvPowerSeries.map e (expansionIn A tor hco f)) * ∏ i, (1 + par i) ^ (-l (Fin.cast h i)).toNat =
        e f * ∏ i, (1 + par i) ^ (l (Fin.cast h i)).toNat := by
  obtain ⟨-, -, h, hw⟩ := ht
  refine ⟨h, fun l f hf => ?_⟩
  have key : expansionIn A tor hco f * ∏ i, (1 + X i) ^ (-l (Fin.cast h i)).toNat =
      C f * ∏ i, (1 + X i) ^ (l (Fin.cast h i)).toNat := by
    apply map_algebraMap_injective A tor.N
    simp only [map_mul, map_prod, map_pow, map_add, map_one, MvPowerSeries.map_X, MvPowerSeries.map_C, map_algebraMap_expansionIn]
    exact hw l f hf
  have := congrArg (fun F => ψ (MvPowerSeries.map e F)) key
  simp only [map_mul, map_prod, map_pow, map_add, map_one, MvPowerSeries.map_X, MvPowerSeries.map_C,
    hψ.1, hψ.2.1] at this
  exact this

theorem coeff_zero_expansionIn (A : Subalgebra kb K) (q : LocalPresentation kb K) (hco : ∀ f ∈ A, HasCoeffsIn (A : Set K) (q.τ f)) (f : A) :
    coeff (0 : Fin q.N →₀ ℕ) (expansionIn A q hco f) = f := by
  apply Subtype.ext
  rw [coeff_expansionIn, coeff_zero_eq_constantCoeff_apply, q.id0]

theorem valuation_eval_sub_le_sup (A : Subalgebra kb K) (q : LocalPresentation kb K) (hco : ∀ f ∈ A, HasCoeffsIn (A : Set K) (q.τ f)) (e : A →+* O)
    (ψ : MvPowerSeries (Fin q.N) O →+* O) (par : Fin q.N → O) (hψ : IsPowerSeriesEval Vp par ψ)
    (f : A) : Vp.v (ψ (MvPowerSeries.map e (expansionIn A q hco f)) - e f) ≤ Finset.univ.sup fun i => Vp.v (par i) := by
  have e1 : ψ (MvPowerSeries.map e (expansionIn A q hco f)) - e f =
      ψ (MvPowerSeries.map e (expansionIn A q hco f) - C (e f)) := by rw [map_sub, hψ.2.1]
  rw [e1]
  refine (hψ.2.2 1 _ fun d hd => ?_).trans (pow_one _).le
  have hd0 : d = 0 := by
    ext i
    have : d i ≤ ∑ j, d j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    simp only [Finsupp.coe_zero, Pi.zero_apply]; omega
  subst hd0
  rw [map_sub, coeff_map, coeff_zero_expansionIn, coeff_zero_C, sub_self]

theorem eval_map_expansionIn_of_expansion_eq_C (A : Subalgebra kb K) (q : LocalPresentation kb K) (hco : ∀ f ∈ A, HasCoeffsIn (A : Set K) (q.τ f)) (e : A →+* O)
    (ψ : MvPowerSeries (Fin q.N) O →+* O) (hC : ∀ c, ψ (C c) = c) (f : A) (hf : q.τ (f : K) = C (f : K)) :
    ψ (MvPowerSeries.map e (expansionIn A q hco f)) = e f := by
  have : expansionIn A q hco f = C f := by
    apply map_algebraMap_injective A q.N
    rw [map_algebraMap_expansionIn, MvPowerSeries.map_C]; exact hf
  rw [this, MvPowerSeries.map_C, hC]

theorem eval_map_expansionIn_of_expansion_eq_add_mul_X (A : Subalgebra kb K) (q : LocalPresentation kb K) (hco : ∀ f ∈ A, HasCoeffsIn (A : Set K) (q.τ f)) (e : A →+* O)
    (ψ : MvPowerSeries (Fin q.N) O →+* O) (par : Fin q.N → O) (hψ : IsPowerSeriesEval Vp par ψ) (x y : A) (k : Fin q.N)
    (hf : q.τ (x : K) = C (x : K) + C (y : K) * X k) :
    ψ (MvPowerSeries.map e (expansionIn A q hco x)) = e x + e y * par k := by
  have : expansionIn A q hco x = C x + C y * X k := by
    apply map_algebraMap_injective A q.N
    rw [map_algebraMap_expansionIn, map_add, map_mul, MvPowerSeries.map_C, MvPowerSeries.map_C, MvPowerSeries.map_X]; exact hf
  rw [this, map_add, map_mul, MvPowerSeries.map_C, MvPowerSeries.map_C, MvPowerSeries.map_X, map_add, map_mul,
    hψ.2.1, hψ.2.1, hψ.1]

end

section
variable {kb K : Type u} [Field kb] [Field K] [Algebra kb K]

theorem residueMap_coeff_eq_coeff_map_expansionIn (A : Subalgebra kb K) (q : LocalPresentation kb K) (hco : ∀ f ∈ A, HasCoeffsIn (A : Set K) (q.τ f))
    (ζ : TiltPoint Vp kb K) (e : A →+* O) (hval : ∀ x : A, HasValue Vp ζ x (e x)) (f : A) :
    ∀ d (hd : coeff d (q.τ f) ∈ ζ.R), ζ.η ⟨coeff d (q.τ f), hd⟩ =
      algebraMap O (FractionRing O) (coeff d (MvPowerSeries.map e (expansionIn A q hco f))) := by
  intro d hd
  rw [coeff_map]
  obtain ⟨h1, h2⟩ := hval (coeff d (expansionIn A q hco f))
  rw [← h2]
  exact residueMap_congr ζ _ _ (coeff_expansionIn A q hco f d).symm

theorem v_prod_one_add_pow_eq_one {N : ℕ} (par : Fin N → O) (n : Fin N → ℕ) (h : ∀ i, Vp.v (par i) < 1) :
    Vp.v (∏ i, (1 + par i) ^ n i) = 1 := by
  rw [map_prod]
  exact Finset.prod_eq_one fun i _ => by rw [map_pow, v_one_add_eq_one_of_v_lt_one (h i), one_pow]

end

theorem hasCoeffsIn_chartAlgebra_torusPres_expansion {kb : Type u} [Field kb] (A : Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.LocalizedFrame kb) (D : MixedChartData A.F) (i : D.ι)
    (hInv : A.F.G.IsGradedSubalgebra (D.A i)) : ∀ f ∈ D.A i, Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.HasCoeffsIn (D.A i : Set A.K) (D.tor.τ f) := by
  intro f hf
  have hf' : f ∈ ⨆ l, A.F.G.pc l ⊓ Subalgebra.toSubmodule (D.A i) := hInv hf
  refine Submodule.iSup_induction (motive := fun x => Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.HasCoeffsIn (D.A i : Set A.K) (D.tor.τ x)) _ hf' ?_ ?_ ?_
  · intro l x hx
    obtain ⟨c, hc⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusGaussNorm.isTorusEigenvector_of_mem_component A.F.G D.tor D.isTor hx.1
    intro d
    rw [hc, coeff_C_mul, coeff_map]
    exact mul_mem hx.2 (intCast_mem _ _)
  · intro d
    rw [map_zero, map_zero]
    exact zero_mem _
  · intro x y hx hy d
    rw [map_add, map_add]
    exact add_mem (hx d) (hy d)

theorem exists_isMixPres_openMove {kb : Type u} [Field kb] [Desingularization.LogResolution.FFiniteCharPos kb] (A : Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.LocalizedFrame kb) (D : MixedChartData A.F) (i : D.ι)
    (ζg ζ' : TiltPoint Vp kb A.K) (g e' : D.A i →+* O)
    (hg : ∀ x : D.A i, HasValue Vp ζg x (g x)) (he' : ∀ x : D.A i, HasValue Vp ζ' x (e' x))
    (hco : ∀ q : LocalPresentation kb A.K, IsMixedTaylorPresentation (D.CA i) D.T q → ∀ f ∈ D.A i, HasCoeffsIn (D.A i : Set A.K) (q.τ f))
    (hX : ∀ a (h : (D.CA i).X a ∈ D.A i), g ⟨_, h⟩ = e' ⟨_, h⟩)
    (hθ : ∀ m (h : (D.CA i).θ m ∈ D.A i), Vp.v (e' ⟨_, h⟩ - g ⟨_, h⟩) < Vp.v (g ⟨D.T, D.T_mem i⟩))
    {ρ : NNReal} (hρ : ρ < 1) (hresu : ∀ x, Vp.v (e' x - g x) ≤ ρ) :
    ∃ q, IsMixedTaylorPresentation (D.CA i) D.T q ∧ IsOpenMove Vp (D.A i) q ζg ζ' := by
  classical
  have hres : ∀ x, Vp.v (e' x - g x) < 1 := fun x => (hresu x).trans_lt hρ
  have hall : ∀ a, (D.CA i).allCoords a ∈ D.A i := TiltFrameReduction.RationalModuloUnits.allCoords_mem (D.etale i).1
  have hθm : ∀ m, (D.CA i).θ m ∈ D.A i := fun m => hall (Sum.inr (Sum.inl m))
  have hωm : ∀ b, (D.CA i).ω b ∈ D.A i := fun b => hall (Sum.inr (Sum.inr b))
  have hTX : D.T ∈ Subfield.closure (Set.range (D.CA i).X) := by
    rw [(D.X_eq i).1]; exact D.T_X
  obtain ⟨q, hq⟩ := existsMixedPresentation kb A.K (D.CA i) D.T (D.sep i).1 hTX
  have hq' := hq
  obtain ⟨hqT, -, σq, hqX, hqθ, hqω⟩ := hq'
  have hco' := hco q hq
  let gT := g ⟨D.T, D.T_mem i⟩
  have hcA : ∀ m, ∃ c, e' ⟨_, hθm m⟩ - g ⟨_, hθm m⟩ = gT * c ∧ Vp.v c < 1 := fun m => exists_eq_mul_valuation_lt_one (hθ m (hθm m))
  choose cA hcA using hcA
  let cW : Fin (D.CA i).e → O := fun b => e' ⟨_, hωm b⟩ - g ⟨_, hωm b⟩
  let par : Fin q.N → O := fun k => Sum.elim cA cW (σq.symm k)
  have hpar : ∀ k, Vp.v (par k) < 1 := by
    intro k
    show Vp.v (Sum.elim cA cW (σq.symm k)) < 1
    rcases σq.symm k with m | b
    · exact (hcA m).2
    · exact hres _
  obtain ⟨ψ, hψ⟩ := exists_isPowerSeriesEval Vp par hpar
  let h : D.A i →+* O := ψ.comp ((MvPowerSeries.map g).comp (expansionIn (D.A i) q hco'))
  have hh : ∀ x, h x = ψ (MvPowerSeries.map g (expansionIn (D.A i) q hco' x)) := fun _ => rfl
  have hsup : (Finset.univ.sup fun k => Vp.v (par k)) < 1 := by
    rw [Finset.sup_lt_iff (by norm_num)]; intro k _; exact hpar k
  have hhe : ∀ x, h x = e' x := by
    refine ringHom_ext_of_eq_on_coords_of_uniformly_close (Vp := Vp) (D.etale i).1 h e' (max_lt hsup hρ) ?_ ?_
    · rintro (a | m | b) hm
      · show h ⟨_, hm⟩ = e' ⟨_, hm⟩
        rw [hh, eval_map_expansionIn_of_expansion_eq_C (D.A i) q hco' g ψ hψ.2.1 _ (hqX a)]
        exact hX a hm
      · show h ⟨_, hm⟩ = e' ⟨_, hm⟩
        rw [hh, eval_map_expansionIn_of_expansion_eq_add_mul_X (D.A i) q hco' g ψ par hψ ⟨_, hm⟩ ⟨D.T, D.T_mem i⟩ (σq (Sum.inl m)) (hqθ m)]
        have hk : par (σq (Sum.inl m)) = cA m := by simp [par]
        rw [hk]
        have := (hcA m).1
        show g ⟨_, hθm m⟩ + gT * cA m = e' ⟨_, hθm m⟩
        rw [← this]; ring
      · show h ⟨_, hm⟩ = e' ⟨_, hm⟩
        rw [hh, eval_map_expansionIn_of_expansion_eq_add_mul_X (D.A i) q hco' g ψ par hψ ⟨_, hm⟩ 1 (σq (Sum.inr b))
          (by
            show q.τ ((D.CA i).ω b) = C ((D.CA i).ω b) + C ((1 : D.A i) : A.K) * X (σq (Sum.inr b))
            rw [hqω b]; simp)]
        have hk : par (σq (Sum.inr b)) = cW b := by simp [par]
        rw [hk, map_one, one_mul]
        show g ⟨_, hωm b⟩ + (e' ⟨_, hωm b⟩ - g ⟨_, hωm b⟩) = e' ⟨_, hωm b⟩
        ring
    · intro x
      refine (v_sub_le_max_v_sub (h x) (g x) (e' x)).trans (max_le_max ?_ ?_)
      · rw [hh]; exact valuation_eval_sub_le_sup (D.A i) q hco' g ψ par hψ x
      · rw [← Valuation.map_neg, neg_sub]; exact hresu x
  refine ⟨q, hq, fun x hx => (hg ⟨x, hx⟩).1, fun x hx => (he' ⟨x, hx⟩).1, hco', par, ψ, hpar, hψ,
    fun f hf => ⟨MvPowerSeries.map g (expansionIn (D.A i) q hco' ⟨f, hf⟩), fun d hd => ?_, fun hf' => ?_⟩⟩
  · rw [coeff_map]
    obtain ⟨h1, h2⟩ := hg (coeff d (expansionIn (D.A i) q hco' ⟨f, hf⟩))
    rw [← h2]
    exact residueMap_congr ζg _ _ (coeff_expansionIn (D.A i) q hco' ⟨f, hf⟩ d).symm
  · obtain ⟨h1, h2⟩ := he' ⟨f, hf⟩
    rw [← hh, hhe]
    exact h2

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusParameterExpansion
