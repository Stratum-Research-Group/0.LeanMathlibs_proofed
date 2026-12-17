import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.DictionaryProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.ValueRingHom
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.CongruenceAndNearness
open MvPowerSeries

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.PointCorrespondence Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots UntiltFieldIsValued)
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (torusWeight extendWeight boundaryTube)

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

namespace ResidueValueOnBall

variable {Vp : PerfectCompleteValuation p O}

theorem hasValue_coeff_C {kb K : Type u} [Field kb] [Field K] [Algebra kb K] {ζ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint Vp kb K} {σ : Type}
    {f : K} {c : O} (h : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ f c) (d : σ →₀ ℕ) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ (coeff d (C f : MvPowerSeries σ K)) (coeff d (C c : MvPowerSeries σ O)) := by
  classical
  rw [coeff_C, coeff_C]
  split_ifs
  · exact h
  · exact hasValue_zero ζ

theorem hasValue_coeff_C_add_C_mul_X {kb K : Type u} [Field kb] [Field K] [Algebra kb K] {ζ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint Vp kb K} {σ : Type}
    {f T : K} {c t : O} (h : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ f c) (hT : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ T t) (k : σ) (d : σ →₀ ℕ) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ (coeff d (C f + C T * X k : MvPowerSeries σ K)) (coeff d (C c + C t * X k : MvPowerSeries σ O)) := by
  classical
  rw [map_add, map_add, coeff_C_mul, coeff_C_mul]
  refine hasValue_add (hasValue_coeff_C h d) (hasValue_mul hT ?_)
  rw [coeff_X, coeff_X]
  split_ifs
  · exact hasValue_one ζ
  · exact hasValue_zero ζ

theorem residueMap_coeff_eq_of_hasValue {kb K : Type u} [Field kb] [Field K] [Algebra kb K] {ζ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint Vp kb K} {σ : Type}
    {G : MvPowerSeries σ K} {F : MvPowerSeries σ O} (h : ∀ d, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ (coeff d G) (coeff d F)) :
    ∀ d (hd : coeff d G ∈ ζ.R), ζ.η ⟨coeff d G, hd⟩ = algebraMap O (FractionRing O) (coeff d F) := by
  intro d hd
  obtain ⟨_, e⟩ := h d
  exact e

theorem exists_hasValue_of_isOpenMove {kb K : Type u} [Field kb] [Field K] [Algebra kb K] {A : Subalgebra kb K} {q : LocalPresentation kb K}
    {ζ ζ' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint Vp kb K} (h : IsOpenMove Vp A q ζ ζ') : ∀ x : A, ∃ c : O, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ' x c := by
  obtain ⟨-, hA', -, a, ψ, -, -, hc⟩ := h
  intro x
  obtain ⟨c, -, hc2⟩ := hc x x.2
  exact ⟨ψ c, hA' x.2, hc2 _⟩

theorem reduction_torsorCoord_eq {n : ℕ} {S : Type u} [CommRing S] (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (J : Finset (Fin n)) {r r' : ℕ}
    (lab : Fin r ≃ ↥J ⊕ Fin r') (j : S →+* WittVector p O) (ξ : Fin n → O) (ξe : Fin r' → O) (ϖ : O)
    (ρ : TorsorAlgebra p C J r' →+* O ⧸ Ideal.span {ϖ}) (hR : IsReductionOnTorsorAlgebra C J j ξ ξe ϖ ρ) (a : Fin r) :
    ρ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.torsorCoord p C J lab a) = Ideal.Quotient.mk _ (Sum.elim (fun l => ξ l.1) ξe (lab a)) := by
  unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.torsorCoord
  rcases h : lab a with i | e
  · obtain ⟨l, hl, hρl⟩ := hR.2.1 i
    simp only [Sum.elim_inl]
    rw [map_mul, hR.1, hρl, ← map_mul, mul_comm, hl]
  · simp only [Sum.elim_inr]
    rw [hR.2.2 e]

theorem exists_quotientHom_hasValue_compatible {kb K : Type u} [Field kb] [Field K] [Algebra kb K] {E : Type*} [CommRing E]
    (A : Subalgebra kb K) (ζ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint Vp kb K) (h : ∀ a : A, ∃ c : O, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ a c) (x : A) (ϖ : O)
    (hx : ϖ ∣ valueRingHom ζ A h x) (s : E →+* A ⧸ Ideal.span {x}) :
    ∃ φ : E →+* O ⧸ Ideal.span {ϖ}, ∀ e (a : A) (c : O), Ideal.Quotient.mk _ a = s e → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ a c →
      φ e = Ideal.Quotient.mk _ c := by
  let g : A →+* O ⧸ Ideal.span {ϖ} := (Ideal.Quotient.mk (Ideal.span {ϖ})).comp (valueRingHom ζ A h)
  have hg : ∀ a ∈ Ideal.span {x}, g a = 0 := by
    intro a ha
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    show Ideal.Quotient.mk _ (valueRingHom ζ A h (b * x)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, map_mul]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton.mpr hx)
  refine ⟨(Ideal.Quotient.lift _ g hg).comp s, ?_⟩
  intro e a c ha hc
  rw [RingHom.comp_apply, ← ha, Ideal.Quotient.lift_mk]
  show Ideal.Quotient.mk _ (valueRingHom ζ A h a) = _
  rw [valueRingHom_eq ζ A h a hc]

theorem valuation_sub_le_sup_of_isOpenMove {kb K : Type u} [Field kb] [Field K] [Algebra kb K] (A : Subalgebra kb K) (q : LocalPresentation kb K)
    (ζ ζ' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint Vp kb K) (h : ∀ a : A, ∃ c : O, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ a c) (a : Fin q.N → O)
    (ψ : MvPowerSeries (Fin q.N) O →+* O) (hψ : IsPowerSeriesEval Vp a ψ)
    (hcoef : ∀ f ∈ A, HasCoeffsIn (A : Set K) (q.τ f))
    (hval : ∀ f ∈ A, ∀ F : MvPowerSeries (Fin q.N) O,
      (∀ d (hd : coeff d (q.τ f) ∈ ζ.R), ζ.η ⟨coeff d (q.τ f), hd⟩ = algebraMap O (FractionRing O) (coeff d F)) →
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ' f (ψ F))
    (f : A) (c c' : O) (hc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ f c) (hc' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ' f c') :
    Vp.v (c' - c) ≤ Finset.univ.sup fun i => Vp.v (a i) := by
  let F : MvPowerSeries (Fin q.N) O := fun d => valueRingHom ζ A h ⟨coeff d (q.τ f), hcoef f f.2 d⟩
  have hF : ∀ d, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ (coeff d (q.τ f)) (coeff d F) := fun d =>
    hasValue_valueRingHom ζ A h ⟨coeff d (q.τ f), hcoef f f.2 d⟩
  have e1 : c' = ψ F := eq_of_hasValue hc' (hval f f.2 F (residueMap_coeff_eq_of_hasValue hF))
  have e0 : coeff 0 F = c := by
    have h0 := hF 0
    rw [coeff_zero_eq_constantCoeff_apply, q.id0] at h0
    exact eq_of_hasValue h0 hc
  have hb := hψ.2.2 1 (F - C (coeff 0 F)) (by
    intro d hd
    have hd0 : d = 0 := by
      ext i
      have : d i ≤ ∑ j, d j := Finset.single_le_sum (fun j _ => Nat.zero_le (d j)) (Finset.mem_univ i)
      simp only [Finsupp.coe_zero, Pi.zero_apply]
      omega
    subst hd0
    rw [map_sub, coeff_C, if_pos rfl, sub_self])
  rw [map_sub, hψ.2.1, pow_one, e0, ← e1] at hb
  exact hb

end ResidueValueOnBall

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence
