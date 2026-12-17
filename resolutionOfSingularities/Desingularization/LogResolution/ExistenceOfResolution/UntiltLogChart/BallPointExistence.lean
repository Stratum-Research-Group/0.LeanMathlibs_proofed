import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UnitBallSurjectivity.SmallTranslations
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallRadiusBound
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltPropositions
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.BallPointExistence
section

open NNReal MvPowerSeries

universe u w

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

section

variable {n : ℕ} {S : Type w} [CommRing S]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UnitBallSurjectivity.sub_mem_span_of_coords_sub_mem (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltNormIsValuation V) {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ)
    (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (f g : S →+* WittVector p O) (ht : ∀ i, f (C.coord i) - g (C.coord i) ∈ Ideal.span {ξ})
    (hs : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (f s - g s) < 1) : ∀ s, f s - g s ∈ Ideal.span {ξ} := by
  classical
  obtain ⟨hT, -, -, hle, hzero, -⟩ := hN ξ hξ
  let mk : WittVector p O →+* WittVector p O ⧸ Ideal.span {ξ} := Ideal.Quotient.mk _
  let _ : Algebra (MvPolynomial (Fin n) ℤ) S := C.τ.toAlgebra
  let _ : Algebra (MvPolynomial (Fin n) ℤ) (WittVector p O ⧸ Ideal.span {ξ}) :=
    (mk.comp (g.comp C.τ)).toAlgebra
  have : Algebra.FormallyEtale (MvPolynomial (Fin n) ℤ) S := C.etale
  have : Algebra.EssFiniteType (MvPolynomial (Fin n) ℤ) S := C.eft
  have hτ : (mk.comp f).comp C.τ = (mk.comp g).comp C.τ := by
    apply MvPolynomial.ringHom_ext
    · intro r
      rw [show (MvPolynomial.C r : MvPolynomial (Fin n) ℤ) = (r : MvPolynomial (Fin n) ℤ) from
        eq_intCast MvPolynomial.C r]
      simp only [map_intCast]
    · intro i
      simp only [RingHom.comp_apply]
      exact Ideal.Quotient.eq.2 (ht i)
  let g₁ : S →ₐ[MvPolynomial (Fin n) ℤ] WittVector p O ⧸ Ideal.span {ξ} :=
    { mk.comp f with commutes' := fun r => RingHom.congr_fun hτ r }
  let g₂ : S →ₐ[MvPolynomial (Fin n) ℤ] WittVector p O ⧸ Ideal.span {ξ} :=
    { mk.comp g with commutes' := fun r => rfl }
  let t : Finset S := Algebra.EssFiniteType.finset (MvPolynomial (Fin n) ℤ) S
  have hr : t.sup (fun x => _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (f x - g x)) < 1 :=
    (Finset.sup_lt_iff zero_lt_one).2 fun x _ => hs x
  obtain ⟨a, ha⟩ := V.exists_val (max (t.sup fun x => _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (f x - g x)) (1 / 2))
    (lt_of_lt_of_le (by norm_num) (le_max_right _ _)) (max_le hr.le (by norm_num))
  have hva : V.v a < 1 := by
    rw [ha]; exact max_lt hr (by norm_num)
  let I : Ideal (WittVector p O ⧸ Ideal.span {ξ}) :=
    Ideal.span {mk (WittVector.teichmuller p a)}
  have hmemI : ∀ (y : WittVector p O) (k : ℕ), mk y ∈ I ^ k ↔ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ y ≤ V.v a ^ k := by
    intro y k
    rw [Ideal.span_singleton_pow, ← map_pow, ← map_pow, ← map_pow, hle]
    constructor
    · intro hy
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hy
      obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
      have hc' : c * WittVector.teichmuller p (a ^ k) - y ∈ Ideal.span {ξ} := by
        rw [← Ideal.Quotient.eq]; rw [map_mul]; exact hc
      have : y = c * WittVector.teichmuller p (a ^ k)
          - (c * WittVector.teichmuller p (a ^ k) - y) := by ring
      rw [this]
      exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
        (Ideal.span_mono (Set.subset_insert _ _) hc')
    · intro hy
      obtain ⟨c, d, hcd⟩ := Ideal.mem_span_pair.1 hy
      refine Ideal.mem_span_singleton'.2 ⟨mk c, ?_⟩
      rw [← map_mul, ← hcd, map_add, map_mul mk d,
        Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self ξ), mul_zero, add_zero]
  have hI : ⨅ k, I ^ k = ⊥ := by
    rw [eq_bot_iff]
    intro y hy
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [Ideal.mem_iInf] at hy
    rw [Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem, ← hzero]
    by_contra hne
    obtain ⟨k, hk⟩ := NNReal.exists_pow_lt_of_lt_one (pos_iff_ne_zero.2 hne) hva
    exact absurd hk (not_lt.2 ((hmemI y k).1 (hy k)))
  have hH : ∀ x, Ideal.Quotient.mk I (g₁ x) = Ideal.Quotient.mk I (g₂ x) := by
    have hal : (Ideal.Quotient.mkₐ (MvPolynomial (Fin n) ℤ) I).comp g₁ =
        (Ideal.Quotient.mkₐ (MvPolynomial (Fin n) ℤ) I).comp g₂ := by
      refine Algebra.EssFiniteType.algHom_ext _ _ _ fun x hx => ?_
      simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
      rw [Ideal.Quotient.eq]
      show mk (f x) - mk (g x) ∈ I
      rw [← map_sub, ← pow_one I, hmemI, pow_one]
      exact (Finset.le_sup (f := fun x => _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (f x - g x)) hx).trans
        (ha ▸ le_max_left _ _)
    intro x; exact AlgHom.congr_fun hal x
  have heq := Algebra.FormallyUnramified.ext_of_iInf (I := I) hI hH
  intro s
  exact Ideal.Quotient.eq.1 (AlgHom.congr_fun heq s)

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.existsBallPointOfChartDistLtOne_of_axioms (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (n : ℕ) (S : Type w) [CommRing S] (hS : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SharpSurjectiveOfAlgClosed V)
    (hE : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ExistsBallPoint V n) (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltNormIsValuation V) (hD : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguishedSubTeichmuller V) (hU : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsUnitOfDistinguishedDvd V)
    (hA : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.WittIsAdicComplete V) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ExistsBallPointOfChartDistLtOne V n S := by
  intro hac C j j' τ₀ τ₀' J hL hL' hG hC hd
  have hξ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UnitBallSurjectivity.isDistinguished_chartEquation_of_isPointLift V hD C j' τ₀' hL'
  obtain ⟨ε, hε, hεt⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UnitBallSurjectivity.exists_small_translation_of_chartDist_lt_one V (hS hac) hN C j j' τ₀ hL hξ hd
  obtain ⟨ψ, hψ⟩ := hE ε hε
  have hagree : ∀ s, j' s - ψ (J s) ∈ Ideal.span {j' (C.equation p)} :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UnitBallSurjectivity.sub_mem_span_of_coords_sub_mem V hN hξ C j' (ψ.toRingHom.comp J)
      (fun i => by
        show j' (C.coord i) - ψ (J (C.coord i)) ∈ _
        rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UnitBallSurjectivity.powerSeriesExtension_coord_eq C j J hG ψ hψ i]; exact hεt i)
      (fun s => by
        show _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V _ (j' s - ψ (J s)) < 1
        have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UnitBallSurjectivity.untiltNorm_lt_one_of_v_constantCoeff_lt_one hN hξ (j' s - j s) (hC s)
        have h2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UnitBallSurjectivity.untiltNorm_map_sub_constantCoeff_le_ballRadius hN hξ hψ (J s)
        rw [hG.1 s] at h2
        have : j' s - ψ (J s) = (j' s - j s) - (ψ (J s) - j s) := by ring
        rw [this]
        exact lt_of_le_of_lt (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UnitBallSurjectivity.untiltNorm_sub_le_max hN hξ _ _)
          (max_lt h1 (lt_of_le_of_lt h2 (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UnitBallSurjectivity.ballRadius_lt_one V hε))))
  refine ⟨ε, ψ, hψ, ?_, hagree⟩
  have hξ2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (ψ (J (C.equation p))) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UnitBallSurjectivity.isDistinguished_chartEquation_of_isPointLift V hD C (ψ.toRingHom.comp J) τ₀
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UnitBallSurjectivity.isPointLift_comp_powerSeriesExtension V hA C j τ₀ J hG ψ hψ hL)
  have hmem : ψ (J (C.equation p)) ∈ Ideal.span {j' (C.equation p)} := by
    have : ψ (J (C.equation p)) = j' (C.equation p) - (j' (C.equation p) - ψ (J (C.equation p))) := by ring
    rw [this]
    exact Ideal.sub_mem _ (Ideal.mem_span_singleton_self _) (hagree _)
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hmem
  have hu := hU _ _ c hξ hξ2 (by rw [← hc, mul_comm])
  rw [← hc, mul_comm, Ideal.span_singleton_mul_right_unit hu]

end

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.BallPointExistence
