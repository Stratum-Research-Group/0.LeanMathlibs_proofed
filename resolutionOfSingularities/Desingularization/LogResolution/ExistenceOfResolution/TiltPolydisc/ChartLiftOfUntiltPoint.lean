import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartLiftConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RigidityCondition
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.PrecompleteLifting
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.AdicFormallyEtaleLiftSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointTheoremsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheoremsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldNorm
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltPropositions
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.WittVectorAdicComplete
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartLiftOfUntiltPoint
section
open NNReal
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsChartLiftOfUntiltPoint.exists_isAdicComplete_of_untiltRingNorm_lt_one (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltNormIsValuation V) {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ)
    (π' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V ξ)
    (h0 : 0 < _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm V ξ π') (h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm V ξ π' < 1) :
    ∃ I : Ideal (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V ξ), IsAdicComplete I (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V ξ) ∧ π' ∈ I := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective π'
  obtain ⟨c, w, hw, hx⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormalForm V ξ hξ x
  have hN' := hN ξ hξ
  have hnx : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm V ξ (Ideal.Quotient.mk _ x) = V.v c := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldNorm.untiltRingNorm_mk V ξ hN hξ, hN'.2.2.2.2.2.2.1 _ _ hx, hN'.2.1, hN'.1,
      hN'.2.2.2.2.2.2.2.2.2.1 w hw, mul_one]
  rw [hnx] at h0 h1
  have hc0 : c ≠ 0 := by rintro rfl; simp at h0
  let g : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V ξ := Ideal.Quotient.mk _ (WittVector.teichmuller p c)
  refine ⟨Ideal.span {g}, ?_, ?_⟩
  · have hI : Ideal.span {g} =
        (Ideal.span {WittVector.teichmuller p c}).map (Ideal.Quotient.mk (Ideal.span {ξ})) := by
      rw [Ideal.map_span, Set.image_singleton]
    refine { toIsHausdorff := ⟨fun y hy => ?_⟩, toIsPrecomplete := ?_ }
    · have hmem : ∀ n : ℕ, y ∈ Ideal.span {g ^ n} := by
        intro n
        have := hy n
        rwa [SModEq.zero, Ideal.smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow] at this
      have hle : ∀ n : ℕ, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm V ξ y ≤ V.v c ^ n := by
        intro n
        obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 (hmem n)
        obtain ⟨a', rfl⟩ := Ideal.Quotient.mk_surjective a
        have hg : g ^ n = Ideal.Quotient.mk _ (WittVector.teichmuller p (c ^ n)) := by
          simp only [g, ← map_pow]
        rw [← ha, hg, ← map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldNorm.untiltRingNorm_mk V ξ hN hξ, hN'.2.1, hN'.1, map_pow]
        calc _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ a' * V.v c ^ n ≤ 1 * V.v c ^ n :=
              mul_le_mul_of_nonneg_right (hN'.2.2.2.2.2.1 a') (by positivity)
          _ = V.v c ^ n := one_mul _
      exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldNorm.untiltRingNorm_eq_zero_iff V ξ hN hξ y).1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.PrecompleteLifting.eq_zero_of_forall_le_pow h1 hle)
    · rw [hI]
      exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.PrecompleteLifting.isPrecomplete_map_of_surjective _ Ideal.Quotient.mk_surjective _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.wittIsAdicComplete V c hc0 h1).toIsPrecomplete
  · rw [Ideal.Quotient.eq.2 hx, map_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self g)

end

section
open NNReal
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.existsChartLiftOfUntiltPoint_of_liftsModDistinguishedUnique (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (Λ K kb Kb : Type u) [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb]
    [Field Kb] [Algebra kb Kb] [Algebra Λ (WittVector p O)] [Algebra kb O] (hRig : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LiftsModDistinguishedUnique V Λ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsChartLiftOfUntiltPoint V Λ K kb Kb := by
  intro hAC red D P _hRC hsub hle hpos hlt hΛ
  have hN := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V
  have hξ := P.dist
  have hDP : D.R ≤ P.R := fun x hx => hsub ⟨x, hx⟩
  let f₀ : D.R →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V P.ξ := P.η.toRingHom.comp (Subalgebra.inclusion hDP).toRingHom
  have hf₀ : ∀ x : D.R, f₀ x = P.η ⟨(x : K), hsub x⟩ := fun x => rfl
  have hrange : ∀ x, f₀ x ∈ (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V P.ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V P.ξ)).range := by
    intro x
    have h1 := hle x
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint.seminorm, dif_pos (hsub x)] at h1
    obtain ⟨y, hy⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldNorm.untiltFieldNorm_le_one_iff V P.ξ hN hξ (f₀ x)).1 (by rw [hf₀]; exact_mod_cast h1)
    exact ⟨y, hy⟩
  have hinj : Function.Injective (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V P.ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V P.ξ)) := IsFractionRing.injective _ _
  obtain ⟨η', hη'⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.PrecompleteLifting.exists_ringHom_comp_eq_of_forall_mem_range _ hinj f₀ hrange
  have hnorm : ∀ x : D.R, P.seminorm (x : K) = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm V P.ξ (η' x) := by
    intro x
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint.seminorm, dif_pos (hsub x), ← hf₀, ← hη', _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldNorm.untiltFieldNorm_algebraMap V P.ξ hN hξ]
  have h0 : 0 < _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm V P.ξ (η' D.πR) := by have := hpos; rw [hnorm] at this; exact_mod_cast this
  have h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm V P.ξ (η' D.πR) < 1 := by have := hlt; rw [hnorm] at this; exact_mod_cast this
  have hπ0 : η' D.πR ≠ 0 := by
    intro h; rw [h, (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldNorm.untiltRingNorm_eq_zero_iff V P.ξ hN hξ 0).2 rfl] at h0; exact lt_irrefl _ h0
  obtain ⟨I, hI, hπI⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsChartLiftOfUntiltPoint.exists_isAdicComplete_of_untiltRingNorm_lt_one V hN hξ (η' D.πR) h0 h1
  let f1 : D.R →+* (D.S ⧸ Ideal.span {D.C.equation p}) ⧸
      Ideal.span {(Ideal.Quotient.mk (Ideal.span {D.C.equation p}) (∏ i, D.C.coord i ^ D.C.α i))} :=
    (Ideal.Quotient.mk _).comp D.ι
  have hf1 : Function.Surjective f1 := by
    intro z
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨x, y, hxy⟩ := (D.modπ 1).1 s
    refine ⟨x, ?_⟩
    show Ideal.Quotient.mk _ (D.ι x) = _
    rw [Ideal.Quotient.eq, ← neg_sub, hxy, pow_one, map_mul]
    exact neg_mem (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))
  let g1 : D.R →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V P.ξ ⧸ Ideal.span {η' D.πR} := (Ideal.Quotient.mk _).comp η'
  have hker : RingHom.ker f1 ≤ RingHom.ker g1 := by
    intro x hx
    rw [RingHom.mem_ker] at hx ⊢
    have hx' := Ideal.Quotient.eq_zero_iff_mem.1 hx
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 hx'
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨z, hz⟩ := (D.modπ 1).2 x ⟨y, by rw [← ha, pow_one, map_mul, mul_comm]⟩
    show Ideal.Quotient.mk _ (η' x) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, hz, pow_one, map_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  let ηb : (D.S ⧸ Ideal.span {D.C.equation p}) →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V P.ξ ⧸ Ideal.span {η' D.πR} :=
    ((f1.liftOfSurjective hf1) ⟨g1, hker⟩).comp (Ideal.Quotient.mk _)
  have hηb : ∀ x : D.R, ηb (D.ι x) = Ideal.Quotient.mk _ (η' x) := fun x =>
    RingHom.liftOfSurjective_comp_apply f1 hf1 ⟨g1, hker⟩ x
  let _ : Algebra D.R (D.S ⧸ Ideal.span {D.C.equation p}) := D.ι.toAlgebra
  have : Algebra.FormallyEtale D.R (D.S ⧸ Ideal.span {D.C.equation p}) := D.etale
  obtain ⟨ψ, hψι, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.FormallyEtaleAdicLift.exists_lift_of_formallyEtale_of_isAdicComplete I hI (η' D.πR) hπI η' ηb (fun q => hηb q)
  have hψ : ∀ x : D.R, ψ (D.ι x) = η' x := hψι
  let η2 : D.S →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V P.ξ := ψ.comp (Ideal.Quotient.mk _)
  have hψα : η2 (∏ i, D.C.coord i ^ D.C.α i) = η' D.πR := by
    show ψ (Ideal.Quotient.mk _ _) = _
    rw [← D.hπ]; exact hψ D.πR
  obtain ⟨j, τ₀, hL, hjη, hspan⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.existsLiftOfUntiltPoint V D.n D.S hAC D.C P.ξ η2 hξ
    (by
      show ψ (Ideal.Quotient.mk _ (D.C.equation p)) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _), map_zero])
    (by
      intro i hi h
      apply hπ0
      rw [← hψα, map_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i)
        (by rw [map_pow, h, zero_pow (by have := D.C.α_pos i hi; omega)]))
    (by rw [hψα]; exact h1)
  have hlift : ∀ s : D.S, Ideal.Quotient.mk (Ideal.span {P.ξ}) (j s) = ψ (Ideal.Quotient.mk _ s) := hjη
  refine ⟨j, hsub, ?_, ⟨τ₀, hL⟩, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.equationAtLiftIsDistinguished V D.n D.S D.C j τ₀ hL, hspan, ?_⟩
  · have hr := hRig P.ξ hξ (j.comp D.algΛ) (algebraMap Λ (WittVector p O)) (fun a => by
      rw [← Ideal.Quotient.eq]
      apply hinj
      rw [RingHom.comp_apply, hlift, ← D.ιΛ, hψ, hη', hf₀]
      exact hΛ a)
    intro a
    exact RingHom.congr_fun hr a
  · intro x s hs
    rw [hlift, hs, hψ, hη', hf₀]

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartLiftOfUntiltPoint
