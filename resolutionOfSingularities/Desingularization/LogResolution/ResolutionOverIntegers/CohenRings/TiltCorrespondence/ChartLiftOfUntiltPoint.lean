import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.PrecompleteLifting
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.ChartLiftOfPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.GaussNormProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.UntiltBallProperties
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.PrecompleteLifting end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.PrecompleteLifting
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsChartLiftOfUntiltPoint end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsChartLiftOfUntiltPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsChartLiftOfUntiltPoint
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance NNReal
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.PrecompleteLifting (exists_ringHom_comp_eq_of_forall_mem_range eq_zero_of_forall_le_pow isPrecomplete_map_of_surjective)
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsChartLiftOfUntiltPoint.isAdicComplete_span_teichmuller (V : PerfectCompleteValuation p O) (hN : UntiltNormIsValuation V) {ξ : WittVector p O} (hξ : IsDistinguished V ξ) (c : O)
    (hc0 : c ≠ 0) (h1 : V.v c < 1) :
    IsAdicComplete (Ideal.span {(Ideal.Quotient.mk (Ideal.span {ξ}) (WittVector.teichmuller p c) : UntiltRing V ξ)})
      (UntiltRing V ξ) := by
  have hN' := hN ξ hξ
  let g : UntiltRing V ξ := Ideal.Quotient.mk _ (WittVector.teichmuller p c)
  have hI : Ideal.span {g} =
      (Ideal.span {WittVector.teichmuller p c}).map (Ideal.Quotient.mk (Ideal.span {ξ})) := by
    rw [Ideal.map_span, Set.image_singleton]
  refine { toIsHausdorff := ⟨fun y hy => ?_⟩, toIsPrecomplete := ?_ }
  · have hmem : ∀ n : ℕ, y ∈ Ideal.span {g ^ n} := by
      intro n
      have := hy n
      rwa [SModEq.zero, Ideal.smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow] at this
    have hle : ∀ n : ℕ, untiltRingNorm V ξ y ≤ V.v c ^ n := by
      intro n
      obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 (hmem n)
      obtain ⟨a', rfl⟩ := Ideal.Quotient.mk_surjective a
      have hg : g ^ n = Ideal.Quotient.mk _ (WittVector.teichmuller p (c ^ n)) := by
        simp only [g, ← map_pow]
      rw [← ha, hg, ← map_mul, UntiltFieldNorm.untiltRingNorm_mk V ξ hN hξ, hN'.2.1, hN'.1, map_pow]
      calc untiltNorm V ξ a' * V.v c ^ n ≤ 1 * V.v c ^ n :=
            mul_le_mul_of_nonneg_right (hN'.2.2.2.2.2.1 a') (by positivity)
        _ = V.v c ^ n := one_mul _
    exact (UntiltFieldNorm.untiltRingNorm_eq_zero_iff V ξ hN hξ y).1 (eq_zero_of_forall_le_pow h1 hle)
  · rw [hI]
    exact isPrecomplete_map_of_surjective _ Ideal.Quotient.mk_surjective _ (wittIsAdicComplete V c hc0 h1).toIsPrecomplete

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsChartLiftOfUntiltPoint.isAdicComplete_span_of_untiltRingNorm_lt_one (V : PerfectCompleteValuation p O) (hN : UntiltNormIsValuation V) {ξ : WittVector p O} (hξ : IsDistinguished V ξ)
    (π' : UntiltRing V ξ) (h0 : 0 < untiltRingNorm V ξ π') (h1 : untiltRingNorm V ξ π' < 1) :
    IsAdicComplete (Ideal.span {π'}) (UntiltRing V ξ) := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective π'
  obtain ⟨c, w, hw, hx⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormalForm V ξ hξ x
  have hN' := hN ξ hξ
  have hnx : untiltRingNorm V ξ (Ideal.Quotient.mk _ x) = V.v c := by
    rw [UntiltFieldNorm.untiltRingNorm_mk V ξ hN hξ, hN'.2.2.2.2.2.2.1 _ _ hx, hN'.2.1, hN'.1,
      hN'.2.2.2.2.2.2.2.2.2.1 w hw, mul_one]
  rw [hnx] at h0 h1
  have hc0 : c ≠ 0 := by rintro rfl; simp at h0
  have e : Ideal.span {(Ideal.Quotient.mk (Ideal.span {ξ}) x : UntiltRing V ξ)} =
      Ideal.span {(Ideal.Quotient.mk (Ideal.span {ξ}) (WittVector.teichmuller p c) : UntiltRing V ξ)} := by
    rw [Ideal.Quotient.eq.2 hx, map_mul]
    exact Ideal.span_singleton_mul_right_unit (hw.map _) _
  rw [e]
  exact isAdicComplete_span_teichmuller V hN hξ c hc0 h1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsChartLiftOfUntiltPoint.exists_extend_of_isAdicComplete {Λ K κ Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [CommRing κ] [Field Kb] [Algebra κ Kb]
    (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K κ Kb) {B : Type u} [CommRing B] (π' : B) [IsAdicComplete (Ideal.span {π'}) B]
    (η' : D.R →+* B) (hπ : η' D.πR = π') :
    ∃ ψ : (D.S ⧸ Ideal.span {D.C.definingEquation p}) →+* B, ∀ x : D.R, ψ (D.ι x) = η' x := by
  classical
  let xq : D.S ⧸ Ideal.span {D.C.definingEquation p} := Ideal.Quotient.mk _ D.C.monomial
  let f : ∀ n : ℕ, D.R →+* (D.S ⧸ Ideal.span {D.C.definingEquation p}) ⧸ Ideal.span {xq ^ n} :=
    fun n => (Ideal.Quotient.mk _).comp D.ι
  have hf : ∀ n, Function.Surjective (f n) := by
    intro n z
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨x, y, hxy⟩ := (D.modπ n).1 s
    refine ⟨x, ?_⟩
    show Ideal.Quotient.mk _ (D.ι x) = _
    rw [Ideal.Quotient.eq, ← neg_sub, hxy, map_mul, map_pow]
    exact neg_mem (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))
  let g : ∀ n : ℕ, D.R →+* B ⧸ (Ideal.span {π'}) ^ n := fun n => (Ideal.Quotient.mk _).comp η'
  have hker : ∀ n, RingHom.ker (f n) ≤ RingHom.ker (g n) := by
    intro n x hx
    rw [RingHom.mem_ker] at hx ⊢
    have hx' := Ideal.Quotient.eq_zero_iff_mem.1 hx
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 hx'
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨z, hz⟩ := (D.modπ n).2 x ⟨y, by
      show D.ι x = _
      rw [← ha, map_mul, map_pow, mul_comm]⟩
    show Ideal.Quotient.mk _ (η' x) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, hz, map_mul, map_pow, hπ, Ideal.span_singleton_pow]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  let ψn : ∀ n : ℕ, (D.S ⧸ Ideal.span {D.C.definingEquation p}) →+* B ⧸ (Ideal.span {π'}) ^ n :=
    fun n => ((f n).liftOfSurjective (hf n) ⟨g n, hker n⟩).comp (Ideal.Quotient.mk _)
  have hψq : ∀ n (q : D.S ⧸ Ideal.span {D.C.definingEquation p}) (x : D.R),
      Ideal.Quotient.mk (Ideal.span {xq ^ n}) (D.ι x) = Ideal.Quotient.mk _ q → ψn n q = g n x := by
    intro n q x h
    show (f n).liftOfSurjective (hf n) ⟨g n, hker n⟩ (Ideal.Quotient.mk _ q) = g n x
    rw [← h]
    exact RingHom.liftOfSurjective_comp_apply (f n) (hf n) ⟨g n, hker n⟩ x
  have hmono : ∀ {m n : ℕ} (_ : m ≤ n) (q : D.S ⧸ Ideal.span {D.C.definingEquation p}) (x : D.R),
      Ideal.Quotient.mk (Ideal.span {xq ^ n}) (D.ι x) = Ideal.Quotient.mk _ q →
      Ideal.Quotient.mk (Ideal.span {xq ^ m}) (D.ι x) = Ideal.Quotient.mk _ q := by
    intro m n hle q x h
    rw [Ideal.Quotient.eq] at h ⊢
    exact Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ hle) h
  have hcompat : ∀ {m n : ℕ} (hle : m ≤ n),
      (Ideal.Quotient.factorPow (Ideal.span {π'}) hle).comp (ψn n) = ψn m := by
    intro m n hle
    refine RingHom.ext fun q => ?_
    obtain ⟨x, hx⟩ := hf n (Ideal.Quotient.mk _ q)
    rw [RingHom.comp_apply, hψq n q x hx, hψq m q x (hmono hle q x hx)]
    rfl
  refine ⟨IsAdicComplete.liftRingHom (Ideal.span {π'}) ψn hcompat, fun x => ?_⟩
  rw [← sub_eq_zero]
  apply IsHausdorff.haus' (I := Ideal.span {π'})
  intro k
  rw [SModEq.sub_mem, sub_zero, Ideal.smul_eq_mul, Ideal.mul_top, ← Ideal.Quotient.eq,
    IsAdicComplete.mk_liftRingHom, hψq k (D.ι x) x rfl]
  rfl

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsChartLiftOfUntiltPoint

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance NNReal Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsChartLiftOfUntiltPoint
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.PrecompleteLifting (exists_ringHom_comp_eq_of_forall_mem_range)
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.existsChartLiftOfUntiltPoint_of_frobeniusLiftBase (V : PerfectCompleteValuation p O) (Λ K κ Kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field K] [Algebra Λ K]
    [Field κ] [CharP κ p] [Field Kb] [Algebra κ Kb] {red₀ : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ}
    {φ : Λ →+* Λ} (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red₀ s t φ) :
    ExistsChartLiftOfUntiltPoint V Λ K κ Kb hB := by
  intro hAC red D P _hRC hsub hle hpos hlt
  have hN := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V
  have hξ := P.dist
  have hDP : D.R ≤ P.R := fun x hx => hsub ⟨x, hx⟩
  let f₀ : D.R →+* UntiltField V P.ξ := P.η.comp (Subalgebra.inclusion hDP).toRingHom
  have hf₀ : ∀ x : D.R, f₀ x = P.η ⟨(x : K), hsub x⟩ := fun x => rfl
  have hrange : ∀ x, f₀ x ∈ (algebraMap (UntiltRing V P.ξ) (UntiltField V P.ξ)).range := by
    intro x
    have h1 := hle x
    rw [UntiltPoint.seminorm, dif_pos (hsub x)] at h1
    obtain ⟨y, hy⟩ := (UntiltFieldNorm.untiltFieldNorm_le_one_iff V P.ξ hN hξ (f₀ x)).1 (by rw [hf₀]; exact_mod_cast h1)
    exact ⟨y, hy⟩
  have hinj : Function.Injective (algebraMap (UntiltRing V P.ξ) (UntiltField V P.ξ)) := IsFractionRing.injective _ _
  obtain ⟨η', hη'⟩ := exists_ringHom_comp_eq_of_forall_mem_range _ hinj f₀ hrange
  have hnorm : ∀ x : D.R, P.seminorm (x : K) = untiltRingNorm V P.ξ (η' x) := by
    intro x
    rw [UntiltPoint.seminorm, dif_pos (hsub x), ← hf₀, ← hη', UntiltFieldNorm.untiltFieldNorm_algebraMap V P.ξ hN hξ]
  have h0 : 0 < untiltRingNorm V P.ξ (η' D.πR) := by have := hpos; rw [hnorm] at this; exact_mod_cast this
  have h1 : untiltRingNorm V P.ξ (η' D.πR) < 1 := by have := hlt; rw [hnorm] at this; exact_mod_cast this
  have hπ0 : η' D.πR ≠ 0 := by
    intro h; rw [h, (UntiltFieldNorm.untiltRingNorm_eq_zero_iff V P.ξ hN hξ 0).2 rfl] at h0; exact lt_irrefl _ h0
  haveI := isAdicComplete_span_of_untiltRingNorm_lt_one V hN hξ (η' D.πR) h0 h1
  obtain ⟨ψ, hψ⟩ := exists_extend_of_isAdicComplete D (η' D.πR) η' rfl
  let η2 : D.S →+* UntiltRing V P.ξ := ψ.comp (Ideal.Quotient.mk _)
  have hψα : η2 (∏ i, D.C.coord i ^ D.C.α i) = η' D.πR := by
    show ψ (Ideal.Quotient.mk _ D.C.monomial) = _
    rw [← D.hπ]; exact hψ D.πR
  obtain ⟨j, τ₀, hL, hjη, hspan⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.existsLiftOfPoint V D.n D.S hAC D.C P.ξ η2 hξ
    (by
      show ψ (Ideal.Quotient.mk _ (D.C.definingEquation p)) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _), map_zero])
    (by
      intro i hi h
      apply hπ0
      rw [← hψα, map_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i)
        (by rw [map_pow, h, zero_pow (by have := D.C.α_pos i hi; omega)]))
    (by rw [hψα]; exact h1)
  have hlift : ∀ s : D.S, Ideal.Quotient.mk (Ideal.span {P.ξ}) (j s) = ψ (Ideal.Quotient.mk _ s) := hjη
  refine ⟨j, hsub, ⟨τ₀, hL⟩, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.liftEquationIsDistinguished V D.n D.S D.C j τ₀ hL, hspan, ?_⟩
  intro x s hs
  rw [hlift, hs, hψ, hη', hf₀]

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
