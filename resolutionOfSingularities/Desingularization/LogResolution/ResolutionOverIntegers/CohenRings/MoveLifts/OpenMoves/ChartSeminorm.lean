import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.DictionaryProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.PullbackComposition
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.UnitsInClosedUnitBall
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.SeparatedModels
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.BallSeminorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.SchwarzUntiltNorm
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.ChartLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
open Classical

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.PointCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation UntiltFieldIsValued untiltNorm)

namespace PointLtOneIdeal

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {mt : ℕ} {tl : Fin mt → k}

def pointLtOneIdeal (hC : UntiltFieldIsValued Vp) (P : UntiltPoint Vp k K tl) (A : Subalgebra k K) (hA : ∀ a ∈ A, a ∈ P.R ∧ P.seminorm a ≤ 1) : Ideal A where
  carrier := {a | P.seminorm (a : K) < 1}
  zero_mem' := by
    show P.seminorm ((0 : A) : K) < 1
    rw [ZeroMemClass.coe_zero, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MoveSeminorm.seminorm_zero hC]; exact one_pos
  add_mem' := by
    intro a b ha hb
    show P.seminorm ((a + b : A) : K) < 1
    rw [AddMemClass.coe_add]
    exact lt_of_le_of_lt (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MoveSeminorm.seminorm_add_le_max hC P (hA a a.2).1 (hA b b.2).1) (max_lt ha hb)
  smul_mem' := by
    intro c a ha
    show P.seminorm ((c * a : A) : K) < 1
    rw [MulMemClass.coe_mul, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MoveSeminorm.seminorm_mul hC P (hA c c.2).1 (hA a a.2).1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MoveSeminorm.seminorm_nonneg P _) (hA c c.2).2) ha

theorem mem_pointLtOneIdeal {hC : UntiltFieldIsValued Vp} {P : UntiltPoint Vp k K tl} {A : Subalgebra k K} {hA : ∀ a ∈ A, a ∈ P.R ∧ P.seminorm a ≤ 1}
    (a : A) : a ∈ pointLtOneIdeal hC P A hA ↔ P.seminorm (a : K) < 1 := Iff.rfl

theorem pointLtOneIdeal_isPrime (hC : UntiltFieldIsValued Vp) (P : UntiltPoint Vp k K tl) (A : Subalgebra k K) (hA : ∀ a ∈ A, a ∈ P.R ∧ P.seminorm a ≤ 1) :
    (pointLtOneIdeal hC P A hA).IsPrime := by
  rw [Ideal.isPrime_iff]
  refine ⟨fun h => ?_, fun {a b} hab => ?_⟩
  · have h1 : (1 : A) ∈ pointLtOneIdeal hC P A hA := (Ideal.eq_top_iff_one _).1 h
    rw [mem_pointLtOneIdeal, OneMemClass.coe_one, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MoveSeminorm.seminorm_one hC] at h1
    exact lt_irrefl _ h1
  · rw [mem_pointLtOneIdeal, MulMemClass.coe_mul, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MoveSeminorm.seminorm_mul hC P (hA a a.2).1 (hA b b.2).1] at hab
    by_contra hn
    simp only [not_or] at hn
    rw [mem_pointLtOneIdeal, mem_pointLtOneIdeal, not_lt, not_lt] at hn
    have ha1 : P.seminorm (a : K) = 1 := le_antisymm (hA a a.2).2 hn.1
    have hb1 : P.seminorm (b : K) = 1 := le_antisymm (hA b b.2).2 hn.2
    rw [ha1, hb1, mul_one] at hab
    exact lt_irrefl _ hab

theorem seminorm_eq_one_of_not_mem_pointLtOneIdeal (hC : UntiltFieldIsValued Vp) {P : UntiltPoint Vp k K tl} {A : Subalgebra k K}
    {hA : ∀ a ∈ A, a ∈ P.R ∧ P.seminorm a ≤ 1} {s : A} (hs : s ∉ pointLtOneIdeal hC P A hA) : P.seminorm (s : K) = 1 :=
  le_antisymm (hA s s.2).2 (not_lt.1 hs)

theorem ne_zero_of_not_mem_pointLtOneIdeal (hC : UntiltFieldIsValued Vp) {P : UntiltPoint Vp k K tl} {A : Subalgebra k K}
    {hA : ∀ a ∈ A, a ∈ P.R ∧ P.seminorm a ≤ 1} {s : A} (hs : s ∉ pointLtOneIdeal hC P A hA) : (s : K) ≠ 0 := by
  intro h0
  have h1 := seminorm_eq_one_of_not_mem_pointLtOneIdeal hC hs
  rw [h0, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MoveSeminorm.seminorm_zero hC] at h1
  exact zero_ne_one h1

theorem inv_mem_localizationAt {A : Subalgebra k K} {q : Ideal A} {s : A} (hs : s ∉ q) : (s : K)⁻¹ ∈ localizationAt A q :=
  Algebra.subset_adjoin (Or.inr ⟨s, hs, rfl⟩)

theorem le_localizationAt (A : Subalgebra k K) (q : Ideal A) : A ≤ localizationAt A q := fun _ hx =>
  Algebra.subset_adjoin (Or.inl hx)

theorem isCenter_localizationAt_pointLtOneIdeal (hC : UntiltFieldIsValued Vp) (P : UntiltPoint Vp k K tl) (A : Subalgebra k K)
    (hA : ∀ a ∈ A, a ∈ P.R ∧ P.seminorm a ≤ 1) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P (localizationAt A (pointLtOneIdeal hC P A hA)) := by
  have hq := pointLtOneIdeal_isPrime hC P A hA
  have hle : localizationAt A (pointLtOneIdeal hC P A hA) ≤ P.R := by
    unfold localizationAt; rw [Algebra.adjoin_le_iff]
    rintro x (hx | ⟨b, hb, rfl⟩)
    · exact (hA x hx).1
    · exact (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ChartLiftSeminorm.inv_mem_support_and_seminorm_inv_eq_one hC P (hA b b.2).1 (seminorm_eq_one_of_not_mem_pointLtOneIdeal hC hb)).1
  refine ⟨hle, fun f hf => ?_⟩
  obtain ⟨a, s, hs, e⟩ := Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartLocalization.exists_mul_eq_of_mem_localizationAt A _ hq hf
  have hs1 := seminorm_eq_one_of_not_mem_pointLtOneIdeal hC hs
  have hs0 := ne_zero_of_not_mem_pointLtOneIdeal hC hs
  have hfv : P.seminorm f = P.seminorm (a : K) := by
    have := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MoveSeminorm.seminorm_mul hC P (hle hf) (hA s s.2).1
    rw [e, hs1, mul_one] at this; exact this.symm
  refine ⟨hfv ▸ (hA a a.2).2, ⟨fun hlt hU => ?_, fun hn => ?_⟩⟩
  · have h1 := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MoveSeminorm.seminorm_mul hC P (hle hf) (hle hU.2.2)
    rw [mul_inv_cancel₀ hU.2.1, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MoveSeminorm.seminorm_one hC] at h1
    have h2 : P.seminorm f⁻¹ ≤ 1 := by
      obtain ⟨a', s', hs', e'⟩ := Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartLocalization.exists_mul_eq_of_mem_localizationAt A _ hq hU.2.2
      have := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MoveSeminorm.seminorm_mul hC P (hle hU.2.2) (hA s' s'.2).1
      rw [e', seminorm_eq_one_of_not_mem_pointLtOneIdeal hC hs', mul_one] at this
      rw [← this]; exact (hA a' a'.2).2
    nlinarith [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MoveSeminorm.seminorm_nonneg P f, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MoveSeminorm.seminorm_nonneg P f⁻¹]
  · by_contra hlt
    apply hn
    have hf1 : P.seminorm f = 1 := le_antisymm (hfv ▸ (hA a a.2).2) (not_lt.1 hlt)
    have ha : a ∉ pointLtOneIdeal hC P A hA := by rw [mem_pointLtOneIdeal, ← hfv, hf1]; exact lt_irrefl _
    have ha0 := ne_zero_of_not_mem_pointLtOneIdeal hC ha
    have hfa : f = (a : K) * (s : K)⁻¹ := by rw [← e, mul_assoc, mul_inv_cancel₀ hs0, mul_one]
    refine ⟨hf, ?_, ?_⟩
    · rw [hfa]; exact mul_ne_zero ha0 (inv_ne_zero hs0)
    · rw [hfa, mul_inv, inv_inv]
      exact (localizationAt A _).mul_mem (inv_mem_localizationAt ha) (le_localizationAt A _ s.2)

end
end PointLtOneIdeal
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.PointCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation UntiltFieldIsValued untiltNorm)
namespace PointLtOneIdeal
section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem mem_localizationAt_of_pow_mem {A : Subalgebra k K} (hA : ∀ x : K, IsIntegral A x → x ∈ A) {q : Ideal A}
    (hq : q.IsPrime) {t : K} {r : ℕ} (hr : 0 < r) (ht : t ^ r ∈ localizationAt A q) : t ∈ localizationAt A q := by
  obtain ⟨a, s, hs, e⟩ := Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartLocalization.exists_mul_eq_of_mem_localizationAt A q hq ht
  have hs0 : (s : K) ≠ 0 := fun h => hs (by
    have : s = 0 := Subtype.ext h
    rw [this]; exact q.zero_mem)
  have hpow : ((s : K) * t) ^ r = algebraMap A K (s ^ (r - 1) * a) := by
    rw [Subalgebra.algebraMap_eq, map_mul, map_pow, mul_pow]
    show (s : K) ^ r * t ^ r = (s : K) ^ (r - 1) * (a : K)
    rw [← e]
    obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    ring
  have hint : IsIntegral A ((s : K) * t) := by
    refine IsIntegral.of_pow hr ?_
    rw [hpow]; exact isIntegral_algebraMap
  have hst : (s : K) * t ∈ A := hA _ hint
  have : t = ((s : K) * t) * (s : K)⁻¹ := by field_simp
  rw [this]
  exact (localizationAt A q).mul_mem (le_localizationAt A q hst) (inv_mem_localizationAt hs)

end
end PointLtOneIdeal
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.PointCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation UntiltFieldIsValued untiltNorm)
namespace PointLtOneIdeal
section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {mt : ℕ} {tl : Fin mt → k}
theorem seminorm_pow (hC : UntiltFieldIsValued Vp) (P : UntiltPoint Vp k K tl) {t : K} (ht : t ∈ P.R) (r : ℕ) : P.seminorm (t ^ r) = P.seminorm t ^ r := by
  induction r with
  | zero => rw [pow_zero, pow_zero, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MoveSeminorm.seminorm_one hC]
  | succ n ih => rw [pow_succ, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MoveSeminorm.seminorm_mul hC P (P.R.pow_mem ht n) ht, ih, pow_succ]

theorem seminorm_le_of_mem_spanIn (hC : UntiltFieldIsValued Vp) {P : UntiltPoint Vp k K tl} {R : Subalgebra k K} (hc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R) {f g : K}
    (hg : g ∈ R) (hf : f ∈ spanIn R {g}) : P.seminorm f ≤ P.seminorm g := by
  have hf' : f ∈ Submodule.span R ({g} : Set K) := hf
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hf'
  have e : r • g = (r : K) * g := rfl
  rw [e, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MoveSeminorm.seminorm_mul hC P (hc.1 r.2) (hc.1 hg)]
  exact mul_le_of_le_one_left (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MoveSeminorm.seminorm_nonneg P g) (hc.2 r r.2).1

end
end PointLtOneIdeal

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem chartNormEqUntiltNormPow (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [Field kb] [Desingularization.LogResolution.FFiniteCharPos kb] : ChartNormEqUntiltNormPow Vp Λ kb := by
  intro red mt tl KV _ _ j F V Tv r₀ om I hC hr i P j' τ₀ hL
  let c := I.zc i
  have hA : ∀ a ∈ c.A, a ∈ P.1.R ∧ P.1.seminorm a ≤ 1 := fun a ha => hL.1 a ha
  have hq := PointLtOneIdeal.pointLtOneIdeal_isPrime hC P.1 c.A hA
  have hR₀s : localizationAt c.A (PointLtOneIdeal.pointLtOneIdeal hC P.1 c.A hA) ∈ spec c.A := ⟨_, hq, rfl⟩
  have hXV : ∀ R, R ∈ I.FV.X → R ∈ V := fun R hR => I.FV_X ▸ hR
  have hR₀V : localizationAt c.A (PointLtOneIdeal.pointLtOneIdeal hC P.1 c.A hA) ∈ V := hXV _ (c.sub hR₀s)
  have hcen := PointLtOneIdeal.isCenter_localizationAt_pointLtOneIdeal hC P.1 c.A hA
  have sep : ∀ R ∈ V, ∀ R' ∈ V, ∀ O' : Subalgebra Λ KV, (∀ x : KV, x ∈ O' ∨ x⁻¹ ∈ O') → Dominates O' R →
      Dominates O' R' → R = R' := by
    have h := I.FV.var.2; rw [I.FV_X] at h; exact h
  have hc : ∀ R ∈ V, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P.1 R ↔ R = localizationAt c.A (PointLtOneIdeal.pointLtOneIdeal hC P.1 c.A hA) := fun R hR =>
    ⟨fun h => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.MoveInvariantSeminorm.center_unique hC sep P.1 hR hR₀V h hcen, fun h => h ▸ hcen⟩
  obtain ⟨t, hTv, hpi⟩ := I.TvPi _ hR₀V
  have hg : ((∏ l, c.xA l ^ c.C.α l : c.A) : KV) ∈ localizationAt c.A (PointLtOneIdeal.pointLtOneIdeal hC P.1 c.A hA) :=
    PointLtOneIdeal.le_localizationAt _ _ (Subtype.property _)
  have e1 := c.pi _ hR₀s
  have e2' : ∀ R ∈ V, pullback I.FV.X I.FV.π R = pullback F.X F.π R := by
    intro R hR; rw [I.FV_X, I.FV_π]; exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.pullbackPullbackEq _ _ _ _ _ _ hR
  have e2 := e2' _ hR₀V
  have hspan : spanIn (localizationAt c.A (PointLtOneIdeal.pointLtOneIdeal hC P.1 c.A hA)) {((∏ l, c.xA l ^ c.C.α l : c.A) : KV)} =
      spanIn (localizationAt c.A (PointLtOneIdeal.pointLtOneIdeal hC P.1 c.A hA)) {t ^ r₀} := by
    rw [← hpi, ← e2]; exact e1.symm
  have htr : t ^ r₀ ∈ spanIn (localizationAt c.A (PointLtOneIdeal.pointLtOneIdeal hC P.1 c.A hA))
      {((∏ l, c.xA l ^ c.C.α l : c.A) : KV)} := by
    rw [hspan]; exact Submodule.subset_span rfl
  have htr' : t ^ r₀ ∈ localizationAt c.A (PointLtOneIdeal.pointLtOneIdeal hC P.1 c.A hA) := by
    have h' : t ^ r₀ ∈ Submodule.span (localizationAt c.A (PointLtOneIdeal.pointLtOneIdeal hC P.1 c.A hA))
        ({((∏ l, c.xA l ^ c.C.α l : c.A) : KV)} : Set KV) := htr
    obtain ⟨r, hr'⟩ := Submodule.mem_span_singleton.1 h'
    rw [← hr']
    exact (localizationAt c.A _).mul_mem r.2 hg
  have ht : t ∈ localizationAt c.A (PointLtOneIdeal.pointLtOneIdeal hC P.1 c.A hA) :=
    PointLtOneIdeal.mem_localizationAt_of_pow_mem c.chart.2.2 hq hr htr'
  have huin : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V Tv P.1 = P.1.seminorm t := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ClosedUnitBall.untiltIdealNorm_eq_seminorm_of_eq_spanIn hc hR₀V hTv ht
  have hgv : P.1.seminorm ((∏ l, c.xA l ^ c.C.α l : c.A) : KV) = P.1.seminorm t ^ r₀ := by
    rw [← PointLtOneIdeal.seminorm_pow hC P.1 (hcen.1 ht)]
    refine le_antisymm ?_ ?_
    · apply PointLtOneIdeal.seminorm_le_of_mem_spanIn hC hcen htr'
      rw [← hspan]; exact Submodule.subset_span rfl
    · exact PointLtOneIdeal.seminorm_le_of_mem_spanIn hC hcen hg htr
  have hlift : P.1.seminorm ((∏ l, c.xA l ^ c.C.α l : c.A) : KV) =
      (untiltNorm Vp P.1.ξ (j' (∏ l, c.C.coord l ^ c.C.α l)) : ℝ) :=
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ChartLiftSeminorm.seminorm_eq_norm_of_isChartLift hC c (AlgHom.id Λ KV) P.1 hL _ _ (by simp only [map_prod, map_pow, c.hx])
  have hmono := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SchwarzLemma.untiltNorm_boundaryMonomial_eq_valuation Vp c.C hL.2.1 P.1.dist
  rw [huin, ← hgv, hlift]
  exact congrArg (fun x : NNReal => (x : ℝ)) hmono.symm

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence
