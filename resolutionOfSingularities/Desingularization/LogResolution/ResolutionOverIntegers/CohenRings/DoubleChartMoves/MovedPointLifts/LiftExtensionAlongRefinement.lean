import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.MovedPointLifts.ChartRefinement
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.UnitBallSubalgebra
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.LiftMonomialNorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.WittChartLifts
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.TaylorLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ChartExtension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.GradedChartCover.ChartToQuotientPrimality
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.TeichmullerCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.GaussNormProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.WittVectorAdicComplete
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators end Desingularization.LogResolution.ExistenceOfResolution.Denominators
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators.ChartLiftEstimates end Desingularization.LogResolution.ExistenceOfResolution.Denominators.ChartLiftEstimates
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity


namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity NNReal

universe u

namespace CenterIdeal

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.CenterIdeal.le_localizationAt (A : Subalgebra k K) (q : Ideal A) : A ≤ localizationAt A q := fun _ hx =>
  Algebra.subset_adjoin (Or.inl hx)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.CenterIdeal.inv_mem_localizationAt_of_not_mem (A : Subalgebra k K) (q : Ideal A) {b : A} (hb : b ∉ q) : (b : K)⁻¹ ∈ localizationAt A q :=
  Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.CenterIdeal.inv_coe_mem_of_isUnit {B : Subalgebra k K} {x : B} (hx : IsUnit x) : (x : K)⁻¹ ∈ B := by
  obtain ⟨u, rfl⟩ := hx
  have h : ((u : B) : K) * ((↑u⁻¹ : B) : K) = 1 := by
    exact congrArg Subtype.val u.mul_inv
  rw [inv_eq_of_mul_eq_one_right h]
  exact (↑u⁻¹ : B).2

variable {B : Subalgebra k K} [IsLocalRing B]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.CenterIdeal.centerIdeal {A : Subalgebra k K} (h : A ≤ B) : Ideal A :=
  (IsLocalRing.maximalIdeal B).comap (Subalgebra.inclusion h)

instance _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.CenterIdeal.instIsPrimeCenterIdeal {A : Subalgebra k K} (h : A ≤ B) : (centerIdeal h).IsPrime := Ideal.comap_isPrime _ _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.CenterIdeal.not_mem_centerIdeal_iff_isUnit {A : Subalgebra k K} (h : A ≤ B) (a : A) :
    a ∉ centerIdeal h ↔ IsUnit (⟨(a : K), h a.2⟩ : B) := by
  unfold centerIdeal
  rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.CenterIdeal.localizationAt_centerIdeal_le {A : Subalgebra k K} (h : A ≤ B) : localizationAt A (centerIdeal h) ≤ B := by
  apply Algebra.adjoin_le
  rintro x (hx | ⟨b, hb, rfl⟩)
  · exact h hx
  · exact inv_coe_mem_of_isUnit ((not_mem_centerIdeal_iff_isUnit h b).1 hb)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.CenterIdeal.localizationAt_centerIdeal_eq_of_isUnit {A₁ A₂ : Subalgebra k K} (h₁ : A₁ ≤ B) (h₂ : A₂ ≤ B) (h12 : A₁ ≤ A₂) {F : K} (hF : F ∈ A₁)
    (hFu : IsUnit (⟨F, h₁ hF⟩ : B)) (hden : ∀ x ∈ A₂, ∃ a ∈ A₁, ∃ m : ℕ, x * F ^ m = a) :
    localizationAt A₁ (centerIdeal h₁) = localizationAt A₂ (centerIdeal h₂) := by
  have hF0 : F ≠ 0 := fun h0 => hFu.ne_zero (Subtype.ext h0)
  apply le_antisymm
  · apply Algebra.adjoin_le
    rintro x (hx | ⟨b, hb, rfl⟩)
    · exact le_localizationAt _ _ (h12 hx)
    · exact inv_mem_localizationAt_of_not_mem A₂ (centerIdeal h₂) (b := ⟨b, h12 b.2⟩) ((not_mem_centerIdeal_iff_isUnit h₂ _).2 ((not_mem_centerIdeal_iff_isUnit h₁ b).1 hb))
  · have hFi : F⁻¹ ∈ localizationAt A₁ (centerIdeal h₁) :=
      inv_mem_localizationAt_of_not_mem A₁ (centerIdeal h₁) (b := ⟨F, hF⟩) ((not_mem_centerIdeal_iff_isUnit h₁ _).2 hFu)
    apply Algebra.adjoin_le
    rintro x (hx | ⟨b, hb, rfl⟩)
    · obtain ⟨a, ha, m, e⟩ := hden x hx
      have hx' : x = a * F⁻¹ ^ m := by
        rw [← e, mul_assoc, ← mul_pow, mul_inv_cancel₀ hF0, one_pow, mul_one]
      rw [hx']
      exact mul_mem (le_localizationAt _ _ ha) (pow_mem hFi m)
    · obtain ⟨a, ha, m, e⟩ := hden b b.2
      have hu : IsUnit (⟨a, h₁ ha⟩ : B) := by
        have : (⟨a, h₁ ha⟩ : B) = ⟨(b : K), h₂ b.2⟩ * ⟨F, h₁ hF⟩ ^ m := Subtype.ext (by
          show a = (b : K) * F ^ m
          exact e.symm)
        rw [this]
        exact ((not_mem_centerIdeal_iff_isUnit h₂ b).1 hb).mul (hFu.pow m)
      have hai : a⁻¹ ∈ localizationAt A₁ (centerIdeal h₁) := inv_mem_localizationAt_of_not_mem A₁ (centerIdeal h₁) (b := ⟨a, ha⟩) ((not_mem_centerIdeal_iff_isUnit h₁ _).2 hu)
      have hb' : (b : K)⁻¹ = F ^ m * a⁻¹ := by
        rw [← e, mul_inv, mul_left_comm, mul_inv_cancel₀ (pow_ne_zero _ hF0), mul_one]
      show (b : K)⁻¹ ∈ _
      rw [hb']
      exact mul_mem (pow_mem (le_localizationAt _ _ hF) m) hai

end CenterIdeal

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.CenterIdeal in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.liftExtendsAlongRefinement (k : Type u) [CommRing k] : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.LiftExtendsAlongRefinement k := by
  intro K K' _ _ _ _ p _ π U O _ _ _ Vp mt t ι' c₁ c'' ι e fA fS hR hf hσ hden P j τ hL hfu
  have hCy : UntiltFieldIsValued Vp := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.untiltFieldIsValued Vp
  obtain ⟨-, -, -, -, -, -, -, -, -, hunit, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp P.ξ P.dist
  have h1B : c₁.A ≤ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ChartLiftSeminorm.unitBallSubalgebra hCy P ι' := fun a ha => hL.1 a ha
  set F : K := (fA : K) with hFdef
  have hF1 : P.seminorm (ι' F) = 1 := by
    rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ChartLiftSeminorm.seminorm_eq_norm_of_isChartLift hCy c₁ ι' P hL fA fS hf, hunit _ hfu, NNReal.coe_one]
  have hFB : F ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ChartLiftSeminorm.unitBallSubalgebra hCy P ι' := h1B fA.2
  have hF0 : F ≠ 0 := by
    intro h0
    rw [h0, map_zero, (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ChartLiftSeminorm.seminorm_eq_zero_iff_not_isUnitIn hCy P (zero_mem _)).2 (fun hu => hu.2.1 rfl)] at hF1
    exact zero_ne_one hF1
  have hFi : F⁻¹ ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ChartLiftSeminorm.unitBallSubalgebra hCy P ι' := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ChartLiftSeminorm.inv_mem_of_seminorm_eq_one hCy P ι' hFB hF1
  have hFu : IsUnit (⟨F, hFB⟩ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ChartLiftSeminorm.unitBallSubalgebra hCy P ι') :=
    IsUnit.of_mul_eq_one (⟨F⁻¹, hFi⟩ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ChartLiftSeminorm.unitBallSubalgebra hCy P ι') (Subtype.ext (mul_inv_cancel₀ hF0))
  have h12 : c₁.A ≤ c''.A := by
    intro x hx
    obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (c₁.fch.ι ⟨x, hx⟩)
    obtain ⟨a'', h1, -⟩ := hσ _ s hs
    exact (show (a'' : K) = x from h1) ▸ a''.2
  have h2B : c''.A ≤ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ChartLiftSeminorm.unitBallSubalgebra hCy P ι' := by
    intro x hx
    obtain ⟨a, m, e'⟩ := hden x hx
    have hx' : x = (a : K) * F⁻¹ ^ m := by
      rw [← e', mul_assoc, ← mul_pow, mul_inv_cancel₀ hF0, one_pow, mul_one]
    rw [hx']
    exact mul_mem (h1B a.2) (pow_mem hFi m)
  have hn₁ : P.seminorm (ι' (((∏ m, c₁.xA m ^ c₁.C.α m : c₁.A)) : K)) = (Vp.v (∏ m, τ m ^ c₁.C.α m) : ℝ) := by
    rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ChartLiftSeminorm.seminorm_eq_norm_of_isChartLift hCy c₁ ι' P hL _ _ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.UntiltChartLift.toQuotient_prod_coordinate_pow_exponent c₁).symm, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.UntiltChartLift.untiltNorm_map_prod_coord_pow_exponent Vp c₁.C P.dist j τ
      (fun i hi => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.UntiltChartLift.untiltNorm_lift_coord Vp hL.2.1 P.dist i hi)]
  have hq := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.CenterIdeal.localizationAt_centerIdeal_eq_of_isUnit h1B h2B h12 fA.2 hFu (fun x hx => by obtain ⟨a, m, e'⟩ := hden x hx; exact ⟨_, a.2, m, e'⟩)
  have hR1 : localizationAt c₁.A (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.CenterIdeal.centerIdeal h1B) ∈ spec c₁.A := ⟨_, inferInstance, rfl⟩
  have hR2 : localizationAt c₁.A (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.CenterIdeal.centerIdeal h1B) ∈ spec c''.A := ⟨Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.CenterIdeal.centerIdeal h2B, inferInstance, hq⟩
  have hRB := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.CenterIdeal.localizationAt_centerIdeal_le h1B
  have hpi := (c₁.pi _ hR1).symm.trans (c''.pi _ hR2)
  have hdiv : ∀ {y z : K}, y ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ChartLiftSeminorm.unitBallSubalgebra hCy P ι' → z ∈ spanIn (localizationAt c₁.A (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.CenterIdeal.centerIdeal h1B)) {y} →
      P.seminorm (ι' z) ≤ P.seminorm (ι' y) := by
    intro y z hy hz
    have hz' : z ∈ Submodule.span (localizationAt c₁.A (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.CenterIdeal.centerIdeal h1B)) ({y} : Set K) := hz
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hz'
    rw [Subalgebra.smul_def, smul_eq_mul, map_mul, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ChartLiftSeminorm.seminorm_mul hCy P (hRB r.2).1 hy.1]
    exact mul_le_of_le_one_left (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ChartLiftSeminorm.seminorm_nonneg P _) (hRB r.2).2
  have hmem : ∀ {R : Subalgebra k K} (y : K), y ∈ spanIn R {y} := fun y => Submodule.subset_span rfl
  have heq := le_antisymm (hdiv (h1B (∏ m, c₁.xA m ^ c₁.C.α m).2) (by rw [hpi]; exact hmem _))
    (hdiv (h2B (∏ m, c''.xA m ^ c''.C.α m).2) (by rw [← hpi]; exact hmem _))
  rw [hn₁] at heq
  have : IsDomain (UntiltRing Vp P.ξ) := (hCy P.ξ P.dist).2.1
  let g1 : c''.A →+* P.R :=
    (ι'.toRingHom.comp c''.A.val.toRingHom).codRestrict P.R (fun a => (h2B a.2).1)
  let G : c''.A →+* UntiltField Vp P.ξ := P.η.comp g1
  have hGn : ∀ a : c''.A, (untiltFieldNorm Vp P.ξ (G a) : ℝ) = P.seminorm (ι' a) := fun a => (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ChartLiftSeminorm.seminorm_def P (h2B a.2).1).symm
  have hGv : ∀ a, ∃ y : UntiltRing Vp P.ξ, algebraMap (UntiltRing Vp P.ξ) (UntiltField Vp P.ξ) y = G a := by
    intro a
    refine ((hCy P.ξ P.dist).2.2.2.2.2.2 (G a)).1 ?_
    have h := (h2B a.2).2
    rw [← hGn] at h
    exact_mod_cast h
  choose g0f hg0f using hGv
  have hinj : Function.Injective (algebraMap (UntiltRing Vp P.ξ) (UntiltField Vp P.ξ)) := IsFractionRing.injective _ _
  let g0 : c''.A →+* UntiltRing Vp P.ξ :=
    { toFun := g0f
      map_one' := hinj (by simp only [map_one, hg0f])
      map_mul' := fun x y => hinj (by simp only [map_mul, hg0f])
      map_zero' := hinj (by simp only [map_zero, hg0f])
      map_add' := fun x y => hinj (by simp only [map_add, hg0f]) }
  have hlt : untiltRingNorm Vp P.ξ (g0 (∏ m, c''.xA m ^ c''.C.α m)) < 1 := by
    rw [← (hCy P.ξ P.dist).2.2.2.2.2.1]
    have : (untiltFieldNorm Vp P.ξ (algebraMap (UntiltRing Vp P.ξ) (UntiltField Vp P.ξ) (g0f (∏ m, c''.xA m ^ c''.C.α m))) : ℝ) < 1 := by
      rw [hg0f, hGn, heq]; exact_mod_cast hL.2.1.2.2
    exact_mod_cast this
  have := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.AdicCompleteQuotientLift.isAdicComplete_span_of_norm_lt_one Vp P.dist _ hlt
  obtain ⟨ψ, hψ⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.AdicCompleteQuotientLift.exists_quotient_lift_of_isAdicComplete c'' _ g0 rfl
  let η₀ : c''.S →+* UntiltRing Vp P.ξ := ψ.comp (Ideal.Quotient.mk _)
  have hηι : ∀ (a : c₁.A) (s₁ : c₁.S), Ideal.Quotient.mk _ s₁ = c₁.fch.ι a → η₀ (ι s₁) = Ideal.Quotient.mk _ (j s₁) := by
    intro a s₁ hs
    apply hinj
    obtain ⟨h, hη⟩ := hL.2.2 a s₁ hs
    obtain ⟨a'', h1, h2⟩ := hσ a s₁ hs
    show algebraMap (UntiltRing Vp P.ξ) (UntiltField Vp P.ξ) (ψ (Ideal.Quotient.mk _ (ι s₁))) = _
    rw [← h2, hψ, hη]
    refine (hg0f a'').trans ?_
    show P.η _ = P.η _
    congr 1
    exact Subtype.ext (congrArg ι' h1)
  have htι : ∀ l, c''.C.coord l = ι (c₁.C.coord (e l)) := hR.1
  obtain ⟨a, w, ha, hw, hξeq⟩ := P.dist
  set ρ : ℝ≥0 := max (max (Vp.v a) (Vp.v (∏ m, τ m ^ c₁.C.α m))) (1 / 2) with hρ
  have hhalf : (0 : ℝ≥0) < ρ := lt_max_of_lt_right (by norm_num)
  obtain ⟨ϖ, hϖ⟩ := Vp.exists_val ρ hhalf (max_le (max_le (Vp.le_one _) (Vp.le_one _)) (by norm_num))
  have hϖ0 : ϖ ≠ 0 := by
    rintro rfl
    rw [map_zero] at hϖ
    exact absurd hϖ.symm (ne_of_gt hhalf)
  have hϖ1 : Vp.v ϖ < 1 := by rw [hϖ]; exact max_lt (max_lt ha hL.2.1.2.2) (by norm_num)
  have hT : ∀ x : O, Vp.v x ≤ Vp.v ϖ → WittVector.teichmuller p x ∈
      Ideal.span ({(p : WittVector p O), WittVector.teichmuller p ϖ} : Set (WittVector p O)) := fun x hx => by
    obtain ⟨c, hc⟩ := Vp.dvd_of_le x ϖ hx
    rw [hc, map_mul]; exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
  have hξJ : P.ξ ∈ Ideal.span ({(p : WittVector p O), WittVector.teichmuller p ϖ} : Set (WittVector p O)) := by
    rw [hξeq]
    exact Ideal.add_mem _ (hT a (by rw [hϖ]; exact (le_max_left _ _).trans (le_max_left _ _)))
      (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
  have hJξ := (Ideal.span_singleton_le_iff_mem _).2 hξJ
  have hT' := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FormallyEtaleTargets.formalEtaleTarget_wittVector Vp P.dist ϖ 0 hϖ0 hϖ1 (by rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FormallyEtaleTargets.span_teichmuller_zero_pair_eq]; exact hJξ)
  rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FormallyEtaleTargets.span_teichmuller_zero_pair_eq] at hT'
  obtain ⟨j'', hjη', hjt⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.formalEtaleLiftExists p c''.S c''.n c''.C.coord c''.C.fpair (WittVector p O) _ _ hT' η₀
    (fun l => j (c₁.C.coord (e l))) (fun l => by rw [htι, hηι _ _ (c₁.hx (e l)).symm])
  have hjη : ∀ s, Ideal.Quotient.mk _ (j'' s) = η₀ s := fun s => RingHom.congr_fun hjη' s
  have hjt' : ∀ m, j'' (ι (c₁.C.coord m)) = j (c₁.C.coord m) := fun m => by
    obtain ⟨l, rfl⟩ := e.surjective m
    rw [← htι, hjt]
  have hcomp : j''.comp ι = j := by
    refine Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FormalEtaleLiftUniqueness.formalEtaleLiftUnique p c₁.S c₁.n c₁.C.coord c₁.C.fpair (WittVector p O) _ _
      ⟨hT'.1, hT'.2.1, hT'.2.2.1, le_rfl, le_antisymm (iInf_le_of_le 1 (by rw [pow_one, sup_idem]))
        (le_iInf fun _ => le_sup_left)⟩ _ _ hjt' fun s₁ => ?_
    have hc : ∀ (a : c₁.A) (s : c₁.S), Ideal.Quotient.mk _ s = c₁.fch.ι a → j'' (ι s) - j s ∈ Ideal.span {P.ξ} :=
      fun a s hs => by rw [← Ideal.Quotient.eq, hjη, hηι a s hs]
    obtain ⟨a₁, sa, hsa, y, z, rfl⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ChartDomainShrinking.exists_eq_add_monomial_mul_add_definingEquation_mul c₁.fch s₁
    have hF0' : Ideal.Quotient.mk (Ideal.span {c₁.C.definingEquation p}) (c₁.C.definingEquation p) = c₁.fch.ι 0 := by
      rw [map_zero, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.mem_span_singleton_self _
    have hjF : j (c₁.C.definingEquation p) ∈ Ideal.span {P.ξ} := by
      obtain ⟨h, hη⟩ := hL.2.2 0 _ hF0'
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      apply hinj
      rw [hη, map_zero, ← map_zero P.η]
      congr 1
      exact Subtype.ext (map_zero ι')
    have hx : j'' (ι c₁.C.monomial) = j c₁.C.monomial := by simp only [StrictLogChart.monomial, map_prod, map_pow, hjt']
    obtain ⟨W, -, hW⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.CoordinatePowerUnits.exists_isUnit_prod_coord_pow_eq_teichmuller_mul hL.2.1
    have hxJ : j c₁.C.monomial ∈ Ideal.span ({(p : WittVector p O), WittVector.teichmuller p ϖ} : Set (WittVector p O)) := by
      rw [StrictLogChart.monomial, hW]
      exact Ideal.mul_mem_right _ _ (hT _ (by rw [hϖ]; exact (le_max_right _ _).trans (le_max_left _ _)))
    have e1 : (j''.comp ι) (sa + c₁.C.monomial * y + c₁.C.definingEquation p * z) - j (sa + c₁.C.monomial * y + c₁.C.definingEquation p * z) =
        (j'' (ι sa) - j sa) + j c₁.C.monomial * (j'' (ι y) - j y) +
          ((j'' (ι (c₁.C.definingEquation p)) - j (c₁.C.definingEquation p)) * j'' (ι z) + j (c₁.C.definingEquation p) * (j'' (ι z) - j z)) := by
      simp only [RingHom.comp_apply, map_add, map_mul, hx]; ring
    rw [e1]
    exact Ideal.add_mem _ (Ideal.add_mem _ (hJξ (hc a₁ sa hsa)) (Ideal.mul_mem_right _ _ hxJ))
      (Ideal.add_mem _ (Ideal.mul_mem_right _ _ (hJξ (hc 0 _ hF0'))) (Ideal.mul_mem_right _ _ (hJξ hjF)))
  have hjA : ∀ (a : c''.A) (s : c''.S), Ideal.Quotient.mk _ s = c''.fch.ι a →
      algebraMap (UntiltRing Vp P.ξ) (UntiltField Vp P.ξ) (Ideal.Quotient.mk _ (j'' s)) = G a := fun a s hs => by
    rw [hjη]
    show algebraMap (UntiltRing Vp P.ξ) (UntiltField Vp P.ξ) (ψ (Ideal.Quotient.mk _ s)) = _
    rw [hs, hψ]; exact hg0f a
  have hn₂ : P.seminorm (ι' (((∏ l, c''.xA l ^ c''.C.α l : c''.A)) : K)) = (Vp.v (∏ l, (τ ∘ e) l ^ c''.C.α l) : ℝ) := by
    rw [← hGn, ← hjA _ _ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.UntiltChartLift.toQuotient_prod_coordinate_pow_exponent c'').symm, (hCy P.ξ P.dist).2.2.2.2.2.1, (hCy P.ξ P.dist).1,
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.UntiltChartLift.untiltNorm_map_prod_coord_pow_exponent Vp c''.C P.dist j'' (τ ∘ e)
        (fun l hl => by rw [hjt]; exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.UntiltChartLift.untiltNorm_lift_coord Vp hL.2.1 P.dist (e l) (hR.2 l hl))]
  rw [hn₂] at heq
  have hnorm : Vp.v (∏ l, (τ ∘ e) l ^ c''.C.α l) = Vp.v (∏ m, τ m ^ c₁.C.α m) := by exact_mod_cast heq
  have hlift : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift Vp c''.C j'' (τ ∘ e) := by
    refine ⟨fun l hl => ?_, ?_, ?_⟩
    · obtain ⟨w, hw, he⟩ := hL.2.1.1 (e l) (hR.2 l hl)
      exact ⟨w, hw, by rw [hjt]; exact he⟩
    · intro h0
      apply hL.2.1.2.1
      apply Vp.eq_zero
      rw [← hnorm, h0, map_zero]
    · rw [hnorm]; exact hL.2.1.2.2
  exact ⟨j'', ⟨fun a ha => h2B ha, hlift, fun a s hs => ⟨(h2B a.2).1, hjA a s hs⟩⟩, hcomp, hnorm⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition
