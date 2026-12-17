import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.GeometricCenterConstantCoeff
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ProductChartLift Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GaussNormEqSupOpenMoves
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GaussNormEqSupOpenMoves (le_localizationAt coe_ne_zero_of_not_mem mem_localizationAt)

universe u

namespace GeometricCenterFiber

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O}
  {kb : Type u} [Field kb]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.GeometricCenterFiber.sub_mem_of_sub_mem_on_productChart {Kb K : Type u} [Field Kb] [Algebra kb Kb] [Field K] [Algebra kb K] {N : ℕ}
    (ib : Kb →ₐ[kb] K) (β : Fin N → K) (Rb : Subalgebra kb Kb) (h : K) (A' : Subalgebra kb K)
    (hA' : A' = productChart ib β Rb h) (P0 : MvPolynomial (Fin N) Kb) (hP0c : ∀ d, P0.coeff d ∈ Rb)
    (hP0 : MvPolynomial.aeval β (MvPolynomial.map ib.toRingHom P0) = h)
    (φ₁ φ₂ : A' →+* O) (I : Ideal O)
    (hres : ∀ y (_ : y ∈ Rb) (hy' : ib y ∈ A'), φ₁ ⟨ib y, hy'⟩ - φ₂ ⟨ib y, hy'⟩ ∈ I)
    (hβ₁ : ∀ b (hb : β b ∈ A'), φ₁ ⟨β b, hb⟩ = 0) (hβ₂ : ∀ b (hb : β b ∈ A'), φ₂ ⟨β b, hb⟩ = 0) :
    ∀ x : A', φ₁ x - φ₂ x ∈ I := by
  classical
  subst hA'
  let q := Ideal.Quotient.mk I
  have key : ∀ x, q (φ₁ x) = q (φ₂ x) → φ₁ x - φ₂ x ∈ I := fun x hx => Ideal.Quotient.eq.1 hx
  have key' : ∀ x, φ₁ x - φ₂ x ∈ I → q (φ₁ x) = q (φ₂ x) := fun x hx => Ideal.Quotient.eq.2 hx
  have hS₁ : Algebra.adjoin kb ((ib '' (Rb : Set Kb)) ∪ Set.range β) ≤ productChart ib β Rb h :=
    Algebra.adjoin_mono Set.subset_union_left
  have hk : ∀ c : kb, q (φ₁ (algebraMap kb _ c)) = q (φ₂ (algebraMap kb _ c)) := fun c => by
    have hc : ib (algebraMap kb Kb c) ∈ productChart ib β Rb h := by
      rw [ib.commutes]; exact Subalgebra.algebraMap_mem _ c
    rw [show algebraMap kb (productChart ib β Rb h) c = ⟨_, hc⟩ from Subtype.ext (ib.commutes c).symm]
    exact key' _ (hres _ (Rb.algebraMap_mem c) _)
  have step1 : ∀ y (hy : y ∈ Algebra.adjoin kb ((ib '' (Rb : Set Kb)) ∪ Set.range β)),
      q (φ₁ ⟨y, hS₁ hy⟩) = q (φ₂ ⟨y, hS₁ hy⟩) := by
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with ⟨y, hy, rfl⟩ | ⟨b, rfl⟩
      · exact key' _ (hres y hy _)
      · rw [hβ₁, hβ₂]
    | algebraMap c =>
      have e : (⟨algebraMap kb K c, hS₁ (Subalgebra.algebraMap_mem _ c)⟩ : productChart ib β Rb h) =
          algebraMap kb _ c := rfl
      rw [e, hk]
    | add x y hx hy ihx ihy =>
      have e : (⟨x + y, hS₁ (add_mem hx hy)⟩ : productChart ib β Rb h) = ⟨x, hS₁ hx⟩ + ⟨y, hS₁ hy⟩ := rfl
      rw [e, map_add, map_add, map_add, map_add, ihx, ihy]
    | mul x y hx hy ihx ihy =>
      have e : (⟨x * y, hS₁ (mul_mem hx hy)⟩ : productChart ib β Rb h) = ⟨x, hS₁ hx⟩ * ⟨y, hS₁ hy⟩ := rfl
      rw [e, map_mul, map_mul, map_mul, map_mul, ihx, ihy]
  have hh : h ∈ Algebra.adjoin kb ((ib '' (Rb : Set Kb)) ∪ Set.range β) := by
    rw [← hP0, MvPolynomial.aeval_def, MvPolynomial.eval₂_map, MvPolynomial.eval₂_eq]
    refine Subalgebra.sum_mem _ fun d _ => ?_
    refine Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inl ⟨_, hP0c d, rfl⟩)) ?_
    refine Subalgebra.prod_mem _ fun b _ => ?_
    exact Subalgebra.pow_mem _ (Algebra.subset_adjoin (Or.inr ⟨b, rfl⟩) :
      β b ∈ Algebra.adjoin kb ((ib '' (Rb : Set Kb)) ∪ Set.range β)) _
  intro x
  apply key
  obtain ⟨x, hx⟩ := x
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | hx
    · exact step1 x (Algebra.subset_adjoin hx)
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      by_cases h0 : h = 0
      · have e : (⟨h⁻¹, Algebra.subset_adjoin (Or.inr rfl)⟩ : productChart ib β Rb h) = 0 :=
          Subtype.ext (by simp [h0])
        simp only [e, map_zero]
      · have hinv : h⁻¹ ∈ productChart ib β Rb h := Algebra.subset_adjoin (Or.inr rfl)
        have e1 : (⟨h⁻¹, hinv⟩ : productChart ib β Rb h) * ⟨h, hS₁ hh⟩ = 1 :=
          Subtype.ext (inv_mul_cancel₀ h0)
        have u1 : q (φ₁ ⟨h⁻¹, hinv⟩) * q (φ₁ ⟨h, hS₁ hh⟩) = 1 := by
          rw [← map_mul, ← map_mul, e1, map_one, map_one]
        have u2 : q (φ₂ ⟨h⁻¹, hinv⟩) * q (φ₂ ⟨h, hS₁ hh⟩) = 1 := by
          rw [← map_mul, ← map_mul, e1, map_one, map_one]
        have s := step1 h hh
        calc q (φ₁ ⟨h⁻¹, hinv⟩) = q (φ₁ ⟨h⁻¹, hinv⟩) * (q (φ₂ ⟨h⁻¹, hinv⟩) * q (φ₂ ⟨h, hS₁ hh⟩)) := by
              rw [u2, mul_one]
          _ = (q (φ₁ ⟨h⁻¹, hinv⟩) * q (φ₁ ⟨h, hS₁ hh⟩)) * q (φ₂ ⟨h⁻¹, hinv⟩) := by rw [s]; ring
          _ = q (φ₂ ⟨h⁻¹, hinv⟩) := by rw [u1, one_mul]
  | algebraMap c =>
    have e : (⟨algebraMap kb K c, Subalgebra.algebraMap_mem _ c⟩ : productChart ib β Rb h) =
        algebraMap kb _ c := rfl
    rw [e, hk]
  | add x y hx hy ihx ihy =>
    have e : (⟨x + y, add_mem hx hy⟩ : productChart ib β Rb h) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
    rw [e, map_add, map_add, map_add, map_add, ihx, ihy]
  | mul x y hx hy ihx ihy =>
    have e : (⟨x * y, mul_mem hx hy⟩ : productChart ib β Rb h) = ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
    rw [e, map_mul, map_mul, map_mul, map_mul, ihx, ihy]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.GeometricCenterFiber.sameReductionOn_of_valuation_sub_lt_one {K : Type u} [Field K] [Algebra kb K] (A' : Subalgebra kb K) (z₁ z₂ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint Vp kb K)
    (h₁ : A' ≤ z₁.R) (h₂ : A' ≤ z₂.R) (φ₁ φ₂ : A' →+* O)
    (hη₁ : ∀ f (hf : f ∈ A') (h : f ∈ z₁.R), z₁.η ⟨f, h⟩ = algebraMap O (FractionRing O) (φ₁ ⟨f, hf⟩))
    (hη₂ : ∀ f (hf : f ∈ A') (h : f ∈ z₂.R), z₂.η ⟨f, h⟩ = algebraMap O (FractionRing O) (φ₂ ⟨f, hf⟩))
    (hres : ∀ x : A', Vp.v (φ₁ x - φ₂ x) < 1) : SameReductionOn Vp A' z₁ z₂ := by
  refine ⟨fun f hf => h₁ hf, fun f hf => h₂ hf, fun f hf => ⟨?_, ?_, ?_⟩⟩
  · unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint.seminorm
    rw [dif_pos (h₁ hf), hη₁ f hf, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.fractionNorm_algebraMap]
    exact_mod_cast Vp.le_one _
  · unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint.seminorm
    rw [dif_pos (h₂ hf), hη₂ f hf, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.fractionNorm_algebraMap]
    exact_mod_cast Vp.le_one _
  · rw [hη₁ f hf, hη₂ f hf, ← map_sub, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.fractionNorm_algebraMap]
    exact_mod_cast hres ⟨f, hf⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.GeometricCenterFiber.isCentredAt_of_eq_on_chart {Kb : Type u} [Field Kb] [Algebra kb Kb] {A R₀ : Subalgebra kb Kb} (hR₀ : R₀ ∈ spec A)
    {w w₀ : LocalSeminorm kb Kb} (hc₀ : w₀.IsCentredAt R₀) (hAw : A ≤ w.R) (hag : ∀ x ∈ A, w.v x = w₀.v x) :
    w.IsCentredAt R₀ ∧ ∀ f ∈ R₀, w.v f = w₀.v f := by
  obtain ⟨q, hq, rfl⟩ := hR₀
  have hval : ∀ f ∈ localizationAt A q, f ∈ w.R ∧ w.v f = w₀.v f := by
    intro f hf
    obtain ⟨a, b, hb, rfl⟩ := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GaussNormEqSupOpenMoves.mem_localizationAt hq).1 hf
    have hbinv : (b : Kb)⁻¹ ∈ localizationAt A q := Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)
    have hbU : IsUnitIn (localizationAt A q) (b : Kb) := ⟨Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GaussNormEqSupOpenMoves.le_localizationAt A q b.2, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GaussNormEqSupOpenMoves.coe_ne_zero_of_not_mem hb, hbinv⟩
    have hb1 : w₀.v b = 1 := IdealNormDescentAlongLocalProduct.toFun_eq_one_of_isUnitIn hc₀ hbU
    have hbw : w.v b = 1 := by rw [hag _ b.2, hb1]
    have hbwR : (b : Kb) ∈ w.R := hAw b.2
    have hbwU : IsUnitIn w.R b := by
      by_contra hn
      have := (w.supp _ hbwR).2 hn
      rw [hbw] at this
      exact one_ne_zero this
    have hdiv : (a : Kb) / b ∈ w.R := by
      rw [div_eq_mul_inv]; exact mul_mem (hAw a.2) hbwU.2.2
    refine ⟨hdiv, ?_⟩
    have m := w.mul _ hdiv _ hbwR
    have m₀ := w₀.mul _ (hc₀.1 hf) _ (hc₀.1 (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GaussNormEqSupOpenMoves.le_localizationAt A q b.2))
    rw [div_mul_cancel₀ _ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GaussNormEqSupOpenMoves.coe_ne_zero_of_not_mem hb)] at m m₀
    rw [hbw, mul_one] at m
    rw [hb1, mul_one] at m₀
    rw [← m, ← m₀]
    exact hag _ a.2
  refine ⟨⟨fun f hf => (hval f hf).1, fun f hf => ?_⟩, fun f hf => (hval f hf).2⟩
  rw [(hval f hf).2]
  exact hc₀.2 f hf

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.GeometricCenterFiber.idealNorm_eq_of_eq_on_chart {Kb : Type u} [Field Kb] [Algebra kb Kb] [FaithfulSMul kb Kb] (hPt : ValuativePointProperties kb)
    {X : PointSpace kb Kb} (hX : IsNormalVariety X) {J : IdealSheaf kb Kb} (hJ : IsCoherentIdeal X J) {A R₀ : Subalgebra kb Kb}
    (hR₀X : R₀ ∈ X) (hR₀ : R₀ ∈ spec A) {w w₀ : LocalSeminorm kb Kb} (hc₀ : w₀.IsCentredAt R₀) (hAw : A ≤ w.R)
    (hag : ∀ x ∈ A, w.v x = w₀.v x) : idealNorm X J w = idealNorm X J w₀ := by
  obtain ⟨hc, hv⟩ := isCentredAt_of_eq_on_chart hR₀ hc₀ hAw hag
  unfold idealNorm
  congr 1
  ext t
  constructor
  · rintro ⟨R, hR, hcR, f, hf, rfl⟩
    have e := hPt.cen_uniq hX hR hR₀X hcR hc
    subst e
    exact ⟨R, hR, hc₀, f, hf, hv f (ExistsDescentOfBallConstTiltIdeal.apply_subset_of_isCoherentIdeal hX hJ hR hf)⟩
  · rintro ⟨R, hR, hcR, f, hf, rfl⟩
    have e := hPt.cen_uniq hX hR hR₀X hcR hc₀
    subst e
    exact ⟨R, hR, hc, f, hf, (hv f (ExistsDescentOfBallConstTiltIdeal.apply_subset_of_isCoherentIdeal hX hJ hR hf)).symm⟩

end GeometricCenterFiber

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
