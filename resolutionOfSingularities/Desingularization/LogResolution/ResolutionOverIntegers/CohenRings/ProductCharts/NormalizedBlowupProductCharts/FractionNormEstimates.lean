import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.UnitBallHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.LocalSeminormOfTiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.ClosedEmbeddingDescentDefs
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocalizationAtPoint
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ValuationSubalgebras
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.ValuationCenterIntegers
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.TiltPairChartBasis
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.DoubleChartCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPointOfChartTilt
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.GaussQuotientTeichmuller
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.GaussNormWordExpansion
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.UnitBallGaussNorm

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence

universe u

namespace FractionNormProducts

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O}

theorem fractionNorm_one : fractionNorm Vp 1 = 1 := by
  have h := NormFunctionTransfer.fractionNorm_algebraMap Vp 1
  rw [map_one, map_one] at h
  exact h

theorem fractionNorm_sub_comm (a b : FractionRing O) : fractionNorm Vp (a - b) = fractionNorm Vp (b - a) := by
  rw [← TiltPointSeminorm.fractionNorm_neg (a - b), neg_sub]

theorem fractionNorm_eq_of_sub_lt {a b : FractionRing O} (h : fractionNorm Vp (a - b) < fractionNorm Vp b) : fractionNorm Vp a = fractionNorm Vp b := by
  have h1 : fractionNorm Vp a ≤ max (fractionNorm Vp (a - b)) (fractionNorm Vp b) := by
    have h' := NormFunctionTransfer.fractionNorm_add_le_max Vp (a - b) b
    rwa [sub_add_cancel] at h'
  have h2 : fractionNorm Vp b ≤ max (fractionNorm Vp (b - a)) (fractionNorm Vp a) := by
    have h' := NormFunctionTransfer.fractionNorm_add_le_max Vp (b - a) a
    rwa [sub_add_cancel] at h'
  rw [← fractionNorm_sub_comm] at h2
  apply le_antisymm
  · exact h1.trans (max_le h.le le_rfl)
  · rcases le_total (fractionNorm Vp (a - b)) (fractionNorm Vp a) with h3 | h3
    · exact h2.trans (max_le h3 le_rfl)
    · exact absurd (h2.trans (max_le le_rfl h3)) (not_le.2 h)

theorem fractionNorm_mul_sub_mul_lt {a₁ a₂ b₁ b₂ : FractionRing O} (h₁ : fractionNorm Vp (a₁ - b₁) < fractionNorm Vp b₁)
    (h₂ : fractionNorm Vp (a₂ - b₂) < fractionNorm Vp b₂) : fractionNorm Vp (a₁ * a₂ - b₁ * b₂) < fractionNorm Vp (b₁ * b₂) := by
  have e : a₁ * a₂ - b₁ * b₂ = (a₁ - b₁) * a₂ + b₁ * (a₂ - b₂) := by ring
  have ha₂ := fractionNorm_eq_of_sub_lt h₂
  have hb₁ : 0 < fractionNorm Vp b₁ := lt_of_le_of_lt bot_le h₁
  have hb₂ : 0 < fractionNorm Vp b₂ := lt_of_le_of_lt bot_le h₂
  rw [e, NormFunctionTransfer.fractionNorm_mul Vp b₁ b₂]
  refine (NormFunctionTransfer.fractionNorm_add_le_max Vp _ _).trans_lt (max_lt ?_ ?_)
  · rw [NormFunctionTransfer.fractionNorm_mul, ha₂]
    exact mul_lt_mul_of_pos_right h₁ hb₂
  · rw [NormFunctionTransfer.fractionNorm_mul]
    exact mul_lt_mul_of_pos_left h₂ hb₁

theorem fractionNorm_one_sub_one_lt : fractionNorm Vp ((1 : FractionRing O) - 1) < fractionNorm Vp 1 := by
  rw [sub_self, fractionNorm_one, (NormFunctionTransfer.fractionNorm_eq_zero_iff Vp 0).2 rfl]
  exact one_pos

theorem fractionNorm_pow_sub_pow_lt {a b : FractionRing O} (h : fractionNorm Vp (a - b) < fractionNorm Vp b) (n : ℕ) :
    fractionNorm Vp (a ^ n - b ^ n) < fractionNorm Vp (b ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact fractionNorm_one_sub_one_lt
  | succ n ih => rw [pow_succ, pow_succ]; exact fractionNorm_mul_sub_mul_lt ih h

theorem fractionNorm_prod_sub_prod_lt {ι : Type*} (s : Finset ι) (a b : ι → FractionRing O)
    (h : ∀ i ∈ s, fractionNorm Vp (a i - b i) < fractionNorm Vp (b i)) :
    fractionNorm Vp (∏ i ∈ s, a i - ∏ i ∈ s, b i) < fractionNorm Vp (∏ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact fractionNorm_one_sub_one_lt
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact fractionNorm_mul_sub_mul_lt (h i (Finset.mem_insert_self i s)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

section
variable {kb Kb K : Type u} [Field kb] [Field Kb] [Algebra kb Kb] [Field K] [Algebra kb K]

theorem coe_comapHom (ib : Kb →ₐ[kb] K) (R' : Subalgebra kb K) (f : R'.comap ib) :
    ((comapInclusion ib R' f : R') : K) = ib (f : Kb) := rfl

theorem map_mem_boundaryMonoid (ib : Kb →ₐ[kb] K) (R' : Subalgebra kb K) (π : IdealSheaf kb Kb) (π' : IdealSheaf kb K) (g : Kb)
    (hπ : π (R'.comap ib) = spanIn (R'.comap ib) {g}) (hπ' : π' R' = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spanIn R' {ib g}) {f : Kb}
    (hf : f ∈ boundaryMonoid π (R'.comap ib)) : ib f ∈ boundaryMonoid π' R' := by
  obtain ⟨hfR, hf0, hrad⟩ := hf
  have hg : g ∈ π (R'.comap ib) := by rw [hπ]; exact Submodule.subset_span rfl
  obtain ⟨hgR, n, hn⟩ := hrad hg
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hn
  refine ⟨hfR, (map_ne_zero ib).2 hf0, fun y hy => ?_⟩
  rw [hπ'] at hy
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hy
  have hgR' : ib g ∈ R' := hgR
  refine ⟨by rw [Subalgebra.smul_def]; exact R'.mul_mem t.2 hgR', n, ?_⟩
  refine Submodule.mem_span_singleton.2 ⟨t ^ n * ⟨ib r, r.2⟩, ?_⟩
  rw [smul_pow, ← map_pow, ← hr, Subalgebra.smul_def, Subalgebra.smul_def, Subalgebra.smul_def]
  simp only [Subalgebra.coe_mul, SubmonoidClass.coe_pow]
  simp only [smul_eq_mul, map_mul]; ring

theorem map_mem_boundaryIdeal (ib : Kb →ₐ[kb] K) (R' : Subalgebra kb K) (π : IdealSheaf kb Kb) (π' : IdealSheaf kb K) (g : Kb)
    (hπ : π (R'.comap ib) = spanIn (R'.comap ib) {g}) (hπ' : π' R' = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spanIn R' {ib g}) {f : Kb}
    (hf : f ∈ π (R'.comap ib)) : ib f ∈ π' R' := by
  rw [hπ] at hf
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hf
  rw [hπ']
  exact Submodule.mem_span_singleton.2 ⟨⟨ib r, r.2⟩, by simp [Subalgebra.smul_def]⟩

theorem isUnitBallPoint_comp_comapHom (ib : Kb →ₐ[kb] K) (R' : Subalgebra kb K) (π : IdealSheaf kb Kb) (π' : IdealSheaf kb K) (g : Kb)
    (hπ : π (R'.comap ib) = spanIn (R'.comap ib) {g}) (hπ' : π' R' = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spanIn R' {ib g})
    (hgR : g ∈ R'.comap ib)
    (z : TiltPoint Vp kb K) (τ : TiltPoint Vp kb Kb) (hres : TiltPointRestriction.IsRestriction ib z τ) (ψ : R' →+* FractionRing O)
    (hψ : IsUnitBallPoint Vp π' R' z ψ) : IsUnitBallPoint Vp π (R'.comap ib) τ (ψ.comp (comapInclusion ib R')) := by
  obtain ⟨hR, ϖ, hϖ, hb1, hb2, hcl, hmono⟩ := hψ
  have hRb : R'.comap ib ≤ τ.R := fun x hx => by
    rw [hres.1]; exact hR hx
  have key : ∀ f : R'.comap ib, τ.η (Subalgebra.inclusion hRb f) =
      z.η (Subalgebra.inclusion hR (comapInclusion ib R' f)) := fun f => hres.2 _ _ _
  refine ⟨hRb, ϖ, hϖ, fun f hf => ?_, fun f hf => hb2 (comapInclusion ib R' f) (map_mem_boundaryIdeal ib R' π π' g hπ hπ' hf),
    fun f => ?_, fun f hf => ?_⟩
  · have hfR : f ∈ R'.comap ib := by
      rw [hπ] at hf
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hf
      rw [Subalgebra.smul_def]; exact mul_mem r.2 hgR
    have h1 := hb1 _ (map_mem_boundaryIdeal ib R' π π' g hπ hπ' hf)
    have hfz : ib f ∈ z.R := hR hfR
    rw [TiltPointSeminorm.seminorm_eq_fractionNorm_residueMap hfz] at h1
    have e : τ.η ⟨f, hRb hfR⟩ = z.η ⟨ib f, hfz⟩ := key ⟨f, hfR⟩
    rw [TiltPointSeminorm.seminorm_eq_fractionNorm_residueMap (hRb hfR), e]; exact h1
  · rw [RingHom.comp_apply, key]
    exact hcl _
  · rw [RingHom.comp_apply, key, TiltPointSeminorm.seminorm_eq_fractionNorm_residueMap (hRb f.2)]
    have h1 := hmono (comapInclusion ib R' f) (map_mem_boundaryMonoid ib R' π π' g hπ hπ' hf)
    rw [TiltPointSeminorm.seminorm_eq_fractionNorm_residueMap (hR (comapInclusion ib R' f).2)] at h1
    have e : τ.η ⟨(f : Kb), hRb f.2⟩ = z.η ⟨ib (f : Kb), hR (comapInclusion ib R' f).2⟩ := key f
    rw [e]; exact h1

end

end FractionNormProducts

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.UnitBallGaussNorm
