import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.HomogeneousDecompositionGrading
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.TranslationToPowerSeries
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.TiltPointOverBoundaryTube
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.BoundaryNormOnModel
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

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

universe u

namespace TorusGaussPoint

namespace TorusGaussPoint

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {jj : ℕ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusGaussPoint.TorusGaussPoint.mul_mem_iSup_piece (G : TorusGrading k K jj) {x y : K} (hx : x ∈ ⨆ l, G.pc l) (hy : y ∈ ⨆ l, G.pc l) :
    x * y ∈ ⨆ l, G.pc l := by
  obtain ⟨s, c, hc⟩ := exists_isHomogeneousDecomposition_of_mem_iSup G hx
  obtain ⟨t, d, hd⟩ := exists_isHomogeneousDecomposition_of_mem_iSup G hy
  exact mem_iSup_of_isHomogeneousDecomposition G (isHomogeneousDecomposition_mul G hc hd)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusGaussPoint.TorusGaussPoint.isHomogeneousDecomposition_sum (G : TorusGrading k K jj) {ι : Type*} [DecidableEq ι] (I : Finset ι) (g : ι → (Fin jj → ℤ))
    (f : ι → K) (hf : ∀ i, f i ∈ G.pc (g i)) :
    IsHomogeneousDecomposition G (∑ i ∈ I, f i) (I.image g) (fun ν => ∑ i ∈ I.filter (fun i => g i = ν), f i) := by
  refine ⟨fun ν => Submodule.sum_mem _ fun i hi => ?_, ?_⟩
  · rw [← (Finset.mem_filter.1 hi).2]; exact hf i
  · exact (Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem g hi) f).symm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusGaussPoint.TorusGaussPoint.pow_mem_piece (G : TorusGrading k K jj) {x : K} {l : Fin jj → ℤ} (hx : x ∈ G.pc l) (e : ℕ) :
    x ^ e ∈ G.pc (e • l) := by
  induction e with
  | zero => rw [pow_zero, zero_smul]; exact G.one
  | succ e ih => rw [pow_succ, succ_nsmul]; exact G.mul _ _ _ _ ih hx

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusGaussPoint.TorusGaussPoint.prod_pow_mem_piece (G : TorusGrading k K jj) {N : ℕ} (β : Fin N → K) (wβ : Fin N → (Fin jj → ℤ))
    (hβ : ∀ b, β b ∈ G.pc (wβ b)) (α : Fin N →₀ ℕ) (S : Finset (Fin N)) :
    ∏ b ∈ S, β b ^ α b ∈ G.pc (∑ b ∈ S, α b • wβ b) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty]; exact G.one
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact G.mul _ _ _ _ (pow_mem_piece G (hβ a) _) ih

end TorusGaussPoint

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ProductChartLift

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusGaussPoint.TorusGaussPoint.coeff_zero_mem_piece_of_evalVars_mem_piece {kb Kb K : Type u} [Field kb] [Field Kb] [Algebra kb Kb] [Field K] [Algebra kb K]
    {n n' N : ℕ} (Gb : TorusGrading kb Kb n) (Ga : TorusGrading kb K n') (ρ : (Fin n → ℤ) →+ (Fin n' → ℤ))
    (hρ : Function.Injective ρ) (ib : Kb →ₐ[kb] K) (hib : ∀ l f, f ∈ Gb.pc l → ib f ∈ Ga.pc (ρ l))
    (β : Fin N → K) (wβ : Fin N → (Fin n' → ℤ)) (hβ : ∀ b, β b ∈ Ga.pc (wβ b))
    (hinj : Function.Injective (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ProductChartLift.evalVars ib β)) (P : MvPolynomial (Fin N) Kb) (m : Fin n → ℤ)
    (hP : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ProductChartLift.evalVars ib β P ∈ Ga.pc (ρ m)) : P.coeff 0 ∈ Gb.pc m := by
  classical
  let wt : (Fin N →₀ ℕ) → (Fin n' → ℤ) := fun α => ∑ b ∈ α.support, α b • wβ b
  have hmon : ∀ α l c, c ∈ Gb.pc l → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ProductChartLift.evalVars ib β (MvPolynomial.monomial α c) ∈ Ga.pc (ρ l + wt α) := by
    intro α l c hc
    simp only [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ProductChartLift.evalVars, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial, Finsupp.prod]
    exact Ga.mul _ _ _ _ (hib l c hc) (TorusGaussPoint.prod_pow_mem_piece Ga β wβ hβ α α.support)
  have hden : ∀ S : Finset (Fin N →₀ ℕ), ∃ b ∈ ⨆ l, Gb.pc l, b ≠ 0 ∧ ∀ α ∈ S, b * P.coeff α ∈ ⨆ l, Gb.pc l := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨1, Submodule.mem_iSup_of_mem 0 Gb.one, one_ne_zero, by simp⟩
    | insert a S ha ih =>
      obtain ⟨b, hb, hb0, hbS⟩ := ih
      obtain ⟨x, hx, y, hy, hy0, hxy⟩ := Gb.frac (P.coeff a)
      refine ⟨b * y, TorusGaussPoint.mul_mem_iSup_piece Gb hb hy, mul_ne_zero hb0 hy0, fun α hα => ?_⟩
      rcases Finset.mem_insert.1 hα with rfl | hα
      · rw [hxy, show b * y * (x / y) = b * x by field_simp]
        exact TorusGaussPoint.mul_mem_iSup_piece Gb hb hx
      · rw [show b * y * P.coeff α = y * (b * P.coeff α) by ring]
        exact TorusGaussPoint.mul_mem_iSup_piece Gb hy (hbS α hα)
  obtain ⟨b, hb, hb0, hbP⟩ := hden P.support
  have hbP' : ∀ α, b * P.coeff α ∈ ⨆ l, Gb.pc l := fun α => by
    by_cases h : α ∈ P.support
    · exact hbP α h
    · rw [MvPolynomial.notMem_support_iff.1 h, mul_zero]; exact zero_mem _
  choose t e he using fun α => TorusGaussPoint.exists_isHomogeneousDecomposition_of_mem_iSup Gb (hbP' α)
  obtain ⟨tb0, bc0, hbc0⟩ := TorusGaussPoint.exists_isHomogeneousDecomposition_of_mem_iSup Gb hb
  obtain ⟨hbc, hbcnz⟩ := TorusGaussPoint.isHomogeneousDecomposition_filter_ne_zero Gb hbc0
  set tb := tb0.filter (fun l => bc0 l ≠ 0)
  obtain ⟨l0, hl0⟩ : tb.Nonempty := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hb0; rw [hbc.2, h, Finset.sum_empty]
  set σ := P.support.sigma t
  let wg : (Σ _ : Fin N →₀ ℕ, Fin n → ℤ) → (Fin n' → ℤ) := fun q => ρ q.2 + wt q.1
  let fR : (Σ _ : Fin N →₀ ℕ, Fin n → ℤ) → K := fun q => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ProductChartLift.evalVars ib β (MvPolynomial.monomial q.1 (e q.1 q.2))
  have hR : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ProductChartLift.evalVars ib β (MvPolynomial.C b * P) = ∑ q ∈ σ, fR q := by
    conv_lhs => rw [P.as_sum, Finset.mul_sum]
    rw [map_sum, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [MvPolynomial.C_mul_monomial, (he α).2, map_sum, map_sum]
  have hDR := TorusGaussPoint.isHomogeneousDecomposition_sum Ga σ wg fR (fun q => hmon q.1 q.2 _ ((he q.1).1 q.2))
  rw [← hR] at hDR
  let wL : (Fin n → ℤ) → (Fin n' → ℤ) := fun l => ρ l + ρ m
  let fL : (Fin n → ℤ) → K := fun l => ib (bc0 l) * Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ProductChartLift.evalVars ib β P
  have hL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ProductChartLift.evalVars ib β (MvPolynomial.C b * P) = ∑ l ∈ tb, fL l := by
    rw [map_mul, ← Finset.sum_mul]
    congr 1
    rw [← map_sum]
    simp [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ProductChartLift.evalVars, hbc.2]
  have hDL := TorusGaussPoint.isHomogeneousDecomposition_sum Ga tb wL fL (fun l => by
    have := Ga.mul _ _ _ _ (hib l _ (hbc.1 l)) hP
    simpa [fL, wL] using this)
  rw [← hL] at hDL
  have hu := TorusGaussPoint.isHomogeneousDecomposition_unique Ga hDL hDR (ρ l0 + ρ m)
  rw [if_pos (Finset.mem_image_of_mem wL hl0)] at hu
  have hfL : tb.filter (fun l => wL l = ρ l0 + ρ m) = {l0} := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_singleton, wL]
    constructor
    · rintro ⟨-, h⟩; exact hρ (add_right_cancel h)
    · rintro rfl; exact ⟨hl0, rfl⟩
  rw [hfL, Finset.sum_singleton] at hu
  set Pν := ∑ q ∈ σ.filter (fun q => wg q = ρ l0 + ρ m), MvPolynomial.monomial q.1 (e q.1 q.2) with hPν
  have hRν : (if ρ l0 + ρ m ∈ σ.image wg then ∑ q ∈ σ.filter (fun q => wg q = ρ l0 + ρ m), fR q else 0) =
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ProductChartLift.evalVars ib β Pν := by
    rw [hPν, map_sum]
    split_ifs with h
    · rfl
    · rw [Finset.filter_false_of_mem]
      · simp
      · intro q hq hw; exact h (Finset.mem_image.2 ⟨q, hq, hw⟩)
  rw [hRν, show fL l0 = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ProductChartLift.evalVars ib β (MvPolynomial.C (bc0 l0) * P) by simp [fL, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ProductChartLift.evalVars]] at hu
  have hpol := hinj hu
  have hc := congrArg (MvPolynomial.coeff 0) hpol
  rw [MvPolynomial.coeff_C_mul] at hc
  have hmem : Pν.coeff 0 ∈ Gb.pc (l0 + m) := by
    rw [hPν, MvPolynomial.coeff_sum]
    refine Submodule.sum_mem _ fun q hq => ?_
    rw [MvPolynomial.coeff_monomial]
    split_ifs with h0
    · obtain ⟨-, hw⟩ := Finset.mem_filter.1 hq
      have hq2 : q.2 = l0 + m := by
        apply hρ
        have : wt q.1 = 0 := by rw [h0]; simp [wt]
        simp only [wg, this, add_zero] at hw
        rw [hw, map_add]
      rw [← hq2]; exact (he q.1).1 q.2
    · exact zero_mem _
  rw [← hc] at hmem
  have hinv := Gb.inv _ _ (hbc.1 l0)
  have := Gb.mul _ _ _ _ hinv hmem
  rwa [← mul_assoc, inv_mul_cancel₀ (hbcnz l0 hl0), one_mul, neg_add_cancel_left] at this

end TorusGaussPoint

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
