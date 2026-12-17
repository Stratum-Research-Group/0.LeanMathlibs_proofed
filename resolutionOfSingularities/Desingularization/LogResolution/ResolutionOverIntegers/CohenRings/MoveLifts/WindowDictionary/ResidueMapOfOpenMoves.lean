import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.OpenMovesOfEvaluation
open MvPowerSeries

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

namespace ResidueFieldGaussNorm

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity NNReal

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {kb K : Type u} [Field kb] [Field K] [Algebra kb K]

theorem residueMap_eq_of_isOpenMove_of_expansion_eq_C {A : Subalgebra kb K} {q : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.LocalPresentation kb K} {a b : TiltPoint Vp kb K}
    (h : IsOpenMove Vp A q a b) {f : K} (hf : f ∈ A) (hq : q.τ f = C f) (h1 : f ∈ a.R) (h2 : f ∈ b.R) :
    b.η ⟨f, h2⟩ = a.η ⟨f, h1⟩ := by
  classical
  obtain ⟨hA, -, hco, x, ψ, -, hψ, hev⟩ := h
  obtain ⟨c, hc1, hc2⟩ := hev f hf
  have hc : c = C (coeff 0 c) := by
    ext d
    rw [coeff_C]
    split_ifs with hd
    · rw [hd]
    · apply ExistsChartFormOfTiltPoint.inj
      have e := hc1 d (hA (hco f hf d))
      have e0 : (⟨coeff d (q.τ f), hA (hco f hf d)⟩ : a.R) = 0 :=
        Subtype.ext (by show coeff d (q.τ f) = 0; rw [hq, coeff_C, if_neg hd])
      rw [e0, map_zero] at e
      rw [← e, map_zero]
  have e := hc1 0 (hA (hco f hf 0))
  have e0 : (⟨coeff 0 (q.τ f), hA (hco f hf 0)⟩ : a.R) = ⟨f, h1⟩ :=
    Subtype.ext (by show coeff 0 (q.τ f) = f; rw [hq, coeff_C, if_pos rfl])
  rw [e0] at e
  rw [hc2 h2, hc, hψ.2.1, e]

theorem univ_sup_v_lt_one {N : ℕ} (x : Fin N → O) (hx : ∀ i, Vp.v (x i) < 1) :
    (Finset.univ.sup fun i => Vp.v (x i)) < 1 :=
  (Finset.sup_lt_iff (show (⊥ : ℝ≥0) < 1 from zero_lt_one)).2 (fun i _ => hx i)

theorem fractionNorm_lt_one_iff_of_isOpenMove {A : Subalgebra kb K} {q : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.LocalPresentation kb K} {a b : TiltPoint Vp kb K}
    (h : IsOpenMove Vp A q a b) {f : K} (hf : f ∈ A) (h1 : f ∈ a.R) (h2 : f ∈ b.R) :
    fractionNorm Vp (b.η ⟨f, h2⟩) < 1 ↔ fractionNorm Vp (a.η ⟨f, h1⟩) < 1 := by
  classical
  obtain ⟨hA, -, hco, x, ψ, hx, hψ, hev⟩ := h
  obtain ⟨c, hc1, hc2⟩ := hev f hf
  have e := hc1 0 (hA (hco f hf 0))
  have e0 : (⟨coeff 0 (q.τ f), hA (hco f hf 0)⟩ : a.R) = ⟨f, h1⟩ :=
    Subtype.ext (by show coeff 0 (q.τ f) = f; rw [coeff_zero_eq_constantCoeff_apply]; exact q.id0 f)
  rw [e0] at e
  rw [hc2 h2, e, ExistsChartFormOfTiltPoint.norm_algebraMap, ExistsChartFormOfTiltPoint.norm_algebraMap]
  have hsmall : Vp.v (ψ c - coeff 0 c) < 1 := by
    have h3 : ψ c - coeff 0 c = ψ (c - C (coeff 0 c)) := by rw [map_sub, hψ.2.1]
    rw [h3]
    refine lt_of_le_of_lt (hψ.2.2 1 _ fun d hd => ?_) (by rw [pow_one]; exact univ_sup_v_lt_one x hx)
    have hd0 : d = 0 := by
      ext i
      have := Finset.sum_eq_zero_iff.1 (Nat.lt_one_iff.1 hd) i (Finset.mem_univ i)
      simpa using this
    rw [hd0, map_sub, coeff_C, if_pos rfl, sub_self]
  constructor
  · intro hlt
    have e1 : coeff 0 c = ψ c - (ψ c - coeff 0 c) := by ring
    rw [e1]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hlt hsmall)
  · intro hlt
    have e1 : ψ c = coeff 0 c + (ψ c - coeff 0 c) := by ring
    rw [e1]
    exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hlt hsmall)

theorem center_congr {w w' : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.SeminormPoint kb K} (hR : w.R = w'.R) (hv : ∀ f, w.v f = w'.v f)
    {R : Subalgebra kb K} (h : w.HasCenterOn R) : w'.HasCenterOn R := by
  refine ⟨hR ▸ h.1, fun f hf => ?_⟩
  rw [← hv f]
  exact h.2 f hf

end ResidueFieldGaussNorm

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
