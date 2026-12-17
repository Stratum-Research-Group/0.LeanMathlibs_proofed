import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.PDegree
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.LogValuationIndependence
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

namespace RankLEForAll

theorem exists_mem_support_idealNorm_eq_of_isStable (L : CommutativeAlgebraHypotheses k) (A : LocalizedFrame k) {J : IdealSheaf k A.K} (hJ : A.IsStable J) {w : A.Point} (hw : w ∈ A.F.tube A.space) :
    ∃ f ∈ w.R, A.idealNorm J w = w.v f ∧ 0 < w.v f := by
  obtain ⟨hwX, h1, R, hR, c⟩ := hw
  have hv := A.F.var
  obtain ⟨hsub, -, T, hTf, ⟨f0, hf0T, -⟩, hT⟩ := L.idls.at_pt (PrincipalLocus.isOpenIn_self L hv) hJ.1.1 hR
  have hTR : T ⊆ R := fun t ht => hsub (by rw [hT]; exact Submodule.subset_span ht)
  obtain ⟨⟨g, hgT, hg⟩, -⟩ := L.valuation_point.norm hv hR c hTf ⟨f0, hf0T⟩ hTR hT
  have hpos := L.model.pos (L.model.self A.F).1 (PrincipalLocus.isOpenIn_self L hv) hJ.1.1 hJ.1.2.2 ⟨hwX, h1, R, hR, c⟩
  exact ⟨g, c.1 (hTR hgT), hg, hg ▸ hpos⟩

theorem toFun_inv_of_pos {K : Type u} [Field K] [Algebra k K] (w : SeminormPoint k K) {f : K} (hf : f ∈ w.R) (hp : 0 < w.v f) :
    w.v f⁻¹ = (w.v f)⁻¹ := by
  have hu : IsUnitIn w.R f := by
    by_contra h; exact hp.ne' ((w.supp f hf).2 h)
  have e := w.mul f hf f⁻¹ hu.2.2
  rw [mul_inv_cancel₀ hu.2.1, w.one] at e
  exact eq_inv_of_mul_eq_one_right e.symm

theorem trdeg_eq_effectiveDim_add_rank (L : CommutativeAlgebraHypotheses k) (A : LocalizedFrame k) : Algebra.trdeg k A.K = ((A.effectiveDim + A.rank : ℕ) : Cardinal) := by
  have h11 := (L.residueGradingTrdeg A.K A.K A.j A.F A.F.G ⊤ (Subalgebra.topEquiv : (⊤ : Subalgebra k A.K) ≃ₐ[k] A.K).toAlgHom
    (PrincipalLocus.top_mem_space L A.F) (Subalgebra.topEquiv : (⊤ : Subalgebra k A.K) ≃ₐ[k] A.K).surjective
    (fun l x hx => ⟨⟨x, Algebra.mem_top⟩, hx, rfl⟩)).2
  have hfin : A.F.G.effectiveDimension < Cardinal.aleph0 := by
    obtain ⟨⟨s, -, ⟨B, hB⟩, hs, -⟩, -⟩ := A.F.var
    have := Desingularization.LogResolution.FFiniteRings.PDegree.essFiniteType_of_fg_of_isFractionSubalgebra (hs B hB).1 (hs B hB).2.1
    obtain ⟨d, h2⟩ := Desingularization.LogResolution.FFiniteRings.PDegree.exists_trdeg_eq_natCast (k := k) (K := A.K)
    rw [h11] at h2
    have h3 : A.F.G.effectiveDimension + (A.F.G.rank : Cardinal) < Cardinal.aleph0 := h2 ▸ Cardinal.natCast_lt_aleph0
    exact lt_of_le_of_lt le_self_add h3
  rw [h11, LocalizedFrame.effectiveDim, LocalizedFrame.rank, Nat.cast_add, Cardinal.cast_toNat_of_lt_aleph0 hfin]

end RankLEForAll

open Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.RankLEForAll in
theorem rankLEForAll_of_orderCalculus (L : CommutativeAlgebraHypotheses k) (_C : OrderCalculus k) : RankLEForAll k := by
  intro A w hw r a b hab hli
  choose f hfR hf hfpos using fun l => exists_mem_support_idealNorm_eq_of_isStable L A (hab l).1 hw.1
  choose g hgR hg hgpos using fun l => exists_mem_support_idealNorm_eq_of_isStable L A (hab l).2 hw.1
  let u : Fin r → w.Rˣ := fun l => toUnit w (hfR l) (hfpos l) * (toUnit w (hgR l) (hgpos l))⁻¹
  have hu : ∀ l, ((u l : w.R) : A.K) = f l * (g l)⁻¹ := fun l => rfl
  have hlog : ∀ l, Real.log ((valuation w (u l : w.R) : NNReal) : ℝ) = A.logIdealNorm (a l) w - A.logIdealNorm (b l) w := fun l => by
    have hgi : (g l)⁻¹ ∈ w.R := ((toUnit w (hgR l) (hgpos l))⁻¹ : w.Rˣ).1.2
    rw [coe_valuation_apply, hu, w.mul _ (hfR l) _ hgi, toFun_inv_of_pos w (hgR l) (hgpos l),
      Real.log_mul (hfpos l).ne' (inv_pos.2 (hgpos l)).ne', Real.log_inv, LocalizedFrame.logIdealNorm, LocalizedFrame.logIdealNorm, hf l, hg l]
    ring
  have hli' : LinearIndependent ℚ (fun l => Real.log ((valuation w (u l : w.R) : NNReal) : ℝ)) := by
    simpa only [hlog] using hli
  have hind := algebraicIndependent_of_linearIndependent_log_valuation (valuation w) r u (valuation_algebraMap w) hli'
  have hK : AlgebraicIndependent k (fun l => ((u l : w.R) : A.K)) := hind.map' (f := w.R.val) Subtype.val_injective
  have hle := hK.lift_cardinalMk_le_trdeg
  rw [trdeg_eq_effectiveDim_add_rank L A, Cardinal.mk_fin, Cardinal.lift_natCast, Cardinal.lift_natCast] at hle
  exact_mod_cast hle

end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
