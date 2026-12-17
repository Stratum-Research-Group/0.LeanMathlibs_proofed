import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LocalDominatingModels.ValuationAlgebraicIndependence
namespace Desingularization.SemistableReduction.Cubes
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

namespace AbhyankarInequalityForAllFrames

theorem exists_mem_ring_idealNorm_eq_of_isStable (L : LocalAlgebraInputs k) (A : LocalizedFrame k) {J : Desingularization.LogRegularModels.IdealSheaf k A.K} (hJ : A.IsStable J) {w : A.Point} (hw : w ∈ A.F.tube A.space) :
    ∃ f ∈ w.R, A.idealNorm J w = w.v f ∧ 0 < w.v f := by
  obtain ⟨hwX, h1, R, hR, c⟩ := hw
  have hv := A.F.var
  obtain ⟨hsub, -, T, hTf, ⟨f0, hf0T, -⟩, hT⟩ := L.idls.at_pt (NormalizedBlowup.isOpenSubspace_self L hv) hJ.1.1 hR
  have hTR : T ⊆ R := fun t ht => hsub (by rw [hT]; exact Submodule.subset_span ht)
  obtain ⟨⟨g, hgT, hg⟩, -⟩ := L.valuation_point.norm hv hR c hTf ⟨f0, hf0T⟩ hTR hT
  have hpos := L.model.pos (L.model.self A.F).1 (NormalizedBlowup.isOpenSubspace_self L hv) hJ.1.1 hJ.1.2.2 ⟨hwX, h1, R, hR, c⟩
  exact ⟨g, c.1 (hTR hgT), hg, hg ▸ hpos⟩

theorem toFun_inv {K : Type u} [Field K] [Algebra k K] (w : Desingularization.LogRegularModels.SeminormPoint k K) {f : K} (hf : f ∈ w.R) (hp : 0 < w.v f) :
    w.v f⁻¹ = (w.v f)⁻¹ := by
  have hu : Desingularization.LogRegularModels.IsUnitIn w.R f := by
    by_contra h; exact hp.ne' ((w.supp f hf).2 h)
  have e := w.mul f hf f⁻¹ hu.2.2
  rw [mul_inv_cancel₀ hu.2.1, w.one] at e
  exact eq_inv_of_mul_eq_one_right e.symm

theorem trdeg_eq_effectiveDim_add_rank (L : LocalAlgebraInputs k) (A : LocalizedFrame k) : Algebra.trdeg k A.K = ((A.effectiveDim + A.rank : ℕ) : Cardinal) := by
  have h11 := (L.trdegResidueEqEffPlusRank A.K A.K A.j A.F A.F.G ⊤ (Subalgebra.topEquiv : (⊤ : Subalgebra k A.K) ≃ₐ[k] A.K).toAlgHom
    (NormalizedBlowup.top_mem_variety L A.F) (Subalgebra.topEquiv : (⊤ : Subalgebra k A.K) ≃ₐ[k] A.K).surjective
    (fun l x hx => ⟨⟨x, Algebra.mem_top⟩, hx, rfl⟩)).2
  obtain ⟨lc⟩ := NormalizedBlowup.isLogRegular_boundaryIdeal_top L A.F
  have hfin : A.F.G.effectiveDim < Cardinal.aleph0 := by
    have h2 := lc.dim
    rw [h11] at h2
    have h3 : A.F.G.effectiveDim + (A.F.G.torusRank : Cardinal) < Cardinal.aleph0 := h2 ▸ Cardinal.natCast_lt_aleph0
    exact lt_of_le_of_lt le_self_add h3
  rw [h11, LocalizedFrame.effectiveDim, LocalizedFrame.rank, Nat.cast_add, Cardinal.cast_toNat_of_lt_aleph0 hfin]

end AbhyankarInequalityForAllFrames

open Desingularization.SemistableReduction.Cubes.AbhyankarInequalityForAllFrames in
theorem abhyankarInequalityForAllFrames_of_localAlgebraInputs (L : LocalAlgebraInputs k) (_C : NormCalculus k) : AbhyankarInequalityForAllFrames k := by
  intro A w hw r a b hab hli
  choose f hfR hf hfpos using fun l => exists_mem_ring_idealNorm_eq_of_isStable L A (hab l).1 hw.1
  choose g hgR hg hgpos using fun l => exists_mem_ring_idealNorm_eq_of_isStable L A (hab l).2 hw.1
  let u : Fin r → w.Rˣ := fun l => unitOfValuationPos w (hfR l) (hfpos l) * (unitOfValuationPos w (hgR l) (hgpos l))⁻¹
  have hu : ∀ l, ((u l : w.R) : A.K) = f l * (g l)⁻¹ := fun l => rfl
  have hlog : ∀ l, Real.log ((valuation w (u l : w.R) : NNReal) : ℝ) = A.logNorm (a l) w - A.logNorm (b l) w := fun l => by
    have hgi : (g l)⁻¹ ∈ w.R := ((unitOfValuationPos w (hgR l) (hgpos l))⁻¹ : w.Rˣ).1.2
    rw [coe_valuation_apply, hu, w.mul _ (hfR l) _ hgi, toFun_inv w (hgR l) (hgpos l),
      Real.log_mul (hfpos l).ne' (inv_pos.2 (hgpos l)).ne', Real.log_inv, LocalizedFrame.logNorm, LocalizedFrame.logNorm, hf l, hg l]
    ring
  have hli' : LinearIndependent ℚ (fun l => Real.log ((valuation w (u l : w.R) : NNReal) : ℝ)) := by
    simpa only [hlog] using hli
  have hind := algebraicIndependent_of_linearIndependent_log_valuation (valuation w) r u (valuation_algebraMap w) hli'
  have hK : AlgebraicIndependent k (fun l => ((u l : w.R) : A.K)) := hind.map' (f := w.R.val) Subtype.val_injective
  have hle := hK.lift_cardinalMk_le_trdeg
  rw [trdeg_eq_effectiveDim_add_rank L A, Cardinal.mk_fin, Cardinal.lift_natCast, Cardinal.lift_natCast] at hle
  exact_mod_cast hle

end Desingularization.SemistableReduction.Cubes
