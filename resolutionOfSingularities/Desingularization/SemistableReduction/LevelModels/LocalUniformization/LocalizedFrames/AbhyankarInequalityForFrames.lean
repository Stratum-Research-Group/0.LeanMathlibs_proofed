import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.AlgebraicIndependenceOfLogValuations
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

namespace AbhyankarInequalityForAllFrames

theorem exists_mem_support_idealNorm_eq_toFun_pos (L : AlgebraicLemmas vk) (A : LocalizedFrame vk) {J : IdealSheaf vk A.K} (hJ : A.IsStableIdeal J) {w : A.Point} (hw : w ∈ A.F.tube A.variety) :
    ∃ f ∈ w.R, A.idealNorm J w = w.v f ∧ 0 < w.v f := by
  obtain ⟨hwX, h1, R, hR, c⟩ := hw
  have hv := A.F.var
  obtain ⟨hsub, -, T, hTf, ⟨f0, hf0T, -⟩, hT⟩ := L.idls.at_pt (PrincipalLocus.isOpenSubspace_self L hv) hJ.1.1 hR
  have hTR : T ⊆ R := fun t ht => hsub (by rw [hT]; exact Submodule.subset_span ht)
  obtain ⟨⟨g, hgT, hg⟩, -⟩ := L.valuation_point.norm hv hR c hTf ⟨f0, hf0T⟩ hTR hT
  have hpos := L.model.pos (L.model.self A.F).1 (PrincipalLocus.isOpenSubspace_self L hv) hJ.1.1 hJ.1.2.2 ⟨hwX, h1, R, hR, c⟩
  exact ⟨g, c.1 (hTR hgT), hg, hg ▸ hpos⟩

theorem toFun_inv {K : Type u} [Field K] [Algebra k K] (w : SeminormPoint vk K) {f : K} (hf : f ∈ w.R) (hp : 0 < w.v f) :
    w.v f⁻¹ = (w.v f)⁻¹ := by
  have hu : IsUnitIn w.R f := by
    by_contra h; exact hp.ne' ((w.supp f hf).2 h)
  have e := w.mul f hf f⁻¹ hu.2.2
  rw [mul_inv_cancel₀ hu.2.1, w.one] at e
  exact eq_inv_of_mul_eq_one_right e.symm

theorem trdeg_eq_degreeZeroTrdeg_add_rank (L : AlgebraicLemmas vk) (A : LocalizedFrame vk) : Algebra.trdeg k A.K = ((A.degreeZeroTrdeg + A.rank : ℕ) : Cardinal) := by
  have h11 := (L.trdegResidueFieldBound A.K A.K A.j A.F A.F.G ⊤ (Subalgebra.topEquiv : (⊤ : Subalgebra vk.integer A.K) ≃ₐ[vk.integer] A.K).toAlgHom
    (PrincipalLocus.top_mem_variety L A.F) (Subalgebra.topEquiv : (⊤ : Subalgebra vk.integer A.K) ≃ₐ[vk.integer] A.K).surjective
    (fun l x hx => ⟨⟨x, Algebra.mem_top⟩, hx, rfl⟩)).2
  obtain ⟨lc⟩ := PrincipalLocus.hasLogCoordinates_top L A.F
  have hfin : A.F.G.degreeZeroTrdeg < Cardinal.aleph0 := by
    have h2 := lc.dim
    rw [h11] at h2
    have h3 : A.F.G.degreeZeroTrdeg + (A.F.G.rank : Cardinal) < Cardinal.aleph0 := h2 ▸ Cardinal.natCast_lt_aleph0
    exact lt_of_le_of_lt le_self_add h3
  rw [h11, LocalizedFrame.degreeZeroTrdeg, LocalizedFrame.rank, Nat.cast_add, Cardinal.cast_toNat_of_lt_aleph0 hfin]

end AbhyankarInequalityForAllFrames

open Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.AbhyankarInequalityForAllFrames in
theorem abhyankarInequalityForAllFrames_of_algebraicLemmas (L : AlgebraicLemmas vk) (_C : LogTaylorCalculus vk) : AbhyankarInequalityForAllFrames vk := by
  intro A w hw r a b hab hli
  choose f hfR hf hfpos using fun l => exists_mem_support_idealNorm_eq_toFun_pos L A (hab l).1 hw.1
  choose g hgR hg hgpos using fun l => exists_mem_support_idealNorm_eq_toFun_pos L A (hab l).2 hw.1
  let u : Fin r → w.Rˣ := fun l => unitOfPos w (hfR l) (hfpos l) * (unitOfPos w (hgR l) (hgpos l))⁻¹
  have hu : ∀ l, ((u l : w.R) : A.K) = f l * (g l)⁻¹ := fun l => rfl
  have hlog : ∀ l, Real.log ((valuation w (u l : w.R) : NNReal) : ℝ) = A.logNorm (a l) w - A.logNorm (b l) w := fun l => by
    have hgi : (g l)⁻¹ ∈ w.R := ((unitOfPos w (hgR l) (hgpos l))⁻¹ : w.Rˣ).1.2
    rw [coe_valuation, hu, w.mul _ (hfR l) _ hgi, toFun_inv w (hgR l) (hgpos l),
      Real.log_mul (hfpos l).ne' (inv_pos.2 (hgpos l)).ne', Real.log_inv, LocalizedFrame.logNorm, LocalizedFrame.logNorm, hf l, hg l]
    ring
  refine le_add_one_of_linearIndependent_cons _ (logUniformizerValue vk) (logUniformizerValue_neg vk).ne hli fun s e he => ?_
  have he' : LinearIndependent ℚ (Fin.cons (logUniformizerValue vk) (fun i => Real.log ((valuation w ((u (e i) : w.Rˣ) : w.R) : NNReal) : ℝ)) :
      Fin (s + 1) → ℝ) := by
    have hfun : (fun i => Real.log ((valuation w ((u (e i) : w.Rˣ) : w.R) : NNReal) : ℝ)) =
        (fun l => A.logNorm (a l) w - A.logNorm (b l) w) ∘ e := funext fun i => hlog (e i)
    rw [hfun]
    exact he
  have hK : AlgebraicIndependent k (fun i => ((u (e i) : w.R) : A.K)) :=
    algebraicIndependent_of_linearIndependent_log_valuation w.R.val.toRingHom Subtype.val_injective (const w) (fun _ => rfl) (valuation w) s (fun i => u (e i)) (logUniformizerValue vk)
      (valuation_const_ne_zero_and_exists_rat_log_eq w) he'
  have hle := hK.lift_cardinalMk_le_trdeg
  rw [trdeg_eq_degreeZeroTrdeg_add_rank L A, Cardinal.mk_fin, Cardinal.lift_natCast, Cardinal.lift_natCast] at hle
  exact_mod_cast hle

end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
