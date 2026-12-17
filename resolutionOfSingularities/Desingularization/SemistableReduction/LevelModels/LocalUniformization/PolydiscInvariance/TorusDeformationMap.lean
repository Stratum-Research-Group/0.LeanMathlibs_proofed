import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.PresentationExtension
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
universe rbu
private theorem Desingularization.SemistableReduction.seminormPoint_toFun_algebraMap_integer_le_one {k K : Type rbu} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]
    (w : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.SeminormPoint vk K) (c : vk.integer) : w.v (algebraMap k K (c : k)) ≤ 1 := by
  rcases w.triv with h | h
  · rw [h]; exact_mod_cast (Valuation.mem_integer_iff _ _).mp c.2
  · by_cases h0 : (c : k) = 0
    · rw [h0, map_zero]
      have h1 := w.mul 0 w.R.zero_mem 0 w.R.zero_mem
      rw [mul_zero] at h1
      nlinarith [w.nonneg 0]
    · exact (h _ h0).le

noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.DirectionConclusionOfNotBallInvariant
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
universe u
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem isInvariantUnderPolydisc_renameVariables {σ τ : Type} (e : σ ≃ τ) {w : SeminormPoint vk K} {q : PowerSeriesHom vk K σ} {r : ℝ}
    (h : IsInvariantUnderPolydisc w (fun _ => r) q) : IsInvariantUnderPolydisc w (fun _ => r) (RenameVariables.renameVariables e q) := by
  intro f hf
  obtain ⟨h1, h2⟩ := h f hf
  refine ⟨fun d => ?_, fun d => ?_⟩
  · have e1 := RenameVariables.coeff_renameVariables e q f (Finsupp.equivMapDomain e.symm d)
    rw [← Finsupp.equivMapDomain_trans, Equiv.symm_trans_self, Finsupp.equivMapDomain_refl] at e1
    rw [e1]; exact h1 _
  · have e1 := RenameVariables.coeff_renameVariables e q f (Finsupp.equivMapDomain e.symm d)
    rw [← Finsupp.equivMapDomain_trans, Equiv.symm_trans_self, Finsupp.equivMapDomain_refl] at e1
    rw [e1]
    have := h2 (Finsupp.equivMapDomain e.symm d)
    rwa [RenameVariables.radiusPow_const_equivMapDomain] at this

theorem isStandardEtale_comp_equiv {σ τ : Type} (e : σ ≃ τ) {S : Set K} {x : σ → K} {A : Subalgebra vk.integer K} {h : K} (hs : IsStandardEtale S x A h) :
    IsStandardEtale S (x ∘ e.symm) A h := by
  obtain ⟨θ, g, hm, hc, hev, hθ, hx, hh, hh', hf⟩ := hs
  exact ⟨θ, g, hm, hc, hev, hθ, fun i => hx _, hh, hh', hf⟩

theorem isInvariantUnderEtaleBall_of_isInvariantUnderPolydisc {η w : SeminormPoint vk K} (Cr : FramedSemistableRing η) {q : PowerSeriesHom vk K Cr.CoordIndex} {r : ℝ} (hr : 0 < r) (hb : IsTranslationBall vk q Cr.coord Cr.isMultiplicative)
    (hf : IsInvariantUnderPolydisc w (fun _ => r) q) : IsInvariantUnderEtaleBall w := by
  let e := Fintype.equivFin Cr.CoordIndex
  exact ⟨Fintype.card Cr.CoordIndex, RenameVariables.renameVariables e q, Cr.coord ∘ e.symm, Cr.isMultiplicative ∘ e.symm, r, hr, RenameVariables.isTranslationBall_renameVariables e hb, isInvariantUnderPolydisc_renameVariables e hf⟩

theorem isExtensionFixing_apply_eq_map {ι σ : Type} {i : K →ₐ[k] K'} {v : ι → K'} {τ : K → MvPowerSeries σ K} {τ' : PowerSeriesHom vk K' σ}
    (h : IsExtensionFixing i v τ τ') (f : K) : τ' (i f) = MvPowerSeries.map (i : K →+* K') (τ f) := by
  ext d; rw [h.1 f d, coeff_map]; rfl

theorem isTorusPresentation_extension_apply {i : K →ₐ[k] K'} {u : K'} {j : ℕ} (K₀ : IntermediateField k K)
    (χ : Fin j → K) (b : Fin j) (q : LocalPresentation vk K) (τc : PowerSeriesHom vk K' (Fin q.N)) (hx : IsExtensionFixing i ![u] q.τ τc)
    (hq : IsTorusPresentation K₀ χ b q) :
    ∃ l : Fin q.N, (∀ f ∈ K₀.map i, τc f = C f) ∧ ∀ i' : Fin (j + 1),
      τc (Fin.snoc (α := fun _ => K') (fun a => i (χ a)) u i') =
        if i' = b.castSucc then C (Fin.snoc (α := fun _ => K') (fun a => i (χ a)) u i') * (1 + X l)
        else C (Fin.snoc (α := fun _ => K') (fun a => i (χ a)) u i') := by
  obtain ⟨l, h0, h1⟩ := hq
  refine ⟨l, fun f hf => ?_, fun i' => ?_⟩
  · rw [IntermediateField.mem_map] at hf
    obtain ⟨g, hg, rfl⟩ := hf
    rw [isExtensionFixing_apply_eq_map hx, h0 g hg, map_C]; rfl
  · induction i' using Fin.lastCases with
    | last =>
      rw [Fin.snoc_last, if_neg (Fin.castSucc_ne_last b).symm]
      have := hx.2 0; simpa using this
    | cast a =>
      rw [Fin.snoc_castSucc, isExtensionFixing_apply_eq_map hx, h1 a]
      by_cases hab : a = b
      · subst hab; simp [map_C]
      · rw [if_neg hab, if_neg (fun h => hab (Fin.castSucc_injective _ h)), map_C]; rfl

theorem isTorusPresentation_extendPresentation (hG : GaussExtensionProperties vk) {i : K →ₐ[k] K'} {u : K'} (hV : IsPurelyTranscendentalBy i ![u]) {j : ℕ} (K₀ : IntermediateField k K)
    (χ : Fin j → K) (b : Fin j) (q : LocalPresentation vk K) (hq : IsTorusPresentation K₀ χ b q) :
    IsTorusPresentation (K₀.map i) (Fin.snoc (α := fun _ => K') (fun a => i (χ a)) u) b.castSucc (extendPresentation hG hV q) :=
  isTorusPresentation_extension_apply K₀ χ b q _ ((exists_isExtensionFixing_presentation hG hV q).choose_spec.choose_spec.choose_spec.1) hq

theorem exists_torus_isDeformationMap (hPowerSeriesExtension : PowerSeriesExtensionProperties vk) {i : K →ₐ[k] K'} {u : K'} (hV : IsPurelyTranscendentalBy i ![u]) :
    ∃ τ : PowerSeriesHom vk K' (Fin 1), IsDeformationMap τ ∧ (∀ f, τ (i f) = C (i f)) ∧ τ u = C u * (1 + X 0) := by
  obtain ⟨τ, hm, hi, hv⟩ := hPowerSeriesExtension.ext i ![u] ((ExtensionFixing.const vk (Fin 1)).comp i) ![C u * (1 + X 0)] hV.1 hV.2
    (fun f => by simp [ExtensionFixing.const_apply]) (fun a => by
      rw [Fin.fin_one_eq_zero a]; simp)
  refine ⟨τ, hm, fun f => by rw [hi f]; simp [ExtensionFixing.const_apply], ?_⟩
  have := hv 0; simpa using this

def valuationLeOne (w : SeminormPoint vk K) (hw : w.R = ⊤) : Subalgebra vk.integer K where
  carrier := {f | w.v f ≤ 1}
  mul_mem' := fun {a b} ha hb => by
    show w.v (a * b) ≤ 1
    rw [RationalFunctionExtension.toFun_mul w hw]; exact mul_le_one₀ ha (w.nonneg b) hb
  add_mem' := fun {a b} ha hb => by
    show w.v (a + b) ≤ 1
    exact le_trans (RationalFunctionExtension.toFun_add_le_max w hw a b) (max_le ha hb)
  algebraMap_mem' := fun c => (Desingularization.SemistableReduction.seminormPoint_toFun_algebraMap_integer_le_one w c)

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.DirectionConclusionOfNotBallInvariant
