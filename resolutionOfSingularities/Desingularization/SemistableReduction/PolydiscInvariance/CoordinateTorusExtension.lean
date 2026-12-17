import Desingularization.SemistableReduction.PolydiscInvariance.PresentationExtension
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.DirectionConclusionOfNotInvariantBall
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.CubeTranslations
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem isInvariantUnderPolydisc_rename {σ τ : Type} (e : σ ≃ τ) {w : Desingularization.LogRegularModels.SeminormPoint k K} {q : SeriesAlgHom k K σ} {r : ℝ}
    (h : IsInvariantUnderPolydisc w (fun _ => r) q) : IsInvariantUnderPolydisc w (fun _ => r) (VariableRenaming.rename e q) := by
  intro f hf
  obtain ⟨h1, h2⟩ := h f hf
  refine ⟨fun d => ?_, fun d => ?_⟩
  · have e1 := VariableRenaming.coeff_equivMapDomain_rename_apply e q f (Finsupp.equivMapDomain e.symm d)
    rw [← Finsupp.equivMapDomain_trans, Equiv.symm_trans_self, Finsupp.equivMapDomain_refl] at e1
    rw [e1]; exact h1 _
  · have e1 := VariableRenaming.coeff_equivMapDomain_rename_apply e q f (Finsupp.equivMapDomain e.symm d)
    rw [← Finsupp.equivMapDomain_trans, Equiv.symm_trans_self, Finsupp.equivMapDomain_refl] at e1
    rw [e1]
    have := h2 (Finsupp.equivMapDomain e.symm d)
    rwa [VariableRenaming.radiusPow_const_equivMapDomain] at this

theorem isStandardEtale_rename {σ τ : Type} (e : σ ≃ τ) {x : σ → K} {A : Subalgebra k K} {h : K} (hs : IsStandardEtale x A h) :
    IsStandardEtale (x ∘ e.symm) A h := by
  have hr : Set.range (x ∘ e.symm) = Set.range x := e.symm.surjective.range_comp x
  obtain ⟨θ, g, hm, hc, hev, hθ, hx, hh, hh', hf⟩ := hs
  refine ⟨θ, g, hm, ?_, hev, hθ, fun i => hx _, hh, ?_, ?_⟩
  · rw [hr]; exact hc
  · rw [hr]; exact hh'
  · rw [hr]; exact hf

theorem isInvariantUnderBall_of_isInvariantUnderPolydisc {η w : Desingularization.LogRegularModels.SeminormPoint k K} (Cr : LogCoordinateSystem η) {q : SeriesAlgHom k K Cr.CoordinateIndex} {r : ℝ} (hr : 0 < r) (hb : IsCoordinateBall k q Cr.coord Cr.isMonomialIndex)
    (hf : IsInvariantUnderPolydisc w (fun _ => r) q) : IsInvariantUnderBall w := by
  let e := Fintype.equivFin Cr.CoordinateIndex
  exact ⟨Fintype.card Cr.CoordinateIndex, VariableRenaming.rename e q, Cr.coord ∘ e.symm, Cr.isMonomialIndex ∘ e.symm, r, hr, VariableRenaming.isCoordinateBall_rename e hb, isInvariantUnderPolydisc_rename e hf⟩

theorem extendsFixing_apply_eq_map {ι σ : Type} {i : K →ₐ[k] K'} {v : ι → K'} {τ : K → MvPowerSeries σ K} {τ' : SeriesAlgHom k K' σ}
    (h : ExtendsFixing i v τ τ') (f : K) : τ' (i f) = MvPowerSeries.map (i : K →+* K') (τ f) := by
  ext d; rw [h.1 f d, coeff_map]; rfl

theorem exists_index_of_extendsFixing_isCoordinateTorus {i : K →ₐ[k] K'} {u : K'} {j : ℕ} (K₀ : IntermediateField k K)
    (χ : Fin j → K) (b : Fin j) (q : LocalPresentation k K) (τc : SeriesAlgHom k K' (Fin q.N)) (hx : ExtendsFixing i ![u] q.τ τc)
    (hq : IsCoordinateTorus K₀ χ b q) :
    ∃ l : Fin q.N, (∀ f ∈ K₀.map i, τc f = C f) ∧ ∀ i' : Fin (j + 1),
      τc (Fin.snoc (α := fun _ => K') (fun a => i (χ a)) u i') =
        if i' = b.castSucc then C (Fin.snoc (α := fun _ => K') (fun a => i (χ a)) u i') * (1 + X l)
        else C (Fin.snoc (α := fun _ => K') (fun a => i (χ a)) u i') := by
  obtain ⟨l, h0, h1⟩ := hq
  refine ⟨l, fun f hf => ?_, fun i' => ?_⟩
  · rw [IntermediateField.mem_map] at hf
    obtain ⟨g, hg, rfl⟩ := hf
    rw [extendsFixing_apply_eq_map hx, h0 g hg, map_C]; rfl
  · induction i' using Fin.lastCases with
    | last =>
      rw [Fin.snoc_last, if_neg (Fin.castSucc_ne_last b).symm]
      have := hx.2 0; simpa using this
    | cast a =>
      rw [Fin.snoc_castSucc, extendsFixing_apply_eq_map hx, h1 a]
      by_cases hab : a = b
      · subst hab; simp [map_C]
      · rw [if_neg hab, if_neg (fun h => hab (Fin.castSucc_injective _ h)), map_C]; rfl

theorem isCoordinateTorus_extendPresentation (hG : GaussExtensionProperties k) {i : K →ₐ[k] K'} {u : K'} (hV : IsPureTranscendentalExtension i ![u]) {j : ℕ} (K₀ : IntermediateField k K)
    (χ : Fin j → K) (b : Fin j) (q : LocalPresentation k K) (hq : IsCoordinateTorus K₀ χ b q) :
    IsCoordinateTorus (K₀.map i) (Fin.snoc (α := fun _ => K') (fun a => i (χ a)) u) b.castSucc (extendPresentation hG hV q) :=
  exists_index_of_extendsFixing_isCoordinateTorus K₀ χ b q _ ((exists_extendsFixing_localPresentation hG hV q).choose_spec.choose_spec.choose_spec.1) hq

theorem exists_isDeformation_torus (hDeformationExtensionProperties : DeformationExtensionProperties k) {i : K →ₐ[k] K'} {u : K'} (hV : IsPureTranscendentalExtension i ![u]) :
    ∃ τ : SeriesAlgHom k K' (Fin 1), IsDeformation τ ∧ (∀ f, τ (i f) = C (i f)) ∧ τ u = C u * (1 + X 0) := by
  obtain ⟨τ, hm, hi, hv⟩ := hDeformationExtensionProperties.ext i ![u] ((ExtendedPresentation.constSeriesAlgHom k (Fin 1)).comp i) ![C u * (1 + X 0)] hV.1 hV.2
    (fun f => by simp [ExtendedPresentation.constSeriesAlgHom_apply]) (fun a => by
      rw [Fin.fin_one_eq_zero a]; simp)
  refine ⟨τ, hm, fun f => by rw [hi f]; simp [ExtendedPresentation.constSeriesAlgHom_apply], ?_⟩
  have := hv 0; simpa using this

def normLeOne (w : Desingularization.LogRegularModels.SeminormPoint k K) (hw : w.R = ⊤) : Subalgebra k K where
  carrier := {f | w.v f ≤ 1}
  mul_mem' := fun {a b} ha hb => by
    show w.v (a * b) ≤ 1
    rw [PureTranscendentalExtension.toFun_mul w hw]; exact mul_le_one₀ ha (w.nonneg b) hb
  add_mem' := fun {a b} ha hb => by
    show w.v (a + b) ≤ 1
    exact le_trans (PureTranscendentalExtension.toFun_add_le_max w hw a b) (max_le ha hb)
  algebraMap_mem' := fun c => w.triv c

end Desingularization.SemistableReduction.CubeTranslations.DirectionConclusionOfNotInvariantBall
