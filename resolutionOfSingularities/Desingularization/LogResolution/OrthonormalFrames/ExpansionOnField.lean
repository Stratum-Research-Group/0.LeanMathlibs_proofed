import Desingularization.LogResolution.OrthonormalFrames.ModelCoordinates
import Desingularization.LogResolution.OrthonormalFrames.PointEmbeddingRangeCard
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.ModelCoordinates
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} {S₀ : TangentModelData p ι t j} {hj : j ≤ n}
  {w₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {E : BigIsometricExtension k P} {L : FieldTower S₀ hj w₀ E}

lemma topEquiv_symm_apply (h : K) :
    (IntermediateField.topEquiv (F := k) (E := K)).symm h = ⟨h, trivial⟩ := by
  apply Subtype.ext; simp

noncomputable def expansionOnField {m : ℕ} {B₀ : IntermediateField k K} (H : PolydiscHull L.η ⊤ B₀ m) : K →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m E.Q :=
  H.ex.comp (IntermediateField.topEquiv (F := k) (E := K)).symm.toAlgHom

lemma expansionOnField_apply {m : ℕ} {B₀ : IntermediateField k K} (H : PolydiscHull L.η ⊤ B₀ m) (h : K) :
    expansionOnField H h = H.ex ⟨h, trivial⟩ := by
  show H.ex ((IntermediateField.topEquiv (F := k) (E := K)).symm h) = _
  rw [topEquiv_symm_apply]

lemma isContractingPolydisc_expansionOnField {m : ℕ} {B₀ : IntermediateField k K} (H : PolydiscHull L.η ⊤ B₀ m) :
    FiberSystems.IsContractingPolydisc ⊥ ((AlgHom.id k E.Q).comp L.η) (expansionOnField H) := by
  refine ⟨fun h => ?_, fun h I => ?_, fun b hb => ?_⟩
  · rw [expansionOnField_apply, H.const]; rfl
  · rw [expansionOnField_apply]
    by_cases hI : I = 0
    · subst hI; rw [coeff_zero_eq_constantCoeff_apply, H.const]; exact le_rfl
    by_cases hh : h = 0
    · subst hh
      have : (⟨0, trivial⟩ : (⊤ : IntermediateField k K)) = 0 := rfl
      rw [this, map_zero, map_zero, norm_zero]; exact norm_nonneg _
    · exact (H.cls ⟨h, trivial⟩ (fun e => hh (congrArg Subtype.val e)) I hI).le
  · obtain ⟨c, rfl⟩ := IntermediateField.mem_bot.1 hb
    rw [AlgHom.commutes, AlgHom.commutes, MvPowerSeries.algebraMap_apply]

lemma hasSubst_of_coeffNormLeOne {σ τ : Type} [Finite σ] {R : Type u} [NormedField R] {a : σ → MvPowerSeries τ R}
    (h : ∀ s, CoeffNormLeOne (a s) ∧ constantCoeff (a s) = 0) : HasSubst a :=
  hasSubst_of_constantCoeff_zero fun s => (h s).2

theorem exists_lift_subst_taylor_eq_expansion [Fact p.Prime] [CharP P p] [CharP E.Q p] (hroot : ∀ x : P, ∃ y, y ^ p = x)
    (hVC : FiberSystems.VirtualCoordinatesIsFiberSystem k p) (hsep : IsSeparatingBasis k t) (Y : TaylorData L) (H : PolydiscHull L.η ⊤ (baseSubfield k t j) (n - j)) :
    ∃ lift : Fin n ⊕ Fin 0 → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) E.Q, (∀ a, CoeffNormLeOne (lift a) ∧ constantCoeff (lift a) = 0) ∧
      (∀ h : K, subst lift (Y.taylor ⟨L.η h, Y.L_le h⟩) = H.ex ⟨h, trivial⟩) ∧
      ∀ i, subst lift (Y.st' i) = 0 := by
  classical
  have hfib := (hVC K E.Q n L.η Y.Φ Y.vc (Desingularization.LogResolution.FrameConstructions.ResidueFieldCardPointEmbedding.cardLtResidueField_range_pointEmbedding Y)).1 t hsep
  obtain ⟨τ, hτ, hτeq⟩ := hfib.univ E.Q (AlgHom.id k E.Q) (fun x => rfl) (Fin (n - j)) (expansionOnField H)
    (isContractingPolydisc_expansionOnField H)
  have hmap : ∀ f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n E.Q, map ((AlgHom.id k E.Q) : E.Q →+* E.Q) f = f := fun f => by
    ext I; simp
  let lift : Fin n ⊕ Fin 0 → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) E.Q := fun s => Sum.elim τ (fun z => Fin.elim0 z) s
  have hlift : ∀ a, CoeffNormLeOne (lift a) ∧ constantCoeff (lift a) = 0 := by
    intro a; rcases a with m | z
    · exact hτ m
    · exact Fin.elim0 z
  have hsl : HasSubst lift := hasSubst_of_coeffNormLeOne hlift
  have hL : ∀ h : K, subst lift (Y.taylor ⟨L.η h, Y.L_le h⟩) = H.ex ⟨h, trivial⟩ := by
    intro h
    rw [Y.taylor_pointEmbedding, subst_comp_subst_apply hasSubst_X_inl hsl]
    have : (fun m : Fin n => subst lift (X (Sum.inl m) : MvPowerSeries (Fin n ⊕ Fin 0) E.Q)) = τ := by
      funext m; rw [subst_X hsl]; rfl
    rw [this, ← expansionOnField_apply, hτeq h, hmap]
  refine ⟨lift, hlift, hL, fun i => ?_⟩
  let δ : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) E.Q := fun s => subst lift (Y.c s)
  have hδ0 : ∀ s, constantCoeff (δ s) = 0 := fun s => by
    simp only [δ]; rw [Desingularization.LogResolution.DeckTransformations.RestrictTaylor.constantCoeff_subst_of_constantCoeff_eq_zero (fun a => (hlift a).2), (Y.c_int s).2]
  have hsδ : HasSubst δ := hasSubst_of_constantCoeff_zero hδ0
  let γ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) E.Q := fun l => δ (Fin.castLE hj l)
  have hγ0 : ∀ l, constantCoeff (γ l) = 0 := fun l => hδ0 _
  have hcomp : ∀ G : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E.Q, subst lift (subst Y.c (baseToAll hj G)) = subst γ G := by
    intro G
    rw [subst_comp_subst_apply (hasSubst_coordChange Y) hsl]
    show subst δ (subst (fun m : Fin j => (X (Fin.castLE hj m) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n E.Q)) G) = _
    rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero fun m => constantCoeff_X _) hsδ]
    congr 1; funext l; rw [subst_X hsδ]
  have hF : ∀ a, subst γ (baseMap Y.S hj a) = C (constantCoeff (baseMap Y.S hj a)) := by
    intro a
    rw [← hcomp, ← state_seriesMap_baseElement Y a, ← flagTaylor_pointEmbedding hroot Y (baseElement Y a),
      ← Y.taylor_eq_subst_coordChange ⟨L.η (baseElement Y a), pointEmbedding_mem_completedFirstVarsField Y (baseElement Y a)⟩ (Y.L_le _)]
    have e1 : subst lift (Y.taylor ⟨L.η ((baseElement Y a : Y.S.M) : K), Y.L_le _⟩) = H.ex ⟨t (Fin.castLE hj a), trivial⟩ :=
      hL _
    rw [e1, H.base _ (IntermediateField.subset_adjoin _ _ ⟨Fin.castLE hj a, a.2, rfl⟩)]
    congr 1
    show L.η (t (Fin.castLE hj a)) = coeff (Finsupp.mapDomain (Fin.castLE hj) 0 + Finsupp.mapDomain Subtype.val 0) _
    rw [Finsupp.mapDomain_zero, Finsupp.mapDomain_zero, add_zero, coeff_zero_eq_constantCoeff_apply]
    exact (Y.S.vc.const (baseElement Y a)).symm
  have hγ : γ = 0 := eq_zero_of_subst_eq_C_of_det_ne_zero _ γ hγ0 hF (det_linearCoeff_baseMap_ne_zero hroot hVC hsep Y)
  have hw0 : constantCoeff (Y.w i) = 0 := by
    have h1 : constantCoeff (Y.st' i) = 0 := by rw [Y.st_eq, map_sub, Y.constantCoeff_taylor, constantCoeff_C, sub_self]
    rw [Y.w_eq, Desingularization.LogResolution.DeckTransformations.RestrictTaylor.constantCoeff_subst_of_constantCoeff_eq_zero (fun s => (Y.c_int s).2)] at h1
    unfold baseToAll at h1
    rwa [Desingularization.LogResolution.DeckTransformations.RestrictTaylor.constantCoeff_subst_of_constantCoeff_eq_zero (fun m => constantCoeff_X _)] at h1
  rw [Y.w_eq, hcomp, hγ]
  exact subst_zero_of_constantCoeff_zero hw0

end Desingularization.LogResolution.DeckTransformations.ModelCoordinates
