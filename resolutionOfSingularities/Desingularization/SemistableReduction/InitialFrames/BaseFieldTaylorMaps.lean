import Desingularization.SemistableReduction.InitialFrames.SubtowerTaylorMaps
import Desingularization.SemistableReduction.InitialFrames.BoundedRenaming
import Desingularization.SemistableReduction.PthRootSeries.BaseEmbedding
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.TowerLayers
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} {S₀ : PowerSeriesModel p ι t j} {hj : j ≤ n}
  {w₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {E : BigIsometricExtension k P}

lemma subtowerCompletedField_le_completedField (L : FieldTower S₀ hj w₀ E) : L.KKj ≤ L.KK := by
  rw [L.KK_eq]
  exact le_sup_left

lemma norm_le_one_of_orthogonalPBasis [Fact p.Prime] {F : Type u} [NormedField F] {σ : Type} [Fintype σ] [DecidableEq σ]
    {u : σ → F} (h : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) (m : σ) : ‖u m‖ ≤ 1 :=
  (h.2 (fun _ => 0) (fun _ => ⟨0, (Fact.out : p.Prime).pos⟩)).2 m

noncomputable def taylorCoordSubCoord (L : FieldTower S₀ hj w₀ E) (tay : L.KK →+* MvPowerSeries (Fin n ⊕ Fin 0) E.Q) :
    Fin n → MvPowerSeries (Fin n ⊕ Fin 0) E.Q :=
  fun m => tay ⟨L.εj m, subtowerCompletedField_le_completedField L (L.εj m).2⟩ - C (L.εj m : E.Q)

lemma coeffsNormLeOne_sub_C {σ : Type} {F : Type u} [NormedField F] (f : MvPowerSeries σ F) (a : F)
    (h0 : constantCoeff f = a) (h : ∀ I, ‖coeff I f‖ ≤ 1) : CoeffsNormLeOne (f - C a) := by
  classical
  intro I
  by_cases hI : I = 0
  · subst hI
    rw [coeff_zero_eq_constantCoeff_apply, map_sub, h0, constantCoeff_C, sub_self, norm_zero]
    exact zero_le_one
  · rw [map_sub, coeff_C, if_neg hI, sub_zero]
    exact h I

theorem taylorMap_eq_subst_taylorCoordSubCoord [Fact p.Prime] [CharP k p] (L : FieldTower S₀ hj w₀ E)
    (tay : L.KK →+* MvPowerSeries (Fin n ⊕ Fin 0) E.Q) (htc : ∀ x, constantCoeff (tay x) = x)
    (htle : ∀ x I, ‖coeff I (tay x)‖ ≤ ‖x‖)
    (tayj : L.KKj →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n E.Q) (hjc : ∀ x, constantCoeff (tayj x) = x)
    (hje : ∀ m, tayj (L.εj m) = C (L.εj m : E.Q) + X m) :
    (∀ m, CoeffsNormLeOne (taylorCoordSubCoord L tay m) ∧ constantCoeff (taylorCoordSubCoord L tay m) = 0) ∧
    ∀ (x : L.KKj) (hx : (x : E.Q) ∈ L.KK), tay ⟨x, hx⟩ = subst (taylorCoordSubCoord L tay) (tayj x) := by
  have : CharP E.Q p := charP_of_injective_algebraMap (algebraMap k E.Q).injective p
  have hc0 : ∀ m, constantCoeff (taylorCoordSubCoord L tay m) = 0 := by
    intro m
    rw [taylorCoordSubCoord, map_sub, htc, constantCoeff_C, sub_self]
  have hint : ∀ m, CoeffsNormLeOne (taylorCoordSubCoord L tay m) := by
    intro m
    apply coeffsNormLeOne_sub_C _ _ (htc _)
    intro I
    exact le_trans (htle _ I) (norm_le_one_of_orthogonalPBasis L.opbKj m)
  refine ⟨fun m => ⟨hint m, hc0 m⟩, ?_⟩
  have hs : HasSubst (taylorCoordSubCoord L tay) := hasSubst_of_constantCoeff_zero hc0
  let φ : L.KKj →+* MvPowerSeries (Fin n ⊕ Fin 0) E.Q := tay.comp (Subfield.inclusion (subtowerCompletedField_le_completedField L))
  let ψ : L.KKj →+* MvPowerSeries (Fin n ⊕ Fin 0) E.Q := (substAlgHom hs).toRingHom.comp tayj
  have hψ : ∀ x, ψ x = subst (taylorCoordSubCoord L tay) (tayj x) := fun x => by
    simp only [ψ, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      substAlgHom_apply]
  have heq : φ = ψ := by
    apply ringHom_ext_of_orthogonalPBasis L.opbKj
    · intro x
      rw [hψ, RestrictedSeries.constantCoeff_subst_of_constantCoeff_eq_zero hc0, hjc]
      exact htc _
    · intro m
      rw [hψ, hje, subst_add hs, subst_C, subst_X hs]
      show tay _ = _
      simp only [taylorCoordSubCoord]
      abel
  intro x hx
  rw [← hψ, ← heq]
  rfl

theorem exists_taylorMap_baseField [Fact p.Prime] [CharP k p] (hExistsUniqueTaylorMap : UniversalPolydiscs.ExistsUniqueTaylorMap.{u} p) (L : FieldTower S₀ hj w₀ E)
    (tay : L.KK →+* MvPowerSeries (Fin n ⊕ Fin 0) E.Q) (htc : ∀ x, constantCoeff (tay x) = x) :
    ∃ tay' : L.K' →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E.Q, (∀ x, constantCoeff (tay' x) = x) ∧
      (∀ m, tay' (L.u m) = C (L.u m : E.Q) + X m) ∧ (∀ x I, ‖coeff I (tay' x)‖ ≤ ‖x‖) ∧
      ∀ x : L.K', tay ⟨x, L.le₂ x.2⟩ =
        subst (fun i => tay ⟨L.u i, L.le₂ (L.u i).2⟩ - C ((L.u i : L.K') : E.Q)) (tay' x) := by
  have : CharP E.Q p := charP_of_injective_algebraMap (algebraMap k E.Q).injective p
  have : CharP L.K' p := charP_subfield L.K'
  obtain ⟨T0, hT0, -⟩ := hExistsUniqueTaylorMap L.K' (Fin j) L.u L.opb
  let st : Fin j → MvPowerSeries (Fin n ⊕ Fin 0) E.Q :=
    fun i => tay ⟨L.u i, L.le₂ (L.u i).2⟩ - C ((L.u i : L.K') : E.Q)
  have hst0 : ∀ i, constantCoeff (st i) = 0 := fun i => by
    simp only [st, map_sub, htc, constantCoeff_C, sub_self]
  have hs : HasSubst st := hasSubst_of_constantCoeff_zero hst0
  let tay' : L.K' →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E.Q := (MvPowerSeries.map L.K'.subtype).comp T0
  have hc : ∀ x, constantCoeff (tay' x) = x := fun x => by
    simp only [tay', RingHom.comp_apply, constantCoeff_map, hT0.const x]
    rfl
  have hu : ∀ m, tay' (L.u m) = C (L.u m : E.Q) + X m := fun m => by
    simp only [tay', RingHom.comp_apply, hT0.gen m, map_add, map_C, map_X]
    rfl
  let φ : L.K' →+* MvPowerSeries (Fin n ⊕ Fin 0) E.Q := tay.comp (Subfield.inclusion L.le₂)
  let ψ : L.K' →+* MvPowerSeries (Fin n ⊕ Fin 0) E.Q := (substAlgHom hs).toRingHom.comp tay'
  have hψ : ∀ x, ψ x = subst st (tay' x) := fun x => by
    simp only [ψ, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      substAlgHom_apply]
  have heq : φ = ψ := by
    apply ringHom_ext_of_orthogonalPBasis L.opb
    · intro x
      rw [hψ, RestrictedSeries.constantCoeff_subst_of_constantCoeff_eq_zero hst0, hc]
      exact htc _
    · intro m
      rw [hψ, hu, subst_add hs, subst_C, subst_X hs]
      show tay _ = _
      simp only [st]
      abel
  refine ⟨tay', hc, hu, fun x I => ?_, fun x => ?_⟩
  · simp only [tay', RingHom.comp_apply, coeff_map]
    exact hT0.le x I
  · rw [← hψ, ← heq]
    rfl
end

section
open Desingularization.SemistableReduction.ArtinSchreierDiscs.BaseChangeJacobian Desingularization.SemistableReduction.AffinoidFrames.RenameVariables
variable {P : Type u} [NormedField P] {n j : ℕ}

lemma dependsOnly_lt_rename_baseEmbedding (hj : j ≤ n) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    Desingularization.NonarchimedeanAnalysis.VarsSubset {m : Fin n | (m : ℕ) < j} (MvPowerSeries.rename (baseEmbedding hj) f) := by
  intro I hI m hm
  by_contra hc
  apply hI
  apply coeff_rename_eq_zero
  rintro ⟨I', hI'⟩
  rw [← Finsupp.embDomain_eq_mapDomain] at hI'
  subst hI'
  exact hc (lt_of_mem_support_embDomain hj I' hm)

lemma coeff_eq_zero_of_dependsOnly_lt {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P} (hf : Desingularization.NonarchimedeanAnalysis.VarsSubset {m : Fin n | (m : ℕ) < j} f)
    {I : Fin n →₀ ℕ} {m : Fin n} (hm : m ∈ I.support) (hmj : ¬ (m : ℕ) < j) : coeff I f = 0 := by
  by_contra h
  exact hmj (hf I h m hm)

theorem hasseDeriv_embDomain_rename (hj : j ≤ n) (I : Fin j →₀ ℕ) (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    hasseDeriv (Finsupp.embDomain (baseEmbedding hj) I) (MvPowerSeries.rename (baseEmbedding hj) g) = MvPowerSeries.rename (baseEmbedding hj) (hasseDeriv I g) := by
  classical
  ext J
  by_cases hJ : ∀ m ∈ J.support, (m : ℕ) < j
  · obtain ⟨J', rfl⟩ := exists_embDomain_baseEmbedding_eq hj hJ
    rw [coeff_embDomain_rename]
    show (∏ s, (((Finsupp.embDomain (baseEmbedding hj) J') s + (Finsupp.embDomain (baseEmbedding hj) I) s).choose
        ((Finsupp.embDomain (baseEmbedding hj) I) s) : P)) *
        coeff (Finsupp.embDomain (baseEmbedding hj) J' + Finsupp.embDomain (baseEmbedding hj) I) (MvPowerSeries.rename (baseEmbedding hj) g) =
      (∏ s, ((J' s + I s).choose (I s) : P)) * coeff (J' + I) g
    rw [← Finsupp.embDomain_add, coeff_embDomain_rename]
    congr 1
    symm
    apply Fintype.prod_of_injective (baseEmbedding hj) (baseEmbedding hj).injective
    · intro s hs
      have h1 : (Finsupp.embDomain (baseEmbedding hj) J') s = 0 :=
        Finsupp.embDomain_of_notMem_range _ _ _ (by simpa using hs)
      have h2 : (Finsupp.embDomain (baseEmbedding hj) I) s = 0 :=
        Finsupp.embDomain_of_notMem_range _ _ _ (by simpa using hs)
      rw [h1, h2]
      simp
    · intro s
      rw [Finsupp.embDomain_apply_self, Finsupp.embDomain_apply_self]
  · push Not at hJ
    obtain ⟨m, hm, hmj⟩ := hJ
    rw [coeff_eq_zero_of_dependsOnly_lt (dependsOnly_lt_rename_baseEmbedding hj _) hm (not_lt.2 hmj)]
    show (∏ s, ((J s + (Finsupp.embDomain (baseEmbedding hj) I) s).choose
        ((Finsupp.embDomain (baseEmbedding hj) I) s) : P)) *
        coeff (J + Finsupp.embDomain (baseEmbedding hj) I) (MvPowerSeries.rename (baseEmbedding hj) g) = 0
    rw [coeff_eq_zero_of_dependsOnly_lt (dependsOnly_lt_rename_baseEmbedding hj _) (m := m) ?_ (not_lt.2 hmj), mul_zero]
    rw [Finsupp.mem_support_iff] at hm ⊢
    simp only [Finsupp.coe_add, Pi.add_apply]
    omega
end

end Desingularization.SemistableReduction.AffinoidFrames.TowerLayers
