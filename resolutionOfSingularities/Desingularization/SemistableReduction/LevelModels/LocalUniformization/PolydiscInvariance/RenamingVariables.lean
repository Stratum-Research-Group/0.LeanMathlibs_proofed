import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.TorusPresentationInvariance
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.FieldOfDefinitionAdjoin
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExtensionFixing
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {σ σ' : Type}

noncomputable def renameVars (e : σ ≃ σ') (τ : PowerSeriesHom vk K σ) : PowerSeriesHom vk K σ' :=
  ((renameEquiv K e).toAlgHom.restrictScalars k).comp τ

theorem renameEquiv_eq_rename (e : σ ≃ σ') (F : MvPowerSeries σ K) : renameEquiv K e F = rename (⇑e) F := rfl

theorem renameVars_apply (e : σ ≃ σ') (τ : PowerSeriesHom vk K σ) (f : K) : renameVars e τ f = renameEquiv K e (τ f) := rfl

theorem coeff_renameEquiv (e : σ ≃ σ') (F : MvPowerSeries σ K) (x : σ' →₀ ℕ) :
    coeff x (renameEquiv K e F) = coeff (Finsupp.equivMapDomain e.symm x) F := by
  have hx : x = Finsupp.embDomain e.toEmbedding (Finsupp.equivMapDomain e.symm x) := by
    ext a
    obtain ⟨b, rfl⟩ := e.surjective a
    show x (e b) = (Finsupp.embDomain e.toEmbedding _) (e.toEmbedding b)
    rw [Finsupp.embDomain_apply]; simp
  rw [renameEquiv_eq_rename]; conv_lhs => rw [hx]
  exact coeff_embDomain_rename e.toEmbedding F _

theorem hasCoeffsIn_renameEquiv_iff (e : σ ≃ σ') (F : MvPowerSeries σ K) (S : Set K) :
    HasCoeffsIn S (renameEquiv K e F) ↔ HasCoeffsIn S F := by
  constructor
  · intro h d
    have := h (Finsupp.equivMapDomain e d)
    have hd : Finsupp.equivMapDomain e.symm (Finsupp.equivMapDomain e d) = d := by ext a; simp
    rwa [coeff_renameEquiv, hd] at this
  · intro h d; rw [coeff_renameEquiv]; exact h _

theorem renameEquiv_C (e : σ ≃ σ') (a : K) : renameEquiv K e (C a : MvPowerSeries σ K) = C a := by
  rw [renameEquiv_eq_rename, rename_C]

theorem isDeformationMap_renameVars (e : σ ≃ σ') {τ : PowerSeriesHom vk K σ} (h : IsDeformationMap τ) : IsDeformationMap (renameVars e τ) := by
  intro f; rw [renameVars_apply, renameEquiv_eq_rename, constantCoeff_rename, h f]

theorem mapsCoeffsInto_renameVars_iff (e : σ ≃ σ') (τ : PowerSeriesHom vk K σ) (S : Set K) : MapsCoeffsInto (renameVars e τ) S ↔ MapsCoeffsInto τ S := by
  constructor
  · intro h f hf; exact (hasCoeffsIn_renameEquiv_iff e _ S).1 (h f hf)
  · intro h f hf; exact (hasCoeffsIn_renameEquiv_iff e _ S).2 (h f hf)

theorem scalesByUnit_of_renameVars (e : σ ≃ σ') (τ : PowerSeriesHom vk K σ) {S : Set K} {m : K} (h : ScalesByUnit S (renameVars e τ) m) :
    ScalesByUnit S τ m := by
  obtain ⟨u, hu, hu1, hm⟩ := h
  refine ⟨(renameEquiv K e).symm u, ?_, ?_, ?_⟩
  · rw [renameEquiv_symm]; exact (hasCoeffsIn_renameEquiv_iff e.symm u S).2 hu
  · rw [renameEquiv_symm, renameEquiv_eq_rename, constantCoeff_rename, hu1]
  · have : τ m = (renameEquiv K e).symm (renameVars e τ m) := by rw [renameVars_apply, AlgEquiv.symm_apply_apply]
    rw [this, hm, map_mul, ← renameEquiv_C e.symm m, ← renameEquiv_symm]

theorem preservesCoordinates_of_renameVars {η : SeminormPoint vk K} (C₁ : FramedSemistableRing η) (e : σ ≃ σ') (τ : PowerSeriesHom vk K σ) (h : C₁.PreservesCoordinates (renameVars e τ)) :
    C₁.PreservesCoordinates τ :=
  ⟨(mapsCoeffsInto_renameVars_iff e τ _).1 h.1, fun i => scalesByUnit_of_renameVars e τ (h.2.1 i), fun j => scalesByUnit_of_renameVars e τ (h.2.2 j)⟩

theorem mapsFieldOfDefinitionToPowerSeries_renameVars (e : σ ≃ σ') {τ : PowerSeriesHom vk K σ} (h : MapsFieldOfDefinitionToPowerSeries vk τ) : MapsFieldOfDefinitionToPowerSeries vk (renameVars e τ) := by
  obtain ⟨K₀, hK, hc⟩ := h
  exact ⟨K₀, hK, fun f hf d => by rw [renameVars_apply, coeff_renameEquiv]; exact hc f hf _⟩

theorem radiusPow_equivMapDomain (e : σ ≃ σ') (r : ℝ) (x : σ' →₀ ℕ) :
    radiusPow (fun _ : σ => r) (Finsupp.equivMapDomain e.symm x) = radiusPow (fun _ : σ' => r) x := by
  unfold radiusPow; rw [Finsupp.prod_equivMapDomain]

theorem isInvariantUnderPolydisc_renameVars (e : σ ≃ σ') {w : SeminormPoint vk K} {r : ℝ} {τ : PowerSeriesHom vk K σ} (h : IsInvariantUnderPolydisc w (fun _ => r) τ) :
    IsInvariantUnderPolydisc w (fun _ => r) (renameVars e τ) := by
  intro f hf
  refine ⟨(hasCoeffsIn_renameEquiv_iff e _ _).2 (h f hf).1, fun d => ?_⟩
  rw [renameVars_apply, coeff_renameEquiv, ← radiusPow_equivMapDomain e r d]
  exact (h f hf).2 _

theorem isInvariantUnderEtaleBall_of_isTranslationBall {η : SeminormPoint vk K} {ι : Type} [Fintype ι] (q : PowerSeriesHom vk K ι) (x : ι → K) (ε : ι → Bool) (r : ℝ)
    (hr : 0 < r) (hb : IsTranslationBall vk q x ε) (hf : IsInvariantUnderPolydisc η (fun _ => r) q) : IsInvariantUnderEtaleBall η := by
  classical
  let e := Fintype.equivFin ι
  refine ⟨Fintype.card ι, renameVars e q, x ∘ e.symm, ε ∘ e.symm, r, hr, ⟨isDeformationMap_renameVars e hb.1, ?_, ?_, ?_, ?_⟩, isInvariantUnderPolydisc_renameVars e hf⟩
  · intro f; rw [e.symm.surjective.range_comp x]; exact hb.2.1 f
  · rw [hb.2.2.1, Fintype.card_fin]
  · intro i
    have h := hb.2.2.2.1 (e.symm i)
    simp only [Function.comp_apply, renameVars_apply, h]
    split_ifs <;> simp [map_mul, map_add, renameEquiv_eq_rename, rename_C, rename_X]
  · intro i hi; exact hb.2.2.2.2 (e.symm i) hi

noncomputable def oneVarPresentation (τ : PowerSeriesHom vk K Unit) (h : IsDeformationMap τ) (hl : MapsFieldOfDefinitionToPowerSeries vk τ) : LocalPresentation vk K where
  N := 1
  τ := renameVars finOneEquiv.symm τ
  id0 := isDeformationMap_renameVars _ h
  T := 0
  ε := fun _ => true
  expansion_radius := by rw [map_zero, map_zero]
  lev := mapsFieldOfDefinitionToPowerSeries_renameVars _ hl

section
variable {K' : Type u} [Field K'] [Algebra k K'] {ι : Type}

theorem mapsFieldOfDefinitionToPowerSeries_of_isExtensionFixing [Finite ι] (hG : GaussExtensionProperties vk) {i : K →ₐ[k] K'} {v : ι → K'} (hV : IsPurelyTranscendentalBy i v) (q : LocalPresentation vk K)
    {τ' : PowerSeriesHom vk K' (Fin q.N)} (h : IsExtensionFixing i v q.τ τ') : MapsFieldOfDefinitionToPowerSeries vk τ' := by
  obtain ⟨p', ⟨⟨hN, -, -, hco⟩, hv⟩, -⟩ := (hG.extM hV).2 q
  have h2 : IsExtensionFixing i v q.τ (renameVars (vk := vk) (finCongr hN) p'.τ) := by
    refine ⟨fun f d => ?_, fun a => by rw [renameVars_apply (vk := vk), hv, renameEquiv_C]⟩
    obtain ⟨hf, he⟩ := hco ⟨f, Algebra.mem_top⟩ (Finsupp.equivMapDomain (finCongr hN).symm d)
    have hd : Finsupp.equivMapDomain (finCongr hN) (Finsupp.equivMapDomain (finCongr hN).symm d) = d := by ext a; simp
    have he' : coeff (Finsupp.equivMapDomain (finCongr hN).symm d) (p'.τ (i f)) =
        i (coeff (Finsupp.equivMapDomain (finCongr hN) (Finsupp.equivMapDomain (finCongr hN).symm d)) (q.τ f)) := he
    rw [hd] at he'
    rw [renameVars_apply (vk := vk), coeff_renameEquiv]; exact he'
  rw [isExtensionFixing_unique hV h h2]; exact mapsFieldOfDefinitionToPowerSeries_renameVars _ p'.lev

noncomputable def extendPresentation [Finite ι] (hG : GaussExtensionProperties vk) {i : K →ₐ[k] K'} {v : ι → K'} (hV : IsPurelyTranscendentalBy i v) (q : LocalPresentation vk K) : LocalPresentation vk K' where
  N := q.N
  τ := Classical.choose ((hG.extM hV).1 q.τ q.id0)
  id0 := (Classical.choose_spec ((hG.extM hV).1 q.τ q.id0)).1
  T := i q.T
  ε := q.ε
  expansion_radius := by
    classical
    ext d
    rw [(Classical.choose_spec ((hG.extM hV).1 q.τ q.id0)).2.1, q.expansion_radius, coeff_C, coeff_C]
    split_ifs <;> simp
  lev := mapsFieldOfDefinitionToPowerSeries_of_isExtensionFixing hG hV q (Classical.choose_spec ((hG.extM hV).1 q.τ q.id0)).2

theorem isExtensionFixing_extendPresentation [Finite ι] (hG : GaussExtensionProperties vk) {i : K →ₐ[k] K'} {v : ι → K'} (hV : IsPurelyTranscendentalBy i v) (q : LocalPresentation vk K) :
    IsExtensionFixing i v q.τ (extendPresentation hG hV q).τ := (Classical.choose_spec ((hG.extM hV).1 q.τ q.id0)).2

theorem exists_isVariableTorus (hPowerSeriesExtension : PowerSeriesExtensionProperties vk) {s : ℕ} {i : K →ₐ[k] K'} {v : Fin s → K'} (hV : IsPurelyTranscendentalBy i v) (b : Fin s) :
    ∃ τ : PowerSeriesHom vk K' Unit, IsVariableTorus i v b τ := by
  classical
  obtain ⟨τ, -, h1, h2⟩ := hPowerSeriesExtension.ext i v ((const vk Unit).comp i)
    (fun b' => if b' = b then C (v b') * (1 + X ()) else C (v b')) hV.1 hV.2
    (fun f => by simp only [AlgHom.comp_apply, const_apply, constantCoeff_C])
    (fun b' => by split_ifs <;> simp)
  exact ⟨τ, fun f => by rw [h1]; simp only [AlgHom.comp_apply, const_apply], h2⟩

theorem mapsFieldOfDefinitionToPowerSeries_of_coeff_mem_closure [Finite ι] {i : K →ₐ[k] K'} {v : ι → K'} (hV : IsPurelyTranscendentalBy i v) {τ : PowerSeriesHom vk K' σ} (hτ : IsDeformationMap τ)
    {K₀ : Subfield K} (hK₀ : IsFieldOfDefinition vk K₀)
    (h1 : ∀ f ∈ K₀, ∀ d, coeff d (τ (i f)) ∈ Subfield.closure ((i : K → K') '' (K₀ : Set K) ∪ Set.range v))
    (h2 : ∀ a d, coeff d (τ (v a)) ∈ Subfield.closure ((i : K → K') '' (K₀ : Set K) ∪ Set.range v)) : MapsFieldOfDefinitionToPowerSeries vk τ := by
  haveI := Fintype.ofFinite ι
  refine mapsFieldOfDefinitionToPowerSeries_of_generators τ hτ (isFieldOfDefinition_cube vk i ι v (fun _ => 1) ⟨fun _ => Nat.one_pos, hV.1, hV.2⟩ K₀ hK₀)
    ((i : K → K') '' (K₀ : Set K) ∪ Set.range v) le_rfl ?_
  rintro _ (⟨f, hf, rfl⟩ | ⟨a, rfl⟩) d
  · exact h1 f hf d
  · exact h2 a d

theorem exists_isFieldOfDefinition_of_isPurelyTranscendentalBy [Finite ι] {i : K →ₐ[k] K'} {v : ι → K'} (hV : IsPurelyTranscendentalBy i v) (hlev : ∃ K₀ : Subfield K, IsFieldOfDefinition vk K₀) :
    ∃ K₀ : Subfield K', IsFieldOfDefinition vk K₀ := by
  haveI := Fintype.ofFinite ι
  obtain ⟨K₀, hK₀⟩ := hlev
  exact ⟨_, isFieldOfDefinition_cube vk i ι v (fun _ => 1) ⟨fun _ => Nat.one_pos, hV.1, hV.2⟩ K₀ hK₀⟩

theorem coeff_C_mul_one_add_X_mem_subfield {L : Subfield K'} {c : K'} (hc : c ∈ L) (l : σ) (d : σ →₀ ℕ) :
    coeff d (C c * (1 + X l) : MvPowerSeries σ K') ∈ L := by
  classical
  rw [coeff_C_mul, map_add, coeff_one, coeff_X]
  refine mul_mem hc (add_mem ?_ ?_) <;> split_ifs <;> first | exact one_mem _ | exact zero_mem _

theorem coeff_C_mem_subfield {L : Subfield K'} {c : K'} (hc : c ∈ L) (d : σ →₀ ℕ) : coeff d (C c : MvPowerSeries σ K') ∈ L := by
  classical
  rw [coeff_C]; split_ifs
  · exact hc
  · exact zero_mem _

theorem mapsFieldOfDefinitionToPowerSeries_of_isVariableTorus (hlev : ∃ K₀ : Subfield K, IsFieldOfDefinition vk K₀) {s : ℕ} {i : K →ₐ[k] K'} {v : Fin s → K'}
    (hV : IsPurelyTranscendentalBy i v) {b : Fin s} {τ : PowerSeriesHom vk K' Unit} (h : IsVariableTorus i v b τ) : MapsFieldOfDefinitionToPowerSeries vk τ := by
  obtain ⟨K₀, hK₀⟩ := hlev
  refine mapsFieldOfDefinitionToPowerSeries_of_coeff_mem_closure hV (isDeformationMap_of_isVariableTorus hV h) hK₀ (fun f hf d => ?_) (fun a d => ?_)
  · have hm : i f ∈ Subfield.closure ((i : K → K') '' (K₀ : Set K) ∪ Set.range v) :=
      Subfield.subset_closure (Or.inl ⟨f, hf, rfl⟩)
    rw [h.1]; exact coeff_C_mem_subfield hm d
  · have hv : v a ∈ Subfield.closure ((i : K → K') '' (K₀ : Set K) ∪ Set.range v) :=
      Subfield.subset_closure (Or.inr ⟨a, rfl⟩)
    rw [h.2]; split_ifs
    · exact coeff_C_mul_one_add_X_mem_subfield hv _ d
    · exact coeff_C_mem_subfield hv d

end
end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExtensionFixing
