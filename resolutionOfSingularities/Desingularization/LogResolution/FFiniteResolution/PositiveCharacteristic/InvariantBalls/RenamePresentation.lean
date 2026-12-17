import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.TorusFamilyInvariance
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ExtensionFixingPresentations
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ σ' : Type}

noncomputable def rename (e : σ ≃ σ') (τ : PowerSeriesHom k K σ) : PowerSeriesHom k K σ' :=
  ((renameEquiv K e).toAlgHom.restrictScalars (⊥ : Subfield k)).comp τ

theorem renameEquiv_eq_rename (e : σ ≃ σ') (F : MvPowerSeries σ K) : renameEquiv K e F = MvPowerSeries.rename (⇑e) F := rfl

theorem rename_apply (e : σ ≃ σ') (τ : PowerSeriesHom k K σ) (f : K) : rename e τ f = renameEquiv K e (τ f) := rfl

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

theorem isConstantCoeffSection_rename (e : σ ≃ σ') {τ : PowerSeriesHom k K σ} (h : IsConstantCoeffSection τ) : IsConstantCoeffSection (rename e τ) := by
  intro f; rw [rename_apply, renameEquiv_eq_rename, constantCoeff_rename, h f]

theorem preserves_rename_iff (e : σ ≃ σ') (τ : PowerSeriesHom k K σ) (S : Set K) : Preserves (rename e τ) S ↔ Preserves τ S := by
  constructor
  · intro h f hf; exact (hasCoeffsIn_renameEquiv_iff e _ S).1 (h f hf)
  · intro h f hf; exact (hasCoeffsIn_renameEquiv_iff e _ S).2 (h f hf)

theorem isUnitMultiple_of_rename (e : σ ≃ σ') (τ : PowerSeriesHom k K σ) {S : Set K} {m : K} (h : IsUnitMultiple S (rename e τ) m) :
    IsUnitMultiple S τ m := by
  obtain ⟨u, hu, hu1, hm⟩ := h
  refine ⟨(renameEquiv K e).symm u, ?_, ?_, ?_⟩
  · rw [renameEquiv_symm]; exact (hasCoeffsIn_renameEquiv_iff e.symm u S).2 hu
  · rw [renameEquiv_symm, renameEquiv_eq_rename, constantCoeff_rename, hu1]
  · have : τ m = (renameEquiv K e).symm (rename e τ m) := by rw [rename_apply, AlgEquiv.symm_apply_apply]
    rw [this, hm, map_mul, ← renameEquiv_C e.symm m, ← renameEquiv_symm]

theorem preservesRingAndMonomials_of_rename {η : SeminormPoint k K} (C₁ : LogRegularLocalRing η) (e : σ ≃ σ') (τ : PowerSeriesHom k K σ) (h : C₁.PreservesRingAndMonomials (rename e τ)) :
    C₁.PreservesRingAndMonomials τ :=
  ⟨(preserves_rename_iff e τ _).1 h.1, fun i => isUnitMultiple_of_rename e τ (h.2 i)⟩

noncomputable def presentationOfMove (τ : PowerSeriesHom k K Unit) (h : IsConstantCoeffSection τ) : LocalPresentation k K where
  N := 1
  τ := rename finOneEquiv.symm τ
  id0 := isConstantCoeffSection_rename _ h
  T := 0
  ε := fun _ => true
  apply_radius := by rw [map_zero, map_zero]

theorem presentationOfMove_expansion (τ : PowerSeriesHom k K Unit) (h : IsConstantCoeffSection τ) : (presentationOfMove τ h).τ = rename finOneEquiv.symm τ := rfl

section
variable {K' : Type u} [Field K'] [Algebra k K'] {ι : Type}

noncomputable def extendPresentation (hG : GaussExtensionProperties k) {i : K →ₐ[k] K'} {v : ι → K'} (hV : IsPureTranscendentalBy i v) (q : LocalPresentation k K) : LocalPresentation k K' where
  N := q.N
  τ := Classical.choose ((hG.extM hV).1 q.τ q.id0)
  id0 := (Classical.choose_spec ((hG.extM hV).1 q.τ q.id0)).1
  T := i q.T
  ε := q.ε
  apply_radius := by
    classical
    ext d
    rw [(Classical.choose_spec ((hG.extM hV).1 q.τ q.id0)).2.1, q.apply_radius, coeff_C, coeff_C]
    split_ifs <;> simp

theorem isExtensionFixing_extendPresentation (hG : GaussExtensionProperties k) {i : K →ₐ[k] K'} {v : ι → K'} (hV : IsPureTranscendentalBy i v) (q : LocalPresentation k K) :
    IsExtensionFixing i v q.τ (extendPresentation hG hV q).τ := (Classical.choose_spec ((hG.extM hV).1 q.τ q.id0)).2

theorem exists_isTorusOfVariable (hPowerSeriesHomExtensionLaws : PowerSeriesHomExtensionLaws k) {s : ℕ} {i : K →ₐ[k] K'} {v : Fin s → K'} (hV : IsPureTranscendentalBy i v) (b : Fin s) :
    ∃ τ : PowerSeriesHom k K' Unit, IsTorusOfVariable i v b τ := by
  classical
  obtain ⟨τ, -, h1, h2⟩ := hPowerSeriesHomExtensionLaws.ext i v ((constMove k Unit).comp (Desingularization.LogResolution.FFiniteRings.PDegree.algHomBotOfRingHom i.toRingHom))
    (fun b' => if b' = b then C (v b') * (1 + X ()) else C (v b')) hV.1 hV.2
    (fun f => by simp only [AlgHom.comp_apply, Desingularization.LogResolution.FFiniteRings.PDegree.algHomBotOfRingHom_apply, constant_apply_eq_C, constantCoeff_C]; rfl)
    (fun b' => by split_ifs <;> simp)
  exact ⟨τ, fun f => by rw [h1]; simp only [AlgHom.comp_apply, Desingularization.LogResolution.FFiniteRings.PDegree.algHomBotOfRingHom_apply, constant_apply_eq_C]; rfl, h2⟩

end
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ExtensionFixingPresentations
