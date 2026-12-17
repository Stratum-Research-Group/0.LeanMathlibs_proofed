import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedRunExistence.SaturatedIdeals
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataEtalePullback.EtalePullback
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTower
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTowerSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.IdealSheafCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.IdealSheafCorrespondenceSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedRunExistence.EqualityOpens
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedRunExistence.stage_eq_comap_of_isBlowupTower (Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s) {s0 : ℕ} {X0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s0} {T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowTower X0} {I : X0.V.IdealSheafData}
    {L : ℕ} {Θ : ℕ → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowConstants} {D : ℕ → ℕ} {J K : ∀ j, (T.level j).2.V.IdealSheafData}
    (hT : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsBlowupTower Tr T I L Θ D J K) : ∀ j ≤ L,
    (T.level j).2.π = X0.π.comap (T.toBase j) ∧ (T.level j).2.Tm = X0.Tm.comap (T.toBase j) ∧
      T.toBase j ≫ X0.str = (T.level j).2.str
  | 0, _ => ⟨(Scheme.IdealSheafData.comap_id _).symm, (Scheme.IdealSheafData.comap_id _).symm, Category.id_comp _⟩
  | j + 1, hj => by
    obtain ⟨h1, h2, h3⟩ := stage_eq_comap_of_isBlowupTower Tr hT j (by omega)
    obtain ⟨-, -, -, -, -, -, hπ, hTm, -, -, hstr, -⟩ := hT j (by omega)
    refine ⟨?_, ?_, ?_⟩
    · rw [hπ, h1, ← Scheme.IdealSheafData.comap_comp]; rfl
    · rw [hTm, h2, ← Scheme.IdealSheafData.comap_comp]; rfl
    · change (T.ν j ≫ T.toBase j) ≫ X0.str = _
      rw [Category.assoc, h3, hstr]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedRunExistence.principalIdealSheaf_pow_le_comap {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f] (g : Γ(Y, ⊤)) (k : ℕ)
    (J : Y.IdealSheafData) (hJ : Scheme.IdealSheafData.ofIdealTop (Ideal.span {g ^ k}) ≤ J) (U : X.affineOpens) :
    ((Scheme.IdealSheafData.ofIdealTop (Ideal.span {g})).comap f).ideal U ^ k ≤ (J.comap f).ideal U := by
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion, Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion]
  refine (Ideal.le_comap_pow _ k).trans (Ideal.comap_mono ?_)
  refine le_trans ?_ (hJ _)
  rw [Scheme.IdealSheafData.ofIdealTop_ideal, Scheme.IdealSheafData.ofIdealTop_ideal, ← Ideal.map_pow,
    Ideal.span_singleton_pow]

section
variable {V : Scheme.{u}} (A B : V.IdealSheafData)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedRunExistence.equalizerOpen : V.Opens := ⨆ (W : V.affineOpens) (_ : A.ideal W = B.ideal W), W.1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedRunExistence.mem_equalizerOpen_iff (x : V) : x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedRunExistence.equalizerOpen A B ↔ ∃ W : V.affineOpens, x ∈ W.1 ∧ A.ideal W = B.ideal W := by
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedRunExistence.equalizerOpen, TopologicalSpace.Opens.mem_iSup]
  exact ⟨fun ⟨W, hW, hx⟩ => ⟨W, hx, hW⟩, fun ⟨W, hx, hW⟩ => ⟨W, hW, hx⟩⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedRunExistence.comap_equalizerOpen : A.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedRunExistence.equalizerOpen A B).ι = B.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedRunExistence.equalizerOpen A B).ι := by
  set O := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedRunExistence.equalizerOpen A B with hO
  refine Scheme.IdealSheafData.ext_of_iSup_eq_top
    (ι := {W : O.toScheme.affineOpens // ∃ W' : V.affineOpens, A.ideal W' = B.ideal W' ∧ O.ι ''ᵁ W.1 ≤ W'.1})
    (fun W => W.1) ?_ ?_
  · rw [eq_top_iff]
    intro y _
    obtain ⟨W', hyW', hW'⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedRunExistence.mem_equalizerOpen_iff A B y.1).mp y.2
    have hy : y ∈ O.ι ⁻¹ᵁ W'.1 := by
      change O.ι y ∈ W'.1
      exact hyW'
    obtain ⟨_, ⟨W'', hW'', rfl⟩, hyW'', hsub⟩ :=
      O.toScheme.isBasis_affineOpens.exists_subset_of_mem_open hy (O.ι ⁻¹ᵁ W'.1).isOpen
    refine TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨⟨W'', hW''⟩, W', hW', ?_⟩, hyW''⟩
    rintro _ ⟨z, hz, rfl⟩
    exact hsub hz
  · rintro ⟨W, W', hAB, hle⟩
    rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion, Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion]
    congr 1
    exact (A.map_ideal (U := ⟨O.ι ''ᵁ W, W.2.image_of_isOpenImmersion O.ι⟩) (V := W') hle).symm.trans
      ((congrArg (Ideal.map _) hAB).trans
        (B.map_ideal (U := ⟨O.ι ''ᵁ W, W.2.image_of_isOpenImmersion O.ι⟩) (V := W') hle))

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedRunExistence.isNoetherian_windowData {s : ℕ} (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) : IsNoetherian X.V := by
  obtain ⟨-, hlft, hqc, -⟩ := X.crs
  have : IsNoetherianRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) := _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.isNoetherianRing_intLocalizationAtPrime p
  have : CompactSpace X.V := QuasiCompact.compactSpace_of_compactSpace X.str
  exact { __ := LocallyOfFiniteType.isLocallyNoetherian X.str }

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedRunExistence.restrictWindowData {s : ℕ} (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (O : X.V.Opens) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s :=
  haveI := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedRunExistence.isNoetherian_windowData X
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataEtalePullback.pullback X O.ι

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedRunExistence.restrictWindowData_scheme {s : ℕ} (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (O : X.V.Opens) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedRunExistence.restrictWindowData X O).V = O.toScheme := rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedRunExistence.isWindowDataHom_restrictWindowData {s : ℕ} (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (O : X.V.Opens) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsWindowDataHom X (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedRunExistence.restrictWindowData X O) O.ι :=
  have hs : Smooth (O.ι : O.toScheme ⟶ X.V) := inferInstance
  ⟨⟨hs, rfl, fun _ => rfl⟩, rfl, rfl, rfl⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedRunExistence.EqualityOpens
