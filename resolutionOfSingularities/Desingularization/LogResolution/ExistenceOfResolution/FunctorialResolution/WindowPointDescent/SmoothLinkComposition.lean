import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartOverUntiltPointOfHom
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ReducedSections.ReducedOverSmooth
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.LiftConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.StrictNormalCrossingsOfTilt
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.ChartIndependence
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowColorCharts.AgreementWithChartColors
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.Definitions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.SmoothLinkInvariants
import Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.AffineIdealSheaves
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowPointDescent.SmoothLinkComposition
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowPointDescent.isWindowDataHom_comp {s : ℕ} {X X' Y : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s} {f : X'.V ⟶ X.V} {g : Y.V ⟶ X'.V} (hf : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsWindowDataHom X X' f)
    (hg : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsWindowDataHom X' Y g) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsWindowDataHom X Y (g ≫ f) := by
  obtain ⟨⟨hs, hπ, hB⟩, hT, hr, hstr⟩ := hf
  obtain ⟨⟨hs', hπ', hB'⟩, hT', hr', hstr'⟩ := hg
  refine ⟨⟨?_, ?_, fun n => ?_⟩, ?_, hr'.trans hr, ?_⟩
  · have := hs
    have := hs'
    infer_instance
  · rw [hπ', hπ, Scheme.IdealSheafData.comap_comp]
  · rw [hB' n, hB n]
    rfl
  · rw [hT', hT, Scheme.IdealSheafData.comap_comp]
  · rw [Category.assoc, hstr, hstr']

section
variable {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowPointDescent.untiltIdealNorm_eq_of_sameDomain (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (j j' : χ.S →+* WittVector p O)
    (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.SameDomain χ.C j j') (K : V.IdealSheafData) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j K = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j' K := by
  obtain ⟨I, hI⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.exists_eq_specIdealSheaf (K.comap χ.c)
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.ideal_norm_eq_sSup Vp K χ j I hI (j (χ.C.equation p)) rfl (RingHom.id _) (fun _ => rfl),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.ideal_norm_eq_sSup Vp K χ j' I hI (j (χ.C.equation p)) h.1.symm (Ideal.quotEquivOfEq h.1.symm).toRingHom
      (fun w => Ideal.quotEquivOfEq_mk _ w)]
  congr 4
  refine Ideal.Quotient.ringHom_ext (RingHom.ext fun s => ?_)
  simp only [RingHom.comp_apply, Ideal.quotientMap_mk, RingHom.id_apply, RingEquiv.toRingHom_eq_coe,
    RingEquiv.coe_toRingHom, Ideal.quotEquivOfEq_mk]
  rw [Ideal.Quotient.eq]
  exact h.2 s

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowPointDescent.isSmoothLink_trans {O : Type u} [CommRing O] {s : ℕ} {V₁ V₂ V₃ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.Variety (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p)}
    {B₁ : Fin s → Set V₁.X} {J₁ : V₁.X.IdealSheafData} {B₂ : Fin s → Set V₂.X} {J₂ : V₂.X.IdealSheafData}
    {B₃ : Fin s → Set V₃.X} {J₃ : V₃.X.IdealSheafData}
    {ρ₁ : Spec (CommRingCat.of O) ⟶ V₁.X} {ρ₂ : Spec (CommRingCat.of O) ⟶ V₂.X} {ρ₃ : Spec (CommRingCat.of O) ⟶ V₃.X}
    (h12 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.IsSmoothLink B₁ J₁ B₂ J₂ ρ₁ ρ₂) (h23 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.IsSmoothLink B₂ J₂ B₃ J₃ ρ₂ ρ₃) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.IsSmoothLink B₁ J₁ B₃ J₃ ρ₁ ρ₃ := by
  obtain ⟨s1, -, R, a, b, σ, ha, hb, hc, hJ, hσa, hσb⟩ := h12
  obtain ⟨-, s3, R', a', b', σ', ha', hb', hc', hJ', hσa', hσb'⟩ := h23
  have := ha
  have := hb
  have := ha'
  have := hb'
  have := R.reduced
  have := R.separated
  have := R.lft
  have := R.qc
  have : IsSeparated V₂.s := V₂.separated
  have e' : a' ≫ V₂.s = R'.s := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.hom_to_spec_zmod_ext _ _
  have : IsSeparated (a' ≫ V₂.s) := by rw [e']; exact R'.separated
  have : QuasiCompact (a' ≫ V₂.s) := by rw [e']; exact R'.qc
  have : IsSeparated a' := IsSeparated.of_comp a' V₂.s
  have : QuasiCompact a' := QuasiCompact.of_comp a' V₂.s
  let P : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.Variety (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p) :=
    { X := pullback b a'
      s := pullback.fst b a' ≫ R.s
      reduced := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.reduced_of_smooth_over_reduced _ _ (pullback.fst b a')
      separated := inferInstance
      lft := inferInstance
      qc := inferInstance }
  have hcond : ∀ x : ↥(pullback b a'), b.base ((pullback.fst b a').base x) = a'.base ((pullback.snd b a').base x) := by
    intro x
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, pullback.condition]
  refine ⟨s1, s3, P, pullback.fst b a' ≫ a, pullback.snd b a' ≫ b', pullback.lift σ σ' (by rw [hσb, hσa']),
    (inferInstance : Smooth (pullback.fst b a' ≫ a)), (inferInstance : Smooth (pullback.snd b a' ≫ b')),
    fun m => ?_, ?_, by rw [pullback.lift_fst_assoc, hσa], by rw [pullback.lift_snd_assoc, hσb']⟩
  · ext x
    have e1 := Set.ext_iff.mp (hc m) ((pullback.fst b a').base x)
    have e2 := Set.ext_iff.mp (hc' m) ((pullback.snd b a').base x)
    simp only [Set.mem_preimage, Scheme.Hom.comp_apply] at e1 e2 ⊢
    rw [e1, hcond x, e2]
  · rw [Scheme.IdealSheafData.comap_comp, hJ, ← Scheme.IdealSheafData.comap_comp, pullback.condition,
      Scheme.IdealSheafData.comap_comp, hJ', ← Scheme.IdealSheafData.comap_comp]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowPointDescent.SmoothLinkComposition
