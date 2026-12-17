import Desingularization.HironakaResolution.Blowup.BlowupExistence
import Desingularization.HironakaResolution.Blowup.BlowupOpenCover
import Desingularization.HironakaResolution.Blowup.BlowupProper
import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.FiniteOverBlowup.EventualFiniteness
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalChartCover.EffectiveCartierPullback
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.BlowupPrincipalChartCover
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.LocallyPrincipalNonZeroDivisorSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.NormalizedBlowupComp
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalChartCover.FinitenessOfBlowup
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

set_option maxHeartbeats 1000000 in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalChartCover.exists_isFinite_of_isBlowup_composedIdeal {X W₁ W₂ : Scheme.{u}} [IsNoetherian X] (π₁ : W₁ ⟶ X) (π₂ : W₂ ⟶ W₁) (I : X.IdealSheafData)
    (J : W₁.IdealSheafData) (h₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong π₁ I) (h₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup π₂ J) :
    ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ (B : Scheme.{u}) (b : B ⟶ X) (ν : W₂ ⟶ B),
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong b (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.kernelOfPowMul π₁ I J d) → ν ≫ b = π₂ ≫ π₁ → IsFinite ν := by
  have hPr : IsProper π₁ := _root_.Desingularization.Blowup.isProper_of_isBlowupAlongIdealSheaf h₁
  have hIW : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor (I.comap (π₂ ≫ π₁)) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalChartCover.isEffectiveCartier_comap_comp h₁ h₂
  have hJW : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor (J.comap π₂) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.isLocallyPrincipalNonZeroDivisor_comap_of_isNormalizedBlowup h₂
  obtain ⟨d₀, hd⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalChartCover.eventually_comap_kernelOfPowMul_eq_pow_mul π₁ I J h₁
  obtain ⟨d₁, hd₁⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalChartCover.exists_isEffectiveCartier_composedIdeal_comap π₁ π₂ I J h₁ h₂
  refine ⟨d₀ + d₁ + 1, fun d hdd B b ν hb hνb => ?_⟩
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  have hKd : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.kernelOfPowMul π₁ I J (e + 1)).comap π₁ = (I.comap π₁) ^ (e + 1) * J := hd _ (by omega)
  have hKd' : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.kernelOfPowMul π₁ I J e).comap π₁ = (I.comap π₁) ^ e * J := hd _ (by omega)
  have hKW : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.kernelOfPowMul π₁ I J (e + 1)).comap (ν ≫ b)) := by
    rw [hνb]; exact hd₁ _ (by omega)
  have hle : I * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.kernelOfPowMul π₁ I J e ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.kernelOfPowMul π₁ I J (e + 1) := by
    show I * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.kernelOfPowMul π₁ I J e ≤ ((I.comap π₁) ^ (e + 1) * J).map π₁
    rw [Scheme.IdealSheafData.le_map_iff_comap_le, _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul, hKd', ← mul_assoc,
      ← pow_succ']
  have heq : (I * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.kernelOfPowMul π₁ I J e).comap (ν ≫ b) = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.kernelOfPowMul π₁ I J (e + 1)).comap (ν ≫ b) := by
    rw [hνb, Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.kernelOfPowMul π₁ I J (e + 1)),
      _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul, hKd', hKd, ← mul_assoc, ← pow_succ']
  obtain ⟨B₁, b₁, ν₁, hb₁, hν₁, hfin₁⟩ : ∃ (B₁ : Scheme.{u}) (b₁ : B₁ ⟶ X) (ν₁ : W₁ ⟶ B₁),
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong b₁ I ∧ ν₁ ≫ b₁ = π₁ ∧ IsFinite ν₁ :=
    ⟨W₁, π₁, 𝟙 W₁, h₁, Category.id_comp _, inferInstance⟩
  obtain ⟨B₂, b₂, ν₂, hb₂, hν₂, hfin₂, -, -⟩ := h₂
  have : IsLocallyNoetherian W₁ := LocallyOfFiniteType.isLocallyNoetherian π₁
  have : IsProper b := _root_.Desingularization.Blowup.isProper_of_isBlowupAlongIdealSheaf hb
  have : IsProper b₂ := _root_.Desingularization.Blowup.isProper_of_isBlowupAlongIdealSheaf hb₂
  have : IsProper π₂ := hν₂ ▸ (inferInstance : IsProper (ν₂ ≫ b₂))
  have : IsProper (ν ≫ b) := hνb ▸ (inferInstance : IsProper (π₂ ≫ π₁))
  have : IsProper ν := IsProper.of_comp ν b
  rw [IsFinite.iff_isProper_and_locallyQuasiFinite]
  refine ⟨inferInstance, ?_⟩
  rw [← Scheme.Hom.quasiFiniteLocus_eq_top_iff]
  refine eq_top_iff.2 fun w _ => ?_
  rw [Scheme.Hom.mem_quasiFiniteLocus]
  obtain ⟨V, a, g, hyV, hg, hKV, ha, hIV⟩ :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.FiniteOverBlowup.exists_affine_principal_generators b ν I (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.kernelOfPowMul π₁ I J (e + 1)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.kernelOfPowMul π₁ I J e) hb.1 hKW hle heq w
  have hECV : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor (I.comap (V.1.ι ≫ b)) := by
    rw [Scheme.IdealSheafData.comap_comp]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.FiniteOverBlowup.isEffectiveCartier_comap_affineOpen _ V a ha hIV
  obtain ⟨β, hβ⟩ : ∃ β : V.1.toScheme ⟶ B₁, β ≫ b₁ = V.1.ι ≫ b :=
    ⟨_, _root_.Desingularization.Blowup.IsBlowupAlongIdealSheaf.lift_comp hb₁ _ hECV⟩
  have hw : w ∈ ν ⁻¹ᵁ V.1 := hyV
  have hν' : (ν ∣_ V.1) ≫ V.1.ι = (ν ⁻¹ᵁ V.1).ι ≫ ν := morphismRestrict_ι ν V.1
  have hIO : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor (I.comap ((ν ⁻¹ᵁ V.1).ι ≫ π₂ ≫ π₁)) := by
    rw [Scheme.IdealSheafData.comap_comp]
    exact _root_.Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor.comap_of_isOpenImmersion hIW _
  have hcomm : ((ν ⁻¹ᵁ V.1).ι ≫ π₂) ≫ ν₁ = (ν ∣_ V.1) ≫ β := by
    refine _root_.Desingularization.Blowup.IsBlowupAlongIdealSheaf.hom_ext hb₁ hIO ?_ ?_
    · simp only [Category.assoc, hν₁]
    · simp only [Category.assoc, hβ]
      rw [reassoc_of% hν', hνb]
  have : IsFinite ν₁ := hfin₁
  have : IsFinite ν₂ := hfin₂
  obtain ⟨θ, hθfst, hθsnd⟩ : ∃ θ : (ν ⁻¹ᵁ V.1).toScheme ⟶ pullback ν₁ β,
      θ ≫ pullback.fst ν₁ β = (ν ⁻¹ᵁ V.1).ι ≫ π₂ ∧ θ ≫ pullback.snd ν₁ β = ν ∣_ V.1 :=
    ⟨pullback.lift _ _ hcomm, pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
  have : QuasiCompact (θ ≫ pullback.snd ν₁ β) := by rw [hθsnd]; infer_instance
  have : QuasiCompact θ := QuasiCompact.of_comp θ (pullback.snd ν₁ β)
  obtain ⟨_, ⟨U₁, hU₁, rfl⟩, hpU₁, -⟩ := W₁.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (pullback.fst ν₁ β (θ.imageι (θ.toImage ⟨w, hw⟩)))) isOpen_univ
  obtain ⟨_, ⟨UP, hUP, rfl⟩, hpUP, -⟩ := (pullback ν₁ β).isBasis_affineOpens.exists_subset_of_mem_open
    (show θ.imageι (θ.toImage ⟨w, hw⟩) ∈ pullback.fst ν₁ β ⁻¹ᵁ U₁ from hpU₁)
    (pullback.fst ν₁ β ⁻¹ᵁ U₁).2
  let Us : θ.image.affineOpens := ⟨θ.imageι ⁻¹ᵁ UP, hUP.preimage θ.imageι⟩
  have hpUs : θ.toImage ⟨w, hw⟩ ∈ Us.1 := hpUP
  have hUc : Us.1 ≤ (θ.imageι ≫ pullback.snd ν₁ β ≫ V.1.ι) ⁻¹ᵁ V.1 := fun z _ => by simp
  have hc : (θ.imageι ≫ pullback.snd ν₁ β ≫ V.1.ι) ≫ b = (θ.imageι ≫ pullback.fst ν₁ β) ≫ π₁ := by
    simp only [Category.assoc, ← hβ, ← hν₁]
    rw [pullback.condition_assoc]
  set gS := ((θ.imageι ≫ pullback.snd ν₁ β ≫ V.1.ι).appLE V.1 Us.1 hUc).hom g with hgS_def
  set aS := ((θ.imageι ≫ pullback.snd ν₁ β ≫ V.1.ι).appLE V.1 Us.1 hUc).hom a with haS_def
  have hKS : ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.kernelOfPowMul π₁ I J (e + 1)).comap ((θ.imageι ≫ pullback.snd ν₁ β ≫ V.1.ι) ≫ b)).ideal Us =
      Ideal.span {gS} := by
    rw [Scheme.IdealSheafData.comap_comp, _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_ideal_eq_map_appLE _ _ V Us hUc, hKV,
      Ideal.map_span, Set.image_singleton]
  have hIS : (I.comap ((θ.imageι ≫ pullback.snd ν₁ β ≫ V.1.ι) ≫ b)).ideal Us = Ideal.span {aS} := by
    rw [Scheme.IdealSheafData.comap_comp, _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_ideal_eq_map_appLE _ _ V Us hUc, hIV,
      Ideal.map_span, Set.image_singleton]
  have hrel : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.kernelOfPowMul π₁ I J (e + 1)).comap ((θ.imageι ≫ pullback.snd ν₁ β ≫ V.1.ι) ≫ b) =
      (I.comap ((θ.imageι ≫ pullback.snd ν₁ β ≫ V.1.ι) ≫ b)) ^ (e + 1) *
        J.comap (θ.imageι ≫ pullback.fst ν₁ β) := by
    rw [hc, Scheme.IdealSheafData.comap_comp _ (θ.imageι ≫ pullback.fst ν₁ β) π₁, hKd,
      _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul, _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow, ← Scheme.IdealSheafData.comap_comp]
  have hrelU : Ideal.span {gS} = Ideal.span {aS} ^ (e + 1) *
      (J.comap (θ.imageι ≫ pullback.fst ν₁ β)).ideal Us := by
    rw [← hKS, ← hIS, hrel, Scheme.IdealSheafData.ideal_mul, Scheme.IdealSheafData.ideal_pow, Pi.mul_apply,
      Pi.pow_apply]
  have hcomp : θ.toImage ≫ (θ.imageι ≫ pullback.snd ν₁ β ≫ V.1.ι) ≫ b = (ν ⁻¹ᵁ V.1).ι ≫ ν ≫ b := by
    simp only [Category.assoc]
    rw [reassoc_of% θ.toImage_imageι, reassoc_of% hθsnd, reassoc_of% hν']
  have hEC : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.kernelOfPowMul π₁ I J (e + 1)).comap
      (θ.toImage ≫ (θ.imageι ≫ pullback.snd ν₁ β ≫ V.1.ι) ≫ b)) := by
    rw [hcomp, Scheme.IdealSheafData.comap_comp]
    exact _root_.Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor.comap_of_isOpenImmersion hKW _
  have hs := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.FiniteOverBlowup.section_mem_nonZeroDivisors hEC (θ.toImage ⁻¹ᵁ Us.1) ((θ.toImage.app Us.1).hom gS) (fun W hW => by
    rw [Scheme.IdealSheafData.comap_comp, _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_ideal_eq_map_appLE _ _ Us W hW, hKS,
      Ideal.map_span, Set.image_singleton]
    rfl)
  have hgS : gS ∈ nonZeroDivisors Γ(θ.image, Us.1) := by
    rw [mem_nonZeroDivisors_iff_right]
    intro x hx
    apply θ.toImage_app_injective ⟨UP, hUP⟩
    rw [map_zero]
    exact mem_nonZeroDivisors_iff_right.1 hs _ (by rw [← map_mul, hx, map_zero])
  obtain ⟨j₀, hj₀, hJU⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.FiniteOverBlowup.principal_of_span_eq_pow_mul gS aS _ (e + 1) hrelU hgS
  have hECJ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor (J.comap (Us.1.ι ≫ θ.imageι ≫ pullback.fst ν₁ β)) := by
    rw [Scheme.IdealSheafData.comap_comp]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.FiniteOverBlowup.isEffectiveCartier_comap_affineOpen _ Us j₀ hj₀ hJU
  obtain ⟨γ, hγ⟩ : ∃ γ : Us.1.toScheme ⟶ B₂, γ ≫ b₂ = Us.1.ι ≫ θ.imageι ≫ pullback.fst ν₁ β :=
    ⟨_, _root_.Desingularization.Blowup.IsBlowupAlongIdealSheaf.lift_comp hb₂ _ hECJ⟩
  have hτ : (θ.toImage ∣_ Us.1) ≫ Us.1.ι = (θ.toImage ⁻¹ᵁ Us.1).ι ≫ θ.toImage := morphismRestrict_ι _ _
  have hJ2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor (J.comap ((θ.toImage ⁻¹ᵁ Us.1).ι ≫ (ν ⁻¹ᵁ V.1).ι ≫ π₂)) := by
    rw [Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp]
    exact _root_.Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor.comap_of_isOpenImmersion
      (_root_.Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor.comap_of_isOpenImmersion hJW _) _
  have hτγ : (θ.toImage ∣_ Us.1) ≫ γ = (θ.toImage ⁻¹ᵁ Us.1).ι ≫ (ν ⁻¹ᵁ V.1).ι ≫ ν₂ := by
    refine _root_.Desingularization.Blowup.IsBlowupAlongIdealSheaf.hom_ext hb₂ hJ2 ?_ ?_
    · simp only [Category.assoc, hγ]
      rw [reassoc_of% hτ, reassoc_of% θ.toImage_imageι, hθfst]
    · simp only [Category.assoc, hν₂]
  have : LocallyQuasiFinite ((θ.toImage ∣_ Us.1) ≫ γ) := by rw [hτγ]; infer_instance
  have : LocallyQuasiFinite (θ.toImage ∣_ Us.1) := LocallyQuasiFinite.of_comp _ γ
  have heq2 : (θ.toImage ∣_ Us.1) ≫ Us.1.ι ≫ θ.imageι ≫ pullback.snd ν₁ β =
      (θ.toImage ⁻¹ᵁ Us.1).ι ≫ (ν ∣_ V.1) := by
    rw [reassoc_of% hτ, reassoc_of% θ.toImage_imageι, hθsnd]
  have : LocallyQuasiFinite ((θ.toImage ⁻¹ᵁ Us.1).ι ≫ (ν ∣_ V.1)) := heq2 ▸ inferInstance
  have h1 := ((θ.toImage ⁻¹ᵁ Us.1).ι ≫ (ν ∣_ V.1)).quasiFiniteAt ⟨⟨w, hw⟩, hpUs⟩
  have h1' := (Scheme.Hom.quasiFiniteAt_comp_iff_of_isOpenImmersion (f := (θ.toImage ⁻¹ᵁ Us.1).ι)
    (g := ν ∣_ V.1) (x := ⟨⟨w, hw⟩, hpUs⟩)).1 h1
  have h2 : ((ν ∣_ V.1) ≫ V.1.ι).QuasiFiniteAt ⟨w, hw⟩ :=
    (Scheme.Hom.quasiFiniteAt_comp_iff (f := ν ∣_ V.1) (g := V.1.ι) (x := ⟨w, hw⟩)).2 h1'
  rw [hν'] at h2
  exact (Scheme.Hom.quasiFiniteAt_comp_iff_of_isOpenImmersion (f := (ν ⁻¹ᵁ V.1).ι) (g := ν)
    (x := ⟨w, hw⟩)).1 h2

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalChartCover.FinitenessOfBlowup
