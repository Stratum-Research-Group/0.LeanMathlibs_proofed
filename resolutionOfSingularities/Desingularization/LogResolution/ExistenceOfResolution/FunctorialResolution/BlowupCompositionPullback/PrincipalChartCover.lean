import Desingularization.HironakaResolution.Blowup.BlowupIsoOffCenter
import Desingularization.HironakaResolution.Blowup.BlowupProper
import Desingularization.HironakaResolution.Schemes.AffineOpens
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupComposition.StabilityConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.EventualPowers
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.BlowupIsoOverDenseOpen
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocusAffine
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.NormalizedBlowupSections
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.PrincipalChartCover
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.PrincipalChartCoverComap
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCompositionPullback.PrincipalChartCover
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCompositionPullback.exists_principal_chart_cover {X W : Scheme.{u}} [IsNoetherian X] (π : W ⟶ X) (I : X.IdealSheafData)
    (hb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong π I) (U : X.affineOpens) :
    ∃ (G : Finset Γ(X, U.1)) (O : Γ(X, U.1) → W.Opens),
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.IsPrincipalChartCover (π ⁻¹ᵁ U.1) (π.app U.1).hom (I.ideal U) G O := by
  have hEC := hb.1
  have : IsNoetherianRing Γ(X, U.1) := IsLocallyNoetherian.component_noetherian U
  obtain ⟨G, hG⟩ : (I.ideal U).FG := IsNoetherian.noetherian (I.ideal U)
  refine ⟨G, _, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.isPrincipalChartCover_generatorLocus hEC (fun V h => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.comap_ideal_eq_map_restrict_app _ I U V h) hG (fun a ha => ?_)⟩
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.isAffineOpen_generatorLocus U (𝟙 W) π I hb (by rw [Category.id_comp]; exact hEC) (hG ▸ Ideal.subset_span ha)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCompositionPullback.exists_pow_mul_mem_range_app {X W : Scheme.{u}} [IsNoetherian X] (π : W ⟶ X) [QuasiCompact π]
    (I : X.IdealSheafData) (hb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong π I) (U : X.affineOpens) (s : Γ(W, π ⁻¹ᵁ U.1)) :
    ∃ m : ℕ, ∀ y ∈ I.ideal U ^ m, ∃ r, (π.app U.1).hom y * s = (π.app U.1).hom r := by
  have : IsNoetherianRing Γ(X, U.1) := IsLocallyNoetherian.component_noetherian U
  set ψ := (π.app U.1).hom with hψ
  let Ann : Ideal Γ(X, U.1) :=
    { carrier := {r | ∃ r', ψ r * s = ψ r'}
      add_mem' := fun {a c} ⟨a', ha⟩ ⟨c', hc⟩ => ⟨a' + c', by rw [map_add, add_mul, ha, hc, map_add]⟩
      zero_mem' := ⟨0, by rw [map_zero, zero_mul]⟩
      smul_mem' := fun c {r} ⟨r', h⟩ => ⟨c * r', by rw [smul_eq_mul, map_mul, mul_assoc, h, map_mul]⟩ }
  suffices hrad : I.ideal U ≤ Ann.radical by
    obtain ⟨m, hm⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hrad (IsNoetherian.noetherian _)
    exact ⟨m, fun y hy => hm hy⟩
  intro u hu
  have hbS : IsIso (π ∣_ I.support.compl) := _root_.Desingularization.Blowup.blowupIsIsoOffCenter _ _ π I hb
  have hDS' : X.basicOpen u ≤ I.support.compl := fun z hz => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.notMem_support_of_mem_basicOpen I U hu z hz
  have : IsIso (π ∣_ X.basicOpen u) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.isIso_restrict_of_le π I.support.compl hDS'
  have hbij := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.app_bijective_of_isIso_restrict π (X.basicOpen u)
  have hDU : X.basicOpen u ≤ U.1 := X.basicOpen_le u
  have hPD : π ⁻¹ᵁ X.basicOpen u ≤ π ⁻¹ᵁ U.1 := fun w hw => hDU hw
  obtain ⟨a₀, ha₀⟩ := hbij.2 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.restrict hPD s)
  have := U.2.isLocalization_basicOpen u
  obtain ⟨⟨r', ⟨_, k, rfl⟩⟩, hr'⟩ := IsLocalization.mk'_surjective (Submonoid.powers u) a₀
  have hmk : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.restrict hDU (u ^ k) * a₀ = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.restrict hDU r' := by
    rw [← hr']
    exact IsLocalization.mk'_spec' (M := Submonoid.powers u) (S := Γ(X, X.basicOpen u)) r' ⟨u ^ k, k, rfl⟩
  have hnat : ∀ z, (π.app (X.basicOpen u)).hom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.restrict hDU z) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.restrict hPD (ψ z) := fun z =>
    congrArg (fun g => g.hom z) (π.naturality (homOfLE hDU).op)
  have heq : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.restrict hPD (ψ (u ^ k) * s - ψ r') = 0 := by
    rw [map_sub, map_mul, ← hnat, ← hnat, ← ha₀, ← map_mul, hmk, sub_self]
  have hcpt : IsCompact ((π ⁻¹ᵁ U.1 : W.Opens) : Set W) :=
    QuasiCompact.isCompact_preimage _ U.1.2 U.2.isCompact
  obtain ⟨N, hN0⟩ := exists_pow_mul_eq_zero_of_res_basicOpen_eq_zero_of_isCompact W hcpt
    (ψ (u ^ k) * s - ψ r') (ψ u) (by
      apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.ext_of_germ_eq
      intro w hw
      rw [map_zero]
      have hwD : w ∈ π ⁻¹ᵁ X.basicOpen u := by
        rw [Scheme.preimage_basicOpen]
        exact hw
      show W.presheaf.germ _ w hw (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.restrict (W.basicOpen_le _) _) = 0
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.germ_restrict, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.germ_restrict hPD w hwD, heq, map_zero])
  refine ⟨N + k, u ^ N * r', ?_⟩
  rw [← sub_eq_zero]
  have e : ψ (u ^ (N + k)) * s - ψ (u ^ N * r') = ψ u ^ N * (ψ (u ^ k) * s - ψ r') := by
    rw [pow_add, map_mul, map_mul, map_pow]
    ring
  rw [e, hN0]

end

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.comap_kernel_of_pow_mul_eq : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupComposition.ComapKernelOfPowMulEq.{u} := by
  intro X W _ π I J _ _ hb
  have : IsProper π := _root_.Desingularization.Blowup.isProper_of_isBlowupAlongIdealSheaf hb
  have : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian π
  have : CompactSpace W := QuasiCompact.compactSpace_of_compactSpace π
  have hloc : ∀ w : W, ∃ (V : W.affineOpens) (d₀ : ℕ), w ∈ V.1 ∧ ∀ d ≥ d₀,
      ((I.comap π) ^ d * J).ideal V ≤ ((((I.comap π) ^ d * J).map π).comap π).ideal V := by
    intro w
    obtain ⟨U, hU⟩ := X.exists_affineOpens_mem (π w)
    obtain ⟨G, O, C⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCompositionPullback.exists_principal_chart_cover π I hb U
    obtain ⟨a, ha, hwa⟩ := C.hcov w hU
    have hfg : ∀ a (ha : a ∈ G), (J.ideal ⟨O a, C.hO a ha⟩).FG := fun a ha => by
      have := IsLocallyNoetherian.component_noetherian (X := W) ⟨O a, C.hO a ha⟩
      exact IsNoetherian.noetherian _
    obtain ⟨d₀, hd⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.exists_ideal_pow_mul_le_comap_map π I J U C hfg (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCompositionPullback.exists_pow_mul_mem_range_app π I hb U) ha
    exact ⟨⟨O a, C.hO a ha⟩, d₀, hwa, hd⟩
  choose V d₀ hwV hd using hloc
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun w => ((V w).1 : Set W)) (fun w => (V w).1.2)
    (fun w _ => Set.mem_iUnion.2 ⟨w, hwV w⟩)
  refine ⟨t.sup d₀, fun d hd' => le_antisymm (Scheme.IdealSheafData.comap_map_le _ _) ?_⟩
  refine Scheme.IdealSheafData.le_of_iSup_eq_top (fun i : t => V i.1) ?_
    (fun i => hd i.1 d ((Finset.le_sup (f := d₀) i.2).trans hd'))
  rw [eq_top_iff]
  intro w _
  obtain ⟨i, hi, hwi⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ w))
  exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨i, hi⟩, hwi⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCompositionPullback.PrincipalChartCover
