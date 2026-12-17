import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocusAffine
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.NormalizedBlowupSections
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.LocallyPrincipalNonZeroDivisor
import Desingularization.HironakaResolution.Blowup.BlowupIsoOffCenter
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumWithBlowup
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalChartCover

open Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup

theorem exists_isPrincipalChartCover_of_id_comp_eq {X W : Scheme.{u}} [IsNoetherian X] (π f : W ⟶ X) (hf : 𝟙 W ≫ π = f)
    (I : X.IdealSheafData) (hb : Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong π I) (U : X.affineOpens) :
    ∃ (G : Finset Γ(X, U.1)) (O : Γ(X, U.1) → W.Opens),
      IsPrincipalChartCover (f ⁻¹ᵁ U.1) (f.app U.1).hom (I.ideal U) G O := by
  subst hf
  have hEC : Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor (I.comap (𝟙 W ≫ π)) := by
    rw [Category.id_comp]
    exact hb.1
  have : IsNoetherianRing Γ(X, U.1) := IsLocallyNoetherian.component_noetherian U
  obtain ⟨G, hG⟩ : (I.ideal U).FG := IsNoetherian.noetherian (I.ideal U)
  refine ⟨G, _, isPrincipalChartCover_generatorLocus hEC (fun V h => comap_ideal_eq_map_restrict_app _ I U V h) hG ?_⟩
  intro a ha
  exact isAffineOpen_generatorLocus U (𝟙 W) π I hb hEC (hG ▸ Ideal.subset_span ha)

theorem exists_isPrincipalChartCover_of_isBlowupAlong {X W : Scheme.{u}} [IsNoetherian X] (π : W ⟶ X) (I : X.IdealSheafData)
    (hb : Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong π I) (U : X.affineOpens) :
    ∃ (G : Finset Γ(X, U.1)) (O : Γ(X, U.1) → W.Opens),
      IsPrincipalChartCover (π ⁻¹ᵁ U.1) (π.app U.1).hom (I.ideal U) G O :=
  exists_isPrincipalChartCover_of_id_comp_eq π π (Category.id_comp π) I hb U

theorem exists_pow_mul_mem_range_app_of_isBlowupAlong {X W : Scheme.{u}} [IsNoetherian X] (π : W ⟶ X) [QuasiCompact π]
    (I : X.IdealSheafData) (hb : Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong π I)
    (U : X.affineOpens) (s : Γ(W, π ⁻¹ᵁ U.1)) :
    ∃ m : ℕ, ∀ y ∈ I.ideal U ^ m, ∃ r, (π.app U.1).hom y * s = (π.app U.1).hom r := by
  have : IsNoetherianRing Γ(X, U.1) := IsLocallyNoetherian.component_noetherian U
  set ψ := (π.app U.1).hom with hψ
  let Ann : Ideal Γ(X, U.1) :=
    { carrier := {r | ∃ r', ψ r * s = ψ r'}
      add_mem' := fun {a c} ⟨a', ha⟩ ⟨c', hc⟩ =>
        ⟨a' + c', by rw [map_add, add_mul, ha, hc, map_add]⟩
      zero_mem' := ⟨0, by rw [map_zero, zero_mul]⟩
      smul_mem' := fun c {r} ⟨r', h⟩ =>
        ⟨c * r', by rw [smul_eq_mul, map_mul, mul_assoc, h, map_mul]⟩ }
  suffices hrad : I.ideal U ≤ Ann.radical by
    obtain ⟨m, hm⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hrad (IsNoetherian.noetherian _)
    exact ⟨m, fun y hy => hm hy⟩
  intro u hfI
  have hDS : ∀ z ∈ X.basicOpen u, z ∉ I.support := notMem_support_of_mem_basicOpen I U hfI
  have hbS : IsIso (π ∣_ I.support.compl) := Desingularization.Blowup.blowupIsIsoOffCenter _ _ π I hb
  have hDS' : X.basicOpen u ≤ I.support.compl := fun z hz => hDS z hz
  have : IsIso (π ∣_ (X.basicOpen u)) := isIso_restrict_of_le π I.support.compl hDS'
  have hbij := app_bijective_of_isIso_restrict π (X.basicOpen u)
  have hDU : X.basicOpen u ≤ U.1 := X.basicOpen_le u
  have hPreimageBasicOpenLe : π ⁻¹ᵁ X.basicOpen u ≤ π ⁻¹ᵁ U.1 := fun w hw => hDU hw
  obtain ⟨a₀, ha₀⟩ := hbij.2 (Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.restrict hPreimageBasicOpenLe s)
  have := U.2.isLocalization_basicOpen u
  obtain ⟨⟨r', ⟨_, k, rfl⟩⟩, hr'⟩ := IsLocalization.mk'_surjective (Submonoid.powers u) a₀
  have hmk : Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.restrict hDU (u ^ k) * a₀ = Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.restrict hDU r' := by
    rw [← hr']
    exact IsLocalization.mk'_spec' (M := Submonoid.powers u) (S := Γ(X, X.basicOpen u)) r'
      ⟨u ^ k, k, rfl⟩
  have hnat : ∀ z, (π.app (X.basicOpen u)).hom (Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.restrict hDU z) = Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.restrict hPreimageBasicOpenLe (ψ z) := fun z =>
    congrArg (fun g => g.hom z) (π.naturality (homOfLE hDU).op)
  have heq : Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.restrict hPreimageBasicOpenLe (ψ (u ^ k) * s - ψ r') = 0 := by
    rw [map_sub, map_mul, ← hnat, ← hnat, ← ha₀, ← map_mul, hmk, sub_self]
  have hcpt : IsCompact ((π ⁻¹ᵁ U.1 : W.Opens) : Set W) :=
    QuasiCompact.isCompact_preimage _ U.1.2 U.2.isCompact
  obtain ⟨N, hN0⟩ := exists_pow_mul_eq_zero_of_res_basicOpen_eq_zero_of_isCompact W hcpt
    (ψ (u ^ k) * s - ψ r') (ψ u) (by
      apply ext_of_germ_eq
      intro w hw
      rw [map_zero]
      have hwD : w ∈ π ⁻¹ᵁ X.basicOpen u := by
        rw [Scheme.preimage_basicOpen]
        exact hw
      show W.presheaf.germ _ w hw (Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.restrict (W.basicOpen_le _) _) = 0
      rw [germ_restrict, ← germ_restrict hPreimageBasicOpenLe w hwD, heq, map_zero])
  refine ⟨N + k, u ^ N * r', ?_⟩
  rw [← sub_eq_zero]
  have e : ψ (u ^ (N + k)) * s - ψ (u ^ N * r') = ψ u ^ N * (ψ (u ^ k) * s - ψ r') := by
    rw [pow_add, map_mul, map_mul, map_pow]
    ring
  rw [e, hN0]

theorem eventually_comap_kernelOfPowMul_eq_pow_mul {X W : Scheme.{u}} [IsNoetherian X] (π : W ⟶ X) (I : X.IdealSheafData)
    (J : W.IdealSheafData) (hb : Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong π I) :
    ∃ d₀ : ℕ, ∀ d ≥ d₀, (kernelOfPowMul π I J d).comap π = (I.comap π) ^ d * J := by
  have : IsProper π := Desingularization.Blowup.isProper_of_isBlowupAlongIdealSheaf hb
  have : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian π
  have : CompactSpace W := QuasiCompact.compactSpace_of_compactSpace π
  have hloc : ∀ w : W, ∃ (V : W.affineOpens) (d₀ : ℕ), w ∈ V.1 ∧ ∀ d ≥ d₀,
      ((I.comap π) ^ d * J).ideal V ≤ ((((I.comap π) ^ d * J).map π).comap π).ideal V := by
    intro w
    obtain ⟨U, hU⟩ := X.exists_affineOpens_mem (π w)
    obtain ⟨G, O, C⟩ := exists_isPrincipalChartCover_of_isBlowupAlong π I hb U
    obtain ⟨a, ha, hwa⟩ := C.hcov w hU
    have hfg : ∀ a (ha : a ∈ G), (J.ideal ⟨O a, C.hO a ha⟩).FG := fun a ha => by
      have := IsLocallyNoetherian.component_noetherian (X := W) ⟨O a, C.hO a ha⟩
      exact IsNoetherian.noetherian _
    obtain ⟨d₀, hd⟩ := exists_ideal_pow_mul_le_comap_map π I J U C hfg (exists_pow_mul_mem_range_app_of_isBlowupAlong π I hb U) ha
    exact ⟨⟨O a, C.hO a ha⟩, d₀, hwa, hd⟩
  choose V d₀ hwV hd using hloc
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun w => ((V w).1 : Set W))
    (fun w => (V w).1.2) (fun w _ => Set.mem_iUnion.2 ⟨w, hwV w⟩)
  refine ⟨t.sup d₀, fun d hd' => le_antisymm (Scheme.IdealSheafData.comap_map_le _ _) ?_⟩
  refine Scheme.IdealSheafData.le_of_iSup_eq_top (fun i : t => V i.1) ?_
    (fun i => hd i.1 d ((Finset.le_sup (f := d₀) i.2).trans hd'))
  rw [eq_top_iff]
  intro w _
  obtain ⟨i, hi, hwi⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ w))
  exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨i, hi⟩, hwi⟩

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalChartCover
