import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.ReindexingGaussExtensions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.LogCoordinatesOrCube
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.HasGoodCenterAtGaussPoints
universe u

theorem map_mem_of_mem_spec_of_hasCenter {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']
    (hB : SpecLocalizationProperties vk) {O R : Subalgebra vk.integer K} {T : Subalgebra vk.integer K'} {i : K →ₐ[k] K'} {η : SeminormPoint vk K} {η' : SeminormPoint vk K'}
    (hR : R ∈ spec O) (hc : η.HasCenter R) (hres : IsRestriction i η' η) (hc' : η'.HasCenter T)
    (hO : ∀ f ∈ O, i f ∈ T) : ∀ f ∈ R, i f ∈ T := by
  obtain ⟨-, -, hloc⟩ := hB.spec_iff.1 hR
  intro x hx
  obtain ⟨a, ha, b, hb, hbu, rfl⟩ := hloc x hx
  have hbR : b ∈ R := hbu.1
  have h1 : η.v b = 1 :=
    le_antisymm (hc.2 b hbR).1 (not_lt.1 fun h => ((hc.2 b hbR).2.1 h) hbu)
  have h2 : η'.v (i b) = 1 := by
    rw [← hres.2]
    exact h1
  have hbT := hO b hb
  have hbu' : IsUnitIn T (i b) := by
    by_contra hn
    have h3 := (hc'.2 _ hbT).2.2 hn
    rw [h2] at h3
    exact lt_irrefl _ h3
  rw [map_div₀, div_eq_mul_inv]
  exact T.mul_mem (hO a ha) hbu'.2.2

variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem exists_isStableIdeal_sees_pullback_of_isCube (hB : SpecLocalizationProperties vk) (hI : IdealSheafProperties vk) (hN : NormalizedBlowupProperties vk) (hPt : ValuationPointProperties vk) (hM : ModelProperties vk) (hVr : VarietyProperties vk)
    (hChF : ChainProperties vk) (hG : GaussExtensionProperties vk) (hGC : GaussPointsOfCubes vk) (hCC : CenterMemSpecNormalizationOnCubeAndBlowup vk) (hRho : RhoCharacterization vk)
    (hExistsUniqueGaussPoint : GlobalPrincipalization.ExistsUniqueGaussPoint vk) (hGaussPointSeparation : GlobalPrincipalization.GaussPointSeparation vk) (hFL : CubeFamilyProperties vk) (hTC : TorusOfCubeIsProduct vk) (hKM : ExistsGoodModelOfInvariantChart vk)
    (A : LocalizedFrame vk) (w : A.Point) (hw : w ∈ A.F.normalizedTube) (η : A.Point) (hη : A.c.IsGaussPoint w η) (hηR : η.R = ⊤)
    (hηt : η ∈ A.F.tube A.variety) (J : IdealSheaf vk A.K) (hJ : A.IsStableIdeal J) (R R₁ O : Subalgebra vk.integer A.K)
    (hRW : R ∈ normalizedBlowup A.variety J) (hcen : η.HasCenter R) (hR₁ : R₁ ∈ A.variety) (hd1 : Dominates R R₁) (hRO : R ∈ spec O)
    (l' : List (LocalPresentation vk A.K)) (hl'R : List.Forall₂ (fun (m : PresentationFamily A.F.X) q => q ∈ m.presentationsAt R) A.c.M l')
    (p : A.K) (hπR : A.boundaryIdeal R = span R {p}) (hnm : A.idealNorm A.F.π η = η.v p) (P : List (LocalPresentation vk A.K))
    (hP : ∀ q ∈ A.c.tor :: l', q ∈ P) (s N : ℕ) (c : Fin s → ℝ) (hc : ∀ a, η.v p ^ N < c a ∧ c a < 1)
    (hK : ∀ (K' : Type u) [Field K'] [Algebra k K'] (i : A.K →ₐ[k] K') (v : Fin s → K') (η' : SeminormPoint vk K'),
      IsPurelyTranscendentalBy i v → IsGaussExtension i v c η η' → ∃ C' : FramedSemistableRing η', C'.HasMonomialDenominators (Algebra.adjoin vk.integer (i '' (O : Set A.K) ∪ Set.range v)) ∧
        (∀ a, i p ^ N / v a ∈ C'.R) ∧ C'.IsMonomial (i p) ∧ i p ∈ span C'.R {g | ∃ c : k, vk c < 1 ∧ g = algebraMap k K' c} ∧
        IsPreservedByExtensionsAndTori P i v C' ∧ C'.s = 0)
    (B : LocalizedFrame vk) (i : A.K →ₐ[k] B.K) (ι : Type) [Fintype ι] (v : ι → B.K) (e : Fin s ≃ ι)
    (hcube : IsCube A B i v (fun _ => N)) :
    ∃ W, B.IsStableIdeal W ∧ ∀ z ∈ B.F.normalizedTube, ∀ w' ∈ A.levelSet w, IsRestriction i z w' → (∀ a, z.v (v (e a)) = c a) →
      B.BoundsIdealAt W (pullbackIdeal i A.variety J) z := by
  have hV : IsPurelyTranscendentalBy i v := ⟨hcube.indep, hcube.gen⟩
  have hc0 : ∀ a, 0 < c a := fun a => lt_of_le_of_lt (pow_nonneg (η.nonneg p) N) (hc a).1
  set c' : ι → ℝ := c ∘ e.symm with hc'
  obtain ⟨η', hη', huniq⟩ := hG.ex i v c' η hV (by rw [hηR]; exact isFractionRing_top) (fun a => hc0 _)
  have hη'e : IsGaussExtension i (v ∘ e) c η η' := by
    have h1 := isGaussExtension_comp_equiv hη' e
    have hce : c' ∘ e = c := by funext a; simp [hc']
    rwa [hce] at h1
  obtain ⟨C', hC'den, hC'pv, hC'mon, hC'x, hC'kept, hC's⟩ := hK B.K i (v ∘ e) η' (isPurelyTranscendentalBy_comp_equiv hV e) hη'e
  have hη'top : η'.R = ⊤ := ((hG.top hV hη' (fun a => hc0 _)).1).2 hηR
  obtain ⟨hη't, -, -⟩ := (hGC A B i ι v (fun _ => N) hcube).2 η η' c' hηt
    (fun a => ⟨by rw [hnm]; exact (hc (e.symm a)).1.le, (hc (e.symm a)).2.le⟩) hη'
  have hcf := hFL.cube_properties A B i ι v (fun _ => N) hcube
  have hs' : B.IsStableIdeal (pullbackIdeal i A.variety J) := hcf.2.2.2.1 J hJ
  have hXvB : IsSeparatedVariety B.F.X := B.F.var
  have hXv : IsSeparatedVariety A.F.X := A.F.var
  have hXmB : B.F.IsAdmissibleBlowup B.F.X := (hM.self B.F).1
  have hWm' : B.F.IsAdmissibleBlowup (normalizedBlowup B.F.X (pullbackIdeal i A.variety J)) := hM.isModel_normalizedBlowup hXmB hs'.1
  obtain ⟨y', ⟨hy'W, hy'cen⟩, -⟩ := hM.centre hWm' hη't
  obtain ⟨hπy', hy'spec⟩ := hCC.1 A B i ι v (fun _ => N) hcube J hJ.1 η' hη't η R y' p hη'.1 ⟨hRW, hcen⟩
    ⟨hy'W, hy'cen⟩ hπR
  have hOC : ∀ f ∈ O, i f ∈ C'.R := fun f hf =>
    hC'den.1 (Algebra.subset_adjoin (Or.inl ⟨f, hf, rfl⟩))
  have hRC : ∀ f ∈ R, i f ∈ C'.R := map_mem_of_mem_spec_of_hasCenter hB hRO hcen hη'.1 C'.cen hOC
  have hvC : ∀ a, v a ∈ C'.R := fun a =>
    hC'den.1 (Algebra.subset_adjoin (Or.inr ⟨e.symm a, by simp⟩))
  have hnorm : IsNormal C'.R := (hB.pt C'.pt).2.1
  have hy'C : y' ≤ C'.R := by
    refine le_of_mem_spec_of_hasCenter hB hy'spec hy'cen C'.cen (normalization_le_of_isNormal hB (Algebra.adjoin_le ?_) hnorm)
    rintro x (⟨f, hf, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩)
    · exact hRC f hf
    · exact hvC a
    · have h1 := hC'pv (e.symm a)
      simpa using h1
  have hny := (hB.spec_iff.1 hy'spec).2.1
  have hRy : ∀ f ∈ R, i f ∈ y' := fun f hf =>
    hny (le_normalization _ (Algebra.subset_adjoin (Or.inl ⟨f, hf, rfl⟩)))
  have hvy : ∀ a, v a ∈ y' := fun a =>
    hny (le_normalization _ (Algebra.subset_adjoin (Or.inr (Or.inl ⟨a, rfl⟩))))
  have hOR : O ≤ R := (hB.spec_iff.1 hRO).2.1
  have hbase : Algebra.adjoin vk.integer (i '' (O : Set A.K) ∪ Set.range (v ∘ e)) ≤ y' := by
    refine Algebra.adjoin_le ?_
    rintro x (⟨f, hf, rfl⟩ | ⟨a, rfl⟩)
    · exact hRy f (hOR hf)
    · exact hvy (e a)
  have hDen : C'.HasMonomialDenominators y' := ⟨hy'C, fun f hf => by
    obtain ⟨b, hb, hm, hfb⟩ := hC'den.2 f hf
    exact ⟨b, hbase hb, hm, hbase hfb⟩⟩
  have hy'loc : IsLocalSubalgebra y' := hPt.cen_loc hy'cen
  obtain ⟨y'', hy''X, -, -, -, -, -, -, hd'⟩ := id hy'W
  have hy''loc : IsLocalSubalgebra y'' := by
    obtain ⟨A', -, hA', -⟩ := hVr.pt hXvB hy''X
    exact (hB.spec_iff.1 hA').1
  have hy''m : y'' ∈ cubeModelSpace i A.F.X A.F.π v (fun _ => N) := hcube.X_eq ▸ hy''X
  obtain ⟨R₂, hR₂, hd2, -⟩ := hy''m
  have hdomR : Dominates (y'.comap (i.restrictScalars vk.integer)) R := by
    refine ⟨fun f hf => hRy f hf, fun f hf => ⟨hRy f hf.1, fun hu => ?_⟩⟩
    have h1 : η.v f < 1 := (hcen.2 f hf.1).2.2 hf.2
    have h2 : η'.v (i f) < 1 := by
      rw [← hη'.1.2]
      exact h1
    exact ((hy'cen.2 (i f) (hRy f hf.1)).2.1 h2) ((isUnitIn_comap_iff i).1 hu)
  have hd2' : Dominates (y'.comap (i.restrictScalars vk.integer)) R₂ :=
    Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IdealSheaves.dominates_trans (dominates_comap i hd') (dominates_comap_of_dominates_map i hd2)
  have hR12 : R₁ = R₂ :=
    hVr.dom_eq hXv hR₁ hR₂ (isLocalSubalgebra_comap i hy'loc) (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IdealSheaves.dominates_trans hdomR hd1) hd2'
  have hRloc : IsLocalSubalgebra R := hPt.cen_loc hcen
  have hq : ∀ m : PresentationFamily A.F.X, ∀ q ∈ m.presentationsAt R,
      q ∈ m.presentationsAt (y''.comap (i.restrictScalars vk.integer)) := by
    intro m q hq
    rw [hChF.at_dom m hXv hR₂ (isLocalSubalgebra_comap i hy''loc) (dominates_comap_of_dominates_map i hd2), ← hR12]
    rwa [hChF.at_dom m hXv hR₁ hRloc hd1] at hq
  have H : ∀ (m : PresentationFamily A.F.X) (q : LocalPresentation vk A.K) (m' : PresentationFamily B.F.X), q ∈ m.presentationsAt R →
      (∀ R' ∈ B.F.X, (∀ p' ∈ m'.presentationsAt R', ∃ p ∈ m.presentationsAt (R'.comap (i.restrictScalars vk.integer)), ExtendsPresentationFixingVars i v p p') ∧
        (∀ p ∈ m.presentationsAt (R'.comap (i.restrictScalars vk.integer)), ∃ p' ∈ m'.presentationsAt R', ExtendsPresentationFixingVars i v p p')) →
      ∃ q', q' ∈ m'.presentationsAt y' ∧ ExtendsPresentationFixingVars i v q q' := by
    intro m q m' hqm hl
    obtain ⟨q', hq', hind⟩ := (hl y'' hy''X).2 q (hq m q hqm)
    exact ⟨q', by rw [hChF.at_dom m' hXvB hy''X hy'loc hd']; exact hq', hind⟩
  obtain ⟨l'', hl''1, hl''2⟩ := exists_forall₂_of_forall₂_of_forall₂ H hl'R hcube.lifts
  have hword : B.c.IsPresentationWordAt y' (B.c.tor :: l'') := ⟨l'', rfl, hl''1⟩
  have hkept : ∀ q ∈ B.c.tor :: l'', C'.PreservesCoordinates q.τ := by
    intro q hq
    rcases List.mem_cons.1 hq with rfl | hq
    · refine hTC.2 A B i ι v (fun _ => N) s e η' C' hcube ⟨fun q hq' τ' hτ' => ?_, hC'kept.2⟩
      rw [List.mem_singleton] at hq'
      subst hq'
      exact hC'kept.1 _ (hP _ List.mem_cons_self) τ' hτ'
    · obtain ⟨q₀, hq₀, hind⟩ := exists_mem_of_forall₂_of_mem hl''2 hq
      exact preservesCoordinates_of_extendsPresentationFixingVars hind C' e (fun τ' hτ' =>
        hC'kept.1 q₀ (hP q₀ (List.mem_cons_of_mem _ hq₀)) τ' hτ')
  obtain ⟨W, hWst, ξ, hξCn, hξgood, hξdom⟩ := hKM B (pullbackIdeal i A.variety J) η' y' (B.c.tor :: l'') (i p) C' hs'
    hη'top ⟨hy'W, hy'cen⟩ hword hπy' hDen hC'mon hC'x hC's hkept
  refine ⟨W, hWst, ?_⟩
  intro z hz w' hw' hres hrad
  have hξloc : IsLocalSubalgebra ξ := hPt.cen_loc hξCn.2
  have hGd : HasLogCoordinatesAtCenter B.F W η' := ⟨ξ, hξCn, hξgood⟩
  have hPr : IsPrincipalAtCenter B.F W (pullbackIdeal i A.variety J) η' := by
    refine ⟨ξ, hξCn, ?_⟩
    have hpy : IsPrincipalAt (pullback B.F.X (pullbackIdeal i A.variety J)) y' := (hN.var hXvB hs'.1.1).2.2.1 y' hy'W
    exact isPrincipalAt_pullback_of_dominates hI hXvB hy''X hy'loc hξloc hd' hξdom hpy
  have hzt : z ∈ B.F.tube B.F.X := hz.1
  obtain ⟨⟨ζ, hζ, -⟩, -⟩ := hExistsUniqueGaussPoint B.K B.j B.F B.F.X B.F.X B.c hXmB (isOpenSubspace_self hXvB) B.F.inv z hzt
  have hXm : A.F.IsAdmissibleBlowup A.F.X := (hM.self A.F).1
  have hw'G : A.c.IsGaussPoint w' η :=
    ((hGaussPointSeparation A.K A.j A.F A.F.X A.F.X A.c hXm (isOpenSubspace_self hXv) A.F.inv w ⟨hw, hw.1⟩ η hη).1 w'
      ⟨hw'.1, hw'.1.1⟩).2 (fun J' hJ' => hw'.2 J' hJ')
  have hζe := (hGC A B i ι v (fun _ => N) hcube).1 z hzt w' η ζ hres hw'G hζ
  have hzc : (fun a => z.v (v a)) = c' := by
    funext a
    have h1 := hrad (e.symm a)
    simpa [hc'] using h1
  rw [hzc] at hζe
  have hζη : ζ = η' := huniq ζ hζe
  rw [hζη] at hζ
  exact (hRho.trans B W W (pullbackIdeal i A.variety J) z η' hWst hWst hs' hzt hζ).1 hGd hPr

end Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.LogCoordinatesOrCube
