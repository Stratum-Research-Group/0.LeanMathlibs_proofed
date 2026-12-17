import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.SncBlowups.GaussExtensionReindexing
open scoped BigOperators
open MvPowerSeries

namespace Desingularization.SemistableReduction.SingularLocusIdeals.LocalPrincipalizationOrCube

open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.CubeTranslations Desingularization.SemistableReduction.SingularLocusIdeals.GaussPointPrincipalization

universe u

theorem map_mem_of_hasCenter {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
    (hB : SubalgebraSpectrumProperties k) {O R : Subalgebra k K} {T : Subalgebra k K'} {i : K →ₐ[k] K'} {η : Desingularization.LogRegularModels.SeminormPoint k K} {η' : Desingularization.LogRegularModels.SeminormPoint k K'}
    (hR : R ∈ Desingularization.LogRegularModels.spec O) (hc : η.HasCenter R) (hres : IsRestriction i η' η) (hc' : η'.HasCenter T)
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
  have hbu' : Desingularization.LogRegularModels.IsUnitIn T (i b) := by
    by_contra hn
    have h3 := (hc'.2 _ hbT).2.2 hn
    rw [h2] at h3
    exact lt_irrefl _ h3
  rw [map_div₀, div_eq_mul_inv]
  exact T.mul_mem (hO a ha) hbu'.2.2

variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

theorem exists_isStable_sees_pullback_on_cube (hB : SubalgebraSpectrumProperties k) (hI : CoherentIdealProperties k) (hN : NormalizedBlowupChartDescription k) (hPt : SeminormPointProperties k) (hM : NormalizedBlowupModelProperties k) (hVr : NormalVarietyProperties k)
    (hChF : PresentationChainWordProperties k) (hG : GaussExtensionProperties k) (hGC : CubeGaussPoints k) (hCC : CentersOnCubesAndBlowups k) (hRho : RhoCriteria k)
    (hGaussPointUnique : BallPresentations.GaussPointUnique k) (hGaussPointSeparation : BallPresentations.GaussPointSeparation k) (hFL : CubeTorusBallProperties k) (hTC : TorusCarriedAndCubeTorusOfVariables k) (hKM : KeptRegularComesFromStableModel k)
    (A : LocalizedFrame k) (w : A.Point) (hw : w ∈ A.F.link) (η : A.Point) (hη : A.c.IsGaussPoint w η) (hηR : η.R = ⊤)
    (hηt : η ∈ A.F.tube A.space) (J : Desingularization.LogRegularModels.IdealSheaf k A.K) (hJ : A.IsStable J) (R R₁ O : Subalgebra k A.K)
    (hRW : R ∈ Desingularization.LogRegularModels.normalizedBlowup A.space J) (hcen : η.HasCenter R) (hR₁ : R₁ ∈ A.space) (hd1 : Desingularization.LogRegularModels.Dominates R R₁) (hRO : R ∈ Desingularization.LogRegularModels.spec O)
    (l' : List (LocalPresentation k A.K)) (hl'R : List.Forall₂ (fun (m : PresentationFamily A.F.X) q => q ∈ m.presentationsAt R) A.c.M l')
    (p : A.K) (hπR : A.uniformizerIdeal R = Desingularization.LogRegularModels.spanIn R {p}) (hnm : A.idealNorm A.F.π η = η.v p) (P : List (LocalPresentation k A.K))
    (hP : ∀ q ∈ A.c.tor :: l', q ∈ P) (s N : ℕ) (c : Fin s → ℝ) (hc : ∀ a, η.v p ^ N < c a ∧ c a < 1)
    (hK : ∀ (K' : Type u) [Field K'] [Algebra k K'] (i : A.K →ₐ[k] K') (v : Fin s → K') (η' : Desingularization.LogRegularModels.SeminormPoint k K'),
      IsPureTranscendentalExtension i v → IsGaussExtension i v c η η' → ∃ C' : LogCoordinateSystem η', C'.HasMonomialDenominators (Algebra.adjoin k (i '' (O : Set A.K) ∪ Set.range v)) ∧
        (∀ a, i p ^ N / v a ∈ C'.R) ∧ C'.IsMonomial (i p) ∧ i p / ∏ l, C'.x l ∈ C'.R ∧ IsKeptByExtensionsAndVariableTori P i v C')
    (B : LocalizedFrame k) (i : A.K →ₐ[k] B.K) (ι : Type) [Fintype ι] (v : ι → B.K) (e : Fin s ≃ ι)
    (hcube : IsCube A B i v (fun _ => N)) :
    ∃ W, B.IsStable W ∧ ∀ z ∈ B.F.link, ∀ w' ∈ A.levelSet w, IsRestriction i z w' → (∀ a, z.v (v (e a)) = c a) →
      B.ModelBoundsTaylorNorm W (pullAlong i A.space J) z := by
  have hV : IsPureTranscendentalExtension i v := ⟨hcube.indep, hcube.gen⟩
  have hc0 : ∀ a, 0 < c a := fun a => lt_of_le_of_lt (pow_nonneg (η.nonneg p) N) (hc a).1
  set c' : ι → ℝ := c ∘ e.symm with hc'
  obtain ⟨η', hη', huniq⟩ := hG.ex i v c' η hV (by rw [hηR]; exact spansFractionField_top) (fun a => hc0 _)
  have hη'e : IsGaussExtension i (v ∘ e) c η η' := by
    have h1 := isGaussExtension_comp_equiv hη' e
    have hce : c' ∘ e = c := by
      funext a
      simp [hc']
    rwa [hce] at h1
  obtain ⟨C', hC'den, hC'pv, hC'mon, hC'x, hC'kept⟩ := hK B.K i (v ∘ e) η' (isPureTranscendentalExtension_comp_equiv hV e) hη'e
  have hη'top : η'.R = ⊤ := ((hG.top hV hη' (fun a => hc0 _)).1).2 hηR
  obtain ⟨hη't, -, -⟩ := (hGC A B i ι v (fun _ => N) hcube).2 η η' c' hηt
    (fun a => ⟨by rw [hnm]; exact (hc (e.symm a)).1.le, (hc (e.symm a)).2.le⟩) hη'
  have hcf := hFL.cubeProperties A B i ι v (fun _ => N) hcube
  have hs' : B.IsStable (pullAlong i A.space J) := hcf.2.2.2.1 J hJ
  have hXvB : Desingularization.LogRegularModels.IsNormalVariety B.F.X := B.F.var
  have hXv : Desingularization.LogRegularModels.IsNormalVariety A.F.X := A.F.var
  have hXmB : B.F.IsNormalizedBlowupModel B.F.X := (hM.self B.F).1
  have hWm' : B.F.IsNormalizedBlowupModel (Desingularization.LogRegularModels.normalizedBlowup B.F.X (pullAlong i A.space J)) := hM.isModel_blowup hXmB hs'.1
  obtain ⟨y', ⟨hy'W, hy'cen⟩, -⟩ := hM.centre hWm' hη't
  obtain ⟨hπy', hy'spec⟩ := hCC.1 A B i ι v (fun _ => N) hcube J hJ.1 η' hη't η R y' p hη'.1 ⟨hRW, hcen⟩
    ⟨hy'W, hy'cen⟩ hπR
  have hOC : ∀ f ∈ O, i f ∈ C'.R := fun f hf =>
    hC'den.1 (Algebra.subset_adjoin (Or.inl ⟨f, hf, rfl⟩))
  have hRC : ∀ f ∈ R, i f ∈ C'.R := map_mem_of_hasCenter hB hRO hcen hη'.1 C'.cen hOC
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
  have hbase : Algebra.adjoin k (i '' (O : Set A.K) ∪ Set.range (v ∘ e)) ≤ y' := by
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
  have hy''m : y'' ∈ cubeExtensionSpace i A.F.X A.F.π v (fun _ => N) := hcube.X_eq ▸ hy''X
  obtain ⟨R₂, hR₂, hd2, -⟩ := hy''m
  have hdomR : Desingularization.LogRegularModels.Dominates (y'.comap i) R := by
    refine ⟨fun f hf => hRy f hf, fun f hf => ⟨hRy f hf.1, fun hu => ?_⟩⟩
    have h1 : η.v f < 1 := (hcen.2 f hf.1).2.2 hf.2
    have h2 : η'.v (i f) < 1 := by
      rw [← hη'.1.2]
      exact h1
    exact ((hy'cen.2 (i f) (hRy f hf.1)).2.1 h2) ((isUnitIn_comap_iff i).1 hu)
  have hd2' : Desingularization.LogRegularModels.Dominates (y'.comap i) R₂ :=
    Desingularization.SemistableReduction.BirationalAlgebra.IdealSheaves.dominates_trans (dominates_comap i hd') (dominates_comap_of_dominates_map i hd2)
  have hR12 : R₁ = R₂ :=
    hVr.dom_eq hXv hR₁ hR₂ (isLocalSubalgebra_comap i hy'loc) (Desingularization.SemistableReduction.BirationalAlgebra.IdealSheaves.dominates_trans hdomR hd1) hd2'
  have hRloc : IsLocalSubalgebra R := hPt.cen_loc hcen
  have hq : ∀ m : PresentationFamily A.F.X, ∀ q ∈ m.presentationsAt R, q ∈ m.presentationsAt (y''.comap i) := by
    intro m q hq
    rw [hChF.at_dom m hXv hR₂ (isLocalSubalgebra_comap i hy''loc) (dominates_comap_of_dominates_map i hd2), ← hR12]
    rwa [hChF.at_dom m hXv hR₁ hRloc hd1] at hq
  have H : ∀ (m : PresentationFamily A.F.X) (q : LocalPresentation k A.K) (m' : PresentationFamily B.F.X), q ∈ m.presentationsAt R →
      (∀ R' ∈ B.F.X, (∀ p' ∈ m'.presentationsAt R', ∃ p ∈ m.presentationsAt (R'.comap i), InducesFixing i v p p') ∧
        (∀ p ∈ m.presentationsAt (R'.comap i), ∃ p' ∈ m'.presentationsAt R', InducesFixing i v p p')) →
      ∃ q', q' ∈ m'.presentationsAt y' ∧ InducesFixing i v q q' := by
    intro m q m' hqm hl
    obtain ⟨q', hq', hind⟩ := (hl y'' hy''X).2 q (hq m q hqm)
    exact ⟨q', by rw [hChF.at_dom m' hXvB hy''X hy'loc hd']; exact hq', hind⟩
  obtain ⟨l'', hl''1, hl''2⟩ := exists_forall₂_of_forall₂ H hl'R hcube.lifts
  have hword : B.c.IsPresentationWordAt y' (B.c.tor :: l'') := ⟨l'', rfl, hl''1⟩
  have hkept : ∀ q ∈ B.c.tor :: l'', C'.PreservesChart q.τ := by
    intro q hq
    rcases List.mem_cons.1 hq with rfl | hq
    · refine hTC.2 A B i ι v (fun _ => N) s e η' C' hcube ⟨fun q hq' τ' hτ' => ?_, hC'kept.2⟩
      rw [List.mem_singleton] at hq'
      subst hq'
      exact hC'kept.1 _ (hP _ List.mem_cons_self) τ' hτ'
    · obtain ⟨q₀, hq₀, hind⟩ := exists_mem_left_of_forall₂ hl''2 hq
      exact preservesChart_expand_of_inducesFixing hind C' e (fun τ' hτ' =>
        hC'kept.1 q₀ (hP q₀ (List.mem_cons_of_mem _ hq₀)) τ' hτ')
  obtain ⟨W, hWst, ξ, hξCn, hξgood, hξdom⟩ := hKM B (pullAlong i A.space J) η' y' (B.c.tor :: l'') (i p) C' hs'
    hη'top ⟨hy'W, hy'cen⟩ hword hπy' hDen hC'mon hC'x hkept
  refine ⟨W, hWst, ?_⟩
  intro z hz w' hw' hres hrad
  have hξloc : IsLocalSubalgebra ξ := hPt.cen_loc hξCn.2
  have hGd : IsLogRegularAtCenterOnBlowup B.F W η' := ⟨ξ, hξCn, hξgood⟩
  have hPr : IsPrincipalAtCenterOnBlowup B.F W (pullAlong i A.space J) η' := by
    refine ⟨ξ, hξCn, ?_⟩
    have hpy : IsPrincipalAt (Desingularization.LogRegularModels.pullback B.F.X (pullAlong i A.space J)) y' := (hN.var hXvB hs'.1.1).2.2.1 y' hy'W
    exact isPrincipalAt_pullback_of_dominates hI hXvB hy''X hy'loc hξloc hd' hξdom hpy
  have hzt : z ∈ B.F.tube B.F.X := hz.1
  obtain ⟨⟨ζ, hζ, -⟩, -⟩ := hGaussPointUnique B.K B.j B.F B.F.X B.F.X B.c hXmB (isOpenSubspace_self hXvB) B.F.inv z hzt
  have hXm : A.F.IsNormalizedBlowupModel A.F.X := (hM.self A.F).1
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
  exact (hRho.trans B W W (pullAlong i A.space J) z η' hWst hWst hs' hzt hζ).1 hGd hPr

end Desingularization.SemistableReduction.SingularLocusIdeals.LocalPrincipalizationOrCube
