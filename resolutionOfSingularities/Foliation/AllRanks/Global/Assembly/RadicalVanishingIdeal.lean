import Foliation.AllRanks.Global.Assembly.ChartConclusionTransport

open AlgebraicGeometry CategoryTheory Foliation.Statement CompleteModels Desingularization.LogRegularModels Foliation.Compat.Torification Foliation.Curves.GlobalStep

universe u

namespace Foliation.AllRanks.Global.Assembly

def AbelianOrbifoldChartsExistRadical : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [IsAlgClosed k] [Field K] [Algebra k K]
    (F : Submodule K (Derivation k K K)), (∀ D ∈ F, ∀ D' ∈ F, ⁅D, D'⁆ ∈ F) →
  ∀ (sX : ℕ) (AX : Fin sX → Subalgebra k K), IsCompleteModel k AX → IsSmoothModel k AX →
    (∀ j, Algebra.Smooth k (AX j)) →
  ∀ π : IdealSheaf k K, IsCoherentIdeal (spaceOfAffineCharts AX) π → (∀ R ∈ spaceOfAffineCharts AX, radical R (π R) = π R) →
    (∀ R ∈ spaceOfAffineCharts AX, (1 : K) ∈ π R → IsFreeStronglyGoodAtSubring F R) →
    HasAbelianOrbifoldChartModel k K F AX π

def AbelianOrbifoldChartsExistRadicalInAlgClosed : Prop :=
  ∀ (k E : Type u) [Field k] [CharZero k] [IsAlgClosed k] [Field E] [Algebra k E] [IsAlgClosed E]
    (K : IntermediateField k E), Algebra.IsAlgebraic K E →
  ∀ (F : Submodule K (Derivation k K K)), (∀ D ∈ F, ∀ D' ∈ F, ⁅D, D'⁆ ∈ F) →
  ∀ (sX : ℕ) (AX : Fin sX → Subalgebra k K), IsCompleteModel k AX → IsSmoothModel k AX →
    (∀ j, Algebra.Smooth k (AX j)) →
  ∀ π : IdealSheaf k K, IsCoherentIdeal (spaceOfAffineCharts AX) π → (∀ R ∈ spaceOfAffineCharts AX, radical R (π R) = π R) →
    (∀ R ∈ spaceOfAffineCharts AX, (1 : K) ∈ π R → IsFreeStronglyGoodAtSubring F R) →
    HasAbelianOrbifoldChartModel k K F AX π

def SmoothClosedSetIsRadicalVanishingLocus : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u}) (f : X ⟶ Spec (.of k)) [AlgebraicGeometry.IsIntegral X] [IsProper f],
  letI := functionFieldAlgebra f
  ∀ (sX : ℕ) (AX : Fin sX → Subalgebra k X.functionField), IsCompleteModel k AX → IsSmoothModel k AX →
    (∀ R : Subalgebra k X.functionField,
      IsLocalRingOfModel k AX R ↔ ∃ x : X, (R : Set X.functionField) = Curves.GaloisCharts.stalkImage x) →
  ∀ Z : Set X, IsClosed Z → Z ≠ Set.univ →
    ∃ π : IdealSheaf k X.functionField, IsCoherentIdeal (spaceOfAffineCharts AX) π ∧ (∀ R ∈ spaceOfAffineCharts AX, radical R (π R) = π R) ∧
      ∀ x : X, x ∈ Z ↔ (1 : X.functionField) ∉ π (Curves.GaloisCharts.stalkSubalgebra f x)

theorem abelianOrbifoldChartsExistRadical_of_abelianOrbifoldChartsExist (h : AbelianOrbifoldChartsExist.{u}) : AbelianOrbifoldChartsExistRadical.{u} :=
  fun k K _ _ _ _ _ F hF sX AX h1 h2 h3 π h4 _ h5 => h k K F hF sX AX h1 h2 h3 π h4 h5

theorem smoothClosedSetIsRadicalVanishingLocus : SmoothClosedSetIsRadicalVanishingLocus.{u} := by
  intro k _ _ X f _ _
  letI := functionFieldAlgebra f
  intro sX AX hXc hXs hXiff Z hZc hZne
  haveI := perfectBaseField_of_charZero' k
  have hB := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k
  have hId := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.idealSheafAxioms k
  have hX : IsNormalVariety (spaceOfAffineCharts AX) := isVariety_spaceOfAffineCharts hXc hXs
  have hdomXX : ModelDominates k AX AX := fun R hR => ⟨R, hR, Curves.GaloisCharts.ringDominates_refl _⟩
  obtain ⟨W, hWi, ιW, pW, φ, hgl⟩ := Curves.GaloisCharts.modelGluesToScheme k X.functionField sX AX hXc.1 hXc.2.1
  haveI := hWi
  obtain ⟨π, -, -, -, hπu⟩ := Curves.GaloisCharts.exists_hom_of_isGluedSchemeOfModel_of_modelDominates k X f sX AX hXiff sX AX hXc.1 hdomXX W ιW pW φ hgl
  obtain ⟨-, -, -, -, -, -, -, hpt, -⟩ := hgl

  have hunder : ∀ j (P : Ideal (AX j)) (hP : P.IsPrime),
      Curves.GaloisCharts.stalkImage (π (ιW j (⟨P, hP⟩ : PrimeSpectrum (AX j)))) = localizationSet k (AX j) P := by
    intro j P hP
    obtain ⟨x, hx⟩ := (hXiff (Curves.GaloisCharts.localizationAtPrimeSubalgebra' (AX j) P hP)).1 (Curves.GaloisCharts.isLocalRingOfModel_localizationAtPrimeSubalgebra AX j P hP)
    have hw : Curves.GaloisCharts.stalkImageVia φ (ιW j (⟨P, hP⟩ : PrimeSpectrum (AX j))) = Curves.GaloisCharts.stalkImage x :=
      (hpt j _).trans hx
    have := hπu _ x (by rw [hw]; exact Curves.GaloisCharts.ringDominates_refl _)
    rw [this, ← hx]
    rfl

  have hinj : ∀ x x' : X, Curves.GaloisCharts.stalkImage x = Curves.GaloisCharts.stalkImage x' → x = x' := by
    intro x x' he
    obtain ⟨j, P, hP, hRP⟩ := (hXiff (Curves.GaloisCharts.stalkSubalgebra f x)).2 ⟨x, Curves.GaloisCharts.coe_stalkSubalgebra f x⟩
    have hw : Curves.GaloisCharts.stalkImageVia φ (ιW j (⟨P, hP⟩ : PrimeSpectrum (AX j))) = Curves.GaloisCharts.stalkImage x :=
      (hpt j _).trans (hRP.symm.trans (Curves.GaloisCharts.coe_stalkSubalgebra f x))
    have h1 := hπu _ x (by rw [hw]; exact Curves.GaloisCharts.ringDominates_refl _)
    have h2 := hπu _ x' (by rw [hw, he]; exact Curves.GaloisCharts.ringDominates_refl _)
    exact h1.symm.trans h2
  let U : Model k X.functionField :=
    {R | R ∈ spaceOfAffineCharts AX ∧ ∃ x : X, x ∉ Z ∧ (R : Set X.functionField) = Curves.GaloisCharts.stalkImage x}
  have hU : IsOpenSubspace U (spaceOfAffineCharts AX) := by
    refine ⟨fun R h => h.1, ?_⟩
    rintro R ⟨⟨j, P, hP, hRP⟩, x, hx, hRx⟩
    have hAj : IsAffineChart (AX j) := isChart_of_isSmoothModel hXc.1 hXs j
    let O : Set (PrimeSpectrum (AX j)) := (fun y : PrimeSpectrum (AX j) => π (ιW j y)) ⁻¹' Zᶜ
    have hO : IsOpen O := (π.continuous.comp (ιW j).continuous).isOpen_preimage _ hZc.isOpen_compl
    have hyO : (⟨P, hP⟩ : PrimeSpectrum (AX j)) ∈ O := by
      show π (ιW j _) ∈ Zᶜ
      have he : Curves.GaloisCharts.stalkImage (π (ιW j (⟨P, hP⟩ : PrimeSpectrum (AX j)))) = Curves.GaloisCharts.stalkImage x := by
        rw [hunder, ← hRP, hRx]
      rw [hinj _ _ he]
      exact hx
    obtain ⟨v, ⟨a, rfl⟩, hya, hvO⟩ :=
      PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hyO hO
    have haP : a ∉ P := hya
    have ha0 : ((a : AX j) : X.functionField) ≠ 0 := by
      intro h
      exact haP (by rw [show a = 0 from Subtype.ext h]; exact P.zero_mem)
    obtain ⟨hA', hspec⟩ := hB.away_chart hAj a.2 ha0
    refine ⟨Desingularization.SemistableReduction.BirationalAlgebra.away (AX j) (a : X.functionField), hA', ?_, ?_⟩
    · rw [hspec]
      have hRe : R = localizationAt (AX j) P :=
        SetLike.coe_injective (hRP.trans (localizationSet_eq_localizationAt hP))
      refine ⟨⟨P, hP, hRe⟩, ?_⟩
      rw [hRe]
      by_contra h
      exact haP ((Desingularization.SemistableReduction.BirationalAlgebra.Localizations.mem_iff_not_isUnitIn_localizationAt hP a).2 h)
    · intro R' hR'
      rw [hspec] at hR'
      obtain ⟨⟨Q, hQ, rfl⟩, hU'⟩ := hR'
      have haQ : a ∉ Q := fun h => (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.mem_iff_not_isUnitIn_localizationAt hQ a).1 h hU'
      have hQO : (⟨Q, hQ⟩ : PrimeSpectrum (AX j)) ∈ O := hvO haQ
      refine ⟨⟨j, Q, hQ, (localizationSet_eq_localizationAt hQ).symm⟩, π (ιW j (⟨Q, hQ⟩ : PrimeSpectrum (AX j))), hQO, ?_⟩
      rw [hunder, localizationSet_eq_localizationAt hQ]
  obtain ⟨x0, hx0⟩ : ∃ x : X, x ∉ Z := by
    by_contra h
    push Not at h
    exact hZne (Set.eq_univ_of_forall h)
  have hmem : ∀ x : X, Curves.GaloisCharts.stalkSubalgebra f x ∈ spaceOfAffineCharts AX := fun x =>
    (hXiff _).2 ⟨x, Curves.GaloisCharts.coe_stalkSubalgebra f x⟩
  have hUne : U.Nonempty := ⟨_, hmem x0, x0, hx0, Curves.GaloisCharts.coe_stalkSubalgebra f x0⟩
  obtain ⟨hIdl, hone, -⟩ := hId.compl hX hU hUne
  have hopen : IsOpenSubspace (spaceOfAffineCharts AX) (spaceOfAffineCharts AX) := ⟨subset_rfl, fun R hR => (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties k).pt hX hR⟩
  refine ⟨_, hIdl, fun R hR => ?_, fun x => ?_⟩
  · have hsp := (hId.at_pt hopen hIdl hR).2.1
    ext g
    constructor
    · rintro ⟨hgR, n, hn⟩
      rw [hsp] at hn
      obtain ⟨-, hn'⟩ := hn
      refine ⟨hgR, fun R' hR' hle hn'' => ?_⟩
      have h1 := hn' R' hR' hle hn''
      refine ⟨hle hgR, fun hu => h1.2 ?_⟩
      obtain ⟨hg1, hg0, hgi⟩ := hu
      exact ⟨pow_mem hg1 n, pow_ne_zero n hg0, by rw [← inv_pow]; exact pow_mem hgi n⟩
    · intro hg
      exact ⟨hg.1, 1, by rw [pow_one, hsp]; exact hg⟩
  rw [hone _ (hmem x)]
  constructor
  · rintro hx ⟨-, x', hx', he⟩
    rw [Curves.GaloisCharts.coe_stalkSubalgebra] at he
    exact hx' (hinj x x' he ▸ hx)
  · intro h
    by_contra hx
    exact h ⟨hmem x, x, hx, Curves.GaloisCharts.coe_stalkSubalgebra f x⟩

theorem foliationReductionAnyRank_of_abelianOrbifoldChartsExistRadical (hGG : FreeStronglyGoodTransferFromStalk.{u}) (hZ : SmoothClosedSetIsRadicalVanishingLocus.{u}) (hCh : AbelianOrbifoldChartsExistRadical.{u}) :
    FoliationReductionAnyRank.{u} := by
  intro k _ _ _ X f _ _ hsm
  letI := functionFieldAlgebra f
  intro F hF Z hZc hZne hgood
  obtain ⟨sX, AX, hXc, hXiff, hXsm⟩ := Curves.GaloisCharts.exists_isCompleteModel_localRings_eq_stalks_of_isProper k X f
  obtain ⟨hXs, hXsj⟩ := hXsm hsm
  obtain ⟨pZ, hpZ, hpZr, hZiff⟩ := hZ k X f sX AX hXc hXs hXiff Z hZc hZne
  have hstalk : ∀ R : Subalgebra k X.functionField, R ∈ spaceOfAffineCharts AX → ∃ x : X, R = Curves.GaloisCharts.stalkSubalgebra f x := by
    intro R hR
    obtain ⟨x, hx⟩ := (hXiff R).1 hR
    exact ⟨x, SetLike.coe_injective (hx.trans (Curves.GaloisCharts.coe_stalkSubalgebra f x).symm)⟩
  have hGGK : ∀ R ∈ spaceOfAffineCharts AX, (1 : X.functionField) ∈ pZ R → IsFreeStronglyGoodAtSubring F R := by
    intro R hR h1
    obtain ⟨x, rfl⟩ := hstalk R hR
    exact hGG k X f F x (hgood x (fun hx => (hZiff x).1 hx h1))
  obtain ⟨s2, A2, h2c, h2dom, h2iso, ι, hι, j, B, iB1, iB2, iB3, G, iG1, iG2, iG3, iG4, ψ, hψet, hψk, hcov,
    hch⟩ := hCh k X.functionField F hF sX AX hXc hXs hXsj pZ hpZ hpZr hGGK
  obtain ⟨hmd, hsep, hcpl⟩ := h2c
  obtain ⟨W, hWi, ιW, pW, φ, hgl⟩ := Curves.GaloisCharts.modelGluesToScheme k X.functionField s2 A2 hmd hsep
  haveI := hWi
  obtain ⟨π, hπf, hπc, hπd, hπu⟩ := Curves.GaloisCharts.exists_hom_of_isGluedSchemeOfModel_of_modelDominates k X f sX AX hXiff s2 A2 hmd h2dom W ιW pW φ hgl
  have hUC : UniversallyClosed pW :=
    Curves.GaloisCharts.gluedCompleteModelUniversallyClosed k X.functionField s2 A2 ⟨hmd, hsep, hcpl⟩ W ιW pW φ hgl
  obtain ⟨hoi, hcovW, hsame, hk, hlft, hqc, hsepW, hpt, hε⟩ := hgl
  have hprW : IsProper (π ≫ f) := by
    rw [hπf]
    exact { toIsSeparated := hsepW, toUniversallyClosed := hUC, toLocallyOfFiniteType := hlft }
  have hprπ : IsProper π := IsProper.of_comp π f
  obtain ⟨V, hVi, hVmem⟩ := Curves.GaloisCharts.properBirationalIsoNearEqualStalks X W π φ hπc

  have hpre : ∀ x : X, x ∉ Z → ∃ w : W, π w = x ∧ π w ∈ V := by
    intro x hx
    have hR : IsLocalRingOfModel k AX (Curves.GaloisCharts.stalkSubalgebra f x) := (hXiff _).2 ⟨x, Curves.GaloisCharts.coe_stalkSubalgebra f x⟩
    have h1 : (1 : X.functionField) ∈ pZ (Curves.GaloisCharts.stalkSubalgebra f x) := by
      by_contra h
      exact hx ((hZiff x).2 h)
    obtain ⟨j0, P, hP, hRP⟩ := h2iso.1 _ hR h1
    let y : Spec (.of (A2 j0)) := (⟨P, hP⟩ : PrimeSpectrum (A2 j0))
    have hy : Curves.GaloisCharts.stalkImageVia φ (ιW j0 y) = Curves.GaloisCharts.stalkImage x :=
      (hpt j0 y).trans (hRP.symm.trans (Curves.GaloisCharts.coe_stalkSubalgebra f x))
    have hπx : π (ιW j0 y) = x := hπu _ x (by rw [hy]; exact Curves.GaloisCharts.ringDominates_refl _)
    exact ⟨ιW j0 y, hπx, hVmem (ιW j0 y) (by rw [hπx]; exact hy)⟩
  let U : X.Opens := ⟨Zᶜ, hZc.isOpen_compl⟩
  have hUV : U ≤ V := by
    intro x hx
    obtain ⟨w, hw, hwV⟩ := hpre x hx
    rwa [hw] at hwV
  obtain ⟨x0, hx0⟩ : ∃ x : X, x ∉ Z := by
    by_contra h
    push Not at h
    exact hZne (Set.eq_univ_of_forall h)
  obtain ⟨w0, hw0, -⟩ := hpre x0 hx0
  have hεX : ∀ j0, letI := specFunctionFieldAlgebra (A2 j0)
      ∃ ε : X.functionField →+* (Spec (.of (A2 j0))).functionField,
        (∀ a : A2 j0, ε (a : X.functionField) = algebraMap (A2 j0) (Spec (.of (A2 j0))).functionField a) ∧
        ∀ (U : X.Opens) [Nonempty U] [Nonempty ((ιW j0 ≫ π) ⁻¹ᵁ U)] (s : Γ(X, U)),
          ε (X.germToFunctionField U s) =
            (Spec (.of (A2 j0))).germToFunctionField ((ιW j0 ≫ π) ⁻¹ᵁ U) ((ιW j0 ≫ π).app U s) := by
    intro j0
    obtain ⟨ε, hε1, hε2⟩ := hε j0
    refine ⟨ε, hε1, ?_⟩
    intro U _ hne t
    have : Nonempty (π ⁻¹ᵁ U) := by
      obtain ⟨y⟩ := hne
      exact ⟨⟨ιW j0 y.1, y.2⟩⟩
    rw [← hπc U t]
    exact @hε2 (π ⁻¹ᵁ U) _ hne (π.app U t)
  refine ⟨W, π, hprπ, isIso_restrict_of_le π hUV hVi, (π ⁻¹ᵁ U).2.dense ⟨w0, by
      show π w0 ∈ Zᶜ
      rw [hw0]
      exact hx0⟩, ι, hι, B, iB1, iB2, iB3, G, iG1, iG2, iG3, iG4,
    fun i => Spec.map (CommRingCat.ofHom (ψ i)) ≫ ιW (j i), ?_, ?_, ?_⟩
  · intro i
    haveI := hoi (j i)
    haveI : Etale (Spec.map (CommRingCat.ofHom (ψ i))) :=
      (HasRingHomProperty.Spec_iff (P := @Etale)).2 (hψet i)
    infer_instance
  · intro w
    obtain ⟨j0, y, rfl⟩ := hcovW w
    obtain ⟨i, Q, hQ, hRQ⟩ := hcov (Curves.GaloisCharts.localizationAtPrimeSubalgebra' (A2 j0) y.asIdeal y.isPrime)
      (Curves.GaloisCharts.isLocalRingOfModel_localizationAtPrimeSubalgebra A2 j0 _ _)
    haveI := hQ
    refine ⟨i, ⟨Q, hQ⟩, ?_⟩
    exact (hsame j0 (j i) y ⟨Q.comap (ψ i), Ideal.comap_isPrime _ _⟩ hRQ).symm
  · intro i
    obtain ⟨hsmB, hftB, κ, r, x, hκ, hT1, hT2, ha17, hT4a, hT4b⟩ := hch i
    refine ⟨hsmB, hftB, ?_⟩
    intro φ'
    have hφ : φ' = Spec.map (CommRingCat.ofHom
        ((FixedPoints.subring (B i) (G i)).subtype.comp (ψ i))) ≫ ιW (j i) ≫ π := by
      simp only [φ', CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
    refine ⟨?_, κ, r, x, ?_, ?_, hT2, ha17, hT4a, hT4b⟩
    · rw [hφ, Category.assoc, Category.assoc, hπf, hk (j i), ← Spec.map_comp]
      congr 1
      ext c
      exact hψk i c
    · obtain ⟨ε, hε1, hε2⟩ := hεX (j i)
      exact Curves.GaloisCharts.germ_compat_of_spec_map_comp (algebraMap (A2 (j i)) X.functionField) Subtype.val_injective
        (fun z => by
          obtain ⟨a, ha, b, hb, hb0, rfl⟩ := (hmd.2 (j i)).2 z
          exact ⟨⟨a, ha⟩, ⟨b, hb⟩, hb0, rfl⟩)
        ((FixedPoints.subring (B i) (G i)).subtype.comp (ψ i)) (ιW (j i) ≫ π) ε hε1 hε2 κ hκ φ' hφ
    · intro q
      let yq : Ideal (A2 (j i)) := (q.asIdeal.comap (FixedPoints.subring (B i) (G i)).subtype).comap (ψ i)
      haveI := q.isPrime
      have hyq : yq.IsPrime := Ideal.comap_isPrime _ _
      let w : W := ιW (j i) (⟨yq, hyq⟩ : PrimeSpectrum (A2 (j i)))
      have hφq : φ' q = π w := rfl
      have hptw : Curves.GaloisCharts.stalkImageVia φ w = localizationSet k (A2 (j i)) yq := hpt (j i) _
      rw [hφq, ← hT1 q.asIdeal q.isPrime]
      constructor
      · intro hz
        refine ⟨Curves.GaloisCharts.stalkSubalgebra f (π w), (hXiff _).2 ⟨π w, Curves.GaloisCharts.coe_stalkSubalgebra f _⟩, (hZiff _).1 hz, ?_⟩
        rw [Curves.GaloisCharts.coe_stalkSubalgebra, ← hptw]
        exact hπd w
      · rintro ⟨R₀, hR₀, h1, hd⟩
        obtain ⟨x1, hx1⟩ := (hXiff R₀).1 hR₀
        have hπx : π w = x1 := hπu w x1 (by rw [hptw, ← hx1]; exact hd)
        have hR₀e : R₀ = Curves.GaloisCharts.stalkSubalgebra f x1 :=
          SetLike.coe_injective (hx1.trans (Curves.GaloisCharts.coe_stalkSubalgebra f x1).symm)
        rw [hπx]
        rw [hR₀e] at h1
        exact (hZiff x1).2 h1

end Foliation.AllRanks.Global.Assembly

open RationalCharts Foliation.AllRanks.Local.GoodLocus

namespace Foliation.AllRanks.Global.Assembly

variable {k K K' : Type u} [Field k] [Field K] [Field K'] [Algebra k K] [Algebra k K'] (e : K ≃ₐ[k] K')

theorem image_rad (R : Subalgebra k K) (I : Set K) : e '' radical R I = radical (subalgebraTransport e R) (e '' I) := by
  ext z
  constructor
  · rintro ⟨f, ⟨hfR, n, hn⟩, rfl⟩
    refine ⟨by rw [← SetLike.mem_coe, coe_subalgebraTransport]; exact ⟨f, hfR, rfl⟩, n, ?_⟩
    rw [← algEquiv_image_spanIn, ← map_pow]
    exact ⟨_, hn, rfl⟩
  · rintro ⟨hzR, n, hn⟩
    rw [← algEquiv_image_spanIn] at hn
    obtain ⟨y, hy, hyz⟩ := hn
    refine ⟨e.symm z, ⟨(mem_subalgebraTransport e).1 hzR, n, ?_⟩, by simp⟩
    rw [← map_pow, ← hyz]
    simpa using hy

theorem rad_hyp_mapS {s : ℕ} (AX : Fin s → Subalgebra k K) (π : IdealSheaf k K)
    (h : ∀ R ∈ spaceOfAffineCharts AX, radical R (π R) = π R) :
    ∀ R' ∈ spaceOfAffineCharts (fun j => subalgebraTransport e (AX j)), radical R' (idealSheafTransport e π R') = idealSheafTransport e π R' := by
  intro R' hR'
  obtain ⟨R, rfl⟩ : ∃ R, R' = subalgebraTransport e R := ⟨_, (subalgebraTransport_subalgebraTransport_symm e R').symm⟩
  have hR : R ∈ spaceOfAffineCharts AX := (isLocalRingOfModel_subalgebraTransport_iff e AX R).1 hR'
  have h1 : idealSheafTransport e π (subalgebraTransport e R) = e '' π R := by simp only [idealSheafTransport, subalgebraTransport_symm_subalgebraTransport]
  rw [h1, ← image_rad, h _ hR]

end Foliation.AllRanks.Global.Assembly

namespace Foliation.AllRanks.Global.Assembly

open Assembly

theorem abelianOrbifoldChartsExistRadical_of_inAlgClosed (hE : AbelianOrbifoldChartsExistRadicalInAlgClosed.{u}) : AbelianOrbifoldChartsExistRadical.{u} := by
  intro k K _ _ _ _ _ F hF sX AX hXc hXs hXsm π hπ hπr hGG
  let E := AlgebraicClosure K
  let g : K →ₐ[k] E := IsScalarTower.toAlgHom k K E
  let K' : IntermediateField k E := g.fieldRange
  let h : K →ₐ[k] K' :=
    { toFun := fun a => ⟨g a, g.mem_fieldRange.2 ⟨a, rfl⟩⟩
      map_one' := Subtype.ext (map_one g)
      map_mul' := fun a b => Subtype.ext (map_mul g a b)
      map_zero' := Subtype.ext (map_zero g)
      map_add' := fun a b => Subtype.ext (map_add g a b)
      commutes' := fun c => Subtype.ext (g.commutes c) }
  have hbij : Function.Bijective h := by
    refine ⟨fun a b hab => g.toRingHom.injective (congrArg Subtype.val hab), ?_⟩
    rintro ⟨y, hy⟩
    obtain ⟨a, rfl⟩ := g.mem_fieldRange.1 hy
    exact ⟨a, rfl⟩
  let e : K ≃ₐ[k] K' := AlgEquiv.ofBijective h hbij
  have halg : Algebra.IsAlgebraic K' E := by
    refine ⟨fun z => ?_⟩
    obtain ⟨p, hp0, hpz⟩ := Algebra.IsAlgebraic.isAlgebraic (R := K) z
    refine ⟨p.map (h : K →+* K'), (Polynomial.map_ne_zero_iff h.toRingHom.injective).2 hp0, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have hc : (algebraMap K' E).comp (h : K →+* K') = algebraMap K E := by
      ext a
      rfl
    rw [hc, ← Polynomial.aeval_def]
    exact hpz
  apply hasAbelianOrbifoldChartModel_of_transport e F AX π
  exact hE k E K' halg (foliationTransport e F) (foliationTransport_lie_mem e F hF) sX (fun j => subalgebraTransport e (AX j))
    (isCompleteModel_subalgebraTransport e AX hXc) (isSmoothModel_subalgebraTransport e AX hXs)
    (fun j => by haveI := hXsm j; exact Algebra.Smooth.of_equiv (subalgebraTransportEquiv e (AX j)))
    (idealSheafTransport e π) (isCoherentIdeal_idealSheafTransport e AX π hπ) (rad_hyp_mapS e AX π hπr) (ggAtK_foliationTransport_of_one_mem_idealSheafTransport e AX π F hGG)

theorem foliationReductionAnyRank_of_abelianOrbifoldChartsExistRadicalInAlgClosed (h : AbelianOrbifoldChartsExistRadicalInAlgClosed.{u}) : FoliationReductionAnyRank.{u} :=
  foliationReductionAnyRank_of_abelianOrbifoldChartsExistRadical freeStronglyGoodTransferFromStalk smoothClosedSetIsRadicalVanishingLocus (abelianOrbifoldChartsExistRadical_of_inAlgClosed h)

theorem abelianOrbifoldChartsExistRadicalInAlgClosed_of_inAlgClosed (h : AbelianOrbifoldChartsExistInAlgClosed.{u}) : AbelianOrbifoldChartsExistRadicalInAlgClosed.{u} :=
  fun k E _ _ _ _ _ _ K hK F hF sX AX h1 h2 h3 π h4 _ h5 => h k E K hK F hF sX AX h1 h2 h3 π h4 h5

end Foliation.AllRanks.Global.Assembly
