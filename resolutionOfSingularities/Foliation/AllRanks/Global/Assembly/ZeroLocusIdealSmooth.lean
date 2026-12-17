import Foliation.AllRanks.Global.Assembly.TopLayerStatements
import Foliation.Curves.GlobalStep.LcLocusClosed
import Foliation.Curves.GaloisCharts.SchemeOfCompleteModel

open AlgebraicGeometry CategoryTheory Foliation.Statement CompleteModels Desingularization.LogRegularModels Foliation.Compat.Torification Foliation.Curves.GlobalStep

universe u

namespace Foliation.AllRanks.Global.Assembly

def SmoothClosedSetIsVanishingLocus : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u}) (f : X ⟶ Spec (.of k)) [AlgebraicGeometry.IsIntegral X] [IsProper f],
  letI := functionFieldAlgebra f
  ∀ (sX : ℕ) (AX : Fin sX → Subalgebra k X.functionField), IsCompleteModel k AX → IsSmoothModel k AX →
    (∀ R : Subalgebra k X.functionField,
      IsLocalRingOfModel k AX R ↔ ∃ x : X, (R : Set X.functionField) = Curves.GaloisCharts.stalkImage x) →
  ∀ Z : Set X, IsClosed Z → Z ≠ Set.univ →
    ∃ π : IdealSheaf k X.functionField, IsCoherentIdeal (spaceOfAffineCharts AX) π ∧
      ∀ x : X, x ∈ Z ↔ (1 : X.functionField) ∉ π (Curves.GaloisCharts.stalkSubalgebra f x)

theorem smoothClosedSetIsVanishingLocus_of_closedSetIsVanishingLocus (h : ClosedSetIsVanishingLocus.{u}) : SmoothClosedSetIsVanishingLocus.{u} :=
  fun k _ _ X f _ _ sX AX h1 _ h3 Z h4 h5 => h k X f sX AX h1 h3 Z h4 h5

theorem smoothClosedSetIsVanishingLocus : SmoothClosedSetIsVanishingLocus.{u} := by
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
  refine ⟨_, hIdl, fun x => ?_⟩
  rw [hone _ (hmem x)]
  constructor
  · rintro hx ⟨-, x', hx', he⟩
    rw [Curves.GaloisCharts.coe_stalkSubalgebra] at he
    exact hx' (hinj x x' he ▸ hx)
  · intro h
    by_contra hx
    exact h ⟨hmem x, x, hx, Curves.GaloisCharts.coe_stalkSubalgebra f x⟩

end Foliation.AllRanks.Global.Assembly
