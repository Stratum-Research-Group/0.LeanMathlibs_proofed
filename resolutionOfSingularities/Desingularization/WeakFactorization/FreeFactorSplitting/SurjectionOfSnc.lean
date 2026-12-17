import Desingularization.SemistableReduction.SeriesFamilies.UnramifiedOverMonoidAlgebra
import Desingularization.SemistableReduction.LogChartAlgebra.SaturatedMonoidAlgebraNormal
import Desingularization.SemistableReduction.LogChartAlgebra.EtaleOfFormallyUnramified
import Desingularization.SemistableReduction.LogChartAlgebra.GoodLocusPropertiesSupplement
import Desingularization.SemistableReduction.FamilyLocalUniformization.LogChartAlgebra.GoodLocusProperties
import Desingularization.SemistableReduction.FamilyLocalUniformization.LogChartAlgebra.GoodLocusProperties
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalProperties
import Desingularization.Statements
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.GoodLocusPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.SncOfEtaleLogChartSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators

namespace Desingularization.WeakFactorization.FreeFactorSplitting

open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BirationalAlgebra.LogCharts Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.BallFamilies.UnramifiedOverMonoidAlgebraGood

universe u

theorem exists_surjection_of_snc {k K : Type u} [Field k] [Desingularization.PerfectBaseField k] [Field K] [Algebra k K] {Λ : Type} [AddCommGroup Λ]
    (χ : Λ → K) (Q' : Set Λ) {d : ℕ} (W : Fin d → K) (A : Subalgebra k K) (hC : Desingularization.SemistableReduction.BallFamilies.IsCharacterSystem k χ W) {r f : ℕ}
    (ψ : Λ ≃+ (Fin r → ℤ) × (Fin f → ℤ)) (Q'' : AddSubmonoid (Fin r → ℤ)) (hfg : Q''.FG) (hsat : Desingularization.SemistableReduction.BallFamilies.IsSaturated Q'')
    (hgen : AddSubgroup.closure (Q'' : Set (Fin r → ℤ)) = ⊤)
    (hQ' : ∀ x, x ∈ Q' ↔ (ψ x).1 ∈ Q'' ∧ ∀ j, 0 ≤ (ψ x).2 j) (a₀ : Λ) (ha2 : (ψ a₀).2 = 0)
    (ha1 : (ψ a₀).1 ∈ Q'') (hunit : ∀ a ∈ Q'', ∃ N : ℕ, N • (ψ a₀).1 - a ∈ Q'') (hAfg : A.FG) (hfrac : Desingularization.SemistableReduction.BirationalAlgebra.SpansFractionField A)
    (hU : Desingularization.SemistableReduction.BallFamilies.IsFormallyUnramifiedInclusion (Desingularization.SemistableReduction.BallFamilies.monoidSubalgebra k χ Q' W) A) (R : Subalgebra k K) (hR : R ∈ _root_.Desingularization.LogRegularModels.spec A) (π : _root_.Desingularization.LogRegularModels.IdealSheaf k K)
    (hπ : _root_.Desingularization.LogRegularModels.radical R (π R) = _root_.Desingularization.LogRegularModels.radical R {χ a₀}) (hsnc : _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings π R)
    (hface : ∀ a ∈ Q'', _root_.Desingularization.LogRegularModels.IsUnitIn R (χ (ψ.symm (a, 0))) → -a ∈ Q'') :
    ∃ (c : ℕ) (g : (Fin r → ℤ) →+ (Fin c → ℤ)), Function.Surjective g ∧ ∀ a, a ∈ Q'' ↔ ∀ i, 0 ≤ g a i := by
  classical
  have hPeq : monomialSubalgebra (charUnitOnBasisFst hC ψ) Q'' (charValueOnBasisSnd χ ψ) W =
      monoidSubalgebra k χ Q' W :=
    monomialSubalgebra_eq_monoidSubalgebra hC ψ Q' Q'' hQ'
  have hLI : MonomialsLinearIndependent (charUnitOnBasisFst hC ψ) Q'' (charValueOnBasisSnd χ ψ) W :=
    monomialsLinearIndependent_charUnitOnBasisFst hC ψ Q''
  have : IsIntegrallyClosed
      (monomialSubalgebra (charUnitOnBasisFst hC ψ) Q'' (charValueOnBasisSnd χ ψ) W) :=
    (LogChartProperties.saturatedMonoidAlgebraIsNormal k) K r f d _ Q'' _ W hfg hsat hgen hLI
  rw [← hPeq] at hU
  obtain ⟨hle, hfu⟩ := hU
  obtain ⟨hchart, hetale⟩ :=
    isChart_and_isEtaleInclusion_of_formallyUnramified etaleOfFormallyUnramifiedOverNormalDomain _ A hle
      (monomialSubalgebra_fg _ Q'' _ W hfg) hAfg hfrac hfu
  have hmon : laurentMonomial (charUnitOnBasisFst hC ψ) (ψ a₀).1 = χ a₀ := by
    rw [laurentMonomial_charUnitOnBasisFst]
    congr 1
    apply ψ.injective
    rw [AddEquiv.apply_symm_apply]
    exact Prod.ext rfl ha2.symm
  let π' : _root_.Desingularization.LogRegularModels.IdealSheaf k K :=
    fun _ => {laurentMonomial (charUnitOnBasisFst hC ψ) (ψ a₀).1}
  have hchart' : IsEtaleLogChart π' A (charUnitOnBasisFst hC ψ) Q'' (charValueOnBasisSnd χ ψ) W (ψ a₀).1 :=
    ⟨hchart, hfg, hsat, hgen, ⟨hle, hetale⟩, hLI, ha1, hunit, fun _ _ => rfl⟩
  obtain ⟨C, φ, hφs, hCQ, -, hφu, -⟩ :=
    (Desingularization.SemistableReduction.FamilyLocalUniformization.BirationalAlgebra.LogCharts.LogChartProperties.logChartPointHasLogCoord
      k) K π' A r f d _ Q'' _ W (ψ a₀).1 hchart' R hR
  have hrad : _root_.Desingularization.LogRegularModels.radical R (π' R) =
      _root_.Desingularization.LogRegularModels.radical R (π R) := by
    show _root_.Desingularization.LogRegularModels.radical R {laurentMonomial (charUnitOnBasisFst hC ψ) (ψ a₀).1} = _
    rw [hmon, hπ]
  let C' : _root_.Desingularization.LogRegularModels.LogCoordinates R (π R) :=
    { C with bdry := C.bdry.imp fun _ ⟨hb, hu, hr⟩ => ⟨hb, hu, hrad.symm.trans hr⟩ }
  have hpt : IsPoint R := ⟨A, hchart, hR⟩
  obtain ⟨F, hF⟩ := ((LogChartProperties.sncIffMonoidFree k) K π R hpt C').1 hsnc
  have hker : ∀ a, φ a = 0 → a ∈ Q'' := by
    intro a ha
    have hu : _root_.Desingularization.LogRegularModels.IsUnitIn R
        (laurentMonomial (charUnitOnBasisFst hC ψ) a) := by
      have h1 := hφu a
      rwa [ha, laurentMonomial_zero, div_one] at h1
    have hcl := (LogChartProperties.unitMonomialExponentMemUnitFaceGroup k) K π' A r f d _ Q'' _ W (ψ a₀).1
      hchart' R hR a hu
    clear ha hu
    have key : a ∈ Q'' ∧ -a ∈ Q'' := by
      induction hcl using AddSubgroup.closure_induction with
      | mem b hb =>
        refine ⟨hb.1, hface b hb.1 ?_⟩
        rw [← laurentMonomial_charUnitOnBasisFst hC ψ b]
        exact hb.2
      | zero => simp
      | add x y _ _ hx hy =>
        exact ⟨Q''.add_mem hx.1 hy.1, by rw [neg_add]; exact Q''.add_mem hx.2 hy.2⟩
      | neg x _ hx => exact ⟨hx.2, by rw [neg_neg]; exact hx.1⟩
    exact key.1
  refine ⟨C.r, F.toAddMonoidHom.comp φ, F.surjective.comp hφs, fun a => ?_⟩
  constructor
  · intro ha
    have hmem : φ a ∈ C'.Q := by
      show φ a ∈ C.Q
      rw [hCQ]
      exact AddSubmonoid.mem_map_of_mem φ ha
    exact (hF (φ a)).1 hmem
  · intro hg
    have hmem : φ a ∈ C.Q := (hF (φ a)).2 hg
    rw [hCQ] at hmem
    obtain ⟨b, hb, hba⟩ := AddSubmonoid.mem_map.1 hmem
    have hd : a - b ∈ Q'' := hker (a - b) (by rw [map_sub, hba, sub_self])
    simpa using Q''.add_mem hb hd

end Desingularization.WeakFactorization.FreeFactorSplitting
