import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.MaximalFixingPush
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.RenameVariables
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.SeminormOnFractionField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.DirectionConclusionOfNotBallInvariant
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
universe u
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem exists_isExtensionFixing_presentation (hG : GaussExtensionProperties vk) {ι : Type} [Finite ι] {i : K →ₐ[k] K'} {v : ι → K'} (hV : IsPurelyTranscendentalBy i v) (p : LocalPresentation vk K) :
    ∃ (τ' : PowerSeriesHom vk K' (Fin p.N)) (hid : ∀ f, constantCoeff (τ' f) = f) (hfT : τ' (i p.T) = C (i p.T)),
      IsExtensionFixing i v p.τ τ' ∧ ∃ hL : MapsFieldOfDefinitionToPowerSeries vk τ', (p.HasGroupLaw → (LocalPresentation.mk p.N τ' hid (i p.T) p.ε hfT hL).HasGroupLaw) := by
  obtain ⟨p', ⟨⟨h, hε, ⟨_, hT⟩, hc⟩, hv⟩, hg⟩ := (hG.extM hV).2 p
  obtain ⟨N', τ', id0', T', ε', fixT', lev'⟩ := p'
  simp only at h hε hT hc hv hg
  subst h
  have hT2 : T' = i p.T := hT
  subst hT2
  have hε2 : ε' = p.ε := funext fun a => by simpa using hε a
  subst hε2
  refine ⟨τ', id0', fixT', ⟨fun f d => ?_, hv⟩, lev', hg⟩
  obtain ⟨_, e⟩ := hc ⟨f, trivial⟩ d
  simpa [Finsupp.equivMapDomain_refl] using e

noncomputable def extendPresentation (hG : GaussExtensionProperties vk) {ι : Type} [Finite ι] {i : K →ₐ[k] K'} {v : ι → K'} (hV : IsPurelyTranscendentalBy i v) (p : LocalPresentation vk K) :
    LocalPresentation vk K' :=
  LocalPresentation.mk p.N (exists_isExtensionFixing_presentation hG hV p).choose (exists_isExtensionFixing_presentation hG hV p).choose_spec.choose (i p.T) p.ε
    (exists_isExtensionFixing_presentation hG hV p).choose_spec.choose_spec.choose (exists_isExtensionFixing_presentation hG hV p).choose_spec.choose_spec.choose_spec.2.choose

theorem isExtensionFixing_extendPresentation (hG : GaussExtensionProperties vk) {ι : Type} [Finite ι] {i : K →ₐ[k] K'} {v : ι → K'} (hV : IsPurelyTranscendentalBy i v) (p : LocalPresentation vk K) :
    IsExtensionFixing i v p.τ (extendPresentation hG hV p).τ :=
  (exists_isExtensionFixing_presentation hG hV p).choose_spec.choose_spec.choose_spec.1

theorem extendPresentation_radius (hG : GaussExtensionProperties vk) {ι : Type} [Finite ι] {i : K →ₐ[k] K'} {v : ι → K'} (hV : IsPurelyTranscendentalBy i v) (p : LocalPresentation vk K) :
    (extendPresentation hG hV p).T = i p.T := rfl

theorem extendPresentation_hasGroupLaw (hG : GaussExtensionProperties vk) {ι : Type} [Finite ι] {i : K →ₐ[k] K'} {v : ι → K'} (hV : IsPurelyTranscendentalBy i v) (p : LocalPresentation vk K)
    (h : p.HasGroupLaw) : (extendPresentation hG hV p).HasGroupLaw :=
  (exists_isExtensionFixing_presentation hG hV p).choose_spec.choose_spec.choose_spec.2.choose_spec h

theorem hasCoeffsIn_of_mem_polynomialSubalgebra {S : Subalgebra vk.integer K} {σ : Type} {F : MvPowerSeries σ K} (hF : F ∈ polynomialSubalgebra S σ) :
    HasCoeffsIn (S : Set K) F := by
  classical
  let T : Subalgebra vk.integer (MvPowerSeries σ K) :=
    { carrier := {F | HasCoeffsIn (S : Set K) F}
      mul_mem' := fun {a b} ha hb => ExtensionFixing.hasCoeffsIn_mul ha hb
      add_mem' := fun {a b} ha hb d => by rw [map_add]; exact S.add_mem (ha d) (hb d)
      algebraMap_mem' := fun c d => by
        rw [MvPowerSeries.algebraMap_apply, coeff_C]
        split_ifs
        · exact S.algebraMap_mem c
        · exact S.zero_mem }
  have hle : polynomialSubalgebra S σ ≤ T := by
    refine Algebra.adjoin_le ?_
    rintro _ (⟨f, hf, rfl⟩ | ⟨a, rfl⟩)
    · intro d; rw [coeff_C]; split_ifs
      · exact hf
      · exact S.zero_mem
    · intro d; rw [coeff_X]; split_ifs
      · exact S.one_mem
      · exact S.zero_mem
  exact hle hF

theorem isInHenselization_of_map_mem_polynomialSubalgebra {σ : Type} {R S : Subalgebra vk.integer K} {τ : PowerSeriesHom vk K σ} (hSR : S ≤ R)
    (hP : ∀ f ∈ S, τ f ∈ polynomialSubalgebra S σ)
    (hlev : ∃ K₀ : Subfield K, IsFieldOfDefinition vk K₀) : IsInHenselization R S τ := by
  classical
  have hU1 : HasUnitCoeff R (1 : MvPowerSeries σ K) := ⟨0, by rw [coeff_one, if_pos rfl]; exact ExtensionFixing.isUnitIn_one R⟩
  refine ⟨hSR, fun f hf => hasCoeffsIn_of_mem_polynomialSubalgebra (hP f hf), 0, 0, 1, Polynomial.X, fun d => ?_, Polynomial.monic_X,
    fun n => ?_, by simp, ?_, (polynomialSubalgebra S σ).zero_mem, (polynomialSubalgebra S σ).one_mem, hU1, fun d => ?_, fun f hf => ?_,
    hlev.imp fun K₀ h => ⟨h, fun d => by rw [map_zero]; exact K₀.zero_mem⟩⟩
  · rw [map_zero]; exact S.zero_mem
  · rw [Polynomial.coeff_X]; split_ifs
    · exact (polynomialSubalgebra S σ).one_mem
    · exact (polynomialSubalgebra S σ).zero_mem
  · simpa using hU1
  · simp only [mul_zero, sub_zero, map_zero]
    exact ⟨R.zero_mem, fun h => h.2.1 rfl⟩
  · refine ⟨τ f, Algebra.mem_sup_left (hP f hf), 1, Algebra.mem_sup_left (polynomialSubalgebra S σ).one_mem, hU1, one_mul _⟩

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.DirectionConclusionOfNotBallInvariant
