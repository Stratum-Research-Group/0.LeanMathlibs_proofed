import Desingularization.SemistableReduction.PolydiscInvariance.MaximalFixingPush
import Desingularization.SemistableReduction.PolydiscInvariance.VariableRenaming
import Desingularization.SemistableReduction.PolydiscInvariance.ValuedFractions
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.DirectionConclusionOfNotInvariantBall
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.CubeTranslations
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem exists_extendsFixing_localPresentation (hG : GaussExtensionProperties k) {ι : Type} {i : K →ₐ[k] K'} {v : ι → K'} (hV : IsPureTranscendentalExtension i v) (p : LocalPresentation k K) :
    ∃ (τ' : SeriesAlgHom k K' (Fin p.N)) (hid : ∀ f, constantCoeff (τ' f) = f) (hfT : τ' (i p.T) = C (i p.T)),
      ExtendsFixing i v p.τ τ' ∧ (p.IsGroupLaw → (LocalPresentation.mk p.N τ' hid (i p.T) p.ε hfT).IsGroupLaw) := by
  obtain ⟨p', ⟨⟨h, hε, ⟨_, hT⟩, hc⟩, hv⟩, hg⟩ := (hG.extM hV).2 p
  obtain ⟨N', τ', id0', T', ε', fixT'⟩ := p'
  simp only at h hε hT hc hv hg
  subst h
  have hT2 : T' = i p.T := hT
  subst hT2
  have hε2 : ε' = p.ε := funext fun a => by simpa using hε a
  subst hε2
  refine ⟨τ', id0', fixT', ⟨fun f d => ?_, hv⟩, hg⟩
  obtain ⟨_, e⟩ := hc ⟨f, trivial⟩ d
  simpa [Finsupp.equivMapDomain_refl] using e

noncomputable def extendPresentation (hG : GaussExtensionProperties k) {ι : Type} {i : K →ₐ[k] K'} {v : ι → K'} (hV : IsPureTranscendentalExtension i v) (p : LocalPresentation k K) :
    LocalPresentation k K' :=
  LocalPresentation.mk p.N (exists_extendsFixing_localPresentation hG hV p).choose (exists_extendsFixing_localPresentation hG hV p).choose_spec.choose (i p.T) p.ε
    (exists_extendsFixing_localPresentation hG hV p).choose_spec.choose_spec.choose

theorem extendsFixing_extendPresentation (hG : GaussExtensionProperties k) {ι : Type} {i : K →ₐ[k] K'} {v : ι → K'} (hV : IsPureTranscendentalExtension i v) (p : LocalPresentation k K) :
    ExtendsFixing i v p.τ (extendPresentation hG hV p).τ :=
  (exists_extendsFixing_localPresentation hG hV p).choose_spec.choose_spec.choose_spec.1

theorem extendPresentation_radius (hG : GaussExtensionProperties k) {ι : Type} {i : K →ₐ[k] K'} {v : ι → K'} (hV : IsPureTranscendentalExtension i v) (p : LocalPresentation k K) :
    (extendPresentation hG hV p).T = i p.T := rfl

theorem extendPresentation_isGroupLaw (hG : GaussExtensionProperties k) {ι : Type} {i : K →ₐ[k] K'} {v : ι → K'} (hV : IsPureTranscendentalExtension i v) (p : LocalPresentation k K)
    (h : p.IsGroupLaw) : (extendPresentation hG hV p).IsGroupLaw :=
  (exists_extendsFixing_localPresentation hG hV p).choose_spec.choose_spec.choose_spec.2 h

theorem hasCoeffsIn_of_mem_polynomialSubalgebra {S : Subalgebra k K} {σ : Type} {F : MvPowerSeries σ K} (hF : F ∈ polynomialSubalgebra S σ) :
    HasCoeffsIn (S : Set K) F := by
  classical
  let T : Subalgebra k (MvPowerSeries σ K) :=
    { carrier := {F | HasCoeffsIn (S : Set K) F}
      mul_mem' := fun {a b} ha hb => ExtendedPresentation.hasCoeffsIn_mul ha hb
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

theorem inHenselization_of_mem_polynomialSubalgebra {σ : Type} {R S : Subalgebra k K} {τ : SeriesAlgHom k K σ} (hSR : S ≤ R)
    (hP : ∀ f ∈ S, τ f ∈ polynomialSubalgebra S σ) : InHenselization R S τ := by
  classical
  have hU1 : HasUnitCoeff R (1 : MvPowerSeries σ K) := ⟨0, by rw [coeff_one, if_pos rfl]; exact ExtendedPresentation.isUnitIn_one R⟩
  refine ⟨hSR, fun f hf => hasCoeffsIn_of_mem_polynomialSubalgebra (hP f hf), 0, 0, 1, Polynomial.X, fun d => ?_, Polynomial.monic_X,
    fun n => ?_, by simp, ?_, (polynomialSubalgebra S σ).zero_mem, (polynomialSubalgebra S σ).one_mem, hU1, fun d => ?_, fun f hf => ?_⟩
  · rw [map_zero]; exact S.zero_mem
  · rw [Polynomial.coeff_X]; split_ifs
    · exact (polynomialSubalgebra S σ).one_mem
    · exact (polynomialSubalgebra S σ).zero_mem
  · simpa using hU1
  · simp only [mul_zero, sub_zero, map_zero]
    exact ⟨R.zero_mem, fun h => h.2.1 rfl⟩
  · refine ⟨τ f, Algebra.mem_sup_left (hP f hf), 1, Algebra.mem_sup_left (polynomialSubalgebra S σ).one_mem, hU1, one_mul _⟩

end Desingularization.SemistableReduction.CubeTranslations.DirectionConclusionOfNotInvariantBall
