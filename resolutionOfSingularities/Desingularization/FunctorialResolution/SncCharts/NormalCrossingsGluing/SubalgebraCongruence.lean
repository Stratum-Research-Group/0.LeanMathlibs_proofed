import Desingularization.FunctorialResolution.ChainConstruction.RegularChartDescent
import Desingularization.FunctorialResolution.ChainConstruction.SubalgebraLocalization.AdjoinInverse
import Desingularization.FunctorialResolution.SncCharts.Definitions
import Desingularization.FunctorialResolution.SncCharts.LaurentDescent.NormalizedBlowups
import Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.GluingProperties
namespace Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.SubalgebraCongruence
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

universe u

section

noncomputable section

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

theorem _root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.exists_atPrime_equiv_of_adjoin_inverse (R : Subalgebra A K) {t : K} (ht : t ∈ R) (hu : IsUnit t)
    (Pp : Ideal (Algebra.adjoin A ((R : Set K) ∪ {Ring.inverse t}))) [hPp : Pp.IsPrime] :
    ∃ (𝔓 : Ideal R) (_ : 𝔓.IsPrime),
      (∀ z : R, (⟨z, _root_.Desingularization.FunctorialResolution.ChainConstruction.SubalgebraLocalization.le_adjoin_inverse R z.2⟩ : Algebra.adjoin A ((R : Set K) ∪ {Ring.inverse t})) ∈ Pp → z ∈ 𝔓) ∧
      ∃ e : Localization.AtPrime 𝔓 ≃+* Localization.AtPrime Pp, ∀ z : R,
        e (algebraMap R (Localization.AtPrime 𝔓) z) =
          algebraMap (Algebra.adjoin A ((R : Set K) ∪ {Ring.inverse t})) (Localization.AtPrime Pp)
            ⟨z, _root_.Desingularization.FunctorialResolution.ChainConstruction.SubalgebraLocalization.le_adjoin_inverse R z.2⟩ := by
  letI : Algebra R (Algebra.adjoin A ((R : Set K) ∪ {Ring.inverse t})) :=
    (Subalgebra.inclusion (_root_.Desingularization.FunctorialResolution.ChainConstruction.SubalgebraLocalization.le_adjoin_inverse R)).toAlgebra
  haveI := _root_.Desingularization.FunctorialResolution.ChainConstruction.SubalgebraLocalization.isLocalization_adjoin_inverse R ht hu
  haveI : IsScalarTower R (Algebra.adjoin A ((R : Set K) ∪ {Ring.inverse t})) (Localization.AtPrime Pp) :=
    IsScalarTower.of_algebraMap_eq' rfl
  have hL := IsLocalization.isLocalization_isLocalization_atPrime_isLocalization (Submonoid.powers (⟨t, ht⟩ : R))
    (Localization.AtPrime Pp) Pp
  exact ⟨Pp.comap (algebraMap R _), inferInstance, fun z hz => hz,
    (IsLocalization.algEquiv (Pp.comap (algebraMap R _)).primeCompl
      (Localization.AtPrime (Pp.comap (algebraMap R _))) (Localization.AtPrime Pp)).toRingEquiv,
    fun z => (IsLocalization.algEquiv (Pp.comap (algebraMap R _)).primeCompl
      (Localization.AtPrime (Pp.comap (algebraMap R _))) (Localization.AtPrime Pp)).commutes z⟩

theorem _root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.exists_atPrime_comap_ringEquiv {R R' : Type u} [CommRing R] [CommRing R'] (e : R ≃+* R') (P' : Ideal R') [P'.IsPrime] :
    ∃ e' : Localization.AtPrime (P'.comap e) ≃+* Localization.AtPrime P',
      ∀ z : R, e' (algebraMap R _ z) = algebraMap R' _ (e z) := by
  have H : (P'.comap e).primeCompl.map e.toMonoidHom = P'.primeCompl := by
    ext z
    simp only [Submonoid.mem_map, Ideal.mem_primeCompl_iff, Ideal.mem_comap]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact hy
    · intro hz; exact ⟨e.symm z, by simpa using hz, by simp⟩
  exact ⟨IsLocalization.ringEquivOfRingEquiv (M := (P'.comap e).primeCompl) (T := P'.primeCompl)
    (Localization.AtPrime (P'.comap e)) (Localization.AtPrime P') e H,
    fun z => IsLocalization.ringEquivOfRingEquiv_eq H z⟩

theorem _root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.normalCrossings_congr_subalgebra {S S' : Subalgebra A K} (h : S = S') (IS : Ideal A)
    (H : ∀ (Pp : Ideal S') [Pp.IsPrime], IS.map (algebraMap A S') ≤ Pp →
      _root_.Desingularization.FunctorialResolution.SncCharts.IsSimpleNormalCrossing (Localization.AtPrime Pp) (IS.map (algebraMap A (Localization.AtPrime Pp))) Fin.elim0) :
    ∀ (Pp : Ideal S) [Pp.IsPrime], IS.map (algebraMap A S) ≤ Pp →
      _root_.Desingularization.FunctorialResolution.SncCharts.IsSimpleNormalCrossing (Localization.AtPrime Pp) (IS.map (algebraMap A (Localization.AtPrime Pp))) Fin.elim0 := by
  subst h
  exact H

end

end

end

end Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.SubalgebraCongruence
