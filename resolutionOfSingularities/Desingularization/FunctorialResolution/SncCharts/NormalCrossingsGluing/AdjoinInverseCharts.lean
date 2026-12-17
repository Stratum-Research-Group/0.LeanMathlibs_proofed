import Desingularization.FunctorialResolution.ChainConstruction.LocalDescentRegularity
import Desingularization.FunctorialResolution.ChainConstruction.RegularIdealDescent
import Desingularization.FunctorialResolution.ChainConstruction.SubalgebraLocalization.AdjoinInverse
import Desingularization.FunctorialResolution.SncCharts.Definitions
import Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.GluingProperties
import Desingularization.FunctorialResolution.SncCharts.RingEquivInvariance
namespace Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.AdjoinInverseCharts
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

universe u

section

noncomputable section

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

theorem _root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.isSimpleNormalCrossing_map_ringEquiv {R R' : Type u} [CommRing R] [IsLocalRing R] [CommRing R'] [IsLocalRing R'] [Algebra A R]
    [Algebra A R'] (e : R ≃+* R') (he : ∀ a : A, e (algebraMap A R a) = algebraMap A R' a) (IS : Ideal A)
    (h : _root_.Desingularization.FunctorialResolution.SncCharts.IsSimpleNormalCrossing R (IS.map (algebraMap A R)) Fin.elim0) : _root_.Desingularization.FunctorialResolution.SncCharts.IsSimpleNormalCrossing R' (IS.map (algebraMap A R')) Fin.elim0 := by
  have h' := _root_.Desingularization.FunctorialResolution.SncCharts.isSimpleNormalCrossing_of_ringEquiv e _ _ h
  have hcol : (fun l : Fin 0 => ((Fin.elim0 l : Ideal R)).map (e : R →+* R')) = (Fin.elim0 : Fin 0 → Ideal R') :=
    funext fun l => l.elim0
  have hI : (IS.map (algebraMap A R)).map (e : R →+* R') = IS.map (algebraMap A R') := by
    rw [Ideal.map_map]
    congr 1
    ext a
    exact he a
  rw [hcol, hI] at h'
  exact h'

theorem _root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.normalCrossings_of_subalgebra_eq {S S' : Subalgebra A K} (h : S = S') (IS : Ideal A)
    (H : ∀ (Pp : Ideal S') [Pp.IsPrime], IS.map (algebraMap A S') ≤ Pp →
      _root_.Desingularization.FunctorialResolution.SncCharts.IsSimpleNormalCrossing (Localization.AtPrime Pp) (IS.map (algebraMap A (Localization.AtPrime Pp))) Fin.elim0) :
    ∀ (Pp : Ideal S) [Pp.IsPrime], IS.map (algebraMap A S) ≤ Pp →
      _root_.Desingularization.FunctorialResolution.SncCharts.IsSimpleNormalCrossing (Localization.AtPrime Pp) (IS.map (algebraMap A (Localization.AtPrime Pp))) Fin.elim0 := by
  subst h
  exact H

theorem _root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.exists_atPrime_equiv_adjoin_inverse (R : Subalgebra A K) {t : K} (ht : t ∈ R) (hu : IsUnit t) (P : Ideal R) [hP : P.IsPrime]
    (htP : (⟨t, ht⟩ : R) ∉ P) :
    ∃ (P' : Ideal (Algebra.adjoin A ((R : Set K) ∪ {Ring.inverse t}))) (_ : P'.IsPrime),
      (∀ x : R, x ∈ P → (⟨x, _root_.Desingularization.FunctorialResolution.ChainConstruction.SubalgebraLocalization.le_adjoin_inverse R x.2⟩ : Algebra.adjoin A ((R : Set K) ∪ {Ring.inverse t})) ∈ P') ∧
      ∃ E : Localization.AtPrime P ≃+* Localization.AtPrime P',
        ∀ a : A, E (algebraMap A (Localization.AtPrime P) a) = algebraMap A (Localization.AtPrime P') a := by
  set R' := Algebra.adjoin A ((R : Set K) ∪ {Ring.inverse t})
  letI : Algebra R R' := (Subalgebra.inclusion (_root_.Desingularization.FunctorialResolution.ChainConstruction.SubalgebraLocalization.le_adjoin_inverse R)).toAlgebra
  haveI := _root_.Desingularization.FunctorialResolution.ChainConstruction.SubalgebraLocalization.isLocalization_adjoin_inverse R ht hu
  have hd : Disjoint ((Submonoid.powers (⟨t, ht⟩ : R) : Submonoid R) : Set R) (P : Set R) := by
    rw [Set.disjoint_left]
    rintro _ ⟨n, rfl⟩ hn
    exact htP (hP.mem_of_pow_mem n hn)
  set P' := P.map (algebraMap R R')
  haveI hP' : P'.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers (⟨t, ht⟩ : R)) R' P hP hd
  have hc : P'.comap (algebraMap R R') = P :=
    IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers (⟨t, ht⟩ : R)) R' hP hd
  refine ⟨P', hP', fun x hx => Ideal.mem_map_of_mem _ hx, ?_⟩
  haveI : IsScalarTower R R' (Localization.AtPrime P') := IsScalarTower.of_algebraMap_eq' rfl
  have hL := IsLocalization.isLocalization_isLocalization_atPrime_isLocalization (Submonoid.powers (⟨t, ht⟩ : R))
    (Localization.AtPrime P') P'
  have key : ∀ (Q : Ideal R) [Q.IsPrime], Q = P → IsLocalization.AtPrime (Localization.AtPrime P') Q →
      ∃ E : Localization.AtPrime P ≃+* Localization.AtPrime P',
        ∀ a : A, E (algebraMap A (Localization.AtPrime P) a) = algebraMap A (Localization.AtPrime P') a := by
    intro Q _ hQ h
    obtain rfl := hQ
    refine ⟨(IsLocalization.algEquiv Q.primeCompl (Localization.AtPrime Q) (Localization.AtPrime P')).toRingEquiv,
      fun a => ?_⟩
    rw [IsScalarTower.algebraMap_apply A R (Localization.AtPrime Q) a,
      IsScalarTower.algebraMap_apply A R' (Localization.AtPrime P') a]
    exact ((IsLocalization.algEquiv Q.primeCompl (Localization.AtPrime Q) (Localization.AtPrime P')).commutes
      (algebraMap A R a)).trans (congrArg (algebraMap R' (Localization.AtPrime P')) (Subtype.ext rfl))
  exact key _ hc hL

end

end

end

end Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.AdjoinInverseCharts
