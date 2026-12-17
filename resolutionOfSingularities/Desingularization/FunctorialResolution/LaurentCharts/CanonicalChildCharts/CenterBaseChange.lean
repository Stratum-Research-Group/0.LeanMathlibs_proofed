import Desingularization.FunctorialResolution.GradedLaurentCharts.ChainData
import Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.CoefficientMap
import Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.Components
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.CanonicalBaseChangeGrading
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.CanonicalBaseChangeMap
import Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.HomogeneousCenters
import Desingularization.FunctorialResolution.LaurentCharts.CentreNodes
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.GradedCentre
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.HomogeneousElements
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.RegularFlatMaps
namespace Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.CenterBaseChange
universe u

section

open AddMonoidAlgebra

variable {k : Type u} [Field k] {K K' : Type u} [Field K] [Field K'] [Algebra k K] [Algebra k K'] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.isHomogeneous_comap {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {R'' : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r)} (φ : K →+* K') (ψ : R →+* R'')
    (hψ : ∀ x : R, ((ψ x : R'') : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) {P : Ideal R''} (hP : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R'' P) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R (P.comap ψ) := by
  intro f hf n hn
  rw [Ideal.mem_comap] at hf ⊢
  have key : ((ψ ⟨_, hn⟩ : R'') : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) = single n (((ψ f : R'') : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r).coeff n) := by
    rw [hψ, hψ]; simp [mapRingHom_single]
  have h1 : (single n (((ψ f : R'') : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r).coeff n) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) ∈ R'' := by
    rw [← key]; exact (ψ ⟨_, hn⟩).2
  have h2 := hP (ψ f) hf n h1
  convert h2 using 1
  exact Subtype.ext key

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.isHomogeneous_map {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {R'' : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r)} (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R)
    (hR'' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R'') (φ : K →+* K') (ψ : R →+* R'')
    (hψ : ∀ x : R, ((ψ x : R'') : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) {I : Ideal R} (hI : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R I) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R'' (I.map ψ) := by
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.homogeneousIdeal_eq_span_homogeneous R hR I hI, Ideal.map_span]
  refine _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.isHomogeneousIdeal_span R'' hR'' _ ?_
  rintro _ ⟨x, ⟨-, n, hn⟩, rfl⟩
  rw [hψ]
  exact ⟨n, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.homogeneous_coefficientMap φ hn⟩

variable {A A' : Type u} [CommRing A] [IsDomain A] [CommRing A'] [IsDomain A']
  [Algebra k (FractionRing A)] [Algebra k (FractionRing A')]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.gradedCenter_baseChange (h5 : _root_.Desingularization.FunctorialResolution.LaurentCharts.SmoothBaseChangeSmoothAtPrimes.{u}) (b : A →+* A') (hb : b.Smooth) (φ : FractionRing A →+* FractionRing A')
    (hφb : ∀ x, φ (algebraMap A (FractionRing A) x) = algebraMap A' (FractionRing A') (b x))
    (hφ : ∀ c : k, φ (algebraMap k (FractionRing A) c) = algebraMap k (FractionRing A') c)
    (a : A') (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) (hRf : Algebra.FiniteType k R)
    (hA : ∀ x : A, single 0 (algebraMap A (FractionRing A) x) ∈ R) (ρ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) {s : ℕ}
    (e : Fin s → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) (hG : _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.IsSncGradedChart R ρ e) (bnd : ℕ)
    (B : Set (FractionRing A'))
    (hB : B = Set.range (algebraMap A' (FractionRing A')) ∪ {(algebraMap A' (FractionRing A') a)⁻¹})
    (ψ : R →+* _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B R)
    (hψ : ∀ x : R, ((ψ x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B R) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A') r) =
        ofCoeff (Finsupp.mapRange φ φ.map_zero (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r).coeff)) :
    _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B R) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ ρ) bnd = (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre R ρ bnd).map ψ := by
  have hψ' : ∀ x : R, ((ψ x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B R) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A') r) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) :=
    fun x => (hψ x).trans (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.ofCoeff_mapRange_eq φ _)
  have hN : IsNoetherianRing (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B R) := hB ▸ _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.baseChange_isNoetherian b hb φ hφb hφ a R hRf hA
  have hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R := hG.1
  have hR'' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B R) := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.isGradedSubalgebra_baseChange hR
  have hρ : ρ ∈ R := hG.2.2.1
  have hρ'' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ ρ ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B R := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.coefficientMap_mem_baseChange hρ
  have hψρ : ψ ⟨ρ, hρ⟩ = ⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ ρ, hρ''⟩ := Subtype.ext (hψ' _)
  have hhom : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneous (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ ρ) := by
    obtain ⟨n, hn⟩ := hG.2.2.2.1
    exact ⟨n, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.homogeneous_coefficientMap φ hn⟩
  have hsm : ∀ (P : Ideal (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B R)) [P.IsPrime], _root_.Desingularization.FunctorialResolution.LaurentCharts.IsSmoothAtPrime ψ P := by
    subst hB
    exact h5 k A A' r b hb φ hφb hφ a R hRf hA ψ hψ
  have hloc := _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre_map_regularFlat k (FractionRing A) (FractionRing A') r R (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B R) ψ ρ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ ρ) hρ hρ'' hψρ
    hhom hR'' hN e (fun _ => True) bnd hG (fun P _ hP _ => ⟨_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.isHomogeneous_comap φ ψ hψ' hP, hsm P⟩)
  have h1 := _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.isHomogeneous_gradedCenter (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B R) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ ρ) bnd
  have h2 := _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.isHomogeneous_map hR hR'' φ ψ hψ' (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.isHomogeneous_gradedCenter R ρ bnd)
  exact le_antisymm (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.le_of_homogeneous_localizations hR'' h1 h2 fun P _ hP => (hloc P hP trivial).le)
    (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.le_of_homogeneous_localizations hR'' h2 h1 fun P _ hP => (hloc P hP trivial).ge)

end

end Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.CenterBaseChange
