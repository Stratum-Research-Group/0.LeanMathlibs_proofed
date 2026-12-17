import Desingularization.FunctorialResolution.GradedLaurentCharts.ChainData
import Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.CoefficientMap
import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.LocalizationAndBaseChange
import Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.EvenPowers
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.CanonicalBaseChangeGrading
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.CanonicalBaseChangeMap
import Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.CenterBaseChange
import Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.HomogeneousCenters
import Desingularization.FunctorialResolution.LaurentCharts.CentreNodes
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.DivisorBranchCount
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.GradedCentre
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.MonomialInversion.MonomialInversion
namespace Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.CenterExtension
universe u

section

open AddMonoidAlgebra

variable {k : Type u} [Field k] {K K' : Type u} [Field K] [Field K'] [Algebra k K] [Algebra k K'] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.gradedCenter_congr (U : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) {π₁ π₂ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} (h₁ : π₁ ∈ U) (h₂ : π₂ ∈ U)
    (e : Ideal.span {(⟨π₁, h₁⟩ : U)} = Ideal.span {(⟨π₂, h₂⟩ : U)}) (s : ℕ) : _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre U π₁ s = _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre U π₂ s := by
  unfold _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre
  congr 1
  ext P
  constructor
  · rintro ⟨hP, h1, h2⟩
    refine ⟨hP, h1, ?_⟩
    rw [_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.divisorBranchCount_eq_minimalPrimeCountAt U π₂ h₂ P, ← e, ← _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.divisorBranchCount_eq_minimalPrimeCountAt U π₁ h₁ P]; exact h2
  · rintro ⟨hP, h1, h2⟩
    refine ⟨hP, h1, ?_⟩
    rw [_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.divisorBranchCount_eq_minimalPrimeCountAt U π₁ h₁ P, e, ← _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.divisorBranchCount_eq_minimalPrimeCountAt U π₂ h₂ P]; exact h2

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.idealSpan_singleton (U : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) {x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} (hx : x ∈ U) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet U {x} = Ideal.span {(⟨x, hx⟩ : U)} := by
  unfold _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet
  congr 1
  ext y
  simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
  exact ⟨fun h => Subtype.ext h, fun h => by rw [h]⟩

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.mem_gradedCenter_extension {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {ρ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} {bnd : ℕ}
    {φ : K →+* K'} {B : Set K'} {ψ : R →+* _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B R}
    (hψ : ∀ x : R, ((ψ x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B R) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r))
    {V : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r)} (hle : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B R ≤ V)
    (hCV : _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre V (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ ρ) bnd = ((_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre R ρ bnd).map ψ).map (Subalgebra.inclusion hle))
    (x : R) (hx : x ∈ _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre R ρ bnd) :
    (⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r), hle (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.coefficientMap_mem_baseChange x.2)⟩ : V) ∈ _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre V (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ ρ) bnd := by
  rw [hCV]
  have h1 := Ideal.mem_map_of_mem (Subalgebra.inclusion hle) (Ideal.mem_map_of_mem ψ hx)
  convert h1 using 1
  apply Subtype.ext
  show _ = ((ψ x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B R) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r)
  rw [hψ]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.gradedCenter_extension_clear_denominators {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {ρ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} {bnd : ℕ}
    {φ : K →+* K'} {B : Set K'} {ψ : R →+* _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B R}
    {V : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r)} {c : K'} {m : Fin r → ℤ} (hc : c ≠ 0)
    (hm : single m c ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B R) (hV : V = Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B R : Set _) ∪ {_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c m}))
    (hle : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B R ≤ V)
    (hCV : _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre V (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ ρ) bnd = ((_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre R ρ bnd).map ψ).map (Subalgebra.inclusion hle))
    (y : V) (hy : y ∈ _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre V (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ ρ) bnd) :
    ∃ (n : ℕ) (z : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B R), z ∈ (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre R ρ bnd).map ψ ∧
      (z : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) = (y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) * single m c ^ n := by
  rw [hCV] at hy
  let T : Set V := {y | ∃ (n : ℕ) (z : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B R), z ∈ (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre R ρ bnd).map ψ ∧
      (z : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) = (y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) * single m c ^ n}
  have hmul : ∀ (v : V) (y : V), y ∈ T → v * y ∈ T := by
    rintro v y ⟨n, z, hz, hzy⟩
    have hv : (v : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B R) c m := by rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted, ← hV]; exact v.2
    obtain ⟨n0, hn0⟩ := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.exists_mul_pow_mem hc hm hv
    refine ⟨n + n0, ⟨_, hn0 n0 le_rfl⟩ * z, Ideal.mul_mem_left _ _ hz, ?_⟩
    show (v : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) * single m c ^ n0 * (z : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) = _
    rw [hzy, pow_add, Subalgebra.coe_mul]; ring
  have hT : ∀ y ∈ ((_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre R ρ bnd).map ψ).map (Subalgebra.inclusion hle), y ∈ T := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨z, hz, rfl⟩ := hy
      exact ⟨0, z, hz, by simp⟩
    | zero => exact ⟨0, 0, Ideal.zero_mem _, by simp⟩
    | add y₁ y₂ _ _ h1 h2 =>
      obtain ⟨n1, z1, hz1, e1⟩ := h1
      obtain ⟨n2, z2, hz2, e2⟩ := h2
      refine ⟨n1 + n2, z1 * ⟨_, Subalgebra.pow_mem _ hm n2⟩ + z2 * ⟨_, Subalgebra.pow_mem _ hm n1⟩,
        Ideal.add_mem _ (Ideal.mul_mem_right _ _ hz1) (Ideal.mul_mem_right _ _ hz2), ?_⟩
      simp only [Subalgebra.coe_add, Subalgebra.coe_mul, e1, e2, pow_add]
      ring
    | smul v y _ h => exact hmul v y h
  exact hT y hy

variable {A A' : Type u} [CommRing A] [IsDomain A] [CommRing A'] [IsDomain A']
  [Algebra k (FractionRing A)] [Algebra k (FractionRing A')]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.gradedCenter_extension (h5 : _root_.Desingularization.FunctorialResolution.LaurentCharts.SmoothBaseChangeSmoothAtPrimes.{u}) (b : A →+* A') (hb : b.Smooth) (φ : FractionRing A →+* FractionRing A')
    (hφb : ∀ x, φ (algebraMap A (FractionRing A) x) = algebraMap A' (FractionRing A') (b x))
    (hφ : ∀ c : k, φ (algebraMap k (FractionRing A) c) = algebraMap k (FractionRing A') c)
    (a : A') (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) (hRf : Algebra.FiniteType k R)
    (hA : ∀ x : A, single 0 (algebraMap A (FractionRing A) x) ∈ R) (ρ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) {s : ℕ}
    (e : Fin s → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) (hG : _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.IsSncGradedChart R ρ e) (bnd : ℕ)
    (B : Set (FractionRing A'))
    (hB : B = Set.range (algebraMap A' (FractionRing A')) ∪ {(algebraMap A' (FractionRing A') a)⁻¹})
    (ψ : R →+* _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B R)
    (hψ : ∀ x : R, ((ψ x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B R) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A') r) =
        ofCoeff (Finsupp.mapRange φ φ.map_zero (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r).coeff))
    (V : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A') r)) {c : FractionRing A'} {m : Fin r → ℤ} (hc : c ≠ 0)
    (hm : single m c ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B R) (hV : V = Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B R : Set _) ∪ {_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c m}))
    (hle : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B R ≤ V) :
    _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre V (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ ρ) bnd = ((_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre R ρ bnd).map ψ).map (Subalgebra.inclusion hle) := by
  have hN : IsNoetherianRing (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B R) := hB ▸ _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.baseChange_isNoetherian b hb φ hφb hφ a R hRf hA
  have hC := _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.gradedCenter_baseChange h5 b hb φ hφb hφ a R hRf hA ρ e hG bnd B hB ψ hψ
  rw [← hC]
  subst hV
  exact _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre_map_monomialInversion k (FractionRing A') r (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B R) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ ρ) bnd c m hc hm (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.isGradedSubalgebra_baseChange hG.1)
    (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.coefficientMap_mem_baseChange hG.2.2.1) hle

end

end Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.CenterExtension
