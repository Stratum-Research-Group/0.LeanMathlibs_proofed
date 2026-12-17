import Desingularization.FunctorialResolution.JetTubes.JetSetup.CoherenceProperties
import Desingularization.FunctorialResolution.JetTubes.SmoothRestriction.ChartFamilies.ChartSubalgebras
import Desingularization.Statements
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.SemistableReduction.SeriesFamilies.DeformationDefs
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

universe u

namespace Desingularization.FunctorialResolution.JetTubes.SmoothRestriction

open Desingularization.SemistableReduction.BirationalAlgebra

noncomputable section

section

variable {k : Type u} [Field k] {E : Type u} [CommRing E] [Algebra k E] (w : E)
  (B1 : Subalgebra E (Localization.Away w)) {Z : Type} (d : MvPolynomial Z B1)

abbrev PolyLocalization : Type u := Localization.Away d

abbrev toPolyLocalization : B1 →+* PolyLocalization w B1 d := (algebraMap (MvPolynomial Z (B1)) (PolyLocalization w B1 d)).comp MvPolynomial.C

theorem polyLocalization_range_le (Sg : Set (Localization.Away w)) [Algebra k (PolyLocalization w B1 d)] [IsDomain (PolyLocalization w B1 d)] (N : Subalgebra k (FractionRing (PolyLocalization w B1 d)))
    (hN : Desingularization.SemistableReduction.BirationalAlgebra.IsNormal N) (hInt : ∀ y ∈ B1, IsIntegral (Algebra.adjoin E Sg) (y : Localization.Away w))
    (ρ : Localization.Away w →+* FractionRing (PolyLocalization w B1 d))
    (hρ : ∀ e : E, ρ (algebraMap E _ e) = algebraMap (PolyLocalization w B1 d) _ (toPolyLocalization w B1 d (algebraMap E (B1) e)))
    (hw : ρ (algebraMap E _ w) ≠ 0) (hE : ∀ e : E, ρ (algebraMap E _ e) ∈ N) (hS : ∀ z ∈ Sg, ρ z ∈ N)
    (hZ : ∀ z : Z, algebraMap (PolyLocalization w B1 d) _ (algebraMap (MvPolynomial Z (B1)) _ (MvPolynomial.X z)) ∈ N)
    (hD : (algebraMap (PolyLocalization w B1 d) (FractionRing (PolyLocalization w B1 d)) (algebraMap (MvPolynomial Z (B1)) _ d))⁻¹ ∈ N) :
    ∀ y : PolyLocalization w B1 d, algebraMap (PolyLocalization w B1 d) (FractionRing (PolyLocalization w B1 d)) y ∈ N := by
  have hSN : ∀ z ∈ Algebra.adjoin E Sg, ρ z ∈ N := by
    intro z hz
    induction hz using Algebra.adjoin_induction with
    | mem x hx => exact hS x hx
    | algebraMap e => exact hE e
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  let θ : B1 →+* FractionRing (PolyLocalization w B1 d) := (algebraMap (PolyLocalization w B1 d) _).comp (toPolyLocalization w B1 d)
  have hB1 : ∀ y : B1, θ y = ρ (y : Localization.Away w) := by
    intro y
    obtain ⟨⟨e, ⟨_, n, rfl⟩⟩, hed⟩ := IsLocalization.surj (Submonoid.powers w) (y : Localization.Away w)
    dsimp only at hed
    have hy1 : y * algebraMap E (B1) (w ^ n) = algebraMap E (B1) e := by
      apply Subtype.ext
      rw [Subalgebra.coe_mul, Subalgebra.coe_algebraMap, Subalgebra.coe_algebraMap]
      exact hed
    have h2 := congrArg θ hy1
    have h3 := congrArg ρ hed
    rw [map_mul] at h2 h3
    rw [hρ, hρ] at h3
    have hne : θ (algebraMap E (B1) (w ^ n)) ≠ 0 := by
      rw [show θ (algebraMap E (B1) (w ^ n)) = ρ (algebraMap E _ (w ^ n)) from (hρ _).symm, map_pow, map_pow]
      exact pow_ne_zero _ hw
    exact mul_right_cancel₀ hne (h2.trans h3.symm)
  have hB1N : ∀ y : B1, θ y ∈ N := by
    intro y
    rw [hB1]
    have hy := hInt y y.2
    let φ : Algebra.adjoin E Sg →+* N :=
      RingHom.codRestrict (ρ.comp (algebraMap _ (Localization.Away w))) N (fun z => hSN z z.2)
    exact hN _ (IsIntegral.map_of_comp_eq φ ρ (RingHom.ext fun _ => rfl) hy)
  have hP : ∀ p : MvPolynomial Z (B1),
      algebraMap (PolyLocalization w B1 d) (FractionRing (PolyLocalization w B1 d)) (algebraMap (MvPolynomial Z (B1)) _ p) ∈ N := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C b => exact hB1N b
    | add p q hp hq => rw [map_add, map_add]; exact add_mem hp hq
    | mul_X p z hp => rw [map_mul, map_mul]; exact mul_mem hp (hZ z)
  intro y
  obtain ⟨⟨p, ⟨_, n, rfl⟩⟩, hpd⟩ := IsLocalization.surj (Submonoid.powers d) y
  dsimp only at hpd
  have e1 := congrArg (algebraMap (PolyLocalization w B1 d) (FractionRing (PolyLocalization w B1 d))) hpd
  rw [map_mul, map_pow, map_pow] at e1
  have hD0 : algebraMap (PolyLocalization w B1 d) (FractionRing (PolyLocalization w B1 d)) (algebraMap (MvPolynomial Z (B1)) _ d) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (PolyLocalization w B1 d) _)).2
      (IsLocalization.Away.algebraMap_isUnit (S := PolyLocalization w B1 d) d).ne_zero
  have : algebraMap (PolyLocalization w B1 d) (FractionRing (PolyLocalization w B1 d)) y =
      algebraMap (PolyLocalization w B1 d) _ (algebraMap (MvPolynomial Z (B1)) _ p) *
        (algebraMap (PolyLocalization w B1 d) _ (algebraMap (MvPolynomial Z (B1)) _ d))⁻¹ ^ n := by
    rw [← e1, mul_assoc, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hD0), mul_one]
  rw [this]
  exact mul_mem (hP p) (pow_mem hD _)

def chartGenerators {E : Type u} [CommRing E] (T δ : E) (II J NN : Set E) (M₄ M : ℕ) : Set (Localization.Away (T * δ)) :=
  {x | ∃ i ∈ II, x = algebraMap E _ (i * δ ^ M₄) * IsLocalization.Away.invSelf (T * δ) ^ M₄} ∪
    {x | ∃ j ∈ J, x = algebraMap E _ (j * T) * IsLocalization.Away.invSelf (T * δ)} ∪
    {x | ∃ n' ∈ NN, x = algebraMap E _ (n' * T * δ ^ M) * IsLocalization.Away.invSelf (T * δ) ^ (M + 1)}

theorem chartAlgebra_range_le {k : Type u} [Field k] {E : Type u} [CommRing E] [Algebra k E] (T δ : E) (II J NN : Set E)
    (M₄ M : ℕ) (B1 : Subalgebra E (Localization.Away (T * δ))) {Z : Type} (d : MvPolynomial Z B1)
    [Algebra k (PolyLocalization (T * δ) B1 d)] [IsDomain (PolyLocalization (T * δ) B1 d)] (N : Subalgebra k (FractionRing (PolyLocalization (T * δ) B1 d)))
    (hN : Desingularization.SemistableReduction.BirationalAlgebra.IsNormal N) (hInt : ∀ y ∈ B1, IsIntegral (Algebra.adjoin E (chartGenerators T δ II J NN M₄ M)) (y : Localization.Away (T * δ)))
    (ee : E →+* FractionRing (PolyLocalization (T * δ) B1 d))
    (hee : ∀ e, ee e = algebraMap (PolyLocalization (T * δ) B1 d) _ (toPolyLocalization (T * δ) B1 d (algebraMap E B1 e)))
    (hTδ : ee (T * δ) ≠ 0) (hE : ∀ e, ee e ∈ N) (hI : ∀ x ∈ II, ee x / ee T ^ M₄ ∈ N)
    (hJ : ∀ x ∈ J, ee x / ee δ ∈ N) (hNN : ∀ x ∈ NN, ee x / (ee T ^ M * ee δ) ∈ N)
    (hZ : ∀ z : Z, algebraMap (PolyLocalization (T * δ) B1 d) _ (algebraMap (MvPolynomial Z B1) _ (MvPolynomial.X z)) ∈ N)
    (hD : (algebraMap (PolyLocalization (T * δ) B1 d) (FractionRing (PolyLocalization (T * δ) B1 d)) (algebraMap (MvPolynomial Z B1) _ d))⁻¹ ∈ N) :
    ∀ y : PolyLocalization (T * δ) B1 d, algebraMap (PolyLocalization (T * δ) B1 d) (FractionRing (PolyLocalization (T * δ) B1 d)) y ∈ N := by
  have hu : IsUnit (ee (T * δ)) := isUnit_iff_ne_zero.2 hTδ
  let ρ : Localization.Away (T * δ) →+* FractionRing (PolyLocalization (T * δ) B1 d) := IsLocalization.Away.lift (T * δ) hu
  have hρ : ∀ e, ρ (algebraMap E _ e) = ee e := fun e => IsLocalization.Away.lift_eq _ hu e
  have hρu : ρ (IsLocalization.Away.invSelf (T * δ)) = (ee (T * δ))⁻¹ := by
    have e1 : ρ (algebraMap E _ (T * δ)) * ρ (IsLocalization.Away.invSelf (T * δ)) = 1 := by
      rw [← map_mul, IsLocalization.Away.mul_invSelf, map_one]
    rw [hρ] at e1
    exact eq_inv_of_mul_eq_one_right e1
  have hT0 : ee T ≠ 0 := fun h => hTδ (by rw [map_mul, h, zero_mul])
  have hδ0 : ee δ ≠ 0 := fun h => hTδ (by rw [map_mul, h, mul_zero])
  refine polyLocalization_range_le (T * δ) B1 d (chartGenerators T δ II J NN M₄ M) N hN hInt ρ (fun e => (hρ e).trans (hee e)) ?_
    (fun e => by rw [hρ]; exact hE e) ?_ hZ hD
  · rw [hρ]; exact hTδ
  · rintro z ((⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩)
    · rw [map_mul, map_pow, hρ, hρu]
      have e : ee (x * δ ^ M₄) * (ee (T * δ))⁻¹ ^ M₄ = ee x / ee T ^ M₄ := by
        rw [inv_pow, ← div_eq_mul_inv, map_mul, map_mul, map_pow,
          div_eq_div_iff (pow_ne_zero _ (mul_ne_zero hT0 hδ0)) (pow_ne_zero _ hT0)]
        ring
      rw [e]; exact hI x hx
    · rw [map_mul, hρ, hρu]
      have e : ee (x * T) * (ee (T * δ))⁻¹ = ee x / ee δ := by
        rw [← div_eq_mul_inv, map_mul, map_mul, div_eq_div_iff (mul_ne_zero hT0 hδ0) hδ0]
        ring
      rw [e]; exact hJ x hx
    · rw [map_mul, map_pow, hρ, hρu]
      have e : ee (x * T * δ ^ M) * (ee (T * δ))⁻¹ ^ (M + 1) = ee x / (ee T ^ M * ee δ) := by
        rw [inv_pow, ← div_eq_mul_inv, map_mul, map_mul, map_mul, map_pow,
          div_eq_div_iff (pow_ne_zero _ (mul_ne_zero hT0 hδ0)) (mul_ne_zero (pow_ne_zero _ hT0) hδ0)]
        ring
      rw [e]; exact hNN x hx

end

end

end Desingularization.FunctorialResolution.JetTubes.SmoothRestriction
