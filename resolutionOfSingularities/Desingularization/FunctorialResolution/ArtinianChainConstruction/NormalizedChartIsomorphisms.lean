import Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartAlgebras
import Desingularization.FunctorialResolution.ArtinianChainConstruction.NormalizedChartRegularity
import Desingularization.FunctorialResolution.ChainConstruction.Definitions
import Desingularization.FunctorialResolution.ChainConstruction.NormalizedChartIso
import Desingularization.FunctorialResolution.ChainConstruction.SubalgebraLocalization.IntegralTransport
import Desingularization.FunctorialResolution.GoodSetups.Definitions
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
namespace Desingularization.FunctorialResolution.ArtinianChainConstruction.NormalizedChartIsomorphisms
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

universe u

section

noncomputable section

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

private theorem awayLift_algebraMap_baseRing (x : K) (hx : IsUnit x) (a : A) :
    _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayToFractions x hx (algebraMap A (Localization.Away x) a) = algebraMap A K a := by
  rw [IsScalarTower.algebraMap_apply A K (Localization.Away x)]
  exact IsLocalization.lift_eq _ _

private theorem awayLift_algebraMap_self (x : K) (hx : IsUnit x) (w : K) :
    _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayToFractions x hx (algebraMap K (Localization.Away x) w) = w :=
  IsLocalization.lift_eq _ _

private theorem awayLift_invSelf_eq_ringInverse (x : K) (hx : IsUnit x) :
    _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayToFractions x hx (IsLocalization.Away.invSelf x) = Ring.inverse x := by
  have h1 : x * _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayToFractions x hx (IsLocalization.Away.invSelf x) = 1 := by
    have h0 := congrArg (· * _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayToFractions x hx (IsLocalization.Away.invSelf x)) (awayLift_algebraMap_self x hx x)
    rw [← h0, ← map_mul, IsLocalization.Away.mul_invSelf, map_one]
  calc _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayToFractions x hx (IsLocalization.Away.invSelf x)
      = (Ring.inverse x * x) * _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayToFractions x hx (IsLocalization.Away.invSelf x) := by
        rw [Ring.inverse_mul_cancel _ hx, one_mul]
    _ = _ := by rw [mul_assoc, h1, mul_one]

private theorem awayLift_bijective (x : K) (hx : IsUnit x) : Function.Bijective (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayToFractions x hx) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨⟨y, m⟩, hm⟩ := IsLocalization.surj (Submonoid.powers x) z
    have e := congrArg (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayToFractions x hx) hm
    rw [map_mul, hz, zero_mul, awayLift_algebraMap_self] at e
    rw [← e, map_zero] at hm
    exact (IsLocalization.map_units _ m).mul_left_eq_zero.1 hm
  · intro w
    exact ⟨algebraMap K _ w, awayLift_algebraMap_self x hx w⟩

theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.exists_ringEquiv_normalizedChart_chart {mc : ℕ} (cc : Fin mc → K) (𝔟 : Submodule A K) (hspan : Submodule.span A (Set.range cc) = 𝔟)
    (x : K) (hx : IsUnit x) :
    ∃ φ₀ : _root_.Desingularization.FunctorialResolution.GoodSetups.normalizedBlowupChartAway 𝔟 x ≃+* _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc x,
      ∀ y, ((φ₀ y : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc x) : K) = _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayToFractions x hx (y : Localization.Away x) := by
  classical
  set E : Localization.Away x ≃+* K := RingEquiv.ofBijective (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayToFractions x hx) (awayLift_bijective x hx) with hE
  have hEa : ∀ z, E z = _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayToFractions x hx z := fun _ => rfl
  set C := Algebra.adjoin A {z | ∃ g ∈ 𝔟, z = algebraMap K (Localization.Away x) g *
    IsLocalization.Away.invSelf x} with hC
  set D := Algebra.adjoin A (Set.range (algebraMap A K) ∪
    (fun n => n * Ring.inverse x) '' Set.range cc) with hD
  have hgen : ∀ g ∈ 𝔟, g * Ring.inverse x ∈ D := by
    intro g hg
    rw [← hspan] at hg
    induction hg using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      exact Algebra.subset_adjoin (Or.inr ⟨_, ⟨i, rfl⟩, rfl⟩)
    | zero => simp
    | add y z _ _ hy hz => rw [add_mul]; exact add_mem hy hz
    | smul a y _ hy =>
      rw [Algebra.smul_def, mul_assoc]
      exact mul_mem (Subalgebra.algebraMap_mem _ a) hy
  have hCD : ∀ z ∈ C, E z ∈ D := by
    intro z hz
    induction hz using Algebra.adjoin_induction with
    | mem y hy =>
      obtain ⟨g, hg, rfl⟩ := hy
      rw [hEa, map_mul, awayLift_algebraMap_self, awayLift_invSelf_eq_ringInverse]
      exact hgen g hg
    | algebraMap r => rw [hEa, awayLift_algebraMap_baseRing]; exact Subalgebra.algebraMap_mem _ r
    | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
    | mul y z _ _ hy hz => rw [map_mul]; exact mul_mem hy hz
  have hDC : ∀ w ∈ D, ∃ z ∈ C, E z = w := by
    intro w hw
    induction hw using Algebra.adjoin_induction with
    | mem y hy =>
      rcases hy with ⟨a, rfl⟩ | ⟨_, ⟨i, rfl⟩, rfl⟩
      · exact ⟨_, Subalgebra.algebraMap_mem C a, by rw [hEa, awayLift_algebraMap_baseRing]⟩
      · refine ⟨_, Algebra.subset_adjoin ⟨cc i, hspan ▸ Submodule.subset_span ⟨i, rfl⟩, rfl⟩, ?_⟩
        rw [hEa, map_mul, awayLift_algebraMap_self, awayLift_invSelf_eq_ringInverse]
    | algebraMap r => exact ⟨_, Subalgebra.algebraMap_mem C r, by rw [hEa, awayLift_algebraMap_baseRing]⟩
    | add y z _ _ hy hz =>
      obtain ⟨z₁, hz₁, rfl⟩ := hy
      obtain ⟨z₂, hz₂, rfl⟩ := hz
      exact ⟨z₁ + z₂, add_mem hz₁ hz₂, map_add _ _ _⟩
    | mul y z _ _ hy hz =>
      obtain ⟨z₁, hz₁, rfl⟩ := hy
      obtain ⟨z₂, hz₂, rfl⟩ := hz
      exact ⟨z₁ * z₂, mul_mem hz₁ hz₂, map_mul _ _ _⟩
  have hiff := _root_.Desingularization.FunctorialResolution.ChainConstruction.SubalgebraLocalization.isIntegral_transport C D E hCD hDC
  refine ⟨RingEquiv.ofBijective ((E.toRingHom.comp (_root_.Desingularization.FunctorialResolution.GoodSetups.normalizedBlowupChartAway 𝔟 x).val.toRingHom).codRestrict
      (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc x) (fun y => ((hiff y).1 y.2 : IsIntegral D (E y)))) ⟨fun y z h => Subtype.ext
      (E.injective (congrArg Subtype.val h)), fun w => ?_⟩, fun _ => rfl⟩
  refine ⟨⟨E.symm w, ((hiff _).2 (by rw [RingEquiv.apply_symm_apply]; exact w.2) :)⟩, Subtype.ext ?_⟩
  exact E.apply_symm_apply (w : K)

end

theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.exists_ringEquiv_normalizedBlowupChart_extendedChart : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.NormalizedChartEquivChartAlgebra.{u} := by
  intro k _ _ _ p _ _ A K _ _ _ _ hft hred 𝔈 IS Q q m _ S T6 hρ F ι Λ _ _ Ach ci cj hh J k₀ d s e hR hE hEI hD hFF hP mc cc
    hspan hunits c c' hc hc' hc𝔈 hc'𝔈 hu ρ hXX g hg hgu
  have H := _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.exists_ringEquiv_normalizedChart_chart (A := A) cc (𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) hspan (c * c') hu
  refine H.elim fun φ₀ hφ₀ => ?_
  have hgu' : IsUnit ((φ₀ g : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (c * c')) : K) := by rw [hφ₀]; exact hgu
  have H2 := _root_.Desingularization.FunctorialResolution.ChainConstruction.SubalgebraLocalization.exists_normalizedChart_transport (A := A) (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (c * c')) (_root_.Desingularization.FunctorialResolution.ChainConstruction.SubalgebraLocalization.normalizedBlowup_integrallyClosed _ _ _) φ₀
    (Ideal.comap ρ (_root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q hc hc' s e)) g hgu'
  refine H2.elim fun ψ hψ => ?_
  have hfun : (fun y => ((φ₀ y : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (c * c')) : K)) =
      fun y : _root_.Desingularization.FunctorialResolution.GoodSetups.normalizedBlowupChartAway (𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) (c * c') => _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayToFractions (c * c') hu (y : Localization.Away (c * c')) :=
    funext hφ₀
  have hT : _root_.Desingularization.FunctorialResolution.ChainConstruction.normalizedBlowupSubalgebra (A := A) (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (c * c') : Set K)
      ((fun y => ((φ₀ y : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (c * c')) : K)) '' (Ideal.comap ρ (_root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q hc hc' s e) : Set _))
      ((φ₀ g : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (c * c')) : K) = _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.localizedChartAlgebra k Q 𝔈 IS s e cc c c' hc hc' hu ρ g := by
    rw [hfun, hφ₀]; rfl
  have hlift : IsLocalization.Away.lift (S := Localization.Away g) g
      (g := (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (c * c')).val.toRingHom.comp φ₀.toRingHom) hgu' = _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayLiftToFractions 𝔈 IS c c' hu g hgu := by
    unfold _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayLiftToFractions
    refine IsLocalization.ringHom_ext (Submonoid.powers g) ?_
    ext z
    simp only [RingHom.comp_apply]
    erw [IsLocalization.lift_eq, IsLocalization.lift_eq]
    exact hφ₀ z
  have hψ' : ∀ z, (ψ z : K) = _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayLiftToFractions 𝔈 IS c c' hu g hgu (z : Localization.Away g) :=
    fun z => (hψ z).trans (by rw [hlift])
  exact _root_.Desingularization.FunctorialResolution.ChainConstruction.exists_equiv_of_eq hT ⟨ψ, hψ'⟩

end

end

end Desingularization.FunctorialResolution.ArtinianChainConstruction.NormalizedChartIsomorphisms
