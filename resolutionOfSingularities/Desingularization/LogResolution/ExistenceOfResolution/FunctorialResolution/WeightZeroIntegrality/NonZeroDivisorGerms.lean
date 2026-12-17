import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.WeightComponents
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.Projections
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.AffinePreimages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.SpecialFiberInput
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.GeneratorUnits
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.GradingOnNormalizedBlowup
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.WeightedRoots
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatum
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumWithBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.NonZeroDivisorGerms
open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.mem_degree_zero_of_pow_mul_eq {S : Type u} [CommRing S] (𝒜 : ℤ → AddSubgroup S) [GradedRing 𝒜] {f Y r : S} (hf : f ∈ 𝒜 0)
    (hfn : f ∈ nonZeroDivisors S) (hr : r ∈ 𝒜 0) (n : ℕ) (he : f ^ n * Y = r) : Y ∈ 𝒜 0 := by
  classical
  rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.sum_proj 𝒜 Y]
  refine AddSubgroup.sum_mem _ fun i _ => ?_
  by_cases hi : i = 0
  · subst hi
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.proj_mem 𝒜 Y 0
  · have hfn' : f ^ n ∈ 𝒜 0 := by
      have := SetLike.pow_mem_graded n hf
      rwa [smul_zero] at this
    have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.proj_mul_left 𝒜 hfn' Y i
    rw [he, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.proj_of_mem 𝒜 hr, if_neg (Ne.symm hi), sub_zero] at h1
    have h2 : GradedRing.proj 𝒜 i Y = 0 :=
      (mem_nonZeroDivisors_iff_right.mp (pow_mem hfn n)) _ (by rw [mul_comm]; exact h1.symm)
    rw [h2]
    exact zero_mem _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.mem_nonZeroDivisors_of_germ_ne_zero {Y : Scheme.{u}} (hY : ∀ y : Y, IsDomain (Y.presheaf.stalk y)) {W : Y.Opens} {a : Γ(Y, W)}
    (ha : ∀ y (hy : y ∈ W), Y.presheaf.germ W y hy a ≠ 0) : a ∈ nonZeroDivisors Γ(Y, W) := by
  rw [mem_nonZeroDivisors_iff_right]
  intro r hr
  apply TopCat.Presheaf.section_ext Y.sheaf W r 0
  intro y hy
  have h1 : Y.presheaf.germ W y hy r * Y.presheaf.germ W y hy a = 0 := by
    rw [← map_mul, hr, map_zero]
  haveI := hY y
  rw [map_zero]
  exact (mul_eq_zero.mp h1).resolve_right (ha y hy)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.germ_ne_zero_of_mem_nonZeroDivisors {Y : Scheme.{u}} (W : Y.affineOpens) {a : Γ(Y, W.1)}
    (ha : a ∈ nonZeroDivisors Γ(Y, W.1)) (y : Y) (hy : y ∈ W.1) : Y.presheaf.germ W.1 y hy a ≠ 0 := by
  intro h0
  letI : Algebra Γ(Y, W.1) (Y.presheaf.stalk y) :=
    TopCat.Presheaf.algebra_section_stalk Y.presheaf ⟨y, hy⟩
  have hloc := W.2.isLocalization_stalk ⟨y, hy⟩
  have h1 : algebraMap Γ(Y, W.1) (Y.presheaf.stalk y) a = 0 := h0
  obtain ⟨⟨m, hm⟩, hma⟩ := (IsLocalization.map_eq_zero_iff
    (W.2.primeIdealOf ⟨y, hy⟩).asIdeal.primeCompl (Y.presheaf.stalk y) a).mp h1
  have hm0 : m = 0 := (mem_nonZeroDivisors_iff_right.mp ha) m hma
  exact hm (hm0 ▸ Ideal.zero_mem _)

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.normalization_app_mem_weight_zero {Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s} {κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants} {δ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentExponents} {E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p} {X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatumWithBlowup κ E}
    (hX : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.IsSpecialFiberInput Tr κ δ E X) (U : E.EE.affineOpens) (t : Γ(E.EE, U.1)) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.normalizationToAmbient X.D).app U.1 t ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.weightSubgroup X.D.gN (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.normalizationToAmbient X.D ⁻¹ᵁ U.1) 0 := by
  obtain ⟨hUp, -, -, -, -, -, -, -, -, hh1, -, -, -⟩ := hX.2.2.1.1
  haveI := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.isAffineHom_of_isUpOf hUp.1
  intro W hW hWle
  let Uq : X.D.Er.EE.affineOpens := ⟨X.D.q ⁻¹ᵁ U.1, U.2.preimage _⟩
  have hUq : Uq ∈ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.torsorGrading X.D.Er X.D.q).St := ⟨U, rfl⟩
  have hs : X.D.q.app U.1 t ∈ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.torsorGrading X.D.Er X.D.q).wt Uq 0 := by
    apply AddSubgroup.subset_closure
    refine ⟨U, rfl, t, 0, 0, by simp, ?_⟩
    simp
    rw [CategoryTheory.Functor.map_id]
    rfl
  exact hh1.2 Uq hUq W hW hWle 0 _ hs

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.NonZeroDivisorGerms
