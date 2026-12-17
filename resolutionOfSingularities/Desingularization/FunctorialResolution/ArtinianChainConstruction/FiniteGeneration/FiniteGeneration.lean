import Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartAlgebras
import Desingularization.FunctorialResolution.FiniteNormalization.FinitenessOverFiniteType
namespace Desingularization.FunctorialResolution.ArtinianChainConstruction.FiniteGeneration.FiniteGeneration
universe u

section

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.FiniteGeneration.isLocalization_of_le (R' R : Subalgebra A K) (hloc : IsLocalization (nonZeroDivisors R') K) (hle : R' ≤ R) :
    IsLocalization (nonZeroDivisors R) K := by
  have hR'K : ∀ r : R', algebraMap R' K r = (r : K) := fun _ => rfl
  have hnzd : ∀ z : K, z ∈ nonZeroDivisors K → IsUnit z := by
    intro z hz
    obtain ⟨⟨a, s⟩, hzs⟩ := IsLocalization.surj (nonZeroDivisors R') z
    simp only at hzs
    have hs : IsUnit (algebraMap R' K s) := IsLocalization.map_units K s
    have ha : a ∈ nonZeroDivisors R' := by
      rw [mem_nonZeroDivisors_iff_right]
      intro b hb
      have h1 : algebraMap R' K b * z = 0 := by
        apply (hs.mul_left_eq_zero).mp
        rw [mul_assoc, hzs, ← map_mul, hb, map_zero]
      have h2 := (mem_nonZeroDivisors_iff_right.mp hz) _ h1
      exact Subtype.val_injective (by rw [← hR'K, h2]; rfl)
    have hu : IsUnit (z * algebraMap R' K s) := by
      rw [hzs]; exact IsLocalization.map_units K (⟨a, ha⟩ : nonZeroDivisors R')
    exact (IsUnit.mul_iff.mp hu).1
  have hunit : ∀ y : R, y ∈ nonZeroDivisors R → IsUnit (y : K) := by
    intro y hy
    apply hnzd
    rw [mem_nonZeroDivisors_iff_right]
    intro z hz
    obtain ⟨⟨a, s⟩, hzs⟩ := IsLocalization.surj (nonZeroDivisors R') z
    simp only at hzs
    have hs : IsUnit (algebraMap R' K s) := IsLocalization.map_units K s
    have h1 : (⟨(a : K), hle a.2⟩ : R) * y = 0 := by
      apply Subtype.val_injective
      show (a : K) * (y : K) = 0
      rw [← hR'K, ← hzs, mul_comm z, mul_assoc, hz, mul_zero]
    have h2 := (mem_nonZeroDivisors_iff_right.mp hy) _ h1
    have h3 : algebraMap R' K a = 0 := congrArg Subtype.val h2
    rw [h3] at hzs
    exact (hs.mul_left_eq_zero).mp hzs
  refine (isLocalization_iff (M := nonZeroDivisors R) (S := K)).mpr
    ⟨fun y => hunit y y.2, fun z => ?_, fun {x y} hxy => ⟨1, by rw [Subtype.val_injective hxy]⟩⟩
  obtain ⟨⟨a, s⟩, hzs⟩ := IsLocalization.surj (nonZeroDivisors R') z
  simp only at hzs
  have hs : IsUnit (algebraMap R' K s) := IsLocalization.map_units K s
  refine ⟨(⟨(a : K), hle a.2⟩, ⟨⟨(s : K), hle (s : R').2⟩,
    mem_nonZeroDivisors_of_injective (f := R.val) Subtype.val_injective hs.mem_nonZeroDivisors⟩), ?_⟩
  exact hzs

theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.FiniteGeneration.restrictScalars_fg_of_finite (R : Subalgebra A K) (hR : R.FG) (S : Subalgebra R K) (hfin : Module.Finite R S) :
    (S.restrictScalars A).FG := by
  classical
  letI : CommRing R := R.toCommRing
  letI : CommRing S := S.toCommRing
  let aRS : Algebra R S := S.algebra
  letI : SMul R S := aRS.toSMul
  letI : Module R S := aRS.toModule
  obtain ⟨s, hs⟩ := hR
  obtain ⟨g, hg⟩ := hfin.fg_top
  refine ⟨s ∪ g.image Subtype.val, le_antisymm ?_ ?_⟩
  · rw [Algebra.adjoin_le_iff]
    intro x hx
    rw [Finset.coe_union, Set.mem_union] at hx
    rw [SetLike.mem_coe, Subalgebra.mem_restrictScalars]
    rcases hx with hx | hx
    · have hxR : x ∈ R := hs ▸ Algebra.subset_adjoin hx
      exact S.algebraMap_mem (⟨x, hxR⟩ : R)
    · obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      exact y.2
  · intro x hx
    rw [Subalgebra.mem_restrictScalars] at hx
    have hmem : (⟨x, hx⟩ : S) ∈ Submodule.span R (g : Set S) := by rw [hg]; trivial
    have key : ∀ y ∈ Submodule.span R (g : Set S),
        (y : K) ∈ Algebra.adjoin A ((↑(s ∪ g.image Subtype.val) : Set K)) := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy =>
        apply Algebra.subset_adjoin
        rw [Finset.coe_union, Set.mem_union]
        exact Or.inr (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hy))
      | zero => exact zero_mem _
      | add y z _ _ hy hz => exact add_mem hy hz
      | smul r y _ hy =>
        have hr : (r : K) ∈ Algebra.adjoin A ((↑(s ∪ g.image Subtype.val) : Set K)) := by
          have : (r : K) ∈ Algebra.adjoin A (s : Set K) := hs ▸ r.2
          exact Algebra.adjoin_mono (by rw [Finset.coe_union]; exact Set.subset_union_left) this
        have : ((r • y : S) : K) = (r : K) * y := by
          rw [Algebra.smul_def]; rfl
        rw [this]
        exact mul_mem hr hy
    exact key _ hmem

end

theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.integralClosure_fg_of_finiteType_perfectField : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.IntegralClosureFiniteOverIntermediate.{u} := by
  intro k _ _ A K _ _ _ _ hft hred hredK R' _ hloc R hR hle
  haveI : IsReduced K := hredK
  letI : Algebra k R := ((algebraMap A R).comp (algebraMap k A)).toAlgebra
  haveI : IsScalarTower k A R := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : Algebra.FiniteType k A := hft
  haveI : Algebra.FiniteType A R := (Subalgebra.fg_iff_finiteType R).mp hR
  haveI : Algebra.FiniteType k R := Algebra.FiniteType.trans (S := A) inferInstance inferInstance
  haveI : IsReduced R := isReduced_of_injective R.val Subtype.val_injective
  haveI : IsLocalization (nonZeroDivisors R) K := _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.FiniteGeneration.isLocalization_of_le R' R hloc hle
  have h := _root_.Desingularization.FunctorialResolution.FiniteNormalization.finite_integralClosure_of_finiteType k R
  have hfin : Module.Finite R (integralClosure R K) :=
    Module.Finite.equiv (IsLocalization.algEquiv (nonZeroDivisors R) K (FractionRing R)).mapIntegralClosure.symm.toLinearEquiv
  exact _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.FiniteGeneration.restrictScalars_fg_of_finite R hR _ hfin

end

end Desingularization.FunctorialResolution.ArtinianChainConstruction.FiniteGeneration.FiniteGeneration
