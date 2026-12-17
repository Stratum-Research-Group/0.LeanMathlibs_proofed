import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.IntegralClosureDenominators
import Mathlib
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension MvPolynomial

universe u

namespace AdjoinIntegralClosure

theorem isIntegral_of_subalgebra_le_range {L k R : Type*} [Field L] [CommRing k] [Algebra k L] [CommRing R] [Algebra R L]
    {B : Subalgebra k L} (hB : ∀ y ∈ B, y ∈ (algebraMap R L).range) {x : L} (hx : IsIntegral B x) :
    IsIntegral R x := by
  let U := (algebraMap R L).range
  let _ : Algebra B U := ((B.val : B →+* L).codRestrict U (fun y => hB y y.2)).toAlgebra
  have : IsScalarTower B U L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have h1 : IsIntegral U x := hx.tower_top
  let _ : Algebra R U := (algebraMap R L).rangeRestrict.toAlgebra
  have : IsScalarTower R U L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : Algebra.IsIntegral R U := ⟨fun y => by
    obtain ⟨r, hr⟩ := (algebraMap R L).rangeRestrict_surjective y
    subst hr
    exact isIntegral_algebraMap⟩
  exact isIntegral_trans x h1

theorem mem_adjoin_of_isIntegral_of_algebraicIndependent {K K' : Type*} [Field K] [Field K'] [Algebra K K'] {l : ℕ} (v : Fin l → K')
    (hv : AlgebraicIndependent K v) (htop : IntermediateField.adjoin K (Set.range v) = ⊤) (x : K')
    (hx : IsIntegral (Algebra.adjoin K (Set.range v)) x) : x ∈ Algebra.adjoin K (Set.range v) := by
  set S := Algebra.adjoin K (Set.range v)
  have : UniqueFactorizationMonoid S :=
    hv.aevalEquiv.toMulEquiv.uniqueFactorizationMonoid inferInstance
  have : IsFractionRing S K' := IsFractionRing.of_field _ _ fun z => by
    have hz : z ∈ IntermediateField.adjoin K (Set.range v) := htop ▸ IntermediateField.mem_top
    obtain ⟨a, ha, b, hb, e⟩ := IntermediateField.mem_adjoin_iff_div.mp hz
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, e⟩
  have hic : _root_.IsIntegrallyClosedIn S K' :=
    (isIntegrallyClosed_iff_isIntegrallyClosedIn K').mp inferInstance
  obtain ⟨y, hy⟩ := IsIntegrallyClosedIn.isIntegral_iff.mp hx
  exact hy ▸ y.2

end AdjoinIntegralClosure

attribute [local instance] MvPolynomial.algebraMvPolynomial in
theorem integrallyClosedAdjoinIndependent (k : Type u) [CommRing k] : IntegrallyClosedAdjoinIndependent k := by
  intro K K' _ _ _ _ _ _ l A v hv htop hA x hx
  set B := Algebra.adjoin k (((mapToExtensionField (K' := K') A : Subalgebra k K') : Set K') ∪ Set.range v) with hBdef
  set S := Algebra.adjoin K (Set.range v) with hSdef
  have hup : ∀ y ∈ (mapToExtensionField (K' := K') A : Subalgebra k K'), ∃ a ∈ A, y = algebraMap K K' a := by
    intro y hy
    obtain ⟨a, ha, rfl⟩ := Subalgebra.mem_map.mp hy
    exact ⟨a, ha, rfl⟩
  have hBS : B ≤ S.restrictScalars k := by
    refine Algebra.adjoin_le (Set.union_subset ?_ ?_)
    · intro y hy
      obtain ⟨a, -, rfl⟩ := hup y hy
      exact (Subalgebra.mem_restrictScalars k).mpr (S.algebraMap_mem a)
    · intro y hy
      exact (Subalgebra.mem_restrictScalars k).mpr (Algebra.subset_adjoin hy)
  have hxS : x ∈ S := AdjoinIntegralClosure.mem_adjoin_of_isIntegral_of_algebraicIndependent v hv htop x
    (AdjoinIntegralClosure.isIntegral_of_subalgebra_le_range (R := S) (fun y hy => ⟨⟨y, hBS hy⟩, rfl⟩) hx)
  rw [hSdef, Algebra.adjoin_range_eq_range_aeval] at hxS
  obtain ⟨p, rfl⟩ := hxS
  let R := MvPolynomial (Fin l) A
  let φ : MvPolynomial (Fin l) K →+* K' := (aeval v : MvPolynomial (Fin l) K →ₐ[K] K').toRingHom
  let _ : Algebra R K' := (φ.comp (algebraMap R (MvPolynomial (Fin l) K))).toAlgebra
  have hC : ∀ a : A, algebraMap R K' (C a) = algebraMap K K' a := by
    intro a
    show aeval v (MvPolynomial.map (algebraMap A K) (C a)) = _
    rw [map_C, aeval_C]
    rfl
  have hX : ∀ i, algebraMap R K' (X i) = v i := by
    intro i
    show aeval v (MvPolynomial.map (algebraMap A K) (X i)) = _
    rw [map_X, aeval_X]
  have hBR : ∀ y ∈ B, y ∈ (algebraMap R K').range := by
    let T : Subalgebra k K' := { (algebraMap R K').range with
      algebraMap_mem' := fun r => ⟨C (algebraMap k A r), by
        rw [hC]; exact (IsScalarTower.algebraMap_apply k K K' r).symm⟩ }
    have hBT : B ≤ T := by
      refine Algebra.adjoin_le (Set.union_subset ?_ ?_)
      · intro y hy
        obtain ⟨a, ha, rfl⟩ := hup y hy
        exact ⟨C ⟨a, ha⟩, hC _⟩
      · rintro y ⟨i, rfl⟩
        exact ⟨X i, hX i⟩
    exact fun y hy => hBT hy
  have hxR : IsIntegral R (aeval v p) := AdjoinIntegralClosure.isIntegral_of_subalgebra_le_range hBR hx
  let φR : MvPolynomial (Fin l) K →ₐ[R] K' := { φ with commutes' := fun _ => rfl }
  have hpR : IsIntegral R p :=
    (isIntegral_algHom_iff φR (algebraicIndependent_iff_injective_aeval.1 hv)).mp hxR
  have hcoeff : ∀ n, p.coeff n ∈ A := fun n =>
    hA _ (MvPolynomial.isIntegral_iff_isIntegral_coeff.mp hpR n)
  show aeval v p ∈ B
  rw [aeval_def, eval₂_eq]
  refine Subalgebra.sum_mem B fun d _ => Subalgebra.mul_mem B ?_ (Subalgebra.prod_mem B fun i _ => ?_)
  · exact Algebra.subset_adjoin (Or.inl (Subalgebra.mem_map.mpr ⟨_, hcoeff d, rfl⟩))
  exact Subalgebra.pow_mem B (Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)) _

end Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators
