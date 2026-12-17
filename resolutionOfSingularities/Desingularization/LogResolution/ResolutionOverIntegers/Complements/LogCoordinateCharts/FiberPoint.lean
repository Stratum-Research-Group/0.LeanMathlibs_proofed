import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocalizationAtPoint
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.DivisorData
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u

namespace PolynomialFractionRing
variable {Λ : Type u} [CommRing Λ]

lemma apply_pow {K : Type u} [Field K] [Algebra Λ K] (w : LocalSeminorm Λ K) {x : K} (hx : x ∈ w.R) (n : ℕ) :
    w.v (x ^ n) = w.v x ^ n := by
  induction n with
  | zero => simp [w.one]
  | succ n ih => rw [pow_succ, w.mul _ (pow_mem hx n) _ hx, ih, pow_succ]

lemma mem_point_of_apply_ne_zero {K : Type u} [Field K] [Algebra Λ K] (w : LocalSeminorm Λ K) {x : K} (h : w.v x ≠ 0) : x ∈ w.R := by
  by_contra hx
  exact h (w.junk x hx)

lemma isUnitIn_point_of_apply_ne_zero {K : Type u} [Field K] [Algebra Λ K] (w : LocalSeminorm Λ K) {x : K} (hx : x ∈ w.R) (h : w.v x ≠ 0) :
    IsUnitIn w.R x := by
  by_contra hu
  exact h ((w.supp x hx).mpr hu)

lemma torusCoords_last (D : DivisorData Λ) : D.torusCoords (Fin.last D.j) = D.Tp := by
  simp [DivisorData.torusCoords]

lemma torusCoords_succ_last {S : EmbeddedPointData Λ} (XT : RadiusTorsorTower S) (j : ℕ) : XT.torusCoords (j + 1) (Fin.last j) = XT.T j := by
  simp [RadiusTorsorTower.torusCoords]

lemma torsorCoord_mem_fiberPoint {D : DivisorData Λ} (P : DivisorPoint D) : D.Tp ∈ P.ξ := by
  have h := P.Tξ (Fin.last D.j)
  rwa [torusCoords_last] at h

lemma fiberResidueMap_torsorCoord {D : DivisorData Λ} (P : DivisorPoint D) : P.fiberResidueMap ⟨D.Tp, torsorCoord_mem_fiberPoint P⟩ = D.XT.T D.j := by
  obtain ⟨h1, e⟩ := P.agreeT (Fin.last D.j)
  rw [torusCoords_succ_last] at e
  rw [← e]
  have h : (⟨D.Tp, torsorCoord_mem_fiberPoint P⟩ : P.ξ) = ⟨D.torusCoords (Fin.last D.j), P.Tξ _⟩ := Subtype.ext (torusCoords_last D).symm
  rw [h]
  rfl

section
variable {K K' : Type u} [Field K] [Field K'] [Algebra Λ K] [Algebra Λ K'] [Algebra K K'] [IsScalarTower Λ K K']

lemma isUnitIn_algebraMap_of_isUnitIn_comapBase {R' : Subalgebra Λ K'} {x : K} (h : IsUnitIn (comapBase (K := K) R') x) : IsUnitIn R' (algebraMap K K' x) :=
  ⟨h.1, (map_ne_zero _).mpr h.2.1, by rw [← map_inv₀]; exact h.2.2⟩

lemma isUnitIn_comapBase_of_isUnitIn_algebraMap {R' : Subalgebra Λ K'} {x : K} (h : IsUnitIn R' (algebraMap K K' x)) : IsUnitIn (comapBase (K := K) R') x :=
  ⟨h.1, fun h0 => h.2.1 (by rw [h0, map_zero]), by
    show algebraMap K K' x⁻¹ ∈ R'
    rw [map_inv₀]
    exact h.2.2⟩

lemma isLocalSubalgebra_comapBase {R' : Subalgebra Λ K'} (h : IsLocalSubalgebra R') : IsLocalSubalgebra (comapBase (K := K) R') := by
  intro x hx
  rcases h _ hx with h1 | h1
  · exact Or.inl (isUnitIn_comapBase_of_isUnitIn_algebraMap h1)
  · right
    apply isUnitIn_comapBase_of_isUnitIn_algebraMap
    rwa [map_sub, map_one]

lemma algebraMap_mem_of_mem_spec_normalization {A : Subalgebra Λ K} {B : Subalgebra Λ K'} {S : Set K'}
    (hB : B = normalization (Algebra.adjoin Λ (((mapToExtensionField (K' := K') A : Subalgebra Λ K') : Set K') ∪ S)))
    {R' : Subalgebra Λ K'} (hR' : R' ∈ spec B) {a : K} (ha : a ∈ A) : algebraMap K K' a ∈ R' := by
  obtain ⟨q, -, rfl⟩ := hR'
  apply Algebra.subset_adjoin
  left
  rw [hB]
  apply Algebra.subset_adjoin
  have h1 : algebraMap K K' a ∈ Algebra.adjoin Λ (((mapToExtensionField (K' := K') A : Subalgebra Λ K') : Set K') ∪ S) :=
    Algebra.subset_adjoin (Or.inl ⟨a, ha, rfl⟩)
  exact isIntegral_algebraMap (R := Algebra.adjoin Λ _) (x := ⟨_, h1⟩)

end

lemma isUnitIn_of_one_mem_spanIn {K : Type u} [Field K] [Algebra Λ K] {R : Subalgebra Λ K} {m : K} (hm : m ∈ R)
    (h : (1 : K) ∈ spanIn R {m}) : IsUnitIn R m := by
  unfold spanIn at h
  rw [SetLike.mem_coe, Submodule.mem_span_singleton] at h
  obtain ⟨a, ha⟩ := h
  have ha' : (a : K) * m = 1 := ha
  have hm0 : m ≠ 0 := by
    rintro rfl
    simp at ha'
  refine ⟨hm, hm0, ?_⟩
  rw [← eq_inv_of_mul_eq_one_left ha']
  exact a.2

lemma one_mem_spanIn_of_isUnitIn {K : Type u} [Field K] [Algebra Λ K] {R : Subalgebra Λ K} {S : Set K} {g : K}
    (hg : g ∈ spanIn R S) (hu : IsUnitIn R g) : (1 : K) ∈ spanIn R S := by
  have hmem : (⟨g⁻¹, hu.2.2⟩ : R) • g ∈ Submodule.span R S := Submodule.smul_mem _ _ hg
  have e : (⟨g⁻¹, hu.2.2⟩ : R) • g = 1 := by
    show g⁻¹ * g = 1
    exact inv_mul_cancel₀ hu.2.1
  rw [e] at hmem
  exact hmem

end PolynomialFractionRing
end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
