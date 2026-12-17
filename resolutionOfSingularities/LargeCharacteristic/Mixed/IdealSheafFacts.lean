import LargeCharacteristic.Basic
import LargeCharacteristic.StatementPrincipalisation
import LargeCharacteristic.StatementExcellent
import LargeCharacteristic.InverseImageIdeal

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Topology

namespace LargeCharacteristic.Mixed

variable {X : Scheme.{u}}

theorem idealSheafFacts_mem_support_mul (I J : X.IdealSheafData) (x : X) :
    x ∈ (I * J).support ↔ x ∈ I.support ∨ x ∈ J.support := by
  rw [Scheme.IdealSheafData.support_mul]
  exact Iff.rfl

theorem idealSheafFacts_inverseImageIdeal_mul {T : Scheme.{u}} (I J : X.IdealSheafData)
    (f : T ⟶ X) : inverseImageIdeal (I * J) f = inverseImageIdeal I f * inverseImageIdeal J f := by
  have hcov : ∀ t : T, ∃ (V : X.affineOpens) (W : T.affineOpens), t ∈ (W : T.Opens) ∧
      (W : T.Opens) ≤ f ⁻¹ᵁ (V : X.Opens) := by
    intro t
    obtain ⟨V, hV, htV, -⟩ :=
      exists_isAffineOpen_mem_and_subset (x := f.base t) (U := (⊤ : X.Opens)) trivial
    obtain ⟨W, hW, htW, hWV⟩ :=
      exists_isAffineOpen_mem_and_subset (x := t) (U := f ⁻¹ᵁ V) htV
    exact ⟨⟨V, hV⟩, ⟨W, hW⟩, htW, hWV⟩
  choose V W htW hWV using hcov
  refine Scheme.IdealSheafData.ext_of_iSup_eq_top (fun t => W t) ?_ fun t => ?_
  · rw [eq_top_iff]
    intro t _
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨t, htW t⟩
  · rw [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply,
      inverseImageIdeal_ideal _ f (V t) (W t) (hWV t),
      inverseImageIdeal_ideal _ f (V t) (W t) (hWV t),
      inverseImageIdeal_ideal _ f (V t) (W t) (hWV t),
      Scheme.IdealSheafData.ideal_mul, Pi.mul_apply, Ideal.map_mul]

private theorem idealSheafFacts_exists_not_mem {R : Type*} [CommRing R] {I J : Ideal R} {g : R}
    (hIJ : I * J = Ideal.span {g}) (hg : g ∈ nonZeroDivisors R) (m : Ideal R) (hm : m ≠ ⊤) :
    ∃ a ∈ I, ∃ b ∈ J, ∃ c : R, a * b = g * c ∧ c ∉ m := by
  by_contra hcon
  push Not at hcon
  have hle : I * J ≤ Ideal.span {g} * m := by
    refine Submodule.mul_le.mpr fun a ha b hb => ?_
    have hab : a * b ∈ Ideal.span {g} := hIJ ▸ Ideal.mul_mem_mul ha hb
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hab
    have hcm : c ∈ m := hcon a ha b hb c (by rw [← hc, mul_comm])
    rw [← hc, mul_comm c g]
    exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self g) hcm
  have hgmem : g ∈ Ideal.span {g} * m := hle (hIJ ▸ Ideal.mem_span_singleton_self g)
  obtain ⟨z, hz, hgz⟩ := Ideal.mem_span_singleton_mul.mp hgmem
  have h0 : g * (z - 1) = 0 := by rw [mul_sub, hgz, mul_one, sub_self]
  have hz1 : z = 1 := sub_eq_zero.mp ((mem_nonZeroDivisors_iff.mp hg).1 _ h0)
  exact hm ((Ideal.eq_top_iff_one m).mpr (hz1 ▸ hz))

private theorem idealSheafFacts_away_span {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    {c : R} [IsLocalization.Away c S] {I J : Ideal R} {g a b : R}
    (hIJ : I * J = Ideal.span {g}) (hg : g ∈ nonZeroDivisors R) (ha : a ∈ I) (hb : b ∈ J)
    (habc : a * b = g * c) :
    I.map (algebraMap R S) = Ideal.span {algebraMap R S a} ∧
      algebraMap R S a ∈ nonZeroDivisors S := by
  have hc : IsUnit (algebraMap R S c) := IsLocalization.Away.algebraMap_isUnit c
  have hg' : algebraMap R S g ∈ nonZeroDivisors S :=
    IsLocalization.nonZeroDivisors_le_comap (Submonoid.powers c) S hg
  refine ⟨le_antisymm ?_ ?_, ?_⟩
  · rw [Ideal.map_le_iff_le_comap]
    intro x hx
    have hxb : x * b ∈ Ideal.span {g} := hIJ ▸ Ideal.mul_mem_mul hx hb
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp hxb
    have h1 : g * (x * c - a * t) = 0 := by linear_combination (-x) * habc + (-a) * ht
    have hxc : x * c = a * t := sub_eq_zero.mp ((mem_nonZeroDivisors_iff.mp hg).1 _ h1)
    have h2 : algebraMap R S x * algebraMap R S c = algebraMap R S a * algebraMap R S t := by
      rw [← map_mul, ← map_mul, hxc]
    rw [Ideal.mem_comap]
    refine Ideal.mem_span_singleton'.mpr ⟨algebraMap R S t * ↑hc.unit⁻¹, ?_⟩
    calc algebraMap R S t * ↑hc.unit⁻¹ * algebraMap R S a
        = (algebraMap R S x * algebraMap R S c) * ↑hc.unit⁻¹ := by rw [h2]; ring
      _ = algebraMap R S x := by rw [mul_assoc, IsUnit.mul_val_inv, mul_one]
  · exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.mem_map_of_mem _ ha))
  · have key : ∀ y : S, algebraMap R S a * y = 0 → y = 0 := by
      intro y hy
      have hgc : algebraMap R S g * algebraMap R S c = algebraMap R S a * algebraMap R S b := by
        rw [← map_mul, ← map_mul, habc]
      have h3 : algebraMap R S g * (algebraMap R S c * y) = 0 := by
        calc algebraMap R S g * (algebraMap R S c * y)
            = (algebraMap R S g * algebraMap R S c) * y := by ring
          _ = algebraMap R S b * (algebraMap R S a * y) := by rw [hgc]; ring
          _ = 0 := by rw [hy, mul_zero]
      exact hc.mul_right_eq_zero.mp ((mem_nonZeroDivisors_iff.mp hg').1 _ h3)
    exact mem_nonZeroDivisors_iff.mpr ⟨key, fun y hy => key y (by rw [mul_comm]; exact hy)⟩

theorem idealSheafFacts_isEffectiveCartier_of_mul (I J : X.IdealSheafData)
    (h : IsEffectiveCartier (I * J)) : IsEffectiveCartier I := by
  intro x
  obtain ⟨V, hxV, g, hgen, hg⟩ := h x
  rw [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply] at hgen
  obtain ⟨a, ha, b, hb, c, habc, hc⟩ := idealSheafFacts_exists_not_mem hgen hg
    ((IsLocalRing.maximalIdeal (X.presheaf.stalk x)).comap (X.presheaf.germ V x hxV).hom)
    (Ideal.comap_ne_top _ (IsLocalRing.maximalIdeal.isMaximal _).ne_top)
  have hxc : x ∈ X.basicOpen c := by
    rw [Scheme.mem_basicOpen X c x hxV]
    by_contra hu
    exact hc (by rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]; exact hu)
  have := V.2.isLocalization_basicOpen c
  obtain ⟨h1, h2⟩ := idealSheafFacts_away_span (S := Γ(X, X.basicOpen c)) hgen hg ha hb habc
  refine ⟨X.affineBasicOpen c, hxc, algebraMap Γ(X, V) Γ(X, X.basicOpen c) a, ?_, h2⟩
  rw [← I.map_ideal_basicOpen V c]
  exact h1

theorem idealSheafFacts_isNonzeroAtGenericPoints_mul (I J : X.IdealSheafData)
    (hI : IsNonzeroAtGenericPoints I)
    (hJ : ∀ η : X, closure {η} ∈ irreducibleComponents X → η ∉ J.support) :
    IsNonzeroAtGenericPoints (I * J) := by
  intro η hη
  obtain ⟨V, hηV, hne⟩ := hI η hη
  refine ⟨V, hηV, ?_⟩
  have hJη := hJ η hη
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem hηV, Scheme.mem_zeroLocus_iff] at hJη
  push Not at hJη
  obtain ⟨s, hs, hηs⟩ := hJη
  have hu : IsUnit ((X.presheaf.germ V η hηV).hom s) := (Scheme.mem_basicOpen X s η hηV).mp hηs
  have htop : Ideal.map (X.presheaf.germ V η hηV).hom (J.ideal V) = ⊤ :=
    Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hs) hu
  rw [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply, Ideal.map_mul, htop, Ideal.mul_top]
  exact hne

theorem idealSheafFacts_generic_regular_not_mem {d : ℕ} (hX : ExcellentHypotheses d X)
    (I : X.IdealSheafData) (hI : IsNonzeroAtGenericPoints I) (η : X)
    (hη : closure {η} ∈ irreducibleComponents X) :
    IsRegularLocalRing (X.presheaf.stalk η) ∧ η ∉ I.support := by
  have : IsReduced X := hX.2.1
  have hF := isField_stalk_of_closure_mem_irreducibleComponents (X := X) η hη
  let := hF.toField
  refine ⟨inferInstance, ?_⟩
  obtain ⟨V, hηV, hne⟩ := hI η hη
  intro hsupp
  have htop : Ideal.map (X.presheaf.germ V η hηV).hom (I.ideal V) = ⊤ :=
    (Ideal.eq_bot_or_top _).resolve_left hne
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem hηV, Scheme.mem_zeroLocus_iff] at hsupp
  have hle : Ideal.map (X.presheaf.germ V η hηV).hom (I.ideal V) ≤
      IsLocalRing.maximalIdeal (X.presheaf.stalk η) := by
    rw [Ideal.map_le_iff_le_comap]
    intro s hs
    rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    exact hsupp s hs ((Scheme.mem_basicOpen X s η hηV).mpr hu)
  exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top (top_le_iff.mp (htop ▸ hle))

end LargeCharacteristic.Mixed

end
