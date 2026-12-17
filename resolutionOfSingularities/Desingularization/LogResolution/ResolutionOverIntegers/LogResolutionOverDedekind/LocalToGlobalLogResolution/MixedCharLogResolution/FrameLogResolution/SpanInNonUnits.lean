import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ComponentFrame
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BlowupModelBasic
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxiomsOfNoetherian
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SeparatingIdeal

universe u
variable {k K : Type u} [CommRing k] [IsNoetherianRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem mem_spanIn_singleton_iff {R : Subalgebra k K} {g x : K} : x ∈ spanIn R {g} ↔ ∃ r ∈ R, x = r * g := by
  unfold spanIn
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨r, rfl⟩
    exact ⟨r, r.2, rfl⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨⟨r, hr⟩, rfl⟩

theorem spanIn_subset_of_subset {R : Subalgebra k K} {T : Set K} (h : T ⊆ R) : spanIn R T ⊆ R := by
  intro x hx
  unfold spanIn at hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact h hy
  | zero => exact R.zero_mem
  | add y z _ _ hy hz => exact R.add_mem hy hz
  | smul r y _ hy => exact R.mul_mem r.2 hy

theorem spanIn_subset_spanIn_of_le {R R' : Subalgebra k K} (h : R ≤ R') {T : Set K} : spanIn R T ⊆ spanIn R' T := by
  intro x hx
  unfold spanIn at hx ⊢
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span hy
  | zero => exact Submodule.zero_mem _
  | add y z _ _ hy hz => exact Submodule.add_mem _ hy hz
  | smul r y _ hy =>
    have e : r • y = (⟨r, h r.2⟩ : R') • y := rfl
    rw [e]
    exact Submodule.smul_mem _ _ hy

theorem spanIn_spanIn_of_le {R R' : Subalgebra k K} (h : R ≤ R') (T : Set K) :
    spanIn R' (spanIn R T) = spanIn R' T := by
  unfold spanIn
  congr 1
  apply le_antisymm
  · exact Submodule.span_le.mpr (spanIn_subset_spanIn_of_le h)
  · exact Submodule.span_mono Submodule.subset_span

theorem spanIn_subset_nonUnitsIn {O R : Subalgebra k K} (hO : IsValuationSubalgebra O) (hRO : R ≤ O) {T : Set K} (hT : T ⊆ nonUnitsIn O) :
    spanIn R T ⊆ nonUnitsIn O := by
  have hB := chartAxioms_of_isNoetherianRing k
  intro x hx
  rw [← hB.nonU_add (hB.val hO).1]
  exact spanIn_subset_spanIn_of_le hRO (Submodule.span_mono hT hx)

theorem mul_mem_nonUnitsIn {O : Subalgebra k K} (hO : IsValuationSubalgebra O) {a x : K} (ha : a ∈ O) (hx : x ∈ nonUnitsIn O) :
    a * x ∈ nonUnitsIn O := by
  refine spanIn_subset_nonUnitsIn hO le_rfl (T := {x}) (by simpa using hx) ?_
  exact Submodule.smul_mem _ (⟨a, ha⟩ : O) (Submodule.subset_span rfl)

theorem isUnitIn_of_le {R O : Subalgebra k K} (h : R ≤ O) {x : K} (hx : IsUnitIn R x) : IsUnitIn O x :=
  ⟨h hx.1, hx.2.1, h hx.2.2⟩

theorem isUnitIn_mul {O : Subalgebra k K} {x y : K} (hx : IsUnitIn O x) (hy : IsUnitIn O y) : IsUnitIn O (x * y) :=
  ⟨O.mul_mem hx.1 hy.1, mul_ne_zero hx.2.1 hy.2.1, by rw [mul_inv]; exact O.mul_mem hx.2.2 hy.2.2⟩

theorem spanIn_union_ne_spanIn_singleton {R O O' : Subalgebra k K} (hL : IsLocalSubalgebra R) (hO : IsValuationSubalgebra O) (hO' : IsValuationSubalgebra O') (h1 : R ≤ O)
    (h1' : R ≤ O') {A B : Set K} (hA : A ⊆ R) (hAO : A ⊆ nonUnitsIn O) (hBR : B ⊆ R) (hBO : B ⊆ nonUnitsIn O') {g : K}
    (hg : spanIn R (A ∪ B) = spanIn R {g}) {e e' : K} (he : e ∈ B) (heO : e ∉ nonUnitsIn O) (he' : e' ∈ A)
    (he'O : e' ∉ nonUnitsIn O') : False := by
  have hB := chartAxioms_of_isNoetherianRing k
  have hgm : g ∈ spanIn R (A ∪ B) := by rw [hg]; exact Submodule.subset_span rfl
  have hgR : g ∈ R := spanIn_subset_of_subset (Set.union_subset hA hBR) hgm
  have hem : e ∈ spanIn R {g} := by rw [← hg]; exact Submodule.subset_span (Or.inr he)
  have he'm : e' ∈ spanIn R {g} := by rw [← hg]; exact Submodule.subset_span (Or.inl he')
  have hgO : IsUnitIn O g := by
    by_contra hn
    obtain ⟨γ, hγ, hγe⟩ := mem_spanIn_singleton_iff.1 hem
    exact heO (hγe ▸ mul_mem_nonUnitsIn hO (h1 hγ) ⟨h1 hgR, hn⟩)
  have hgO' : IsUnitIn O' g := by
    by_contra hn
    obtain ⟨γ, hγ, hγe⟩ := mem_spanIn_singleton_iff.1 he'm
    exact he'O (hγe ▸ mul_mem_nonUnitsIn hO' (h1' hγ) ⟨h1' hgR, hn⟩)
  have hsup : g ∈ Submodule.span R A ⊔ Submodule.span R B := by
    rw [← Submodule.span_union]; exact hgm
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 hsup
  have hyg : y ∈ spanIn R {g} := by rw [← hg]; exact Submodule.span_mono Set.subset_union_left hy
  have hzg : z ∈ spanIn R {g} := by rw [← hg]; exact Submodule.span_mono Set.subset_union_right hz
  obtain ⟨α, hα, rfl⟩ := mem_spanIn_singleton_iff.1 hyg
  obtain ⟨β, hβ, rfl⟩ := mem_spanIn_singleton_iff.1 hzg
  have hyO : α * g ∈ nonUnitsIn O := spanIn_subset_nonUnitsIn hO h1 hAO hy
  have hzO : β * g ∈ nonUnitsIn O' := spanIn_subset_nonUnitsIn hO' h1' hBO hz
  have hαn : α ∈ nonUnitsIn R := ⟨hα, fun hu => hyO.2 (isUnitIn_mul (isUnitIn_of_le h1 hu) hgO)⟩
  have hβn : β ∈ nonUnitsIn R := ⟨hβ, fun hu => hzO.2 (isUnitIn_mul (isUnitIn_of_le h1' hu) hgO')⟩
  have hsum : α + β = 1 := by
    have h0 : (α + β - 1) * g = 0 := by rw [sub_mul, add_mul, hyz, one_mul, sub_self]
    rcases mul_eq_zero.1 h0 with h | h
    · linear_combination h
    · exact absurd h hgO.2.1
  have hadd : α + β ∈ nonUnitsIn R := by
    rw [← hB.nonU_add hL]
    exact Submodule.add_mem _ (Submodule.subset_span hαn) (Submodule.subset_span hβn)
  rw [hsum] at hadd
  exact hadd.2 ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SeparatingIdeal
