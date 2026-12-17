import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.SncOnNormalizedBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.DisjointedDivisors

open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.BlowupChartHypotheses

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem boundaryIdealWithDivisors_eq_of_iUnion_eq {m n : ℕ} (π : IdealSheaf k K) (D : Fin m → Set (Subalgebra k K)) (E : Fin n → Set (Subalgebra k K))
    (h : (⋃ i, D i) = ⋃ i, E i) : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors π D = Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors π E := by
  unfold Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.allDivisorsIdeal
  rw [h]

theorem isSncWithDivisors_of_isSncAt_boundaryIdealWithDivisors {m n : ℕ} (π : IdealSheaf k K) (D : Fin m → Set (Subalgebra k K)) (E : Fin n → Set (Subalgebra k K))
    (h : (⋃ i, D i) = ⋃ i, E i) (R : Subalgebra k K) (hs : IsSncAt (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors π D) R)
    (hsub : ∀ i, {O | O ∈ E i ∧ R ≤ O}.Subsingleton) : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsSncWithDivisors π E R := by
  refine ⟨?_, hsub⟩
  rw [← boundaryIdealWithDivisors_eq_of_iUnion_eq π D E h]
  exact hs

theorem isSncWithDivisors_of_subset {m n : ℕ} (π : IdealSheaf k K) (D : Fin m → Set (Subalgebra k K)) (E : Fin n → Set (Subalgebra k K))
    (h : (⋃ i, D i) = ⋃ i, E i) (f : Fin n → Fin m) (hf : ∀ i, E i ⊆ D (f i)) (R : Subalgebra k K)
    (hs : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsSncWithDivisors π D R) : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsSncWithDivisors π E R :=
  isSncWithDivisors_of_isSncAt_boundaryIdealWithDivisors π D E h R hs.1 fun i => (hs.2 (f i)).anti fun _ hO => ⟨hf i hO.1, hO.2⟩

def disjointedDivisors {m : ℕ} (D : Fin (m + 1) → Set (Subalgebra k K)) : Fin (m + 1) → Set (Subalgebra k K) :=
  Fin.cons (D 0) (disjointed fun i : Fin m => D i.succ)

theorem disjointedDivisors_zero {m : ℕ} (D : Fin (m + 1) → Set (Subalgebra k K)) : disjointedDivisors D 0 = D 0 := by
  simp [disjointedDivisors]

theorem disjointedDivisors_succ {m : ℕ} (D : Fin (m + 1) → Set (Subalgebra k K)) (i : Fin m) :
    disjointedDivisors D i.succ = disjointed (fun i : Fin m => D i.succ) i := by
  simp [disjointedDivisors]

theorem disjointedDivisors_subset {m : ℕ} (D : Fin (m + 1) → Set (Subalgebra k K)) (i : Fin (m + 1)) : disjointedDivisors D i ⊆ D i := by
  induction i using Fin.cases with
  | zero => rw [disjointedDivisors_zero]
  | succ i => rw [disjointedDivisors_succ]; exact disjointed_subset _ i

theorem iUnion_disjointedDivisors_succ {m : ℕ} (D : Fin (m + 1) → Set (Subalgebra k K)) :
    (⋃ i : Fin m, D i.succ) = ⋃ i : Fin m, disjointedDivisors D i.succ := by
  simp_rw [disjointedDivisors_succ]
  exact iUnion_disjointed.symm

theorem iUnion_disjointedDivisors {m : ℕ} (D : Fin (m + 1) → Set (Subalgebra k K)) : (⋃ i, D i) = ⋃ i, disjointedDivisors D i := by
  ext O
  simp only [Set.mem_iUnion]
  rw [Fin.exists_fin_succ, Fin.exists_fin_succ, disjointedDivisors_zero]
  have := congrArg (O ∈ ·) (iUnion_disjointedDivisors_succ D)
  simp only [Set.mem_iUnion, eq_iff_iff] at this
  rw [this]

theorem disjoint_disjointedDivisors_succ {m : ℕ} (D : Fin (m + 1) → Set (Subalgebra k K)) (i j : Fin m) (hij : i ≠ j) :
    Disjoint (disjointedDivisors D i.succ) (disjointedDivisors D j.succ) := by
  rw [disjointedDivisors_succ, disjointedDivisors_succ]
  exact disjoint_disjointed _ hij

variable {KH : Type u} [Field KH] [Algebra k KH]

theorem traceDivisors_disjointedDivisors_subset {j : ℕ} (F : EquivariantBoundaryVariety k K j) {m : ℕ} (D : Fin (m + 1) → Set (Subalgebra k K))
    (O : Subalgebra k K) (ρ : O →ₐ[k] KH) (i : Fin m) : traceDivisors F (disjointedDivisors D) O ρ i ⊆ traceDivisors F D O ρ i := by
  rintro S ⟨R, hR, h1, hRO, ⟨O', hO', hne, hRO'⟩, hS, hd⟩
  exact ⟨R, hR, h1, hRO, ⟨O', disjointedDivisors_subset D _ hO', hne, hRO'⟩, hS, hd⟩

theorem iUnion_traceDivisors_disjointedDivisors {j : ℕ} (F : EquivariantBoundaryVariety k K j) {m : ℕ} (D : Fin (m + 1) → Set (Subalgebra k K))
    (O : Subalgebra k K) (ρ : O →ₐ[k] KH) : (⋃ i, traceDivisors F D O ρ i) = ⋃ i, traceDivisors F (disjointedDivisors D) O ρ i := by
  refine Set.Subset.antisymm ?_ (Set.iUnion_mono fun i => traceDivisors_disjointedDivisors_subset F D O ρ i)
  rintro S ⟨_, ⟨i, rfl⟩, R, hR, h1, hRO, ⟨O', hO', hne, hRO'⟩, hS, hd⟩
  have : O' ∈ ⋃ i : Fin m, disjointedDivisors D i.succ := iUnion_disjointedDivisors_succ D ▸ Set.mem_iUnion.2 ⟨i, hO'⟩
  obtain ⟨i', hi'⟩ := Set.mem_iUnion.1 this
  exact Set.mem_iUnion.2 ⟨i', R, hR, h1, hRO, ⟨O', hi', hne, hRO'⟩, hS, hd⟩

end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem isDivisorData_disjointedDivisors {j : ℕ} {F : EquivariantBoundaryVariety k K j} {m : ℕ} {D : Fin (m + 1) → Set (Subalgebra k K)}
    (hd : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsDivisorData F D) : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsDivisorData F (disjointedDivisors D) :=
  ⟨fun i => ⟨(hd.1 i).1.subset (disjointedDivisors_subset D i), fun O hO => (hd.1 i).2 O (disjointedDivisors_subset D i hO)⟩,
    fun R hR h1 => isSncWithDivisors_of_subset F.π D (disjointedDivisors D) (iUnion_disjointedDivisors D) id (disjointedDivisors_subset D) R (hd.2 R hR h1)⟩

theorem isFiberSaturated_disjointedDivisors {j : ℕ} {F : EquivariantBoundaryVariety k K j} {m : ℕ} {D : Fin (m + 1) → Set (Subalgebra k K)}
    (hs : IsComponentFiberSaturated F D) : IsComponentFiberSaturated F (disjointedDivisors D) :=
  hs

theorem pullback_subset_of_dominates (W : PointSpace k K) (J : IdealSheaf k K) {R₀ R : Subalgebra k K} (hd : Dominates R R₀) :
    pullback W J R₀ ⊆ pullback W J R := by
  intro x hx
  change x ∈ Submodule.span R₀ {f | ∃ R₁ ∈ W, Dominates R₀ R₁ ∧ f ∈ J R₁} at hx
  change x ∈ Submodule.span R {f | ∃ R₁ ∈ W, Dominates R R₁ ∧ f ∈ J R₁}
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨R₁, hR₁, hd₁, hx⟩ := hx
    exact Submodule.subset_span ⟨R₁, hR₁, ⟨hd₁.1.trans hd.1, fun y hy => hd.2 (hd₁.2 hy)⟩, hx⟩
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul a x _ hx => exact Submodule.smul_mem _ (⟨a, hd.1 a.2⟩ : R) hx

end

section
variable {p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}} [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] {K : Type u} [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K]

theorem mem_disjointedDivisors_zero {m : ℕ} {D : Fin (m + 1) → Set (Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K)} {O : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K}
    (hO : O ∈ D 0) : O ∈ disjointedDivisors D 0 := by
  rw [disjointedDivisors_zero]
  exact hO

noncomputable def withDisjointedDivisors (h : ComponentSetting p K) : ComponentSetting p K :=
  { h with D := disjointedDivisors h.D, dd := isDivisorData_disjointedDivisors h.dd, sat := isFiberSaturated_disjointedDivisors h.sat, hO := mem_disjointedDivisors_zero h.hO }

theorem withDisjointedDivisors_divisors (h : ComponentSetting p K) : (withDisjointedDivisors h).D = disjointedDivisors h.D := rfl

theorem withDisjointedDivisors_divisors_zero (h : ComponentSetting p K) : (withDisjointedDivisors h).D 0 = h.D 0 := disjointedDivisors_zero h.D

theorem withDisjointedDivisors_offOtherComponents_iff (h : ComponentSetting p K) (R : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K) : (withDisjointedDivisors h).OffOtherComponents R ↔ h.OffOtherComponents R := by
  unfold ComponentSetting.OffOtherComponents
  rw [withDisjointedDivisors_divisors_zero]
  exact Iff.rfl

theorem blowupHypotheses_withDisjointedDivisors {h : ComponentSetting p K} {j0 MM : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH} {JJ : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K}
    (hy : BlowupHypotheses h j0 MM JJ) : BlowupHypotheses (withDisjointedDivisors h) j0 MM JJ where
  snc R hR h1 := isSncWithDivisors_of_subset _ (fun i : Fin h.m => h.D i.succ) (fun i : Fin h.m => disjointedDivisors h.D i.succ)
    (iUnion_disjointedDivisors_succ h.D) id (fun i => disjointedDivisors_subset h.D i.succ) R (hy.snc R hR h1)
  pr := hy.pr
  sep R hR O' hO' := hy.sep R hR O' (by rw [withDisjointedDivisors_divisors_zero] at hO'; exact hO')
  q := hy.q
  sncH S hS h1 := isSncWithDivisors_of_subset _ (traceDivisors h.F h.D h.O h.ρ) (traceDivisors h.F (disjointedDivisors h.D) h.O h.ρ)
    (iUnion_traceDivisors_disjointedDivisors h.F h.D h.O h.ρ) id (traceDivisors_disjointedDivisors_subset h.F h.D h.O h.ρ) S (hy.sncH S hS h1)
  prH := hy.prH
  bl := hy.bl
  cs1 := hy.cs1
  cs2 := hy.cs2
  idl := hy.idl
  jj R hR hoff := hy.jj R hR ((withDisjointedDivisors_offOtherComponents_iff h R).1 hoff)

theorem disjoint_withDisjointedDivisors_succ (h : ComponentSetting p K) (i j : Fin (withDisjointedDivisors h).m) (hij : i ≠ j) :
    Disjoint ((withDisjointedDivisors h).D i.succ) ((withDisjointedDivisors h).D j.succ) :=
  disjoint_disjointedDivisors_succ h.D i j hij

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.DisjointedDivisors
