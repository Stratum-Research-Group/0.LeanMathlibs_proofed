import Foliation.AllRanks.Local.TowerCharts.GaloisActionConclusion
import Foliation.AllRanks.Local.GradedData.RationalChartStatements
import Foliation.AllRanks.Local.Slicing.EnlargeCoefficientFieldBasics

universe u

namespace Foliation.AllRanks.Local.TowerCharts

open Statement.RationalCharts TowerCharts IsLocalRing

section Gen

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem exists_eq_add_sum_of_mem_adjoin (κ : IntermediateField k E) {N : ℕ} (z : Fin N → E) {x : E}
    (hx : x ∈ Algebra.adjoin κ (Set.range z)) :
    ∃ a ∈ κ, ∃ c : Fin N → E, (∀ j, c j ∈ Algebra.adjoin κ (Set.range z)) ∧ x = a + ∑ j, c j * z j := by
  classical
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    refine ⟨0, κ.zero_mem, fun i => if i = j then 1 else 0, fun i => ?_, ?_⟩
    · by_cases h : i = j
      · simp only [h, if_true]; exact Subalgebra.one_mem _
      · simp only [h, if_false]; exact Subalgebra.zero_mem _
    · simp
  | algebraMap r =>
    refine ⟨(r : E), r.2, 0, fun _ => Subalgebra.zero_mem _, ?_⟩
    simp
  | add x y hx hy ihx ihy =>
    obtain ⟨a, ha, c, hc, rfl⟩ := ihx
    obtain ⟨a', ha', c', hc', rfl⟩ := ihy
    refine ⟨a + a', κ.add_mem ha ha', c + c', fun j => Subalgebra.add_mem _ (hc j) (hc' j), ?_⟩
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
    ring
  | mul x y hx hy ihx ihy =>
    obtain ⟨a, ha, c, hc, rfl⟩ := ihx
    obtain ⟨a', ha', c', hc', hy'⟩ := ihy
    have haA : a ∈ Algebra.adjoin κ (Set.range z) := by
      have : a = algebraMap κ E ⟨a, ha⟩ := rfl
      rw [this]; exact Subalgebra.algebraMap_mem _ _
    refine ⟨a * a', κ.mul_mem ha ha', fun j => a * c' j + c j * y,
      fun j => Subalgebra.add_mem _ (Subalgebra.mul_mem _ haA (hc' j)) (Subalgebra.mul_mem _ (hc j) hy), ?_⟩
    have e1 : ∑ j, (a * c' j + c j * y) * z j = a * ∑ j, c' j * z j + (∑ j, c j * z j) * y := by
      rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [e1, hy']
    ring

theorem restrictScalars_adjoin_eq_adjoin_union (F : IntermediateField k E) (s : Set E) :
    (Algebra.adjoin F s).restrictScalars k = Algebra.adjoin k ((F : Set E) ∪ s) := by
  apply le_antisymm
  · intro x hx
    rw [Subalgebra.mem_restrictScalars] at hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx => exact Algebra.subset_adjoin (Or.inr hx)
    | algebraMap r => exact Algebra.subset_adjoin (Or.inl r.2)
    | add x y _ _ hx hy => exact Subalgebra.add_mem _ hx hy
    | mul x y _ _ hx hy => exact Subalgebra.mul_mem _ hx hy
  · rw [Algebra.adjoin_le_iff]
    rintro x (hx | hx)
    · show x ∈ Algebra.adjoin F s
      have : x = algebraMap F E ⟨x, hx⟩ := rfl
      rw [this]; exact Subalgebra.algebraMap_mem _ _
    · show x ∈ Algebra.adjoin F s
      exact Algebra.subset_adjoin hx

end Gen

section Hens

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

def maximalIdealSet (R : Subalgebra k E) : Set E := {z | ∃ h : z ∈ R, ¬ IsUnit (⟨z, h⟩ : R)}

theorem mem_maximalIdealSet_iff {R : Subalgebra k E} [IsLocalRing R] (x : R) : (x : E) ∈ maximalIdealSet R ↔ x ∈ maximalIdeal R := by
  rw [mem_maximalIdeal, mem_nonunits_iff]
  constructor
  · rintro ⟨h, hu⟩; exact hu
  · intro hu; exact ⟨x.2, hu⟩

variable {κ : IntermediateField k E} {R : Subalgebra k E} {V : Type*} {y : V → R} {N : ℕ} {z : Fin N → E}

theorem restrictScalars_adjoin_le_of_vars (hk : ∀ c ∈ κ, c ∈ R) (hz : Set.range z = Set.range (fun v => ((y v : R) : E))) :
    (Algebra.adjoin κ (Set.range z)).restrictScalars k ≤ R := by
  intro x hx
  change x ∈ Algebra.adjoin κ (Set.range z) at hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rw [hz] at hx
    obtain ⟨v, rfl⟩ := hx
    exact (y v).2
  | algebraMap r => exact hk r r.2
  | add x x' _ _ hx hx' => exact R.add_mem hx hx'
  | mul x x' _ _ hx hx' => exact R.mul_mem hx hx'

theorem sum_mul_mem_maximalIdeal [IsLocalRing R] (hy : ∀ v, y v ∈ maximalIdeal R)
    (hz : Set.range z = Set.range (fun v => ((y v : R) : E))) {c : Fin N → E} (hc : ∀ j, c j ∈ R) {x : E}
    (hx : x = ∑ j, c j * z j) (hxR : x ∈ R) : (⟨x, hxR⟩ : R) ∈ maximalIdeal R := by
  have hzm : ∀ j, ∃ hzR : z j ∈ R, (⟨z j, hzR⟩ : R) ∈ maximalIdeal R := by
    intro j
    have : z j ∈ Set.range (fun v => ((y v : R) : E)) := hz ▸ ⟨j, rfl⟩
    obtain ⟨v, hv⟩ := this
    exact ⟨hv ▸ (y v).2, by
      have e : (⟨z j, hv ▸ (y v).2⟩ : R) = y v := Subtype.ext hv.symm
      rw [e]; exact hy v⟩
  choose hzR hzM using hzm
  have e : (⟨x, hxR⟩ : R) = ∑ j, (⟨c j, hc j⟩ : R) * ⟨z j, hzR j⟩ := by
    apply Subtype.ext
    show x = _
    rw [hx]
    simp
  rw [e]
  exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (hzM j)

theorem mem_maximalIdealSet_adjoin_iff (h : IsHenselizationAtOrigin κ R y) (hz : Set.range z = Set.range (fun v => ((y v : R) : E))) :
    ∀ x ∈ (Algebra.adjoin κ (Set.range z)).restrictScalars k,
      x ∈ maximalIdealSet R ↔ ∃ c : Fin N → E, (∀ j, c j ∈ (Algebra.adjoin κ (Set.range z)).restrictScalars k) ∧
        x = ∑ j, c j * z j := by
  obtain ⟨hk, hHL, hy, hspan, hUP⟩ := h
  have hle := restrictScalars_adjoin_le_of_vars (k := k) hk hz
  intro x hx
  constructor
  · intro hxm
    obtain ⟨a, ha, c, hc, hxe⟩ := exists_eq_add_sum_of_mem_adjoin κ z hx
    have hmR : (∑ j, c j * z j) ∈ R := by
      have : (∑ j, c j * z j) = x - a := by rw [hxe]; ring
      rw [this]; exact R.sub_mem (hle hx) (hk a ha)
    have hmM := sum_mul_mem_maximalIdeal hy hz (fun j => hle (hc j)) rfl hmR
    by_cases ha0 : a = 0
    · refine ⟨c, hc, ?_⟩
      rw [hxe, ha0, zero_add]
    · exfalso
      have haU : IsUnit (⟨a, hk a ha⟩ : R) := by
        refine IsUnit.of_mul_eq_one (⟨a⁻¹, hk _ (κ.inv_mem ha)⟩ : R) (Subtype.ext ?_)
        simp [ha0]
      have hxM : (⟨x, hle hx⟩ : R) ∈ maximalIdeal R := (mem_maximalIdealSet_iff _).1 hxm
      have e : (⟨a, hk a ha⟩ : R) = ⟨x, hle hx⟩ - ⟨∑ j, c j * z j, hmR⟩ := by
        apply Subtype.ext
        simp only [Subalgebra.coe_sub]
        rw [hxe]; ring
      have : (⟨a, hk a ha⟩ : R) ∈ maximalIdeal R := by
        rw [e]; exact Ideal.sub_mem _ hxM hmM
      exact (mem_maximalIdeal _).1 this haU
  · rintro ⟨c, hc, hxe⟩
    exact (mem_maximalIdealSet_iff (⟨x, hle hx⟩ : R)).2 (sum_mul_mem_maximalIdeal hy hz (fun j => hle (hc j)) hxe (hle hx))

theorem isHenselizationAt_of_isHenselizationAtOrigin (h : IsHenselizationAtOrigin κ R y) (hz : Set.range z = Set.range (fun v => ((y v : R) : E))) :
    Curves.LocalToGlobal.IsHenselizationAt ((Algebra.adjoin κ (Set.range z)).restrictScalars k) R (maximalIdealSet R) := by
  obtain ⟨hk, hHL, hy, hspan, hUP⟩ := h
  have hle := restrictScalars_adjoin_le_of_vars (k := k) hk hz
  have hyS : ∀ v, ((y v : R) : E) ∈ Algebra.adjoin κ (Set.range z) := fun v =>
    Algebra.subset_adjoin (hz ▸ ⟨v, rfl⟩)
  refine ⟨hle, ⟨hHL, fun x => (mem_maximalIdealSet_iff x).symm⟩, ?_⟩
  intro B _ _ _ φ hφ
  let ι : κ →+* (Algebra.adjoin κ (Set.range z)).restrictScalars k :=
    { toFun := fun c => ⟨(c : E), (Algebra.adjoin κ (Set.range z)).algebraMap_mem c⟩
      map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl }
  let _ : Algebra κ B := (φ.toRingHom.comp ι).toAlgebra
  let b : V → B := fun v => φ ⟨((y v : R) : E), hyS v⟩
  have hb : ∀ v, b v ∈ maximalIdeal B := fun v => (hφ _).1 ((mem_maximalIdealSet_iff (y v)).2 (hy v))
  obtain ⟨ψ, ⟨hψk, hψy⟩, huniq⟩ := hUP B b hb
  have hagree : ∀ (x : E) (hx : x ∈ Algebra.adjoin κ (Set.range z)) (hR : x ∈ R),
      ψ ⟨x, hR⟩ = φ ⟨x, hx⟩ := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      intro hR
      have hx' := hx
      rw [hz] at hx'
      obtain ⟨v, rfl⟩ := hx'
      exact hψy v
    | algebraMap r => intro hR; exact hψk r hR
    | add x x' hx hx' ihx ihx' =>
      intro hR
      rw [show (⟨x + x', hR⟩ : R) = ⟨x, hle hx⟩ + ⟨x', hle hx'⟩ from rfl, map_add, ihx, ihx', ← map_add]
      rfl
    | mul x x' hx hx' ihx ihx' =>
      intro hR
      rw [show (⟨x * x', hR⟩ : R) = ⟨x, hle hx⟩ * ⟨x', hle hx'⟩ from rfl, map_mul, ihx, ihx', ← map_mul]
      rfl
  let ψk : R →ₐ[k] B :=
    { ψ with
      commutes' := fun c => by
        have hc : algebraMap k E c ∈ Algebra.adjoin κ (Set.range z) :=
          ((Algebra.adjoin κ (Set.range z)).restrictScalars k).algebraMap_mem c
        have := hagree (algebraMap k E c) hc (R.algebraMap_mem c)
        change ψ (algebraMap k R c) = _
        rw [show algebraMap k R c = ⟨algebraMap k E c, R.algebraMap_mem c⟩ from rfl, this]
        exact φ.commutes c }
  refine ⟨ψk, ⟨fun x hx => ?_, fun s x hsx => ?_⟩, fun ψ' hψ' => ?_⟩
  · have hxM : x ∈ maximalIdeal R := (mem_maximalIdealSet_iff x).1 hx
    rw [← hspan] at hxM
    have hsp : Ideal.span (Set.range y) ≤ (maximalIdeal B).comap ψ := by
      rw [Ideal.span_le]
      rintro _ ⟨v, rfl⟩
      show ψ (y v) ∈ maximalIdeal B
      rw [hψy]; exact hb v
    exact hsp hxM
  · obtain ⟨s, hs⟩ := s
    obtain ⟨x, hxR⟩ := x
    change s = x at hsx
    subst hsx
    exact hagree s hs hxR
  · obtain ⟨hψ'm, hψ'e⟩ := hψ'
    have e : ψ'.toRingHom = ψ := huniq ψ'.toRingHom ⟨fun c hc => hψ'e (ι c) ⟨c, hc⟩ rfl,
      fun v => hψ'e ⟨((y v : R) : E), hyS v⟩ (y v) rfl⟩
    ext x
    exact congrArg (fun g : R →+* B => g x) e

end Hens

end Foliation.AllRanks.Local.TowerCharts
