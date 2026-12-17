import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.CoherentIdealMonomials
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.MonomialIdeals
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isPoint_of_mem {V : BirationalSpace k K} (hV : IsNormalSeparatedVariety V) {R : Subalgebra k K} (hR : R ∈ V) : IsPoint R := by
  obtain ⟨A, hA, hRA, -⟩ := (isOpenIn_self hV).2 R hR
  exact ⟨A, hA, hRA⟩

section
variable {V : BirationalSpace k K} {π : IdealSheaf k K} {η : Subalgebra k K} {w : components V π η → ℚ}

theorem weightedOrder_congr {x x' : K} (h : ∀ ξ : components V π η, ord π ξ.1 x = ord π ξ.1 x') :
    weightedOrder V π η w x = weightedOrder V π η w x' := by
  unfold weightedOrder
  exact finsum_congr fun ξ => by rw [h ξ]

theorem weightedOrder_pow (hfin : (components V π η).Finite) {m : K} (n : ℕ)
    (h : ∀ ξ : components V π η, ord π ξ.1 (m ^ n) = n * ord π ξ.1 m) :
    weightedOrder V π η w (m ^ n) = n * weightedOrder V π η w m := by
  have : Finite (components V π η) := hfin.to_subtype
  unfold weightedOrder
  rw [mul_finsum _ _]
  exact finsum_congr fun ξ => by rw [h ξ]; push_cast; ring

theorem weightedOrder_pos (hfin : (components V π η).Finite) (hw : ∀ ξ, 0 < w ξ) {m : K}
    (h : ∀ ξ : components V π η, 0 ≤ ord π ξ.1 m) (hpos : ∃ ξ : components V π η, 0 < ord π ξ.1 m) :
    0 < weightedOrder V π η w m := by
  haveI : Fintype (components V π η) := hfin.fintype
  unfold weightedOrder
  rw [finsum_eq_sum_of_fintype]
  obtain ⟨ξ, hξ⟩ := hpos
  exact Finset.sum_pos' (fun ξ _ => mul_nonneg (hw ξ).le (by exact_mod_cast h ξ))
    ⟨ξ, Finset.mem_univ _, mul_pos (hw ξ) (by exact_mod_cast hξ)⟩
end

section
variable {π : IdealSheaf k K} {ξ : Subalgebra k K}

theorem ord_mul (hL : LocalToricProperties k) (hξ : IsPoint ξ) (hc : IsBoundaryComponent π ξ) {m m' : K} (hm : m ∈ monomials π ξ)
    (hm' : m' ∈ monomials π ξ) : ord π ξ (m * m') = ord π ξ m + ord π ξ m' :=
  ((hL.ordF K π ξ hξ hc).1 m hm m' hm').1

theorem ord_nonneg (hL : LocalToricProperties k) (hξ : IsPoint ξ) (hc : IsBoundaryComponent π ξ) {m : K} (hm : m ∈ monomials π ξ) :
    0 ≤ ord π ξ m :=
  ((hL.ordF K π ξ hξ hc).1 m hm m hm).2.2.1

theorem ord_eq_zero_iff_isUnitIn (hL : LocalToricProperties k) (hξ : IsPoint ξ) (hc : IsBoundaryComponent π ξ) {m : K} (hm : m ∈ monomials π ξ) :
    ord π ξ m = 0 ↔ IsUnitIn ξ m :=
  ((hL.ordF K π ξ hξ hc).1 m hm m hm).2.2.2

theorem ord_unit_mul (hL : LocalToricProperties k) (hξ : IsPoint ξ) (hc : IsBoundaryComponent π ξ) {u : K} (hu : IsUnitIn ξ u) (x : K) :
    ord π ξ (u * x) = ord π ξ x :=
  (hL.ordF K π ξ hξ hc).2 u hu x

theorem ord_pow (hL : LocalToricProperties k) (hξ : IsPoint ξ) (hc : IsBoundaryComponent π ξ) (hπ : π ξ ⊆ ξ) {m : K} (hm : m ∈ monomials π ξ)
    (n : ℕ) : ord π ξ (m ^ n) = n * ord π ξ m := by
  induction n with
  | zero =>
    rw [pow_zero]
    have h0 := (ord_eq_zero_iff_isUnitIn hL hξ hc (one_mem_monomials hπ)).2 (LocalSubalgebras.isUnitIn_one ξ)
    simp [h0]
  | succ n ih =>
    rw [pow_succ, ord_mul hL hξ hc (pow_mem_monomials hπ hm n) hm, ih]
    push_cast
    ring
end

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.MonomialIdeals
