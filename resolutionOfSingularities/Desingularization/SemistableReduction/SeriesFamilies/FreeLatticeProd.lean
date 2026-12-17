import Desingularization.SemistableReduction.SeriesFamilies.FreeLattice
open scoped BigOperators
namespace Desingularization.SemistableReduction.BallFamilies.TorificationLatticeSplits

variable {r c M : ℕ} (wt : ExponentLattice r c →+ ℤ) (g : Fin M → ExponentLattice r c) (q : ℤ) (hM : 0 < M)

def extendByZero (t : (zeroExponentDirections g) → ℤ) (j : Fin c) : ℤ := if h : j ∈ zeroExponentDirections g then t ⟨j, h⟩ else 0

theorem projection_mem_freeLattice_inf (K : AddSubgroup (ExponentLattice r c)) (hyK : ∀ j, basisVectorSubShifted wt g q hM j ∈ K) {x : ExponentLattice r c} (hx : x ∈ K) :
    projection wt g q hM x ∈ freeLattice g ⊓ K :=
  AddSubgroup.mem_inf.2 ⟨fun _ hi => projection_coord_eq_zero wt g q hM x hi,
    by rw [projection_apply]; exact sub_mem hx (sum_mem fun j _ => AddSubgroup.zsmul_mem _ (hyK j) _)⟩

def equivFreeLatticeProd (K : AddSubgroup (ExponentLattice r c)) (hyK : ∀ j, basisVectorSubShifted wt g q hM j ∈ K) : K ≃+ ↥(freeLattice g ⊓ K) × ((zeroExponentDirections g) → ℤ) where
  toFun x := (⟨projection wt g q hM x, projection_mem_freeLattice_inf wt g q hM K hyK x.2⟩, fun j => (x : ExponentLattice r c).2.1 j)
  invFun p := ⟨(p.1 : ExponentLattice r c) + ∑ j ∈ zeroExponentDirections g, extendByZero g p.2 j • basisVectorSubShifted wt g q hM j,
    add_mem (AddSubgroup.mem_inf.1 p.1.2).2 (sum_mem fun j _ => AddSubgroup.zsmul_mem _ (hyK j) _)⟩
  left_inv x := by
    apply Subtype.ext
    show projection wt g q hM x + ∑ j ∈ zeroExponentDirections g, extendByZero g (fun j => (x : ExponentLattice r c).2.1 j) j • basisVectorSubShifted wt g q hM j = x
    have : ∑ j ∈ zeroExponentDirections g, extendByZero g (fun j => (x : ExponentLattice r c).2.1 j) j • basisVectorSubShifted wt g q hM j =
        ∑ j ∈ zeroExponentDirections g, (x : ExponentLattice r c).2.1 j • basisVectorSubShifted wt g q hM j :=
      Finset.sum_congr rfl fun j hj => by rw [extendByZero, dif_pos hj]
    rw [this, projection_add_sum]
  right_inv p := by
    have hc : ∀ i ∈ zeroExponentDirections g, ((p.1 : ExponentLattice r c) + ∑ j ∈ zeroExponentDirections g, extendByZero g p.2 j • basisVectorSubShifted wt g q hM j).2.1 i = extendByZero g p.2 i := by
      intro i hi
      rw [Prod.snd_add, Prod.fst_add, Pi.add_apply, sum_basisVectorSubShifted_coord wt g q hM _ hi,
        (AddSubgroup.mem_inf.1 p.1.2).1 i hi, zero_add]
    refine Prod.ext (Subtype.ext ?_) (funext fun j => ?_)
    · show projection wt g q hM _ = (p.1 : ExponentLattice r c)
      have : ∑ j ∈ zeroExponentDirections g, ((p.1 : ExponentLattice r c) + ∑ j ∈ zeroExponentDirections g, extendByZero g p.2 j • basisVectorSubShifted wt g q hM j).2.1 j • basisVectorSubShifted wt g q hM j =
          ∑ j ∈ zeroExponentDirections g, extendByZero g p.2 j • basisVectorSubShifted wt g q hM j :=
        Finset.sum_congr rfl fun j hj => by rw [hc j hj]
      rw [projection_apply, this, add_sub_cancel_right]
    · show ((p.1 : ExponentLattice r c) + ∑ j ∈ zeroExponentDirections g, extendByZero g p.2 j • basisVectorSubShifted wt g q hM j).2.1 j = p.2 j
      rw [hc j j.2, extendByZero, dif_pos j.2]
  map_add' x y := Prod.ext (Subtype.ext (map_add _ _ _)) (funext fun _ => rfl)

theorem equivFreeLatticeProd_fst (K : AddSubgroup (ExponentLattice r c)) (hyK : ∀ j, basisVectorSubShifted wt g q hM j ∈ K) (x : K) :
    ((equivFreeLatticeProd wt g q hM K hyK x).1 : ExponentLattice r c) = projection wt g q hM x := rfl

theorem equivFreeLatticeProd_snd (K : AddSubgroup (ExponentLattice r c)) (hyK : ∀ j, basisVectorSubShifted wt g q hM j ∈ K) (x : K) (j : zeroExponentDirections g) :
    (equivFreeLatticeProd wt g q hM K hyK x).2 j = (x : ExponentLattice r c).2.1 j := rfl

end Desingularization.SemistableReduction.BallFamilies.TorificationLatticeSplits
