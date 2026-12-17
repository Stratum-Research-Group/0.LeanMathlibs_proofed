import Mathlib
import Foliation.AllRanks.Global.Stages.IntegrallyClosedLocalization

noncomputable section

namespace Foliation.AllRanks.Global.Stages

universe u

open Statement.RationalCharts Compat.Torification Resolution Stages

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem locE_le_of_inv_mem {B O : Subalgebra k E} {Q : Ideal B} (hB : ∀ b : B, (b : E) ∈ O)
    (hinv : ∀ b : B, b ∉ Q → (b : E)⁻¹ ∈ O) : locE B Q ≤ O := by
  show Algebra.adjoin k _ ≤ O
  refine Algebra.adjoin_le ?_
  rintro _ (hb | ⟨b, hb, rfl⟩)
  · exact hB ⟨_, hb⟩
  · exact hinv b hb

def centre (T : Subalgebra k E) (W : ValuationSubring E) (hTW : ∀ t : T, (t : E) ∈ W) : Ideal T :=
  (IsLocalRing.maximalIdeal W).comap
    ({ toFun := fun t => ⟨t, hTW t⟩, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl,
       map_add' := fun _ _ => rfl } : T →+* W)

theorem mem_centre_iff_nonunits (T : Subalgebra k E) (W : ValuationSubring E) (hTW : ∀ t : T, (t : E) ∈ W) (t : T) :
    t ∈ centre T W hTW ↔ (t : E) ∈ W.nonunits := by
  rw [centre, Ideal.mem_comap, ValuationSubring.mem_nonunits_iff_exists_mem_maximalIdeal]
  exact ⟨fun h => ⟨hTW t, h⟩, fun ⟨_, h⟩ => h⟩

instance centre_isPrime (T : Subalgebra k E) (W : ValuationSubring E) (hTW : ∀ t : T, (t : E) ∈ W) :
    (centre T W hTW).IsPrime := Ideal.comap_isPrime _ _

theorem inv_mem_of_not_mem_nonunits {W : ValuationSubring E} {x : E} (hx : x ∈ W) (hnu : x ∉ W.nonunits) :
    x ≠ 0 ∧ x⁻¹ ∈ W := by
  rw [ValuationSubring.mem_nonunits_iff_or] at hnu
  push Not at hnu; exact hnu

theorem mem_of_mem_locE_centre (T : Subalgebra k E) (W : ValuationSubring E) (hTW : ∀ t : T, (t : E) ∈ W) {x : E}
    (hx : x ∈ locE T (centre T W hTW)) : x ∈ W := by
  obtain ⟨a, b, hb, rfl⟩ := exists_eq_div_of_mem_locE T _ inferInstance hx
  have hbW := inv_mem_of_not_mem_nonunits (hTW b) (fun h => hb ((mem_centre_iff_nonunits T W hTW b).2 h))
  rw [div_eq_mul_inv]; exact W.mul_mem _ _ (hTW a) hbW.2

theorem inv_mem_locE_centre (T : Subalgebra k E) (W : ValuationSubring E) (hTW : ∀ t : T, (t : E) ∈ W) {x : E}
    (hx : x ∈ locE T (centre T W hTW)) (hnu : x ∉ W.nonunits) : x⁻¹ ∈ locE T (centre T W hTW) := by
  obtain ⟨a, b, hb, rfl⟩ := exists_eq_div_of_mem_locE T _ inferInstance hx
  have ha : a ∉ centre T W hTW := by
    intro ha
    apply hnu
    have h1 := (mem_centre_iff_nonunits T W hTW a).1 ha
    have hbW := inv_mem_of_not_mem_nonunits (hTW b) (fun h => hb ((mem_centre_iff_nonunits T W hTW b).2 h))
    obtain ⟨haW, hamax⟩ := ValuationSubring.mem_nonunits_iff_exists_mem_maximalIdeal.1 h1
    rw [ValuationSubring.mem_nonunits_iff_exists_mem_maximalIdeal, div_eq_mul_inv]
    exact ⟨W.mul_mem _ _ haW hbW.2, (IsLocalRing.maximalIdeal W).mul_mem_right (⟨_, hbW.2⟩ : W) hamax⟩
  rw [inv_div, div_eq_mul_inv]
  exact (locE T _).mul_mem (Algebra.subset_adjoin (Or.inl b.2)) (Algebra.subset_adjoin (Or.inr ⟨a, ha, rfl⟩))

def valuationSubalgebra (W : ValuationSubring E) (hk : ∀ c : k, algebraMap k E c ∈ W) : Subalgebra k E :=
  { W.toSubring with algebraMap_mem' := hk }

end Foliation.AllRanks.Global.Stages
