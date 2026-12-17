import Desingularization.SemistableReduction.ValuedFields.AdditiveNormalForm.PullbackProperties
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierExtensions.Henselization
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierExtensions.HenselizationUniqueness
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierExtensions.RootContinuity
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.PairInvariantFrame

section
variable (p : ℕ) [Fact p.Prime] (Ω : Type u) [NormedField Ω] [IsUltrametricDist Ω] [CharP Ω p]

abbrev residueFieldAtPrime : Subfield Ω := (ZMod.castHom (dvd_refl p) Ω).fieldRange

instance instCharPResidueFieldAtPrime : CharP (residueFieldAtPrime p Ω) p := ((residueFieldAtPrime p Ω).subtype.charP_iff_charP p).2 inferInstance

lemma fieldDegree_eq_one : Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.trivialValuation (residueFieldAtPrime p Ω) Ω (NormedField.valuation (K := Ω)) := by
  refine Or.inl fun c hc => ?_
  obtain ⟨x, hx⟩ := RingHom.mem_fieldRange.1 c.2
  have hc' : (c : Ω) = ZMod.castHom (dvd_refl p) Ω x := hx.symm
  have hx0 : x ≠ 0 := by
    rintro rfl; apply hc; ext; rw [hc', map_zero]; rfl
  have h1 : (ZMod.castHom (dvd_refl p) Ω x) ^ (p - 1) = 1 := by
    rw [← map_pow, ZMod.pow_card_sub_one_eq_one hx0, map_one]
  have hn : ‖(c : Ω)‖ = 1 := by
    have := congrArg norm h1
    rw [norm_pow, norm_one] at this
    rw [hc']
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _)
      (by have := (Fact.out : p.Prime).two_le; omega)).1 this
  rw [NormedField.valuation_apply]
  ext
  simp only [coe_nnnorm, NNReal.coe_one]
  exact hn

variable {Ω} {N : Type u} [NormedField N]

lemma mem_upperSet {K' : Subfield Ω} {x : Ω} {e : ℕ} (h : x ^ (p ^ e) ∈ K') (d : ℕ) :
    x ^ (p ^ (e + d)) ∈ K' := by
  rw [pow_add, pow_mul]; exact K'.pow_mem h _

def perfectClosure (f : N →+* Ω) (K : Subfield N) : Subfield Ω where
  carrier := {x | ∃ e : ℕ, x ^ (p ^ e) ∈ K.map f}
  mul_mem' := by
    rintro x y ⟨e, he⟩ ⟨d, hd⟩
    refine ⟨e + d, ?_⟩
    rw [mul_pow]
    exact Subfield.mul_mem _ (mem_upperSet p he d) (by rw [add_comm]; exact mem_upperSet p hd e)
  one_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro x y ⟨e, he⟩ ⟨d, hd⟩
    refine ⟨e + d, ?_⟩
    rw [add_pow_char_pow]
    exact Subfield.add_mem _ (mem_upperSet p he d) (by rw [add_comm]; exact mem_upperSet p hd e)
  zero_mem' := ⟨0, by simp⟩
  neg_mem' := by
    rintro x ⟨e, he⟩
    refine ⟨e, ?_⟩
    have := sub_pow_char_pow (p := p) (0 : Ω) x (n := e)
    rw [zero_sub, zero_pow (pow_pos (Fact.out : p.Prime).pos e).ne', zero_sub] at this
    rw [this]
    exact Subfield.neg_mem _ he
  inv_mem' := by
    rintro x ⟨e, he⟩
    exact ⟨e, by rw [inv_pow]; exact Subfield.inv_mem _ he⟩

lemma map_le_closure (f : N →+* Ω) (K : Subfield N) : K.map f ≤ perfectClosure p f K :=
  fun x hx => ⟨0, by simpa using hx⟩

lemma root_mem_closure [IsAlgClosed Ω] (f : N →+* Ω) (K : Subfield N) {c : Ω} (hc : c ∈ perfectClosure p f K)
    (j : ℕ) : ∃ d ∈ perfectClosure p f K, d ^ (p ^ j) = c := by
  obtain ⟨e, he⟩ := hc
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq c (pow_pos (Fact.out : p.Prime).pos j)
  refine ⟨d, ⟨j + e, ?_⟩, hd⟩
  rw [pow_add, pow_mul, hd]; exact he

lemma fieldDegree_le (f : N →+* Ω) (K : Subfield N) (x : residueFieldAtPrime p Ω) :
    algebraMap (residueFieldAtPrime p Ω) Ω x ∈ perfectClosure p f K := by
  obtain ⟨y, hy⟩ := RingHom.mem_fieldRange.1 x.2
  refine map_le_closure p f K ?_
  show (x : Ω) ∈ K.map f
  rw [← hy, ZMod.castHom_apply, ZMod.cast_eq_val, ← map_natCast f]
  exact Subfield.mem_map.2 ⟨_, natCast_mem K _, rfl⟩

def perfectClosureIdeal (f : N →+* Ω) (K : Subfield N) : IntermediateField (residueFieldAtPrime p Ω) Ω :=
  (perfectClosure p f K).toIntermediateField (fieldDegree_le p f K)

end

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.PairInvariantFrame
