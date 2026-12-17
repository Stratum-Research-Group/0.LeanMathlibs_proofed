import Desingularization.LogResolution.OrthonormalPBasis.TaylorFrameApproximation
import Desingularization.LogResolution.AbhyankarInequality.HenselizationBasicProperties
import Desingularization.LogResolution.AbhyankarInequality.IsometricConjugates
import Desingularization.LogResolution.AbhyankarInequality.StableDiscs
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.EmbeddingPairRows

section
variable (p : ℕ) [Fact p.Prime] (Ω : Type u) [NormedField Ω] [IsUltrametricDist Ω] [CharP Ω p]

abbrev primeSubfield : Subfield Ω := (ZMod.castHom (dvd_refl p) Ω).fieldRange

instance instCharPPrimeSubfield : CharP (primeSubfield p Ω) p := ((primeSubfield p Ω).subtype.charP_iff_charP p).2 inferInstance

lemma isTrivialOn_primeSubfield : Desingularization.LogResolution.Henselization.IsTrivialOn (primeSubfield p Ω) Ω (NormedField.valuation (K := Ω)) := by
  intro c hc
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

lemma pow_char_pow_add_mem {K' : Subfield Ω} {x : Ω} {e : ℕ} (h : x ^ (p ^ e) ∈ K') (d : ℕ) :
    x ^ (p ^ (e + d)) ∈ K' := by
  rw [pow_add, pow_mul]; exact K'.pow_mem h _

def perfectClosureImage (f : N →+* Ω) (K : Subfield N) : Subfield Ω where
  carrier := {x | ∃ e : ℕ, x ^ (p ^ e) ∈ K.map f}
  mul_mem' := by
    rintro x y ⟨e, he⟩ ⟨d, hd⟩
    refine ⟨e + d, ?_⟩
    rw [mul_pow]
    exact Subfield.mul_mem _ (pow_char_pow_add_mem p he d) (by rw [add_comm]; exact pow_char_pow_add_mem p hd e)
  one_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro x y ⟨e, he⟩ ⟨d, hd⟩
    refine ⟨e + d, ?_⟩
    rw [add_pow_char_pow]
    exact Subfield.add_mem _ (pow_char_pow_add_mem p he d) (by rw [add_comm]; exact pow_char_pow_add_mem p hd e)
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

lemma map_le_perfectClosureImage (f : N →+* Ω) (K : Subfield N) : K.map f ≤ perfectClosureImage p f K :=
  fun x hx => ⟨0, by simpa using hx⟩

lemma exists_pow_char_pow_eq_of_mem_perfectClosureImage [IsAlgClosed Ω] (f : N →+* Ω) (K : Subfield N) {c : Ω} (hc : c ∈ perfectClosureImage p f K)
    (j : ℕ) : ∃ d ∈ perfectClosureImage p f K, d ^ (p ^ j) = c := by
  obtain ⟨e, he⟩ := hc
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq c (pow_pos (Fact.out : p.Prime).pos j)
  refine ⟨d, ⟨j + e, ?_⟩, hd⟩
  rw [pow_add, pow_mul, hd]; exact he

lemma algebraMap_primeSubfield_mem_perfectClosureImage (f : N →+* Ω) (K : Subfield N) (x : primeSubfield p Ω) :
    algebraMap (primeSubfield p Ω) Ω x ∈ perfectClosureImage p f K := by
  obtain ⟨y, hy⟩ := RingHom.mem_fieldRange.1 x.2
  refine map_le_perfectClosureImage p f K ?_
  show (x : Ω) ∈ K.map f
  rw [← hy, ZMod.castHom_apply, ZMod.cast_eq_val, ← map_natCast f]
  exact Subfield.mem_map.2 ⟨_, natCast_mem K _, rfl⟩

def perfectClosureImageIntermediateField (f : N →+* Ω) (K : Subfield N) : IntermediateField (primeSubfield p Ω) Ω :=
  (perfectClosureImage p f K).toIntermediateField (algebraMap_primeSubfield_mem_perfectClosureImage p f K)

end

end Desingularization.LogResolution.AdditivePolynomials.EmbeddingPairRows
