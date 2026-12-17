import Foliation.Curves.GaloisCharts.SaturatedCoverClauses

namespace Foliation.Curves.GaloisCharts

open Statement.CompleteModels

variable {k L : Type*} [Field k] [Field L] [Algebra k L] (E : Subalgebra k L)

def MulDerivationMapsInto (δ : Derivation k L L) (c : L) : Prop := ∀ a ∈ E, c * δ a ∈ E

variable {E}

lemma coe_ne_zero_of_notMem_prime {P : Ideal E} {s : E} (hs : s ∉ P) : (s : L) ≠ 0 := by
  intro h
  apply hs
  rw [show s = 0 from Subtype.ext (by simpa using h)]
  exact P.zero_mem

lemma mem_localizationSet_of_mem (P : Ideal E) [hP : P.IsPrime] {a : L} (ha : a ∈ E) : a ∈ localizationSet k E P :=
  ⟨⟨a, ha⟩, 1, fun h => hP.ne_top ((Ideal.eq_top_iff_one _).2 h), by simp⟩

lemma mul_mem_localizationSet (P : Ideal E) [hP : P.IsPrime] {x y : L} (hx : x ∈ localizationSet k E P) (hy : y ∈ localizationSet k E P) :
    x * y ∈ localizationSet k E P := by
  obtain ⟨a, b, hb, rfl⟩ := hx
  obtain ⟨c, d, hd, rfl⟩ := hy
  refine ⟨a * c, b * d, fun h => (hP.mem_or_mem h).elim hb hd, ?_⟩
  push_cast; ring

lemma add_mem_localizationSet (P : Ideal E) [hP : P.IsPrime] {x y : L} (hx : x ∈ localizationSet k E P) (hy : y ∈ localizationSet k E P) :
    x + y ∈ localizationSet k E P := by
  obtain ⟨a, b, hb, rfl⟩ := hx
  obtain ⟨c, d, hd, rfl⟩ := hy
  have hb0 := coe_ne_zero_of_notMem_prime hb
  have hd0 := coe_ne_zero_of_notMem_prime hd
  refine ⟨a * d + b * c, b * d, fun h => (hP.mem_or_mem h).elim hb hd, ?_⟩
  push_cast; field_simp

lemma inv_mem_localizationSet (P : Ideal E) {s : E} (hs : s ∉ P) : (s : L)⁻¹ ∈ localizationSet k E P :=
  ⟨1, s, hs, by simp⟩

def localizationMaximalSet (Q : Ideal E) : Set L := {z | ∃ a b : E, a ∈ Q ∧ b ∉ Q ∧ z = (a : L) / (b : L)}

lemma zero_mem_localizationMaximalSet (Q : Ideal E) [hQ : Q.IsPrime] : (0 : L) ∈ localizationMaximalSet Q :=
  ⟨0, 1, Q.zero_mem, fun h => hQ.ne_top ((Ideal.eq_top_iff_one _).2 h), by simp⟩

lemma add_mem_localizationMaximalSet (Q : Ideal E) [hQ : Q.IsPrime] {x y : L} (hx : x ∈ localizationMaximalSet Q) (hy : y ∈ localizationMaximalSet Q) : x + y ∈ localizationMaximalSet Q := by
  obtain ⟨a, b, ha, hb, rfl⟩ := hx
  obtain ⟨c, d, hc, hd, rfl⟩ := hy
  have hb0 := coe_ne_zero_of_notMem_prime hb
  have hd0 := coe_ne_zero_of_notMem_prime hd
  refine ⟨a * d + b * c, b * d, Q.add_mem (Q.mul_mem_right _ ha) (Q.mul_mem_left _ hc),
    fun h => (hQ.mem_or_mem h).elim hb hd, ?_⟩
  push_cast; field_simp

lemma sum_mem_localizationMaximalSet (Q : Ideal E) [Q.IsPrime] {ι : Type*} (s : Finset ι) (f : ι → L) (hf : ∀ i ∈ s, f i ∈ localizationMaximalSet Q) :
    ∑ i ∈ s, f i ∈ localizationMaximalSet Q := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero_mem_localizationMaximalSet Q
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact add_mem_localizationMaximalSet Q (hf i (Finset.mem_insert_self i s)) (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

lemma mul_mem_localizationMaximalSet (Q : Ideal E) [hQ : Q.IsPrime] {e : E} (he : e ∈ Q) {w : L} (hw : w ∈ localizationSet k E Q) :
    (e : L) * w ∈ localizationMaximalSet Q := by
  obtain ⟨a, b, hb, rfl⟩ := hw
  exact ⟨e * a, b, Q.mul_mem_right _ he, hb, by push_cast; ring⟩

lemma add_localizationMaximalSet_unit (Q : Ideal E) [hQ : Q.IsPrime] {e : E} (he : e ∉ Q) {y : L} (hy : y ∈ localizationMaximalSet Q) :
    (e : L) + y ≠ 0 ∧ ((e : L) + y)⁻¹ ∈ localizationSet k E Q := by
  obtain ⟨a, b, ha, hb, rfl⟩ := hy
  have hb0 := coe_ne_zero_of_notMem_prime hb
  have hn : e * b + a ∉ Q := by
    intro h
    have : e * b ∈ Q := by simpa using Q.sub_mem h ha
    exact (hQ.mem_or_mem this).elim he hb
  have hn0 := coe_ne_zero_of_notMem_prime hn
  have key : (e : L) + (a : L) / (b : L) = ((e * b + a : E) : L) / (b : L) := by
    push_cast; field_simp
  rw [key]
  refine ⟨div_ne_zero hn0 hb0, ?_⟩
  rw [inv_div]
  exact ⟨b, e * b + a, hn, rfl⟩

variable (δ : Derivation k L L)

lemma mulDerivationMapsInto_localizationSet {c : L} (hc : MulDerivationMapsInto E δ c) (P : Ideal E) [hP : P.IsPrime] {a : L} (ha : a ∈ localizationSet k E P) :
    c * δ a ∈ localizationSet k E P := by
  obtain ⟨x, s, hs, rfl⟩ := ha
  have hs0 := coe_ne_zero_of_notMem_prime hs
  have hss : s * s ∉ P := fun h => (hP.mem_or_mem h).elim hs hs
  refine ⟨s * ⟨_, hc x x.2⟩ - x * ⟨_, hc s s.2⟩, s * s, hss, ?_⟩
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  push_cast
  rw [sq]
  ring

lemma mulDerivationMapsInto_of_adjoin (t : Set L) (ht : Algebra.adjoin k t = E) {c : L} (hc : ∀ x ∈ t, c * δ x ∈ E) :
    MulDerivationMapsInto E δ c := by
  intro a ha
  rw [← ht] at ha ⊢
  induction ha using Algebra.adjoin_induction with
  | mem x hx => rw [ht]; exact hc x hx
  | algebraMap r => simp
  | add x y _ _ hx hy => rw [map_add, mul_add]; exact Subalgebra.add_mem _ hx hy
  | mul x y hx' hy' hx hy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      show c * (x * δ y + y * δ x) = x * (c * δ y) + y * (c * δ x) by ring]
    exact Subalgebra.add_mem _ (Subalgebra.mul_mem _ hx' hy) (Subalgebra.mul_mem _ hy' hx)

end Foliation.Curves.GaloisCharts
