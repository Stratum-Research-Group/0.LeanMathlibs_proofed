import Desingularization.SemistableReduction.LevelModels.SpreadingOut.FunctionFieldForm
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelSubrings.EtaleChartLift

theorem exists_fraction_comap_of_sub_mem {P₁ P W' Bc : Type*} [CommRing P₁] [CommRing P] [CommRing W'] [CommRing Bc] (i : P₁ →+* P) (j : W' →+* Bc)
    (s : P →+* Bc) (s₁ : P₁ →+* W') (hjs : ∀ p, j (s₁ p) = s (i p)) (Q : Ideal Bc)
    (happ : ∀ d : P, ∃ d' : P₁, s d - s (i d') ∈ Q) (b : W') (h : ∃ n d, s d ∉ Q ∧ s d * j b - s n ∈ Q) :
    ∃ n d, s₁ d ∉ Q.comap j ∧ s₁ d * b - s₁ n ∈ Q.comap j := by
  obtain ⟨n, d, hd, hdn⟩ := h
  obtain ⟨d', hd'⟩ := happ d
  obtain ⟨n', hn'⟩ := happ n
  refine ⟨n', d', fun hm => hd ?_, ?_⟩
  · have hm' : s (i d') ∈ Q := by rw [← hjs]; exact hm
    have := Q.add_mem hd' hm'
    rwa [sub_add_cancel] at this
  · show j (s₁ d' * b - s₁ n') ∈ Q
    rw [map_sub, map_mul, hjs, hjs]
    have h1 : s (i d') * j b - s (i n') = (s d * j b - s n) - (s d - s (i d')) * j b + (s n - s (i n')) := by ring
    rw [h1]
    exact Q.add_mem (Q.sub_mem hdn (Q.mul_mem_right _ hd')) hn'

theorem exists_mvPolynomial_sub_mem_ideal {A R₁ Bc : Type*} {σ : Type*} [CommRing A] [CommRing R₁] [CommRing Bc] (ι : R₁ →+* A)
    (s : MvPolynomial σ A →+* Bc) (Q : Ideal Bc) (h : ∀ a : A, ∃ r : R₁, s (MvPolynomial.C a) - s (MvPolynomial.C (ι r)) ∈ Q)
    (d : MvPolynomial σ A) : ∃ d' : MvPolynomial σ R₁, s d - s (MvPolynomial.map ι d') ∈ Q := by
  induction d using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨r, hr⟩ := h a
    exact ⟨MvPolynomial.C r, by rw [MvPolynomial.map_C]; exact hr⟩
  | add p q hp hq =>
    obtain ⟨p', hp'⟩ := hp
    obtain ⟨q', hq'⟩ := hq
    refine ⟨p' + q', ?_⟩
    have : s (p + q) - s (MvPolynomial.map ι (p' + q')) = (s p - s (MvPolynomial.map ι p')) + (s q - s (MvPolynomial.map ι q')) := by
      simp only [map_add]; ring
    rw [this]; exact Q.add_mem hp' hq'
  | mul_X p j hp =>
    obtain ⟨p', hp'⟩ := hp
    refine ⟨p' * MvPolynomial.X j, ?_⟩
    have : s (p * MvPolynomial.X j) - s (MvPolynomial.map ι (p' * MvPolynomial.X j)) =
        (s p - s (MvPolynomial.map ι p')) * s (MvPolynomial.X j) := by
      simp only [map_mul, MvPolynomial.map_X]; ring
    rw [this]; exact Q.mul_mem_right _ hp'

theorem exists_sub_mem_ideal_of_adjoin {R K R₁ Bc : Type*} [CommRing R] [CommRing K] [Algebra R K] [CommRing R₁] [CommRing Bc] (A₀ : Subalgebra R K)
    (s₀ : Set K) (hA : Algebra.adjoin R s₀ = A₀) (ι : R₁ →+* A₀) (f : A₀ →+* Bc) (Q : Ideal Bc)
    (h1 : ∀ x ∈ s₀, ∃ r, (ι r : K) = x) (h2 : ∀ c : R, ∃ r, f (algebraMap R A₀ c) - f (ι r) ∈ Q) (a : A₀) :
    ∃ r, f a - f (ι r) ∈ Q := by
  obtain ⟨x, hx⟩ := a
  have hx' : x ∈ Algebra.adjoin R s₀ := hA ▸ hx
  revert hx
  refine Algebra.adjoin_induction (p := fun x _ => ∀ hx : x ∈ A₀, ∃ r, f ⟨x, hx⟩ - f (ι r) ∈ Q) ?_ ?_ ?_ ?_ hx'
  · intro x hxs hx
    obtain ⟨r, hr⟩ := h1 x hxs
    refine ⟨r, ?_⟩
    rw [show (⟨x, hx⟩ : A₀) = ι r from Subtype.ext hr.symm, sub_self]; exact Q.zero_mem
  · intro c hx
    exact h2 c
  · intro x y hx' hy' ihx ihy hxy
    have hx : x ∈ A₀ := hA ▸ hx'
    have hy : y ∈ A₀ := hA ▸ hy'
    obtain ⟨r, hr⟩ := ihx hx
    obtain ⟨r', hr'⟩ := ihy hy
    refine ⟨r + r', ?_⟩
    have : f ⟨x + y, hxy⟩ - f (ι (r + r')) = (f ⟨x, hx⟩ - f (ι r)) + (f ⟨y, hy⟩ - f (ι r')) := by
      rw [show (⟨x + y, hxy⟩ : A₀) = ⟨x, hx⟩ + ⟨y, hy⟩ from rfl]; simp only [map_add]; ring
    rw [this]; exact Q.add_mem hr hr'
  · intro x y hx' hy' ihx ihy hxy
    have hx : x ∈ A₀ := hA ▸ hx'
    have hy : y ∈ A₀ := hA ▸ hy'
    obtain ⟨r, hr⟩ := ihx hx
    obtain ⟨r', hr'⟩ := ihy hy
    refine ⟨r * r', ?_⟩
    have : f ⟨x * y, hxy⟩ - f (ι (r * r')) = f ⟨x, hx⟩ * (f ⟨y, hy⟩ - f (ι r')) + f (ι r') * (f ⟨x, hx⟩ - f (ι r)) := by
      rw [show (⟨x * y, hxy⟩ : A₀) = ⟨x, hx⟩ * ⟨y, hy⟩ from rfl]; simp only [map_mul]; ring
    rw [this]; exact Q.add_mem (Q.mul_mem_left _ hr') (Q.mul_mem_left _ hr)

section
variable {kk : Type u} [Field kk] {g : ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem map_algebraMap_mem_of_valuation_lt_one {Bc : Type*} [CommRing Bc] (A₀ : Subalgebra g.vE.integer K) (f : A₀ →+* Bc) (Q : Ideal Bc) (hQ : Q.IsPrime)
    (T b : A₀) (c₀ : g.Eb) (hc₀ : c₀ ≠ 0) (hT : algebraMap g.Eb K c₀ = (T : K) * b) (hfT : f T ∈ Q) (m : g.vE.integer)
    (hm : g.vE (m : g.Eb) < 1) : f (algebraMap g.vE.integer A₀ m) ∈ Q := by
  have hpos : 0 < g.vE c₀ := by
    rw [pos_iff_ne_zero]; exact (g.vE.ne_zero_iff).mpr hc₀
  obtain ⟨e, he⟩ := exists_pow_lt_of_lt_one hpos hm
  have hz : g.vE ((m : g.Eb) ^ e / c₀) ≤ 1 := by
    rw [map_div₀, map_pow]
    exact div_le_one_of_le₀ he.le zero_le
  let z : g.vE.integer := ⟨(m : g.Eb) ^ e / c₀, hz⟩
  have hkey : (algebraMap g.vE.integer A₀ m) ^ e = T * b * algebraMap g.vE.integer A₀ z := by
    apply Subtype.ext
    show (algebraMap g.Eb K (m : g.Eb)) ^ e = (T : K) * b * algebraMap g.Eb K ((m : g.Eb) ^ e / c₀)
    rw [← hT, ← map_pow, ← map_mul]
    congr 1
    field_simp
  apply hQ.mem_of_pow_mem e
  rw [← map_pow, hkey, map_mul, map_mul]
  exact Q.mul_mem_right _ (Q.mul_mem_right _ hfT)
end

end Desingularization.SemistableReduction.LevelSubrings.EtaleChartLift
