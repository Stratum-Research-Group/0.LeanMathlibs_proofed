import LargeCharacteristic.BlowUp.Veronese

universe u

open Polynomial

noncomputable section

namespace LargeCharacteristic.BlowUp

variable {R : Type u} [CommRing R]

def filtrationRees (F : ℕ → Ideal R) (h0 : F 0 = ⊤) (hmul : ∀ i j, F i * F j ≤ F (i + j)) :
    Subalgebra R R[X] where
  carrier := {f | ∀ i, f.coeff i ∈ F i}
  mul_mem' := fun {f g} hf hg i => by
    rw [coeff_mul]
    refine Ideal.sum_mem _ fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rw [← hp]
    exact hmul _ _ (Ideal.mul_mem_mul (hf p.1) (hg p.2))
  add_mem' := fun {f g} hf hg i => by
    rw [coeff_add]
    exact Ideal.add_mem _ (hf i) (hg i)
  zero_mem' := fun i => by simp
  algebraMap_mem' := fun r i => by
    rw [Polynomial.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, coeff_C]
    split_ifs with h
    · subst h
      rw [h0]
      trivial
    · exact Ideal.zero_mem _

variable (F : ℕ → Ideal R) (h0 : F 0 = ⊤) (hmul : ∀ i j, F i * F j ≤ F (i + j))

theorem mem_filtrationRees_iff (f : R[X]) :
    f ∈ filtrationRees F h0 hmul ↔ ∀ i, f.coeff i ∈ F i :=
  Iff.rfl

theorem filtrationRees_monomial_mem {n : ℕ} {a : R} (ha : a ∈ F n) :
    monomial n a ∈ filtrationRees F h0 hmul := fun i => by
  rw [Polynomial.coeff_monomial_apply]
  split_ifs with h
  · subst h
    exact ha
  · exact Ideal.zero_mem _

def filtrationGrading (n : ℕ) : Submodule R (filtrationRees F h0 hmul) :=
  Submodule.comap (filtrationRees F h0 hmul).val.toLinearMap
    (LinearMap.range (Polynomial.monomial n : R →ₗ[R] R[X]))

theorem mem_filtrationGrading_iff (n : ℕ) (f : filtrationRees F h0 hmul) :
    f ∈ filtrationGrading F h0 hmul n ↔ ∃ a : R, monomial n a = (f : R[X]) :=
  Iff.rfl

private theorem filtrationGrading_coeff_eq_zero {n m : ℕ} {f : filtrationRees F h0 hmul}
    (hf : f ∈ filtrationGrading F h0 hmul n) (hm : m ≠ n) : (f : R[X]).coeff m = 0 := by
  obtain ⟨a, ha⟩ := hf
  change monomial n a = (f : R[X]) at ha
  rw [← ha, Polynomial.coeff_monomial_apply, if_neg (Ne.symm hm)]

private theorem filtrationGrading_gradedMonoid :
    SetLike.GradedMonoid (filtrationGrading F h0 hmul) where
  one_mem := ⟨1, by simp⟩
  mul_mem := by
    intro i j x y hx hy
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    refine ⟨a * b, ?_⟩
    change monomial (i + j) (a * b) = ((x * y : filtrationRees F h0 hmul) : R[X])
    change monomial i a = (x : R[X]) at ha
    change monomial j b = (y : R[X]) at hb
    rw [Subalgebra.coe_mul, ← ha, ← hb, monomial_mul_monomial]

private theorem filtrationGrading_isInternal :
    DirectSum.IsInternal (filtrationGrading F h0 hmul) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  constructor
  · intro n
    rw [Submodule.disjoint_def]
    intro x hx hx'
    have hle : (⨆ (j) (_ : j ≠ n), filtrationGrading F h0 hmul j) ≤
        Submodule.comap (filtrationRees F h0 hmul).val.toLinearMap
          (LinearMap.ker (Polynomial.lcoeff R n)) :=
      iSup₂_le fun j hj y hy => by
        simp only [Submodule.mem_comap, LinearMap.mem_ker, Polynomial.lcoeff_apply]
        exact filtrationGrading_coeff_eq_zero F h0 hmul hy (Ne.symm hj)
    have h1 := hle hx'
    simp only [Submodule.mem_comap, LinearMap.mem_ker, Polynomial.lcoeff_apply] at h1
    obtain ⟨a, ha⟩ := hx
    change monomial n a = (x : R[X]) at ha
    change (x : R[X]).coeff n = 0 at h1
    rw [← ha, coeff_monomial_same] at h1
    apply Subtype.ext
    rw [← ha, h1]
    simp
  · rw [eq_top_iff]
    rintro ⟨f, hf⟩ -
    have e : (⟨f, hf⟩ : filtrationRees F h0 hmul) = ∑ n ∈ f.support,
        (⟨monomial n (f.coeff n), filtrationRees_monomial_mem F h0 hmul (hf n)⟩ :
          filtrationRees F h0 hmul) := by
      apply Subtype.ext
      simp only [AddSubmonoidClass.coe_finsetSum]
      exact f.as_sum_support
    rw [e]
    exact Submodule.sum_mem _ fun n _ =>
      Submodule.mem_iSup_of_mem n ⟨f.coeff n, rfl⟩

theorem filtrationGrading_gradedAlgebra :
    Nonempty (GradedAlgebra (filtrationGrading F h0 hmul)) :=
  ⟨{ toGradedMonoid := filtrationGrading_gradedMonoid F h0 hmul,
     toDecomposition := (filtrationGrading_isInternal F h0 hmul).chooseDecomposition }⟩

instance filtrationGrading.gradedAlgebra : GradedAlgebra (filtrationGrading F h0 hmul) :=
  Classical.choice (filtrationGrading_gradedAlgebra F h0 hmul)

include hmul in
private theorem filtrationRees_pow_le (c : ℕ) : ∀ n : ℕ, 1 ≤ n → F c ^ n ≤ F (n * c) := by
  intro n hn
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn'
    · simp
    · rw [pow_succ, Nat.succ_mul]
      exact (Ideal.mul_mono_left (ih hn')).trans (hmul _ _)

private theorem filtrationRees_coeff_mem_pow (c : ℕ) :
    ∀ n : ℕ, 1 ≤ n → ∀ z ∈ filtrationGrading F h0 hmul c ^ n,
      z ∈ filtrationGrading F h0 hmul (n * c) ∧ (z : R[X]).coeff (n * c) ∈ F c ^ n := by
  intro n hn
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn'
    · intro z hz
      simp only [zero_add, pow_one, one_mul] at hz ⊢
      exact ⟨hz, z.2 c⟩
    · intro z hz
      rw [pow_succ] at hz
      refine Submodule.mul_induction_on hz ?_ ?_
      · intro x hx y hy
        obtain ⟨hx1, hx2⟩ := ih hn' x hx
        obtain ⟨a, ha⟩ := hx1
        obtain ⟨b, hb⟩ := hy
        change monomial (n * c) a = (x : R[X]) at ha
        change monomial c b = (y : R[X]) at hb
        have hxy : ((x * y : filtrationRees F h0 hmul) : R[X]) = monomial ((n + 1) * c) (a * b) := by
          rw [Subalgebra.coe_mul, ← ha, ← hb, monomial_mul_monomial, Nat.succ_mul]
        refine ⟨⟨a * b, hxy.symm⟩, ?_⟩
        rw [hxy, coeff_monomial_same, pow_succ]
        refine Ideal.mul_mem_mul ?_ ?_
        · rw [← ha, coeff_monomial_same] at hx2
          exact hx2
        · have := y.2 c
          rw [← hb, coeff_monomial_same] at this
          exact this
      · intro x y hx hy
        refine ⟨add_mem hx.1 hy.1, ?_⟩
        rw [Subalgebra.coe_add, coeff_add]
        exact add_mem hx.2 hy.2

theorem filtrationRees_exists_pow_eq (hfg : (filtrationRees F h0 hmul).FG) :
    ∃ c : ℕ, 1 ≤ c ∧ ∀ k : ℕ, 1 ≤ k → ∀ n : ℕ, 1 ≤ n →
      F (n * (k * c)) = F (k * c) ^ n := by
  classical
  have hft : Algebra.FiniteType R (filtrationRees F h0 hmul) :=
    (Subalgebra.fg_iff_finiteType _).mp hfg
  obtain ⟨s, hs⟩ := hft.out
  let comp : filtrationRees F h0 hmul → ℕ → filtrationRees F h0 hmul := fun t n =>
    ⟨monomial n ((t : R[X]).coeff n), filtrationRees_monomial_mem F h0 hmul (t.2 n)⟩
  let Y : Finset (filtrationRees F h0 hmul × ℕ) := insert (0, 1)
    (s.biUnion fun t => ((t : R[X]).support.filter (· ≠ 0)).image fun n => (comp t n, n))
  let e := Y.equivFin
  let y : Fin Y.card → filtrationRees F h0 hmul := fun i => (e.symm i).1.1
  let d : Fin Y.card → ℕ := fun i => (e.symm i).1.2
  have hmemY : ∀ i, (y i, d i) ∈ Y := fun i => (e.symm i).2
  have hY : ∀ p ∈ Y, p = (0, 1) ∨ ∃ t ∈ s, ∃ n, n ≠ 0 ∧ p = (comp t n, n) := by
    intro p hp
    rcases Finset.mem_insert.mp hp with h | h
    · exact Or.inl h
    · right
      obtain ⟨t, ht, hp'⟩ := Finset.mem_biUnion.mp h
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hp'
      exact ⟨t, ht, n, (Finset.mem_filter.mp hn).2, rfl⟩
  have hd : ∀ i, 1 ≤ d i := by
    intro i
    rcases hY _ (hmemY i) with h | ⟨t, -, n, hn, h⟩
    · simp only [Prod.mk.injEq] at h
      rw [h.2]
    · simp only [Prod.mk.injEq] at h
      rw [h.2]
      exact Nat.one_le_iff_ne_zero.mpr hn
  have hy : ∀ i, y i ∈ filtrationGrading F h0 hmul (d i) := by
    intro i
    rcases hY _ (hmemY i) with h | ⟨t, -, n, -, h⟩
    · simp only [Prod.mk.injEq] at h
      rw [h.1]
      exact zero_mem _
    · simp only [Prod.mk.injEq] at h
      rw [h.1, h.2]
      exact ⟨_, rfl⟩
  have hgen : Algebra.adjoin R (Set.range y) = ⊤ := by
    rw [eq_top_iff, ← hs, Algebra.adjoin_le_iff]
    intro t ht
    have ht' : t = ∑ n ∈ (t : R[X]).support, comp t n := by
      apply Subtype.ext
      simp only [AddSubmonoidClass.coe_finsetSum, comp]
      exact (t : R[X]).as_sum_support
    rw [SetLike.mem_coe, ht']
    refine Subalgebra.sum_mem _ fun n hn => ?_
    by_cases hn0 : n = 0
    · subst hn0
      have : comp t 0 = algebraMap R _ ((t : R[X]).coeff 0) := by
        apply Subtype.ext
        simp [comp]
      rw [this]
      exact Subalgebra.algebraMap_mem _ _
    · have hp : (comp t n, n) ∈ Y :=
        Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨t, ht, Finset.mem_image.mpr
          ⟨n, Finset.mem_filter.mpr ⟨hn, hn0⟩, rfl⟩⟩)
      refine Algebra.subset_adjoin ⟨e ⟨_, hp⟩, ?_⟩
      change (e.symm (e ⟨_, hp⟩)).1.1 = comp t n
      rw [Equiv.symm_apply_apply]
  have hL : 1 ≤ Finset.univ.lcm d := by
    refine Nat.one_le_iff_ne_zero.mpr fun h0' => ?_
    rw [Finset.lcm_eq_zero_iff] at h0'
    obtain ⟨i, -, hi⟩ := h0'
    have := hd i
    omega
  have hcard : 1 ≤ Y.card := Finset.card_pos.mpr ⟨_, Finset.mem_insert_self _ _⟩
  refine ⟨Y.card * Finset.univ.lcm d, Nat.one_le_iff_ne_zero.mpr (by positivity), ?_⟩
  intro k hk n hn
  have hv := veronese_eq_pow (filtrationGrading F h0 hmul) y d hd hy hgen
    (k * (Y.card * Finset.univ.lcm d)) (dvd_mul_left _ _) n hn
  apply le_antisymm
  · intro a ha
    let x : filtrationRees F h0 hmul := ⟨monomial (n * (k * (Y.card * Finset.univ.lcm d))) a,
      filtrationRees_monomial_mem F h0 hmul ha⟩
    have hx : x ∈ filtrationGrading F h0 hmul (n * (k * (Y.card * Finset.univ.lcm d))) :=
      ⟨a, rfl⟩
    rw [hv] at hx
    have := (filtrationRees_coeff_mem_pow F h0 hmul _ n hn x hx).2
    simpa [x] using this
  · exact filtrationRees_pow_le F hmul _ n hn

end LargeCharacteristic.BlowUp
