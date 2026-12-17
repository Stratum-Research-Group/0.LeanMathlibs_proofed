import Desingularization.SemistableReduction.SeriesFamilies.CubeChartDefs
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalStructure
import Desingularization.SemistableReduction.LogChartAlgebra.UnitMonomialsAndSaturation
open scoped BigOperators
namespace Desingularization.SemistableReduction.BallFamilies.CubeGoodOfGood
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BirationalAlgebra.LogCharts
universe u

section
variable {r : ℕ}

def saturation (M : AddSubmonoid (Fin r → ℤ)) : AddSubmonoid (Fin r → ℤ) where
  carrier := {a | ∃ n : ℕ, 0 < n ∧ n • a ∈ M}
  zero_mem' := ⟨1, one_pos, by simp⟩
  add_mem' := by
    rintro a b ⟨n, hn, ha⟩ ⟨m, hm, hb⟩
    refine ⟨n * m, Nat.mul_pos hn hm, ?_⟩
    have : (n * m) • (a + b) = m • (n • a) + n • (m • b) := by
      funext i
      simp only [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply]
      push_cast; ring
    rw [this]; exact M.add_mem (M.nsmul_mem ha m) (M.nsmul_mem hb n)

theorem mem_saturation {M : AddSubmonoid (Fin r → ℤ)} {a : Fin r → ℤ} : a ∈ saturation M ↔ ∃ n : ℕ, 0 < n ∧ n • a ∈ M :=
  Iff.rfl

theorem le_saturation (M : AddSubmonoid (Fin r → ℤ)) : M ≤ saturation M := fun a ha => ⟨1, one_pos, by simpa using ha⟩

theorem mem_saturation_of_nsmul_mem (M : AddSubmonoid (Fin r → ℤ)) : ∀ a, ∀ n : ℕ, 0 < n → n • a ∈ saturation M → a ∈ saturation M := by
  rintro a n hn ⟨m, hm, h⟩
  exact ⟨m * n, Nat.mul_pos hm hn, by rw [mul_smul]; exact h⟩

theorem saturation_fg (M : AddSubmonoid (Fin r → ℤ)) (hM : M.FG) : (saturation M).FG := by
  classical
  obtain ⟨G, hG, -⟩ := hM.exists_minimal_closure_eq
  set B : ℤ := ∑ g ∈ G, ∑ i, |g i| with hBdef
  let box : Finset (Fin r → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-B) B
  have hGenMem : ∀ g ∈ G, g ∈ M := fun g hg => hG ▸ AddSubmonoid.subset_closure hg
  let generators := G ∪ box.filter (fun x ↦ x ∈ saturation M)
  refine (AddSubmonoid.fg_iff _).2 ⟨↑generators, le_antisymm ?_ ?_, generators.finite_toSet⟩
  · rw [AddSubmonoid.closure_le]
    intro x hx
    rcases Finset.mem_union.1 (Finset.mem_coe.1 hx) with h | h
    · exact le_saturation M (hGenMem x h)
    · exact (Finset.mem_filter.1 h).2
  · rintro a ⟨n, hn, ha⟩
    rw [← hG, AddSubmonoid.mem_closure_finset] at ha
    obtain ⟨f, -, hf⟩ := ha
    have hfi : ∀ i, ∑ g ∈ G, (f g : ℤ) * g i = (n : ℤ) * a i := by
      intro i
      have := congrFun hf i
      simpa only [Finset.sum_apply, Pi.smul_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply] using this
    set b : Fin r → ℤ := a - ∑ g ∈ G, (f g / n) • g with hb
    have h2 : ∀ g, ((f g % n : ℕ) : ℤ) = (f g : ℤ) - n * ((f g / n : ℕ) : ℤ) := by
      intro g
      rw [eq_sub_iff_add_eq]
      exact_mod_cast Nat.mod_add_div (f g) n
    have hbi : ∀ i, (n : ℤ) * b i = ∑ g ∈ G, ((f g % n : ℕ) : ℤ) * g i := by
      intro i
      have h1 : b i = a i - ∑ g ∈ G, ((f g / n : ℕ) : ℤ) * g i := by
        simp only [hb, Pi.sub_apply, Finset.sum_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply]
      rw [h1, mul_sub, ← hfi i, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro g _
      rw [h2]; ring
    have hnb : n • b = ∑ g ∈ G, (f g % n) • g := by
      funext i
      simp only [Pi.smul_apply, nsmul_eq_mul, Finset.sum_apply]
      exact hbi i
    have hbM : b ∈ saturation M := ⟨n, hn, by rw [hnb]; exact sum_mem fun g hg => nsmul_mem (hGenMem g hg) _⟩
    have hbox : b ∈ box := by
      rw [Fintype.mem_piFinset]
      intro i
      rw [Finset.mem_Icc, ← abs_le]
      have hle : (n : ℤ) * |b i| ≤ (n : ℤ) * B := by
        calc (n : ℤ) * |b i| = |(n : ℤ) * b i| := by rw [abs_mul, Nat.abs_cast]
        _ = |∑ g ∈ G, ((f g % n : ℕ) : ℤ) * g i| := by rw [hbi]
        _ ≤ ∑ g ∈ G, |((f g % n : ℕ) : ℤ) * g i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ g ∈ G, (n : ℤ) * |g i| := by
            apply Finset.sum_le_sum
            intro g _
            rw [abs_mul, Nat.abs_cast]
            apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
            exact_mod_cast (Nat.mod_lt _ hn).le
        _ = (n : ℤ) * ∑ g ∈ G, |g i| := by rw [Finset.mul_sum]
        _ ≤ (n : ℤ) * B := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            apply Finset.sum_le_sum
            intro g _
            exact Finset.single_le_sum (f := fun j => |g j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
      exact le_of_mul_le_mul_left hle (by exact_mod_cast hn)
    have hab : a = ∑ g ∈ G, (f g / n) • g + b := by rw [hb]; abel
    rw [hab]
    refine add_mem (sum_mem fun g hg => nsmul_mem (AddSubmonoid.subset_closure ?_) _)
      (AddSubmonoid.subset_closure ?_)
    · exact Finset.mem_coe.2 (Finset.mem_union_left _ hg)
    · exact Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hbox, hbM⟩))

end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem laurentMonomial_add {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) : laurentMonomial e (a + b) = laurentMonomial e a * laurentMonomial e b := by
  unfold laurentMonomial
  rw [← Units.val_mul, ← Finset.prod_mul_distrib]
  congr 2; funext i; rw [Pi.add_apply, zpow_add]

theorem laurentMonomial_zero {r : ℕ} (e : Fin r → Kˣ) : laurentMonomial e 0 = 1 := by
  unfold laurentMonomial; simp

theorem laurentMonomial_ne_zero {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) : laurentMonomial e a ≠ 0 := by
  unfold laurentMonomial; exact Units.ne_zero _

theorem laurentMonomial_nsmul {r : ℕ} (e : Fin r → Kˣ) (n : ℕ) (a : Fin r → ℤ) : laurentMonomial e (n • a) = laurentMonomial e a ^ n := by
  induction n with
  | zero => rw [zero_smul, pow_zero]; exact laurentMonomial_zero e
  | succ n ih => rw [succ_nsmul, laurentMonomial_add, ih, pow_succ]

theorem laurentMonomial_neg {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) : laurentMonomial e (-a) = (laurentMonomial e a)⁻¹ := by
  have h := laurentMonomial_add e (-a) a
  rw [neg_add_cancel, laurentMonomial_zero] at h
  exact eq_inv_of_mul_eq_one_left h.symm

theorem laurentMonomial_sub {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) : laurentMonomial e (a - b) = laurentMonomial e a / laurentMonomial e b := by
  rw [sub_eq_add_neg, laurentMonomial_add, laurentMonomial_neg, div_eq_mul_inv]

def monomialExponentSubmonoid {r : ℕ} (e : Fin r → Kˣ) (D : Subalgebra k K) : AddSubmonoid (Fin r → ℤ) where
  carrier := {a | laurentMonomial e a ∈ D}
  zero_mem' := by show laurentMonomial e 0 ∈ D; rw [laurentMonomial_zero]; exact D.one_mem
  add_mem' := by
    intro a b ha hb
    show laurentMonomial e (a + b) ∈ D
    rw [laurentMonomial_add]; exact D.mul_mem ha hb

theorem mem_monomialExponentSubmonoid {r : ℕ} {e : Fin r → Kˣ} {D : Subalgebra k K} {a : Fin r → ℤ} :
    a ∈ monomialExponentSubmonoid e D ↔ laurentMonomial e a ∈ D := Iff.rfl

theorem isIntegral_of_mem (D : Subalgebra k K) {x : K} (hx : x ∈ D) : IsIntegral D x :=
  isIntegral_algebraMap (R := D) (A := K) (x := (⟨x, hx⟩ : D))

theorem isIntegral_laurentMonomial_of_mem_saturation {r : ℕ} {D : Subalgebra k K} {e : Fin r → Kˣ} {M : AddSubmonoid (Fin r → ℤ)}
    (hM : M ≤ monomialExponentSubmonoid e D) {a : Fin r → ℤ} (ha : a ∈ saturation M) : IsIntegral D (laurentMonomial e a) := by
  obtain ⟨n, hn, hna⟩ := ha
  have h1 : IsIntegral D (laurentMonomial e a ^ n) := by
    rw [← laurentMonomial_nsmul]; exact isIntegral_of_mem D (hM hna)
  exact IsIntegral.of_pow hn h1

theorem le_normalize (D : Subalgebra k K) : D ≤ Desingularization.LogRegularModels.normalization D :=
  fun _ hx => Algebra.subset_adjoin (isIntegral_of_mem D hx)

theorem spanIn_subset (R : Subalgebra k K) {X : Set K} (hX : X ⊆ R) : Desingularization.LogRegularModels.spanIn R X ⊆ R := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact hX hx
  | zero => exact R.zero_mem
  | add x y _ _ hx hy => exact R.add_mem hx hy
  | smul a x _ hx => rw [Subalgebra.smul_def]; exact R.mul_mem a.2 hx

theorem spanIn_idem (R : Subalgebra k K) (X : Set K) : Desingularization.LogRegularModels.spanIn R (Desingularization.LogRegularModels.spanIn R X) = Desingularization.LogRegularModels.spanIn R X := by
  unfold Desingularization.LogRegularModels.spanIn; rw [Submodule.span_eq]

theorem mem_spanIn_singleton {R : Subalgebra k K} {m x : K} : x ∈ Desingularization.LogRegularModels.spanIn R {m} ↔ ∃ r ∈ R, x = r * m := by
  unfold Desingularization.LogRegularModels.spanIn
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩; exact ⟨a, a.2, rfl⟩
  · rintro ⟨r, hr, rfl⟩; exact ⟨⟨r, hr⟩, rfl⟩

theorem le_of_mem_spec (hB : SubalgebraSpectrumProperties k) {A R : Subalgebra k K} (h : R ∈ Desingularization.LogRegularModels.spec A) : A ≤ R := (hB.spec_iff.1 h).2.1

def logCoordOfRadicalEq {R : Subalgebra k K} {πR πR' : Set K} (C : Desingularization.LogRegularModels.LogCoordinates R πR) (h : Desingularization.LogRegularModels.radical R πR = Desingularization.LogRegularModels.radical R πR') :
    Desingularization.LogRegularModels.LogCoordinates R πR' :=
  { C with bdry := (by obtain ⟨a, ha, h1, h2⟩ := C.bdry; exact ⟨a, ha, h1, h.symm.trans h2⟩) }

end
end Desingularization.SemistableReduction.BallFamilies.CubeGoodOfGood
