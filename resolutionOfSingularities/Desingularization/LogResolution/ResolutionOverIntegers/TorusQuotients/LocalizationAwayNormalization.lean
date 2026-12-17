import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Mathlib.RingTheory.Polynomial.ScaleRoots
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BallSupNorm
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Polynomial
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem isIntegral_of_mem_normalization {C : Subalgebra k K} {x : K} (hx : x ∈ normalization C) : IsIntegral C x := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact hx
  | algebraMap r => exact isIntegral_algebraMap (R := C) (x := algebraMap k C r)
  | add x y _ _ a b => exact a.add b
  | mul x y _ _ a b => exact a.mul b

theorem normalization_le_of_isIntegral_mem {C T : Subalgebra k K} (h : C ≤ T) (hT : ∀ x : K, IsIntegral T x → x ∈ T) :
    normalization C ≤ T := by
  apply Algebra.adjoin_le
  rintro x ⟨q, hm, hq⟩
  apply hT
  exact ⟨q.map (Subalgebra.inclusion h).toRingHom, hm.map _, by rw [Polynomial.eval₂_map]; exact hq⟩

theorem mul_pow_mem_of_le {R₁ : Subalgebra k K} {j c : K} (hj : j ∈ R₁) {m m' : ℕ} (hm : m ≤ m')
    (h : c * j ^ m ∈ R₁) : c * j ^ m' ∈ R₁ := by
  have : c * j ^ m' = c * j ^ m * j ^ (m' - m) := by
    rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hm]
  rw [this]; exact mul_mem h (pow_mem hj _)

theorem exists_mul_pow_mem_of_isIntegral {R₁ C : Subalgebra k K} (hN : ∀ x : K, IsIntegral R₁ x → x ∈ R₁) (hRC : R₁ ≤ C)
    {j : K} (hj : j ∈ R₁) (hC : ∀ c ∈ C, ∃ m : ℕ, c * j ^ m ∈ R₁) {y : K} (hy : IsIntegral C y) :
    ∃ m : ℕ, y * j ^ m ∈ R₁ := by
  classical
  obtain ⟨q, hq, hqy⟩ := hy
  choose mm hmm using fun i => hC (q.coeff i : K) (q.coeff i).2
  set d := q.natDegree
  set M := ∑ i ∈ Finset.range (d + 1), mm i with hMdef
  have hM : ∀ i, i ≤ d → mm i ≤ M := fun i hi =>
    Finset.single_le_sum (f := mm) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
  set s : C := ⟨j ^ M, hRC (pow_mem hj M)⟩ with hs
  set q' := scaleRoots q s with hq'
  have hq'm : q'.Monic := (monic_scaleRoots_iff s).2 hq
  have hev : eval₂ (algebraMap C K) (algebraMap C K s * y) q' = 0 := by
    rw [hq', scaleRoots_eval₂_mul, hqy, mul_zero]
  set incl : R₁ →+* C := (Subalgebra.inclusion hRC).toRingHom with hincl
  have hlift : q' ∈ lifts incl := by
    rw [lifts_iff_coeff_lifts]
    intro i
    rw [hq', coeff_scaleRoots]
    have hv : ((q.coeff i * s ^ (d - i) : C) : K) ∈ R₁ := by
      rcases lt_trichotomy i d with hi | hi | hi
      · have h1 : M ≤ M * (d - i) := Nat.le_mul_of_pos_right M (Nat.sub_pos_of_lt hi)
        have : ((q.coeff i * s ^ (d - i) : C) : K) = (q.coeff i : K) * j ^ (M * (d - i)) := by
          simp [hs, pow_mul]
        rw [this]; exact mul_pow_mem_of_le hj (le_trans (hM i hi.le) h1) (hmm i)
      · subst hi
        have h1 : q.coeff d = 1 := hq
        simp [h1]
      · have : q.coeff i = 0 := coeff_eq_zero_of_natDegree_lt hi
        simp [this]
    exact ⟨⟨_, hv⟩, Subtype.ext rfl⟩
  obtain ⟨q'', hmap, -, hmon⟩ := lifts_and_natDegree_eq_and_monic hlift hq'm
  refine ⟨M, hN _ ⟨q'', hmon, ?_⟩⟩
  have hc : (algebraMap C K).comp incl = algebraMap R₁ K := by ext; rfl
  rw [← hc, ← Polynomial.eval₂_map, hmap, mul_comm]
  exact hev

def localizationAway (R₁ : Subalgebra k K) {j : K} (hj : j ∈ R₁) : Subalgebra k K where
  carrier := {x | ∃ m : ℕ, x * j ^ m ∈ R₁}
  mul_mem' := by
    rintro x y ⟨m, hm⟩ ⟨m', hm'⟩
    refine ⟨m + m', ?_⟩
    rw [pow_add, show x * y * (j ^ m * j ^ m') = (x * j ^ m) * (y * j ^ m') by ring]
    exact mul_mem hm hm'
  add_mem' := by
    rintro x y ⟨m, hm⟩ ⟨m', hm'⟩
    exact ⟨m + m', by
      rw [pow_add, show (x + y) * (j ^ m * j ^ m') = (x * j ^ m) * j ^ m' + (y * j ^ m') * j ^ m by ring]
      exact add_mem (mul_mem hm (pow_mem hj _)) (mul_mem hm' (pow_mem hj _))⟩
  algebraMap_mem' := fun c => ⟨0, by rw [pow_zero, mul_one]; exact R₁.algebraMap_mem c⟩

theorem le_localizationAway (R₁ : Subalgebra k K) {j : K} (hj : j ∈ R₁) : R₁ ≤ localizationAway R₁ hj :=
  fun x hx => ⟨0, by rw [pow_zero, mul_one]; exact hx⟩

theorem mem_localizationAway_of_isIntegral {R₁ : Subalgebra k K} (hN : ∀ x : K, IsIntegral R₁ x → x ∈ R₁) {j : K} (hj : j ∈ R₁) :
    ∀ x : K, IsIntegral (localizationAway R₁ hj) x → x ∈ localizationAway R₁ hj := fun _ hx =>
  exists_mul_pow_mem_of_isIntegral hN (le_localizationAway R₁ hj) hj (fun _ hc => hc) hx

theorem exists_mul_pow_mem_of_mem_normalization_adjoin_div {R₁ : Subalgebra k K} (hN : ∀ x : K, IsIntegral R₁ x → x ∈ R₁) {j : K} (hj : j ∈ R₁)
    (hj0 : j ≠ 0) {I : Set K} (hI : I ⊆ R₁) {x : K}
    (hx : x ∈ normalization (Algebra.adjoin k ((R₁ : Set K) ∪ (fun f => f / j) '' I))) :
    ∃ m : ℕ, x * j ^ m ∈ R₁ := by
  refine normalization_le_of_isIntegral_mem ?_ (mem_localizationAway_of_isIntegral hN hj) hx
  refine Algebra.adjoin_le ?_
  rintro y (hy | ⟨g, hg, rfl⟩)
  · exact le_localizationAway R₁ hj hy
  · exact ⟨1, by rw [pow_one, div_mul_cancel₀ _ hj0]; exact hI hg⟩
end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {R₁ : Subalgebra k K} {L : Type u} [Field L] [Algebra R₁ L]

theorem isIntegral_symm_of_mem_normalization_adjoin_div (e : L ≃ₐ[R₁] K) {m : ℕ} (f : Fin (m + 1) → R₁) {S : Set K}
    (hS : ∀ s ∈ S, ∃ i, (f i : K) = s) {x : K}
    (hx : x ∈ normalization (Algebra.adjoin k ((R₁ : Set K) ∪
      (fun g => g / (f 0 : K)) '' (Submodule.span R₁ S : Set K)))) :
    IsIntegral (Algebra.adjoin R₁ (Set.range fun i => algebraMap R₁ L (f i) / algebraMap R₁ L (f 0)))
      (e.symm x) := by
  set D := Algebra.adjoin R₁ (Set.range fun i => algebraMap R₁ L (f i) / algebraMap R₁ L (f 0)) with hD
  have hcomm : ∀ r : R₁, e.symm (r : K) = algebraMap R₁ L r := fun r => e.symm.commutes r
  have hspan : ∀ g ∈ Submodule.span R₁ S, e.symm (g / (f 0 : K)) ∈ D := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem s hs =>
      obtain ⟨i, rfl⟩ := hS s hs
      rw [map_div₀, hcomm, hcomm]; exact Algebra.subset_adjoin ⟨i, rfl⟩
    | zero => rw [zero_div, map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [add_div, map_add]; exact add_mem hx hy
    | smul a x _ hx =>
      rw [Algebra.smul_def, mul_div_assoc, map_mul]
      exact mul_mem (by rw [show algebraMap R₁ K a = (a : K) from rfl, hcomm]; exact Subalgebra.algebraMap_mem _ a) hx
  set B := Algebra.adjoin k ((R₁ : Set K) ∪ (fun g => g / (f 0 : K)) '' (Submodule.span R₁ S : Set K)) with hBdef
  have hB : ∀ b ∈ B, e.symm b ∈ D := by
    intro b hb
    induction hb using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with hx | ⟨g, hg, rfl⟩
      · have := hcomm ⟨x, hx⟩
        simp only at this
        rw [this]; exact Subalgebra.algebraMap_mem _ _
      · exact hspan g hg
    | algebraMap c =>
      have : algebraMap k K c = ((algebraMap k R₁ c : R₁) : K) := rfl
      rw [this, hcomm]; exact Subalgebra.algebraMap_mem _ _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  obtain ⟨q, hm, hq⟩ := isIntegral_of_mem_normalization hx
  let φ : B →+* D := (e.symm.toRingHom.comp (algebraMap B K)).codRestrict D (fun b => hB b b.2)
  refine ⟨q.map φ, hm.map φ, ?_⟩
  have hc : (algebraMap D L).comp φ = e.symm.toRingHom.comp (algebraMap B K) := by ext; rfl
  rw [Polynomial.eval₂_map, hc]
  have := Polynomial.hom_eval₂ q (algebraMap B K) e.symm.toRingHom x
  rw [hq, map_zero] at this
  exact this.symm
end
end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BallSupNorm
