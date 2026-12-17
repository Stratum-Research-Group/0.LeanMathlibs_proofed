import Mathlib.RingTheory.Localization.LocalizationLocalization
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.RegularLocalRing.Defs
universe u

namespace Desingularization.FunctorialResolution.ChainConstruction.SubalgebraLocalization

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

theorem isUnit_of_mem_nonZeroDivisors [IsLocalization (nonZeroDivisors A) K] {x : K} (hx : x ∈ nonZeroDivisors K) : IsUnit x := by
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors A) x
  have ha : a ∈ nonZeroDivisors A := by
    rw [mem_nonZeroDivisors_iff_right] at hx ⊢
    intro b hb
    have h0 : algebraMap A K b * IsLocalization.mk' K a s = 0 := by
      rw [← IsLocalization.mk'_one (M := nonZeroDivisors A) K b, ← IsLocalization.mk'_mul, one_mul, hb,
        IsLocalization.mk'_zero]
    exact (IsLocalization.to_map_eq_zero_iff K le_rfl).1 (hx _ h0)
  have h1 : IsUnit (IsLocalization.mk' K a s * algebraMap A K s) := by
    rw [IsLocalization.mk'_spec]; exact IsLocalization.map_units K ⟨a, ha⟩
  exact isUnit_of_mul_isUnit_left h1

theorem adjoin_le_of_span (R : Subalgebra A K) (G₁ G₂ : Set K) (j : K)
    (h : G₁ ⊆ (Submodule.span R G₂ : Set K)) :
    Algebra.adjoin A ((R : Set K) ∪ (fun n => n * Ring.inverse j) '' G₁) ≤
      Algebra.adjoin A ((R : Set K) ∪ (fun n => n * Ring.inverse j) '' G₂) := by
  rw [Algebra.adjoin_le_iff]
  rintro x (hx | ⟨g, hg, rfl⟩)
  · exact Algebra.subset_adjoin (Or.inl hx)
  · have hs : g ∈ Submodule.span R G₂ := h hg
    clear hg
    induction hs using Submodule.span_induction with
    | mem x hx => exact Algebra.subset_adjoin (Or.inr ⟨x, hx, rfl⟩)
    | zero => simp
    | add x y _ _ hx hy =>
      simp only [SetLike.mem_coe] at hx hy ⊢
      rw [add_mul]; exact add_mem hx hy
    | smul r x _ hx =>
      simp only [SetLike.mem_coe] at hx ⊢
      rw [Subalgebra.smul_def, smul_eq_mul, mul_assoc]
      exact mul_mem (Algebra.subset_adjoin (Or.inl r.2)) hx

theorem adjoin_eq_of_span (R : Subalgebra A K) (G₁ G₂ : Set K) (j : K)
    (h : (Submodule.span R G₁ : Set K) = Submodule.span R G₂) :
    Algebra.adjoin A ((R : Set K) ∪ (fun n => n * Ring.inverse j) '' G₁) =
      Algebra.adjoin A ((R : Set K) ∪ (fun n => n * Ring.inverse j) '' G₂) :=
  le_antisymm (adjoin_le_of_span R G₁ G₂ j (h ▸ Submodule.subset_span))
    (adjoin_le_of_span R G₂ G₁ j (h.symm ▸ Submodule.subset_span))

section

variable (B : Subalgebra A K) {t : K} (ht : t ∈ B) (hu : IsUnit t)

theorem le_adjoin_inverse : B ≤ Algebra.adjoin A ((B : Set K) ∪ {Ring.inverse t}) := fun x hx =>
  Algebra.subset_adjoin (Or.inl hx)

include hu in
theorem pow_mul_inverse_pow (n : ℕ) : t ^ n * Ring.inverse t ^ n = 1 := by
  rw [← mul_pow, Ring.mul_inverse_cancel t hu, one_pow]

include ht hu in
theorem exists_eq_mul_inverse_pow {z : K} (hz : z ∈ Algebra.adjoin A ((B : Set K) ∪ {Ring.inverse t})) :
    ∃ b ∈ B, ∃ n : ℕ, z = b * Ring.inverse t ^ n := by
  induction hz using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | hx
    · exact ⟨x, hx, 0, by simp⟩
    · rw [Set.mem_singleton_iff.1 hx]; exact ⟨1, one_mem _, 1, by simp⟩
  | algebraMap r => exact ⟨_, B.algebraMap_mem r, 0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨b₁, hb₁, n₁, rfl⟩ := hx
    obtain ⟨b₂, hb₂, n₂, rfl⟩ := hy
    refine ⟨b₁ * t ^ n₂ + b₂ * t ^ n₁, add_mem (mul_mem hb₁ (pow_mem ht _)) (mul_mem hb₂ (pow_mem ht _)), n₁ + n₂, ?_⟩
    have e₁ := pow_mul_inverse_pow hu n₁
    have e₂ := pow_mul_inverse_pow hu n₂
    calc b₁ * Ring.inverse t ^ n₁ + b₂ * Ring.inverse t ^ n₂
        = b₁ * Ring.inverse t ^ n₁ * (t ^ n₂ * Ring.inverse t ^ n₂) +
            b₂ * Ring.inverse t ^ n₂ * (t ^ n₁ * Ring.inverse t ^ n₁) := by rw [e₁, e₂, mul_one, mul_one]
      _ = _ := by ring
  | mul x y _ _ hx hy =>
    obtain ⟨b₁, hb₁, n₁, rfl⟩ := hx
    obtain ⟨b₂, hb₂, n₂, rfl⟩ := hy
    exact ⟨b₁ * b₂, mul_mem hb₁ hb₂, n₁ + n₂, by ring⟩

include ht hu in
theorem isLocalization_adjoin_inverse :
    letI : Algebra B (Algebra.adjoin A ((B : Set K) ∪ {Ring.inverse t})) := (Subalgebra.inclusion (le_adjoin_inverse B)).toAlgebra
    IsLocalization (Submonoid.powers (⟨t, ht⟩ : B)) (Algebra.adjoin A ((B : Set K) ∪ {Ring.inverse t})) := by
  letI : Algebra B (Algebra.adjoin A ((B : Set K) ∪ {Ring.inverse t})) := (Subalgebra.inclusion (le_adjoin_inverse B)).toAlgebra
  have hinv : Ring.inverse t ∈ Algebra.adjoin A ((B : Set K) ∪ {Ring.inverse t}) :=
    Algebra.subset_adjoin (Or.inr rfl)
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨y, n, rfl⟩
    refine isUnit_iff_exists_inv.2 ⟨⟨Ring.inverse t ^ n, pow_mem hinv n⟩, Subtype.ext ?_⟩
    change (t ^ n) * Ring.inverse t ^ n = 1
    exact pow_mul_inverse_pow hu n
  · rintro ⟨z, hz⟩
    obtain ⟨b, hb, n, rfl⟩ := exists_eq_mul_inverse_pow B ht hu hz
    refine ⟨⟨⟨b, hb⟩, ⟨⟨t, ht⟩ ^ n, n, rfl⟩⟩, Subtype.ext ?_⟩
    change b * Ring.inverse t ^ n * t ^ n = b
    rw [mul_assoc, mul_comm (Ring.inverse t ^ n), pow_mul_inverse_pow hu n, mul_one]
  · intro x y hxy
    refine ⟨1, ?_⟩
    have h' : x = y := Subalgebra.inclusion_injective (le_adjoin_inverse B) hxy
    rw [h']

include ht hu in
theorem adjoin_inverse_integralClosure :
    Algebra.adjoin A (((integralClosure B K).restrictScalars A : Set K) ∪ {Ring.inverse t}) =
      (integralClosure (Algebra.adjoin A ((B : Set K) ∪ {Ring.inverse t})) K).restrictScalars A := by
  set B' := Algebra.adjoin A ((B : Set K) ∪ {Ring.inverse t}) with hB'
  letI : Algebra B B' := (Subalgebra.inclusion (le_adjoin_inverse B)).toAlgebra
  haveI : IsScalarTower B B' K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI := isLocalization_adjoin_inverse B ht hu
  have hinv : Ring.inverse t ∈ B' := Algebra.subset_adjoin (Or.inr rfl)
  apply le_antisymm
  · rw [Algebra.adjoin_le_iff]
    rintro x (hx | hx)
    · exact IsIntegral.tower_top (A := B') (hx : IsIntegral B x)
    · rw [Set.mem_singleton_iff.1 hx]
      exact (isIntegral_algebraMap : IsIntegral B' (algebraMap B' K ⟨Ring.inverse t, hinv⟩))
  · intro x hx
    obtain ⟨⟨m, n, rfl⟩, hm⟩ :=
      IsIntegral.exists_multiple_integral_of_isLocalization (Submonoid.powers (⟨t, ht⟩ : B)) x (hx : IsIntegral B' x)
    have hmx : (⟨⟨t, ht⟩ ^ n, n, rfl⟩ : Submonoid.powers (⟨t, ht⟩ : B)) • x = t ^ n * x := rfl
    rw [hmx] at hm
    have : x = (t ^ n * x) * Ring.inverse t ^ n := by
      rw [mul_comm (t ^ n), mul_assoc, pow_mul_inverse_pow hu n, mul_one]
    rw [this]
    refine mul_mem ?_ (pow_mem ?_ n)
    · exact Algebra.subset_adjoin (Or.inl hm)
    · exact Algebra.subset_adjoin (Or.inr (Set.mem_singleton _))

end

theorem adjoin_inverse_normalizedBlowup (X' : Subalgebra A K) (G : Set K) (g : K) {t : K} (ht : t ∈ X') (hu : IsUnit t) :
    Algebra.adjoin A (((integralClosure (Algebra.adjoin A ((X' : Set K) ∪ (fun n => n * Ring.inverse g) '' G)) K).restrictScalars A
        : Set K) ∪ {Ring.inverse t}) =
      (integralClosure (Algebra.adjoin A (((Algebra.adjoin A ((X' : Set K) ∪ {Ring.inverse t}) : Subalgebra A K) : Set K) ∪
        (fun n => n * Ring.inverse g) '' G)) K).restrictScalars A := by
  have htB : t ∈ Algebra.adjoin A ((X' : Set K) ∪ (fun n => n * Ring.inverse g) '' G) :=
    Algebra.subset_adjoin (Or.inl ht)
  rw [adjoin_inverse_integralClosure _ htB hu]
  have hE : Algebra.adjoin A (((Algebra.adjoin A ((X' : Set K) ∪ (fun n => n * Ring.inverse g) '' G)) : Set K) ∪
      {Ring.inverse t}) = Algebra.adjoin A (((Algebra.adjoin A ((X' : Set K) ∪ {Ring.inverse t}) : Subalgebra A K) : Set K) ∪
        (fun n => n * Ring.inverse g) '' G) := by
    apply le_antisymm
    · rw [Algebra.adjoin_le_iff]
      rintro x (hx | hx)
      · refine (Algebra.adjoin_le ?_ : Algebra.adjoin A _ ≤ _) hx
        rintro y (hy | hy)
        · exact Algebra.subset_adjoin (Or.inl (Algebra.subset_adjoin (Or.inl hy)))
        · exact Algebra.subset_adjoin (Or.inr hy)
      · exact Algebra.subset_adjoin (Or.inl (Algebra.subset_adjoin (Or.inr hx)))
    · rw [Algebra.adjoin_le_iff]
      rintro x (hx | hx)
      · refine (Algebra.adjoin_le ?_ : Algebra.adjoin A _ ≤ _) hx
        rintro y (hy | hy)
        · exact Algebra.subset_adjoin (Or.inl (Algebra.subset_adjoin (Or.inl hy)))
        · exact Algebra.subset_adjoin (Or.inr hy)
      · exact Algebra.subset_adjoin (Or.inl (Algebra.subset_adjoin (Or.inr hx)))
  rw [hE]

theorem exists_prime_adjoin_inverse_equiv (R : Subalgebra A K) {t : K} (ht : t ∈ R) (hu : IsUnit t) (P : Ideal R) [hP : P.IsPrime]
    (htP : (⟨t, ht⟩ : R) ∉ P) :
    ∃ (P' : Ideal (Algebra.adjoin A ((R : Set K) ∪ {Ring.inverse t}))) (_ : P'.IsPrime),
      (∀ x : R, x ∈ P → (⟨x, le_adjoin_inverse R x.2⟩ : Algebra.adjoin A ((R : Set K) ∪ {Ring.inverse t})) ∈ P') ∧
      Nonempty (Localization.AtPrime P ≃+* Localization.AtPrime P') := by
  set R' := Algebra.adjoin A ((R : Set K) ∪ {Ring.inverse t})
  letI : Algebra R R' := (Subalgebra.inclusion (le_adjoin_inverse R)).toAlgebra
  haveI := isLocalization_adjoin_inverse R ht hu
  have hd : Disjoint ((Submonoid.powers (⟨t, ht⟩ : R) : Submonoid R) : Set R) (P : Set R) := by
    rw [Set.disjoint_left]
    rintro _ ⟨n, rfl⟩ hn
    exact htP (hP.mem_of_pow_mem n hn)
  set P' := P.map (algebraMap R R')
  haveI hP' : P'.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers (⟨t, ht⟩ : R)) R' P hP hd
  have hc : P'.comap (algebraMap R R') = P :=
    IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers (⟨t, ht⟩ : R)) R' hP hd
  refine ⟨P', hP', fun x hx => Ideal.mem_map_of_mem _ hx, ?_⟩
  haveI : IsScalarTower R R' (Localization.AtPrime P') := IsScalarTower.of_algebraMap_eq' rfl
  have hL := IsLocalization.isLocalization_isLocalization_atPrime_isLocalization (Submonoid.powers (⟨t, ht⟩ : R))
    (Localization.AtPrime P') P'
  have key : ∀ (Q : Ideal R) [Q.IsPrime], Q = P → IsLocalization.AtPrime (Localization.AtPrime P') Q →
      Nonempty (Localization.AtPrime P ≃+* Localization.AtPrime P') := by
    intro Q _ hQ h
    obtain rfl := hQ
    exact ⟨(IsLocalization.algEquiv Q.primeCompl (Localization.AtPrime Q) (Localization.AtPrime P')).toRingEquiv⟩
  exact key _ hc hL

end Desingularization.FunctorialResolution.ChainConstruction.SubalgebraLocalization
