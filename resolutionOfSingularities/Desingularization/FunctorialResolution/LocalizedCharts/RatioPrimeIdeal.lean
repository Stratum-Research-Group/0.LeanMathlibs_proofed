import Desingularization.FunctorialResolution.ChainConstruction.Definitions
import Desingularization.FunctorialResolution.LocalizedCharts.AdjoinRatios
import Desingularization.FunctorialResolution.NormalizedBlowupCharts.NonZeroDivisorGenerators
universe u

namespace Desingularization.FunctorialResolution.LocalizedCharts

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.ChainConstruction Desingularization.FunctorialResolution.NormalizedBlowupCharts

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

lemma isUnit_of_mem_nonZeroDivisors [IsLocalization (nonZeroDivisors A) K] {x : K} (hx : x ∈ nonZeroDivisors K) : IsUnit x := by
  obtain ⟨⟨a, s⟩, hxa⟩ := IsLocalization.mk'_surjective (M := nonZeroDivisors A) (S := K) x
  dsimp only at hxa
  subst hxa
  have ha : a ∈ nonZeroDivisors A := by
    rw [mem_nonZeroDivisors_iff_right]
    intro b hb
    have h1 : (algebraMap A K b * algebraMap A K (s : A)) * IsLocalization.mk' K a s = 0 := by
      rw [mul_assoc, IsLocalization.mk'_spec', ← map_mul, hb, map_zero]
    have h2 := (mem_nonZeroDivisors_iff_right.mp hx) _ h1
    rw [← map_mul, IsLocalization.to_map_eq_zero_iff K le_rfl] at h2
    exact (mem_nonZeroDivisors_iff_right.mp s.2) b h2
  exact IsUnit.of_mul_eq_one (IsLocalization.mk' K (s : A) ⟨a, ha⟩)
    (IsLocalization.mk'_mul_mk'_eq_one ⟨a, ha⟩ s)

section

variable [IsLocalization (nonZeroDivisors A) K]

lemma toFraction_algebraMap (x : A) (hx : x ∈ nonZeroDivisors A) (z : K) :
    _root_.Desingularization.FunctorialResolution.ChainConstruction.awayToFraction x hx (algebraMap K (Localization.Away (algebraMap A K x)) z) = z := by
  unfold awayToFraction
  exact IsLocalization.Away.lift_eq _ _ z

lemma toFraction_invSelf (x : A) (hx : x ∈ nonZeroDivisors A) :
    _root_.Desingularization.FunctorialResolution.ChainConstruction.awayToFraction x hx (IsLocalization.Away.invSelf (algebraMap A K x)) = Ring.inverse (algebraMap A K x) := by
  have h2 := toFraction_algebraMap (K := K) x hx (algebraMap A K x)
  have h : _root_.Desingularization.FunctorialResolution.ChainConstruction.awayToFraction x hx
      (IsLocalization.Away.invSelf (algebraMap A K x)) * algebraMap A K x = 1 := by
    conv_lhs => arg 2; rw [← h2]
    rw [← map_mul, mul_comm, IsLocalization.Away.mul_invSelf, map_one]
  exact (ring_inverse_eq_of_mul_eq_one h).symm

lemma toFraction_mem_chart {mc : ℕ} (cc : Fin mc → A) {𝔟 : Ideal A} (h𝔟 : Ideal.span (Set.range cc) = 𝔟) (x : A)
    (hx : x ∈ nonZeroDivisors A) (y : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) 𝔟 x) :
    _root_.Desingularization.FunctorialResolution.ChainConstruction.awayToFraction x hx (y : Localization.Away (algebraMap A K x)) ∈ centerChart (K := K) cc x := by
  classical
  let ψA : Localization.Away (algebraMap A K x) →ₐ[A] K :=
    { toRingHom := _root_.Desingularization.FunctorialResolution.ChainConstruction.awayToFraction x hx
      commutes' := fun a => by
        rw [IsScalarTower.algebraMap_apply A K (Localization.Away (algebraMap A K x))]
        exact toFraction_algebraMap x hx _ }
  have hgen : ∀ g ∈ 𝔟, algebraMap A K g * Ring.inverse (algebraMap A K x) ∈
      (Algebra.adjoin A (Set.range (algebraMap A K) ∪
        (fun n => n * Ring.inverse (algebraMap A K x)) '' Set.range (algebraMap A K ∘ cc)) : Subalgebra A K) := by
    intro g hg
    rw [← h𝔟] at hg
    induction hg using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨i, rfl⟩ := hv
      exact Algebra.subset_adjoin (Or.inr ⟨algebraMap A K (cc i), ⟨i, rfl⟩, rfl⟩)
    | zero => rw [map_zero, zero_mul]; exact Subalgebra.zero_mem _
    | add v w _ _ hv hw => rw [map_add, add_mul]; exact Subalgebra.add_mem _ hv hw
    | smul a v _ hv =>
      rw [smul_eq_mul, map_mul, mul_assoc]
      exact Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inl ⟨a, rfl⟩)) hv
  have hle : Algebra.adjoin A {x_1 | ∃ g ∈ 𝔟, x_1 =
      algebraMap A (Localization.Away (algebraMap A K x)) g * IsLocalization.Away.invSelf (algebraMap A K x)} ≤
      (Algebra.adjoin A (Set.range (algebraMap A K) ∪
        (fun n => n * Ring.inverse (algebraMap A K x)) '' Set.range (algebraMap A K ∘ cc)) : Subalgebra A K).comap ψA := by
    apply Algebra.adjoin_le
    rintro s ⟨g, hg, rfl⟩
    rw [SetLike.mem_coe, Subalgebra.mem_comap]
    rw [map_mul, AlgHom.commutes]
    have hi : ψA (IsLocalization.Away.invSelf (algebraMap A K x)) = Ring.inverse (algebraMap A K x) :=
      toFraction_invSelf x hx
    rw [hi]
    exact hgen g hg
  have hy := y.2
  unfold Rees.normalizedBlowupChart at hy
  rw [Subalgebra.mem_restrictScalars, mem_integralClosure_iff] at hy
  unfold centerChart normalizedBlowupSubalgebra
  rw [Subalgebra.mem_restrictScalars, mem_integralClosure_iff]
  exact IsIntegral.map_of_comp_eq
    ((ψA.toRingHom.comp (algebraMap _ (Localization.Away (algebraMap A K x)))).codRestrict _
      (fun b => hle b.2)) ψA.toRingHom (RingHom.ext fun _ => rfl) hy

end

lemma intOver_of_mem (I : Ideal A) {c : A} (hc : c ∈ I) : IsIntegralOverIdeal (K := K) I (algebraMap A K c) := by
  classical
  refine ⟨0, fun i => if i = 1 then -c else 0, ?_, ?_⟩
  · intro i
    dsimp only
    split_ifs with h
    · subst h
      rw [pow_one]
      exact I.neg_mem hc
    · exact Ideal.zero_mem _
  · simp

lemma algebraMap_mem_firstReesDegree {Q : BigradedData A K} {𝔠 IS : Ideal A} (hR : IsReesData Q 𝔠 IS) {c : A} (hc : c ∈ 𝔠) :
    algebraMap A K c ∈ Q.piece (0 + 1, 0) := by
  have h : (algebraMap A K c ∈ (Q.piece (0 + 1, 0) : Set K)) := by
    rw [hR.2 (0 + 1, 0)]
    exact intOver_of_mem _ (by simpa using hc)
  exact h

lemma algebraMap_mem_secondReesDegree {Q : BigradedData A K} {𝔠 IS : Ideal A} (hR : IsReesData Q 𝔠 IS) {c : A} (hc : c ∈ 𝔠 * IS) :
    algebraMap A K c ∈ Q.piece (0, 0 + 1) := by
  have h : (algebraMap A K c ∈ (Q.piece (0, 0 + 1) : Set K)) := by
    rw [hR.2 (0, 0 + 1)]
    exact intOver_of_mem _ (by simpa using hc)
  exact h

lemma mem_ideal_of_mem_span {B : Subalgebra A K} {S : Set K} (P : Ideal K) (hS : S ⊆ P) {v : K}
    (hv : v ∈ Submodule.span B S) : v ∈ P := by
  have h := (Submodule.span_le (p := P.restrictScalars B)).mpr hS
  exact h hv

section

variable {T : Subalgebra A K} (P : Ideal T) (t : K)

def PowerMultipleInPrime (w : K) : Prop := ∃ (M : ℕ) (h : t ^ M * w ∈ T), (⟨_, h⟩ : T) ∈ P

variable {t}

lemma powerMultipleInPrime_add (ht : t ∈ T) {w₁ w₂ : K} (h₁ : PowerMultipleInPrime P t w₁) (h₂ : PowerMultipleInPrime P t w₂) : PowerMultipleInPrime P t (w₁ + w₂) := by
  obtain ⟨M₁, hM₁, hP₁⟩ := h₁
  obtain ⟨M₂, hM₂, hP₂⟩ := h₂
  have hmem : t ^ (M₁ + M₂) * (w₁ + w₂) ∈ T := by
    have e : t ^ (M₁ + M₂) * (w₁ + w₂) = t ^ M₂ * (t ^ M₁ * w₁) + t ^ M₁ * (t ^ M₂ * w₂) := by ring
    rw [e]
    exact T.add_mem (T.mul_mem (T.pow_mem ht _) hM₁) (T.mul_mem (T.pow_mem ht _) hM₂)
  refine ⟨M₁ + M₂, hmem, ?_⟩
  have e : (⟨_, hmem⟩ : T) = ⟨t, ht⟩ ^ M₂ * ⟨_, hM₁⟩ + ⟨t, ht⟩ ^ M₁ * ⟨_, hM₂⟩ := by
    apply Subtype.ext
    push_cast
    ring
  rw [e]
  exact P.add_mem (P.mul_mem_left _ hP₁) (P.mul_mem_left _ hP₂)

lemma powerMultipleInPrime_mul {b w : K} (hb : ∃ n : ℕ, t ^ n * b ∈ T) (hw : PowerMultipleInPrime P t w) : PowerMultipleInPrime P t (b * w) := by
  obtain ⟨n, hn⟩ := hb
  obtain ⟨M, hM, hP⟩ := hw
  have hmem : t ^ (n + M) * (b * w) ∈ T := by
    have e : t ^ (n + M) * (b * w) = (t ^ n * b) * (t ^ M * w) := by ring
    rw [e]
    exact T.mul_mem hn hM
  refine ⟨n + M, hmem, ?_⟩
  have e : (⟨_, hmem⟩ : T) = ⟨_, hn⟩ * ⟨_, hM⟩ := by
    apply Subtype.ext
    push_cast
    ring
  rw [e]
  exact P.mul_mem_left _ hP

lemma powerMultipleInPrime_zero : PowerMultipleInPrime P t 0 := by
  have h0 : t ^ 0 * (0 : K) ∈ T := by
    rw [mul_zero]
    exact T.zero_mem
  refine ⟨0, h0, ?_⟩
  have e : (⟨_, h0⟩ : T) = 0 := Subtype.ext (by simp)
  rw [e]
  exact P.zero_mem

lemma not_powerMultipleInPrime_one [P.IsPrime] (ht : t ∈ T) (htP : (⟨t, ht⟩ : T) ∉ P) : ¬ PowerMultipleInPrime P t 1 := by
  rintro ⟨M, hM, hP⟩
  have e : (⟨_, hM⟩ : T) = ⟨t, ht⟩ ^ M := Subtype.ext (by simp)
  rw [e] at hP
  exact htP (Ideal.IsPrime.mem_of_pow_mem ‹_› M hP)

end

section

variable {C : Type u} [CommRing C] {T : Subalgebra A K} (P : Ideal T) {t : K}

def ratioPrimeIdeal (φ : C →+* K) (I₀ : Ideal C) (ht : t ∈ T) (g₁ : K) (hφ : ∀ a, ∃ n : ℕ, t ^ n * φ a ∈ T) : Ideal C where
  carrier := {y | y ∈ I₀ ∧ PowerMultipleInPrime P t (φ y * Ring.inverse g₁)}
  add_mem' {a b} ha hb := ⟨I₀.add_mem ha.1 hb.1, by rw [map_add, add_mul]; exact powerMultipleInPrime_add P ht ha.2 hb.2⟩
  zero_mem' := ⟨I₀.zero_mem, by rw [map_zero, zero_mul]; exact powerMultipleInPrime_zero P⟩
  smul_mem' a y hy := ⟨I₀.mul_mem_left a hy.1, by
    rw [smul_eq_mul, map_mul, mul_assoc]; exact powerMultipleInPrime_mul P (hφ a) hy.2⟩

lemma mem_ratioPrimeIdeal_iff (φ : C →+* K) (I₀ : Ideal C) (ht : t ∈ T) (g₁ : K) (hφ : ∀ a, ∃ n : ℕ, t ^ n * φ a ∈ T) (y : C) :
    y ∈ ratioPrimeIdeal P φ I₀ ht g₁ hφ ↔ y ∈ I₀ ∧ PowerMultipleInPrime P t (φ y * Ring.inverse g₁) := by
  exact Iff.rfl

lemma not_le_ratioPrimeIdeal [P.IsPrime] (φ : C →+* K) (I₀ : Ideal C) (ht : t ∈ T) (htP : (⟨t, ht⟩ : T) ∉ P) {g₁ : K}
    (hg₁ : IsUnit g₁) (hφ : ∀ a, ∃ n : ℕ, t ^ n * φ a ∈ T) {B : Subalgebra A K}
    (hB : ∀ b ∈ B, ∃ n : ℕ, t ^ n * b ∈ T) (hS : g₁ ∈ Submodule.span B (φ '' (I₀ : Set C))) :
    ¬ I₀ ≤ ratioPrimeIdeal P φ I₀ ht g₁ hφ := by
  intro hle
  have key : ∀ v ∈ Submodule.span B (φ '' (I₀ : Set C)),
      PowerMultipleInPrime P t (v * Ring.inverse g₁) := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨y, hy, rfl⟩ := hv
      exact ((mem_ratioPrimeIdeal_iff P φ I₀ ht g₁ hφ y).mp (hle hy)).2
    | zero => rw [zero_mul]; exact powerMultipleInPrime_zero P
    | add v w _ _ hv hw => rw [add_mul]; exact powerMultipleInPrime_add P ht hv hw
    | smul b v _ hv =>
      rw [Subalgebra.smul_def, smul_eq_mul, mul_assoc]
      exact powerMultipleInPrime_mul P (hB b b.2) hv
  have h1 := key g₁ hS
  rw [Ring.mul_inverse_cancel g₁ hg₁] at h1
  exact not_powerMultipleInPrime_one P ht htP h1

lemma not_le_comap_minimalPrimes (φ : C →+* K) (I₀ : Ideal C) {g₁ : K} (hg₁ : g₁ ∈ nonZeroDivisors K) {B : Subalgebra A K}
    (hS : g₁ ∈ Submodule.span B (φ '' (I₀ : Set C))) : ∀ Q ∈ minimalPrimes K, ¬ I₀ ≤ Q.comap φ := by
  intro Q hQ hle
  have hg : g₁ ∈ Q := mem_ideal_of_mem_span (B := B) Q (by
    rintro _ ⟨y, hy, rfl⟩
    exact hle hy) hS
  exact notMem_nonZeroDivisors_of_mem_mem_minimalPrimes hg hQ hg₁

omit [Algebra A K] in
lemma exists_mem_avoiding_nonZeroDivisor [IsNoetherianRing K] [IsReduced K] (φ : C →+* K) (I₀ Bad : Ideal C) (hBad : ¬ I₀ ≤ Bad)
    (hQ : ∀ Q ∈ minimalPrimes K, ¬ I₀ ≤ Q.comap φ) : ∃ g ∈ I₀, g ∉ Bad ∧ φ g ∈ nonZeroDivisors K := by
  classical
  have hfin := minimalPrimes.finite_of_isNoetherianRing K
  let f : Option (Ideal K) → Ideal C := fun o => o.elim Bad (fun Q => Q.comap φ)
  let s : Finset (Option (Ideal K)) := hfin.toFinset.image some
  have hp : ∀ i ∈ s, (f i).IsPrime := by
    intro i hi
    obtain ⟨Q, hQm, rfl⟩ := Finset.mem_image.mp hi
    rw [Set.Finite.mem_toFinset] at hQm
    haveI : Q.IsPrime := hQm.1.1
    exact Ideal.comap_isPrime φ Q
  by_contra hcon
  push Not at hcon
  have hsub : (I₀ : Set C) ⊆ ↑(f none) ∪ ↑(f none) ∪ ⋃ i ∈ (↑s : Set (Option (Ideal K))), ↑(f i) := by
    intro g hg
    by_cases hb : g ∈ Bad
    · exact Or.inl (Or.inl hb)
    · right
      have hex : ∃ Q ∈ minimalPrimes K, φ g ∈ Q := by
        by_contra h
        push Not at h
        exact hcon g hg hb (mem_nonZeroDivisors_of_notMem_minimalPrimes _ h)
      obtain ⟨Q, hQm, hgQ⟩ := hex
      have hs : some Q ∈ (↑s : Set (Option (Ideal K))) := by
        simp only [s, Finset.coe_image, Set.Finite.coe_toFinset]
        exact ⟨Q, hQm, rfl⟩
      exact Set.mem_biUnion hs hgQ
  rcases (Ideal.subset_union_prime' (a := none) (b := none) hp).mp hsub with h | h | ⟨i, hi, h⟩
  · exact hBad h
  · exact hBad h
  · obtain ⟨Q, hQm, rfl⟩ := Finset.mem_image.mp hi
    rw [Set.Finite.mem_toFinset] at hQm
    exact hQ Q hQm h

end

end Desingularization.FunctorialResolution.LocalizedCharts
