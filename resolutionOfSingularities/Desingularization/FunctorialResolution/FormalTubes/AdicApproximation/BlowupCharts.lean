import Desingularization.FunctorialResolution.FormalTubes.RegularityConditions
import Desingularization.FunctorialResolution.FormalTubes.RegularityModSquare.Transfer
universe u

open nonZeroDivisors IsLocalization.Away

namespace Desingularization.FunctorialResolution.FormalTubes.AdicApproximation

open Desingularization.FunctorialResolution.FormalTubes

def BijectiveModPower {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (t : A) (n : ℕ) : Prop :=
  (∀ y : B, ∃ a : A, y - φ a ∈ Ideal.span {φ t ^ n}) ∧
    ∀ a : A, φ a ∈ Ideal.span {φ t ^ n} → a ∈ Ideal.span {t ^ n}

section

variable {R : Type*} [CommRing R]

theorem generator_mem_blowupChart (J : Ideal R) (j : R) {a : R} (ha : a ∈ J) :
    algebraMap R (Localization.Away j) a * invSelf j ∈ blowupChart J j :=
  Algebra.subset_adjoin ⟨a, ha, rfl⟩

theorem pow_generator_mem_blowupChart (J : Ideal R) (j : R) (e : ℕ) {β : R} (hβ : β ∈ J ^ e) :
    algebraMap R (Localization.Away j) β * invSelf j ^ e ∈ blowupChart J j := by
  induction e generalizing β with
  | zero => simp only [pow_zero, mul_one]; exact Subalgebra.algebraMap_mem (blowupChart J j) β
  | succ e ih =>
    rw [pow_succ] at hβ
    refine Submodule.mul_induction_on hβ ?_ ?_
    · intro a ha b hb
      have : algebraMap R (Localization.Away j) (a * b) * invSelf j ^ (e + 1) =
          (algebraMap R _ a * invSelf j ^ e) * (algebraMap R _ b * invSelf j) := by
        rw [map_mul, pow_succ]; ring
      rw [this]; exact mul_mem (ih ha) (_root_.Desingularization.FunctorialResolution.FormalTubes.AdicApproximation.generator_mem_blowupChart J j hb)
    · intro x y hx hy; rw [map_add, add_mul]; exact add_mem hx hy

theorem pow_mul_invSelf_pow (j : R) (N : ℕ) :
    algebraMap R (Localization.Away j) j ^ N * invSelf j ^ N = 1 := by
  rw [← mul_pow, mul_invSelf, one_pow]

theorem exists_blowupChart_representation (J : Ideal R) {j : R} (hj : j ∈ J) {x : Localization.Away j} (hx : x ∈ blowupChart J j) :
    ∃ e : ℕ, ∃ β ∈ J ^ e, x = algebraMap R _ β * invSelf j ^ e := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx => obtain ⟨a, ha, rfl⟩ := hx; exact ⟨1, a, by simpa using ha, by simp⟩
  | algebraMap r => exact ⟨0, r, by simp, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨e₁, β₁, h₁, rfl⟩ := hx
    obtain ⟨e₂, β₂, h₂, rfl⟩ := hy
    refine ⟨e₁ + e₂, β₁ * j ^ e₂ + β₂ * j ^ e₁, ?_, ?_⟩
    · rw [pow_add]
      refine add_mem (Ideal.mul_mem_mul h₁ (Ideal.pow_mem_pow hj e₂)) ?_
      rw [mul_comm β₂]
      exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hj e₁) h₂
    · have P1 := pow_mul_invSelf_pow j e₁
      have P2 := pow_mul_invSelf_pow j e₂
      simp only [map_add, map_mul, map_pow]
      linear_combination (-(algebraMap R (Localization.Away j) β₁ * invSelf j ^ e₁)) * P2 +
        (-(algebraMap R (Localization.Away j) β₂ * invSelf j ^ e₂)) * P1
  | mul x y _ _ hx hy =>
    obtain ⟨e₁, β₁, h₁, rfl⟩ := hx
    obtain ⟨e₂, β₂, h₂, rfl⟩ := hy
    exact ⟨e₁ + e₂, β₁ * β₂, by rw [pow_add]; exact Ideal.mul_mem_mul h₁ h₂, by rw [map_mul]; ring⟩

theorem blowupChart_fg [IsNoetherianRing R] (J : Ideal R) (j : R) : (blowupChart J j).FG := by
  classical
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian J
  refine ⟨s.image (fun a => algebraMap R (Localization.Away j) a * invSelf j), ?_⟩
  apply le_antisymm
  · rw [Algebra.adjoin_le_iff]
    intro x hx
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx
    obtain ⟨a, ha, rfl⟩ := hx
    exact _root_.Desingularization.FunctorialResolution.FormalTubes.AdicApproximation.generator_mem_blowupChart J j (hs ▸ Submodule.subset_span ha)
  · rw [blowupChart, Algebra.adjoin_le_iff]
    rintro x ⟨a, ha, rfl⟩
    rw [← hs] at ha
    induction ha using Submodule.span_induction with
    | mem a ha => exact Algebra.subset_adjoin (by simp only [Finset.coe_image]; exact ⟨a, ha, rfl⟩)
    | zero => simp
    | add a b _ _ h1 h2 => rw [map_add, add_mul]; exact add_mem h1 h2
    | smul r a _ h =>
      rw [smul_eq_mul, map_mul, mul_assoc]
      exact mul_mem (Subalgebra.algebraMap_mem _ r) h

instance blowupChart_isNoetherianRing [IsNoetherianRing R] (J : Ideal R) (j : R) : IsNoetherianRing (blowupChart J j) :=
  isNoetherianRing_of_fg (blowupChart_fg J j)

theorem algebraMap_blowupChart_mem_nonZeroDivisors (J : Ideal R) (j : R) {t : R} (ht : t ∈ R⁰) :
    algebraMap R (blowupChart J j) t ∈ (blowupChart J j)⁰ := by
  refine mem_nonZeroDivisors_of_injective (f := (blowupChart J j).val) Subtype.val_injective ?_
  exact IsLocalization.nonZeroDivisors_le_comap (Submonoid.powers j) (Localization.Away j) ht

theorem blowupChart_map_mem {R' : Type*} [CommRing R'] {J : Ideal R} {j : R} {J' : Ideal R'} {j' : R'}
    (ψ : Localization.Away j →+* Localization.Away j') (f : R →+* R')
    (hψ : ∀ r, ψ (algebraMap R _ r) = algebraMap R' _ (f r))
    (hg : ∀ a ∈ J, ψ (algebraMap R _ a * invSelf j) ∈ blowupChart J' j') :
    ∀ x ∈ blowupChart J j, ψ x ∈ blowupChart J' j' := by
  intro x hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx => obtain ⟨a, ha, rfl⟩ := hx; exact hg a ha
  | algebraMap r => rw [hψ]; exact Subalgebra.algebraMap_mem _ _
  | add x y _ _ h1 h2 => rw [map_add]; exact add_mem h1 h2
  | mul x y _ _ h1 h2 => rw [map_mul]; exact mul_mem h1 h2

end

section

theorem exists_pow_torsion_bound {R : Type*} [CommRing R] [IsNoetherianRing R] (x : R) :
    ∃ k₀ : ℕ, ∀ (k : ℕ) (y : R), x ^ k * y = 0 → x ^ k₀ * y = 0 := by
  let F : ℕ →o Ideal R := ⟨fun k => LinearMap.ker (LinearMap.mulLeft R (x ^ k)), by
    intro a b hab y hy
    simp only [LinearMap.mem_ker, LinearMap.mulLeft_apply] at hy ⊢
    rw [← Nat.add_sub_cancel' hab, pow_add, mul_assoc, mul_left_comm, hy, mul_zero]⟩
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr (inferInstance : IsNoetherian R R) F
  refine ⟨n, fun k y hy => ?_⟩
  rcases le_total k n with h | h
  · rw [← Nat.add_sub_cancel' h, pow_add, mul_comm (x ^ k), mul_assoc, hy, mul_zero]
  · have : y ∈ F k := LinearMap.mem_ker.mpr (by simpa using hy)
    rw [← hn k h] at this
    simpa using LinearMap.mem_ker.mp this

theorem exists_geometric_sum (A : Type*) [CommRing A] (a c : A) (n : ℕ) : ∃ g : A, (1 - a * c) * g = 1 - a ^ n * c ^ n := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨g, hg⟩ := ih
    exact ⟨g + a ^ n * c ^ n, by linear_combination hg⟩

theorem mem_span_pow_of_mul_one_sub_mem {A : Type*} [CommRing A] (t z c : A) (n : ℕ)
    (h : c * (1 - t * z) ∈ Ideal.span {t ^ n}) : c ∈ Ideal.span {t ^ n} := by
  obtain ⟨g, hg⟩ := exists_geometric_sum A t z n
  have : c = c * (1 - t * z) * g + (c * z ^ n) * t ^ n := by linear_combination (-c) * hg
  rw [this]
  exact add_mem (Ideal.mul_mem_right _ _ h) (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))

theorem exists_approx_mod_pow {S S' : Type*} [CommRing S] [CommRing S'] (f : S →+* S') (t : S)
    (hs : ∀ (n : ℕ) (x : S'), ∃ s : S, x - f s ∈ Ideal.span {f t ^ n}) (I : Ideal S) (K : ℕ) :
    ∀ b ∈ I.map f, ∃ β ∈ I, ∃ ρ : S', b = f β + f t ^ K * ρ := by
  intro b hb
  rw [Ideal.map] at hb
  induction hb using Submodule.span_induction with
  | mem x hx => obtain ⟨a, ha, rfl⟩ := hx; exact ⟨a, ha, 0, by simp⟩
  | zero => exact ⟨0, I.zero_mem, 0, by simp⟩
  | add x y _ _ h1 h2 =>
    obtain ⟨β₁, hβ₁, ρ₁, rfl⟩ := h1
    obtain ⟨β₂, hβ₂, ρ₂, rfl⟩ := h2
    exact ⟨β₁ + β₂, add_mem hβ₁ hβ₂, ρ₁ + ρ₂, by rw [map_add]; ring⟩
  | smul a x _ h =>
    obtain ⟨β₁, hβ₁, ρ₁, hx⟩ := h
    obtain ⟨σ, hσ⟩ := hs K a
    obtain ⟨τ, hτ⟩ := Ideal.mem_span_singleton'.mp hσ
    refine ⟨σ * β₁, I.mul_mem_left _ hβ₁, τ * f β₁ + a * ρ₁, ?_⟩
    rw [smul_eq_mul, map_mul]
    linear_combination a * hx - f β₁ * hτ

theorem exists_prime_over_of_bijectiveModPower {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (t : A)
    (h : BijectiveModPower φ t 1) (Q : Ideal A) [Q.IsPrime] (htQ : t ∈ Q) :
    ∃ Q' : Ideal B, Q'.IsPrime ∧ φ t ∈ Q' ∧ Q'.comap φ = Q := by
  simp only [BijectiveModPower, pow_one] at h
  obtain ⟨hs, hi⟩ := h
  have c1 : (Ideal.span {φ t}).comap φ = Ideal.span {t} := by
    refine le_antisymm (fun r hr => hi r hr) ?_
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap]
    exact Ideal.mem_span_singleton_self _
  let e := Desingularization.FunctorialResolution.FormalTubes.RegularityModSquare.quotientEquivOfComap φ _ _ c1 hs
  have he : ∀ a, e (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (φ a) := fun a => rfl
  have hle : Ideal.span {t} ≤ Q := by rw [Ideal.span_le, Set.singleton_subset_iff]; exact htQ
  let P := Q.map (Ideal.Quotient.mk (Ideal.span {t}))
  have : P.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
    (by rw [Ideal.mk_ker]; exact hle)
  refine ⟨(P.comap e.symm.toRingHom).comap (Ideal.Quotient.mk _), inferInstance, ?_, ?_⟩
  · rw [Ideal.mem_comap, Ideal.mem_comap,
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _), map_zero]
    exact P.zero_mem
  · ext a
    rw [Ideal.mem_comap, Ideal.mem_comap, Ideal.mem_comap]
    have h2 : e.symm.toRingHom (Ideal.Quotient.mk (Ideal.span {φ t}) (φ a)) =
        Ideal.Quotient.mk _ a := by
      rw [← he]; exact e.symm_apply_apply _
    rw [h2]
    exact Ideal.mem_quotient_iff_mem hle

theorem isRegularLocalRing_iff_of_bijectiveModPower {A B : Type*} [CommRing A] [CommRing B] [IsNoetherianRing A] [IsNoetherianRing B]
    (φ : A →+* B) (t : A) (ht : t ∈ A⁰) (ht' : φ t ∈ B⁰) (h : ∀ n, BijectiveModPower φ t n)
    (Q : Ideal A) [Q.IsPrime] (Q' : Ideal B) [Q'.IsPrime] (hQ : Q = Q'.comap φ) (hQ' : φ t ∈ Q') :
    IsRegularLocalRing (Localization.AtPrime Q) ↔ IsRegularLocalRing (Localization.AtPrime Q') :=
  Desingularization.FunctorialResolution.FormalTubes.RegularityModSquare.isRegularLocalRing_localization_iff_of_mod_sq φ t ht ht' (h 2).1 (h 2).2 Q Q' hQ hQ'

end

section

variable {S S' : Type*} [CommRing S] [CommRing S'] [IsNoetherianRing S'] (f : S →+* S') (t : S)

theorem exists_blowupChart_map_of_approx (hs : ∀ (n : ℕ) (x : S'), ∃ s : S, x - f s ∈ Ideal.span {f t ^ n})
    (hi : ∀ (n : ℕ) (s : S), f s ∈ Ideal.span {f t ^ n} → s ∈ Ideal.span {t ^ n})
    (J : Ideal S) (m : ℕ) (hm : t ^ m ∈ J) {j : S} (hj : j ∈ J) :
    ∃ φ : blowupChart J j →+* blowupChart (J.map f) (f j),
      (∀ s, φ (algebraMap S _ s) = algebraMap S' _ (f s)) ∧ ∀ n, BijectiveModPower φ (algebraMap S _ t) n := by
  let ψ : Localization.Away j →+* Localization.Away (f j) :=
    IsLocalization.Away.lift j (g := (algebraMap S' (Localization.Away (f j))).comp f)
      (IsLocalization.Away.algebraMap_isUnit (f j))
  have hψ : ∀ r, ψ (algebraMap S _ r) = algebraMap S' _ (f r) := fun r =>
    IsLocalization.Away.lift_eq j _ r
  have hψu : ψ (invSelf j) = invSelf (f j) := by
    have h1 := congrArg ψ (mul_invSelf (S := Localization.Away j) j)
    rw [map_mul, hψ, map_one] at h1
    have h2 := mul_invSelf (S := Localization.Away (f j)) (f j)
    linear_combination invSelf (f j) * h1 - ψ (invSelf j) * h2
  have mem : ∀ x ∈ blowupChart J j, ψ x ∈ blowupChart (J.map f) (f j) :=
    blowupChart_map_mem ψ f hψ (fun a ha => by
      rw [map_mul, hψ, hψu]; exact _root_.Desingularization.FunctorialResolution.FormalTubes.AdicApproximation.generator_mem_blowupChart _ _ (Ideal.mem_map_of_mem f ha))
  let φ : blowupChart J j →+* blowupChart (J.map f) (f j) :=
    (ψ.comp (blowupChart J j).val.toRingHom).codRestrict _ (fun x => mem x x.2)
  have hφ : ∀ x, (φ x : Localization.Away (f j)) = ψ x := fun x => rfl
  have hφa : ∀ s, φ (algebraMap S _ s) = algebraMap S' _ (f s) := fun s => Subtype.ext (hψ s)
  refine ⟨φ, hφa, fun n => ⟨fun y => ?_, fun c hc => ?_⟩⟩
  · obtain ⟨e, b', hb', hy⟩ := exists_blowupChart_representation (J.map f) (Ideal.mem_map_of_mem f hj) y.2
    rw [← Ideal.map_pow] at hb'
    obtain ⟨β, hβ, ρ, hρ⟩ := exists_approx_mod_pow f t hs (J ^ e) (n + m * e) b' hb'
    refine ⟨⟨_, pow_generator_mem_blowupChart J j e hβ⟩, ?_⟩
    rw [hφa, Ideal.mem_span_singleton']
    refine ⟨algebraMap S' _ ρ *
      ⟨_, _root_.Desingularization.FunctorialResolution.FormalTubes.AdicApproximation.generator_mem_blowupChart _ _ (Ideal.mem_map_of_mem f hm)⟩ ^ e, ?_⟩
    apply Subtype.ext
    simp only [Subalgebra.coe_mul, Subalgebra.coe_pow, Subalgebra.coe_sub, Subalgebra.coe_algebraMap,
      hφ, map_mul, map_pow, hψ, hψu, hy, hρ, map_add]
    ring
  · rw [hφa, Ideal.mem_span_singleton'] at hc
    obtain ⟨y, hy⟩ := hc
    obtain ⟨d, b, -, hcr⟩ := exists_blowupChart_representation J hj c.2
    obtain ⟨e, b', hb', hyr⟩ := exists_blowupChart_representation (J.map f) (Ideal.mem_map_of_mem f hj) y.2
    rw [← Ideal.map_pow] at hb'
    obtain ⟨k₀, hk₀⟩ := exists_pow_torsion_bound (f j)
    obtain ⟨β, hβ, ρ, hρ⟩ := exists_approx_mod_pow f t hs (J ^ e) (m * (d + e + k₀)) b' hb'
    have hy' := congrArg Subtype.val hy
    simp only [Subalgebra.coe_mul, Subalgebra.coe_pow, Subalgebra.coe_algebraMap, hφ, hcr, hyr,
      map_mul, map_pow, hψ, hψu] at hy'
    have Pd := pow_mul_invSelf_pow (f j) d
    have Pe := pow_mul_invSelf_pow (f j) e
    have heq : algebraMap S' (Localization.Away (f j)) (f b * f j ^ e) =
        algebraMap S' _ (f t ^ n * b' * f j ^ d) := by
      simp only [map_mul, map_pow]
      linear_combination (-(algebraMap S' (Localization.Away (f j)) (f j) ^ (d + e))) * hy' +
        (-(algebraMap S' (Localization.Away (f j)) (f b) *
          algebraMap S' (Localization.Away (f j)) (f j) ^ e)) * Pd +
        (algebraMap S' (Localization.Away (f j)) (f t) ^ n *
          algebraMap S' (Localization.Away (f j)) b' * algebraMap S' _ (f j) ^ d) * Pe
    obtain ⟨⟨_, k, rfl⟩, hk⟩ := IsLocalization.exists_of_eq (M := Submonoid.powers (f j)) heq
    have hk' := hk₀ k (f b * f j ^ e - f t ^ n * b' * f j ^ d) (by linear_combination hk)
    have hmem : f (j ^ k₀ * (b * j ^ e - t ^ n * β * j ^ d)) ∈
        Ideal.span {f t ^ (n + m * (d + e + k₀))} := by
      rw [Ideal.mem_span_singleton']
      refine ⟨ρ * f j ^ (d + k₀), ?_⟩
      rw [hρ] at hk'
      simp only [map_mul, map_sub, map_pow] at hk' ⊢
      linear_combination (-1 : S') * hk'
    obtain ⟨s, hsE⟩ := Ideal.mem_span_singleton'.mp (hi _ _ hmem)
    rw [Ideal.mem_span_singleton']
    refine ⟨⟨_, pow_generator_mem_blowupChart J j e hβ⟩ + algebraMap S _ s * ⟨_, _root_.Desingularization.FunctorialResolution.FormalTubes.AdicApproximation.generator_mem_blowupChart J j hm⟩ ^ (d + e + k₀), ?_⟩
    apply Subtype.ext
    have hsE' := congrArg (algebraMap S (Localization.Away j)) hsE
    simp only [map_mul, map_sub, map_pow] at hsE'
    have P1 := pow_mul_invSelf_pow j (e + k₀)
    have P2 := pow_mul_invSelf_pow j (d + k₀)
    simp only [Subalgebra.coe_mul, Subalgebra.coe_pow, Subalgebra.coe_add, Subalgebra.coe_algebraMap,
      hcr, map_pow]
    linear_combination invSelf j ^ (d + e + k₀) * hsE' +
      algebraMap S (Localization.Away j) b * invSelf j ^ d * P1 -
      algebraMap S (Localization.Away j) t ^ n * algebraMap S (Localization.Away j) β *
        invSelf j ^ e * P2

end

section

variable {R : Type*} [CommRing R]

theorem exists_blowupChart_change (J : Ideal R) (t : R) (m : ℕ) (hm : t ^ m ∈ J) {j k : R} (hj : j ∈ J)
    (hk : k ∈ J) (hjk : k - j ∈ Ideal.span {t ^ (m + 1)}) (p : R) (hp : p = j * k) :
    ∃ φ : blowupChart J j →+* blowupChart (J ^ 2) p,
      (∀ r, φ (algebraMap R _ r) = algebraMap R _ r) ∧ ∀ n, BijectiveModPower φ (algebraMap R _ t) n := by
  subst hp
  have hpU : algebraMap R (Localization.Away (j * k)) j * algebraMap R _ k * invSelf (j * k) = 1 := by
    rw [← map_mul, mul_invSelf]
  let ψ : Localization.Away j →+* Localization.Away (j * k) :=
    IsLocalization.Away.lift j (g := algebraMap R (Localization.Away (j * k)))
      (have h : algebraMap R (Localization.Away (j * k)) j * (algebraMap R _ k * invSelf (j * k)) = 1 := by
        rw [← mul_assoc]; exact hpU
      ⟨⟨_, _, h, (mul_comm _ _).trans h⟩, rfl⟩)
  have hψ : ∀ r, ψ (algebraMap R _ r) = algebraMap R _ r := fun r =>
    IsLocalization.Away.lift_eq j _ r
  have hψu : ψ (invSelf j) = algebraMap R _ k * invSelf (j * k) := by
    have h1 := congrArg ψ (mul_invSelf (S := Localization.Away j) j)
    rw [map_mul, hψ, map_one] at h1
    linear_combination (algebraMap R _ k * invSelf (j * k)) * h1 - ψ (invSelf j) * hpU
  have mem : ∀ x ∈ blowupChart J j, ψ x ∈ blowupChart (J ^ 2) (j * k) :=
    blowupChart_map_mem ψ (RingHom.id R) hψ (fun a ha => by
      rw [map_mul, hψ, hψu, ← mul_assoc, ← map_mul]
      exact _root_.Desingularization.FunctorialResolution.FormalTubes.AdicApproximation.generator_mem_blowupChart _ _ (by rw [pow_two]; exact Ideal.mul_mem_mul ha hk))
  let φ : blowupChart J j →+* blowupChart (J ^ 2) (j * k) :=
    (ψ.comp (blowupChart J j).val.toRingHom).codRestrict _ (fun x => mem x x.2)
  have hφ : ∀ x, (φ x : Localization.Away (j * k)) = ψ x := fun x => rfl
  have hφa : ∀ r, φ (algebraMap R _ r) = algebraMap R _ r := fun r => Subtype.ext (hψ r)
  let ω : blowupChart J j := ⟨_, _root_.Desingularization.FunctorialResolution.FormalTubes.AdicApproximation.generator_mem_blowupChart J j hk⟩
  obtain ⟨x, hx⟩ := Ideal.mem_span_singleton'.mp hjk
  let z : blowupChart J j := -(algebraMap R _ x * ⟨_, _root_.Desingularization.FunctorialResolution.FormalTubes.AdicApproximation.generator_mem_blowupChart J j hm⟩)
  have hω : ω = 1 - algebraMap R _ t * z := by
    apply Subtype.ext
    have hx' := congrArg (algebraMap R (Localization.Away j)) hx
    simp only [map_mul, map_sub, map_pow] at hx'
    have hu := mul_invSelf (S := Localization.Away j) j
    simp only [ω, z, Subalgebra.coe_sub, Subalgebra.coe_mul, Subalgebra.coe_neg, Subalgebra.coe_one,
      Subalgebra.coe_algebraMap, map_pow]
    linear_combination (-(invSelf j : Localization.Away j)) * hx' + hu
  have hωpow : ∀ e : ℕ, ∃ z' : blowupChart J j, ω ^ e = 1 - algebraMap R _ t * z' := by
    intro e
    obtain ⟨q, hq⟩ := sub_dvd_pow_sub_pow ω 1 e
    rw [one_pow] at hq
    exact ⟨z * q, by linear_combination hq + q * hω⟩
  let v : blowupChart (J ^ 2) (j * k) :=
    ⟨algebraMap R _ (j * j) * invSelf (j * k), _root_.Desingularization.FunctorialResolution.FormalTubes.AdicApproximation.generator_mem_blowupChart _ _ (by rw [pow_two]; exact Ideal.mul_mem_mul hj hj)⟩
  have hvω : v * φ ω = 1 := by
    apply Subtype.ext
    simp only [v, ω, Subalgebra.coe_mul, Subalgebra.coe_one, hφ, map_mul, hψ, hψu]
    linear_combination (algebraMap R (Localization.Away (j * k)) j * algebraMap R _ k *
      invSelf (j * k) + 1) * hpU
  have rep : ∀ y : blowupChart (J ^ 2) (j * k), ∃ c : blowupChart J j, ∃ e : ℕ, y = φ c * v ^ e := by
    intro y
    obtain ⟨e, β, hβ, hy⟩ := exists_blowupChart_representation (J ^ 2)
      (by rw [pow_two]; exact Ideal.mul_mem_mul hj hk) y.2
    refine ⟨⟨_, pow_generator_mem_blowupChart J j (2 * e) (by rw [pow_mul]; exact hβ)⟩, e, ?_⟩
    apply Subtype.ext
    have hpe : (algebraMap R (Localization.Away (j * k)) j * algebraMap R _ k * invSelf (j * k)) ^ (2 * e)
        = 1 := by rw [hpU, one_pow]
    simp only [v, Subalgebra.coe_mul, Subalgebra.coe_pow, hφ, map_mul, map_pow, hψ, hψu, hy]
    linear_combination (-(algebraMap R (Localization.Away (j * k)) β * invSelf (j * k) ^ e)) * hpe
  have ker : ∀ c : blowupChart J j, φ c = 0 → ∃ N : ℕ, c * ω ^ N = 0 := by
    intro c hc
    obtain ⟨d, γ, -, hcr⟩ := exists_blowupChart_representation J hj c.2
    have h0 := congrArg Subtype.val hc
    simp only [hφ, hcr, map_mul, map_pow, hψ, hψu, ZeroMemClass.coe_zero] at h0
    have hpd : (algebraMap R (Localization.Away (j * k)) j * algebraMap R _ k * invSelf (j * k)) ^ d
        = 1 := by rw [hpU, one_pow]
    have h1 : algebraMap R (Localization.Away (j * k)) ((j * k) * 0 + γ * k ^ d) = 0 := by
      simp only [mul_zero, zero_add, map_mul, map_pow]
      linear_combination (algebraMap R (Localization.Away (j * k)) j * algebraMap R _ k) ^ d * h0 -
        algebraMap R (Localization.Away (j * k)) γ * algebraMap R _ k ^ d * hpd
    rw [mul_zero, zero_add, IsLocalization.map_eq_zero_iff (Submonoid.powers (j * k))] at h1
    obtain ⟨⟨_, N, rfl⟩, hN⟩ := h1
    refine ⟨N + d, Subtype.ext ?_⟩
    have hN' := congrArg (algebraMap R (Localization.Away j)) hN
    simp only [map_mul, map_pow, map_zero] at hN'
    have P := pow_mul_invSelf_pow j N
    simp only [ω, Subalgebra.coe_mul, Subalgebra.coe_pow, hcr, ZeroMemClass.coe_zero]
    linear_combination invSelf j ^ (2 * N + 2 * d) * hN' -
      (algebraMap R (Localization.Away j) γ * algebraMap R _ k ^ (N + d) * invSelf j ^ (N + 2 * d)) * P
  refine ⟨φ, hφa, fun n => ⟨fun y => ?_, fun c hc => ?_⟩⟩
  · obtain ⟨c, e, rfl⟩ := rep y
    obtain ⟨ze, hze⟩ := hωpow e
    obtain ⟨g, hg⟩ := exists_geometric_sum _ (algebraMap R (blowupChart J j) t) ze n
    refine ⟨c * g, Ideal.mem_span_singleton'.mpr ⟨φ c * v ^ e * φ ze ^ n, ?_⟩⟩
    have hg' := congrArg φ hg
    have hze' := congrArg φ hze
    have hvωe : (v * φ ω) ^ e = 1 := by rw [hvω, one_pow]
    simp only [map_mul, map_sub, map_one, map_pow] at hg' hze' ⊢
    linear_combination (φ c * v ^ e) * hg' + (φ c * v ^ e * φ g) * hze' - (φ c * φ g) * hvωe
  · obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.mp hc
    obtain ⟨c₀, e, rfl⟩ := rep y
    have hvωe : (v * φ ω) ^ e = 1 := by rw [hvω, one_pow]
    obtain ⟨N, hN⟩ := ker (c * ω ^ e - algebraMap R _ t ^ n * c₀) (by
      simp only [map_mul, map_sub, map_pow]
      linear_combination (-(φ ω ^ e)) * hy + (φ (algebraMap R _ t) ^ n * φ c₀) * hvωe)
    obtain ⟨z', hz'⟩ := hωpow (e + N)
    refine mem_span_pow_of_mul_one_sub_mem _ z' c n (Ideal.mem_span_singleton'.mpr ⟨c₀ * ω ^ N, ?_⟩)
    rw [pow_add] at hz'
    linear_combination (-1 : blowupChart J j) * hN + c * hz'

end

theorem _root_.Desingularization.FunctorialResolution.FormalTubes.regularOverAdicApproximation : Desingularization.FunctorialResolution.FormalTubes.BlowupRegularityFormalInvariance.{u} := by
  intro S S' _ _ _ _ f t ht ht' hbij J m hm
  have hs : ∀ (n : ℕ) (x : S'), ∃ s : S, x - f s ∈ Ideal.span {f t ^ n} := fun n => (hbij n).1
  have hi : ∀ (n : ℕ) (s : S), f s ∈ Ideal.span {f t ^ n} → s ∈ Ideal.span {t ^ n} :=
    fun n => (hbij n).2
  constructor
  · intro hreg j' hj' Q' hQ'
    obtain ⟨j, hj, ρ, hρ⟩ := _root_.Desingularization.FunctorialResolution.FormalTubes.AdicApproximation.exists_approx_mod_pow f t hs J (m + 1) j' hj'
    have hm' : f t ^ m ∈ J.map f := by rw [← map_pow]; exact Ideal.mem_map_of_mem f hm
    have hfj : f j ∈ J.map f := Ideal.mem_map_of_mem f hj
    obtain ⟨φ₂, hφ₂a, hφ₂⟩ := _root_.Desingularization.FunctorialResolution.FormalTubes.AdicApproximation.exists_blowupChart_change (J.map f) (f t) m hm' hj' hfj
      (Ideal.mem_span_singleton'.mpr ⟨-ρ, by rw [hρ]; ring⟩) (f j * j') (mul_comm _ _)
    obtain ⟨φ₁, hφ₁a, hφ₁⟩ := _root_.Desingularization.FunctorialResolution.FormalTubes.AdicApproximation.exists_blowupChart_change (J.map f) (f t) m hm' hfj hj'
      (Ideal.mem_span_singleton'.mpr ⟨ρ, by rw [hρ]; ring⟩) (f j * j') rfl
    obtain ⟨φ, hφa, hφ⟩ := _root_.Desingularization.FunctorialResolution.FormalTubes.AdicApproximation.exists_blowupChart_map_of_approx f t hs hi J m hm hj
    obtain ⟨QD, hQDp, hQD, hcomap⟩ := _root_.Desingularization.FunctorialResolution.FormalTubes.AdicApproximation.exists_prime_over_of_bijectiveModPower φ₂ _ (hφ₂ 1) Q'.asIdeal hQ'
    have T2 := _root_.Desingularization.FunctorialResolution.FormalTubes.AdicApproximation.isRegularLocalRing_iff_of_bijectiveModPower φ₂ _ (_root_.Desingularization.FunctorialResolution.FormalTubes.AdicApproximation.algebraMap_blowupChart_mem_nonZeroDivisors _ _ ht') (by rw [hφ₂a]; exact _root_.Desingularization.FunctorialResolution.FormalTubes.AdicApproximation.algebraMap_blowupChart_mem_nonZeroDivisors _ _ ht') hφ₂
      Q'.asIdeal QD hcomap.symm hQD
    rw [hφ₂a] at hQD
    have hQ₁ : algebraMap S' _ (f t) ∈ QD.comap φ₁ := by rw [Ideal.mem_comap, hφ₁a]; exact hQD
    have T1 := _root_.Desingularization.FunctorialResolution.FormalTubes.AdicApproximation.isRegularLocalRing_iff_of_bijectiveModPower φ₁ _ (_root_.Desingularization.FunctorialResolution.FormalTubes.AdicApproximation.algebraMap_blowupChart_mem_nonZeroDivisors _ _ ht') (by rw [hφ₁a]; exact _root_.Desingularization.FunctorialResolution.FormalTubes.AdicApproximation.algebraMap_blowupChart_mem_nonZeroDivisors _ _ ht') hφ₁
      (QD.comap φ₁) QD rfl (by rw [hφ₁a]; exact hQD)
    have T0 := _root_.Desingularization.FunctorialResolution.FormalTubes.AdicApproximation.isRegularLocalRing_iff_of_bijectiveModPower φ _ (_root_.Desingularization.FunctorialResolution.FormalTubes.AdicApproximation.algebraMap_blowupChart_mem_nonZeroDivisors _ _ ht) (by rw [hφa]; exact _root_.Desingularization.FunctorialResolution.FormalTubes.AdicApproximation.algebraMap_blowupChart_mem_nonZeroDivisors _ _ ht') hφ
      ((QD.comap φ₁).comap φ) (QD.comap φ₁) rfl (by rw [hφa]; exact hQ₁)
    have h0 := hreg j hj ⟨(QD.comap φ₁).comap φ, inferInstance⟩
      (by rw [Ideal.mem_comap, hφa]; exact hQ₁)
    exact T2.mpr (T1.mp (T0.mp h0))
  · intro hreg j hj Q hQ
    obtain ⟨φ, hφa, hφ⟩ := _root_.Desingularization.FunctorialResolution.FormalTubes.AdicApproximation.exists_blowupChart_map_of_approx f t hs hi J m hm hj
    obtain ⟨Q', hQ'p, hQ't, hcomap⟩ := _root_.Desingularization.FunctorialResolution.FormalTubes.AdicApproximation.exists_prime_over_of_bijectiveModPower φ _ (hφ 1) Q.asIdeal hQ
    have T := _root_.Desingularization.FunctorialResolution.FormalTubes.AdicApproximation.isRegularLocalRing_iff_of_bijectiveModPower φ _ (_root_.Desingularization.FunctorialResolution.FormalTubes.AdicApproximation.algebraMap_blowupChart_mem_nonZeroDivisors _ _ ht) (by rw [hφa]; exact _root_.Desingularization.FunctorialResolution.FormalTubes.AdicApproximation.algebraMap_blowupChart_mem_nonZeroDivisors _ _ ht') hφ
      Q.asIdeal Q' hcomap.symm hQ't
    rw [hφa] at hQ't
    exact T.mpr (hreg (f j) (Ideal.mem_map_of_mem f hj) ⟨Q', hQ'p⟩ hQ't)

end Desingularization.FunctorialResolution.FormalTubes.AdicApproximation
