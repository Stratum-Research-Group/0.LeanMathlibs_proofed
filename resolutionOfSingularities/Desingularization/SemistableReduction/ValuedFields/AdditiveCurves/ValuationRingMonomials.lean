import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.OrthogonalAlgebraicIndependence
open scoped NNReal
open MvPolynomial

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.InitialForms

open Desingularization.SemistableReduction.RegularModels.AdditiveCurves.ImmediateOrthogonality

variable {p : ℕ} [hp : Fact p.Prime] {L : Type u} [Field L] [CharP L p] {b : ℕ}

def localRingAtP (p : ℕ) [Fact p.Prime] [CharP L p] (y : Fin b → L) (g : L) : Prop :=
  ∃ c : (Fin b → Fin p) → L, (∀ I, c I ∈ powerMap p (⊤ : Subfield L)) ∧ g = ∑ I, c I * monomial y I

variable {y : Fin b → L}

lemma localRingAtP.add {g h : L} (hg : localRingAtP p y g) (hh : localRingAtP p y h) : localRingAtP p y (g + h) := by
  obtain ⟨c, hc, rfl⟩ := hg
  obtain ⟨d, hd, rfl⟩ := hh
  exact ⟨c + d, fun I => Subfield.add_mem _ (hc I) (hd I), by
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]⟩

lemma localRingAtP.smul {g t : L} (hg : localRingAtP p y g) (ht : t ∈ powerMap p (⊤ : Subfield L)) : localRingAtP p y (t * g) := by
  obtain ⟨c, hc, rfl⟩ := hg
  exact ⟨fun I => t * c I, fun I => Subfield.mul_mem _ ht (hc I), by
    simp only [Finset.mul_sum, mul_assoc]⟩

lemma zero_mem : localRingAtP p y 0 := ⟨0, fun _ => Subfield.zero_mem _, by simp⟩

lemma monomial_mem (I : Fin b → Fin p) : localRingAtP p y (monomial y I) := by
  classical
  refine ⟨fun J => if J = I then 1 else 0, fun J => ?_, ?_⟩
  · dsimp only
    split_ifs
    · exact Subfield.one_mem _
    · exact Subfield.zero_mem _
  · simp

lemma monomial_zero_eq_one : monomial y (0 : Fin b → Fin p) = 1 := by simp [monomial]

lemma mem_of_le {t : L} (ht : t ∈ powerMap p (⊤ : Subfield L)) : localRingAtP p y t := by
  have := (monomial_mem (p := p) (y := y) 0).smul ht
  rwa [monomial_zero_eq_one, mul_one] at this

lemma sum_mem {ι : Type*} (s : Finset ι) (f : ι → L) (hf : ∀ i ∈ s, localRingAtP p y (f i)) :
    localRingAtP p y (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero_mem (p := p) (y := y))
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma monomial_mul (I J : Fin b → Fin p) : ∃ (K : Fin b → Fin p) (f : L), monomial y I * monomial y J = f ^ p * monomial y K := by
  refine ⟨fun i => ⟨((I i : ℕ) + J i) % p, Nat.mod_lt _ hp.out.pos⟩,
    ∏ i, y i ^ (((I i : ℕ) + J i) / p), ?_⟩
  simp only [monomial, ← Finset.prod_mul_distrib, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← pow_add, ← pow_mul, ← pow_add]
  congr 1
  have := Nat.div_add_mod ((I i : ℕ) + J i) p
  linarith [mul_comm p (((I i : ℕ) + J i) / p)]

lemma localRingAtP.mul {g h : L} (hg : localRingAtP p y g) (hh : localRingAtP p y h) : localRingAtP p y (g * h) := by
  obtain ⟨c, hc, rfl⟩ := hg
  obtain ⟨d, hd, rfl⟩ := hh
  rw [Finset.sum_mul]
  refine sum_mem _ _ fun I _ => ?_
  rw [Finset.mul_sum]
  refine sum_mem _ _ fun J _ => ?_
  obtain ⟨K, f, hf⟩ := monomial_mul (y := y) I J
  have : c I * monomial y I * (d J * monomial y J) = (c I * d J * f ^ p) * monomial y K := by
    rw [mul_assoc (c I * d J), ← hf]; ring
  rw [this]
  refine (monomial_mem K).smul (Subfield.mul_mem _ (Subfield.mul_mem _ (hc I) (hd J)) ?_)
  exact pow_mem_powers (S := ⊤) trivial

lemma one_mem : localRingAtP p y 1 := by
  have := monomial_mem (p := p) (y := y) 0
  rwa [monomial_zero_eq_one] at this

lemma localRingAtP.pow {g : L} (hg : localRingAtP p y g) (n : ℕ) : localRingAtP p y (g ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact one_mem
  | succ n ih => rw [pow_succ]; exact ih.mul hg

lemma localRingAtP.inv {g : L} (hg : localRingAtP p y g) : localRingAtP p y g⁻¹ := by
  by_cases h0 : g = 0
  · rw [h0, inv_zero]; exact zero_mem
  have hp1 : g ^ p = g ^ (p - 1) * g := by
    rw [← pow_succ, Nat.sub_add_cancel hp.out.one_lt.le]
  have : g⁻¹ = (g ^ p)⁻¹ * g ^ (p - 1) := by
    rw [hp1]; field_simp
  rw [this]
  exact (hg.pow _).smul (Subfield.inv_mem _ (pow_mem_powers (S := ⊤) trivial))

def valuationRing (p : ℕ) [Fact p.Prime] [CharP L p] (y : Fin b → L) : Subfield L where
  carrier := {g | localRingAtP p y g}
  mul_mem' := fun ha hb => localRingAtP.mul ha hb
  one_mem' := one_mem
  add_mem' := fun ha hb => localRingAtP.add ha hb
  zero_mem' := zero_mem
  neg_mem' := fun {g} ha => by
    have := ha.smul (Subfield.neg_mem _ (Subfield.one_mem (powerMap p (⊤ : Subfield L))))
    rwa [neg_one_mul] at this
  inv_mem' := fun _ ha => localRingAtP.inv ha

lemma mem_valuationSubring_iff {g : L} : g ∈ valuationRing p y ↔ localRingAtP p y g := Iff.rfl

lemma le_valuationSubring : powerMap p (⊤ : Subfield L) ≤ valuationRing p y := fun _ ht => mem_of_le ht

lemma pow_linearIndependent {E : Subfield L} {g : L} (hg : g ∉ E) (hgp : g ^ p ∈ E) (c : Fin p → L)
    (hc : ∀ j, c j ∈ E) (h0 : ∑ j, c j * g ^ (j : ℕ) = 0) : ∀ j, c j = 0 := by
  classical
  let Q : Polynomial E := ∑ j : Fin p, Polynomial.C (⟨c j, hc j⟩ : E) * Polynomial.X ^ (j : ℕ)
  have hQ : Polynomial.aeval g Q = 0 := by
    simp only [Q, map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
    exact h0
  have hirr : Irreducible (Polynomial.X ^ p - Polynomial.C (⟨g ^ p, hgp⟩ : E)) := by
    refine X_pow_sub_C_irreducible_of_prime hp.out fun e he => hg ?_
    have h1 : ((e : L) - g) ^ p = 0 := by
      rw [sub_pow_char, sub_eq_zero]
      exact congrArg Subtype.val he
    have := pow_eq_zero_iff hp.out.ne_zero |>.1 h1
    rw [sub_eq_zero] at this
    rw [← this]; exact e.2
  have hmin : minpoly E g = Polynomial.X ^ p - Polynomial.C (⟨g ^ p, hgp⟩ : E) := by
    refine (minpoly.eq_of_irreducible_of_monic hirr ?_ ?_).symm
    · simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]; exact sub_self _
    · exact Polynomial.monic_X_pow_sub_C _ hp.out.ne_zero
  have hQ0 : Q = 0 := by
    by_contra hne
    have hd := Polynomial.natDegree_le_of_dvd (minpoly.dvd E g hQ) hne
    rw [hmin, Polynomial.natDegree_X_pow_sub_C] at hd
    have hlt : Q.degree < p := Polynomial.degree_sum_fin_lt _
    have := Polynomial.natDegree_lt_iff_degree_lt hne |>.2 hlt
    omega
  intro j
  have := congrArg (fun q : Polynomial E => q.coeff j) hQ0
  simp only [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at this
  rw [Finset.sum_eq_single j (fun j' _ hj' => if_neg (fun h => hj' (Fin.ext h).symm))
    (by simp)] at this
  simp only [if_true] at this
  exact congrArg Subtype.val this

lemma isOrthogonal_iff {ι κ : Type*} [Fintype ι] [Fintype κ] {w : Valuation L ℝ≥0} {S : Subfield L}
    {a : ι → L} (ha : Orthogonal w S a) (e : κ ≃ ι) : Orthogonal w S (a ∘ e) := by
  refine ⟨fun i => ha.1 _, fun c hc i => ?_⟩
  have := ha.2 (c ∘ e.symm) (fun _ => hc _) (e i)
  simp only [Function.comp_apply, Equiv.symm_apply_apply] at this
  rw [← Equiv.sum_comp e] at this
  simpa using this

lemma monomial_snoc (g : L) (J : Fin (b + 1) → Fin p) :
    monomial (Fin.snoc y g : Fin (b + 1) → L) J = g ^ (J (Fin.last b) : ℕ) * monomial y (Fin.init J) := by
  simp only [monomial, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, Fin.init]
  ring

theorem isOrthogonal_snoc (hO : Orthogonal (initialWeight L) (powerMap p (⊤ : Subfield L)) (fun I : Fin b → Fin p => monomial y I))
    {g : L} (hg : ¬ localRingAtP p y g) :
    Orthogonal (initialWeight L) (powerMap p (⊤ : Subfield L)) (fun I : Fin (b + 1) → Fin p => monomial (Fin.snoc y g : Fin (b + 1) → L) I) := by
  have hg0 : g ≠ 0 := fun h => hg (h ▸ zero_mem)
  have hA : Orthogonal (initialWeight L) (valuationRing p y) (fun j : Fin p => g ^ (j : ℕ)) := by
    refine ⟨fun j => pow_ne_zero _ hg0, fun c hc j => ?_⟩
    by_cases hs : ∑ j, c j * g ^ (j : ℕ) = 0
    · rw [pow_linearIndependent (E := valuationRing p y) hg (le_valuationSubring (pow_mem_powers (S := ⊤) trivial)) c hc hs j, zero_mul]
      simp
    · rw [weight_of_ne hs]; exact weight_le_one _
  have hT := Orthogonal.mul_of_tower hA hO (fun I => monomial_mem I) le_valuationSubring
  have := isOrthogonal_iff hT (Fin.snocEquiv (fun _ => Fin p)).symm
  convert this using 2 with J
  simp [monomial_snoc]

theorem exists_max_valuation (B : ℕ)
    (hB : ∀ (m : ℕ) (z : Fin m → L), Orthogonal (initialWeight L) (powerMap p (⊤ : Subfield L)) (fun I : Fin m → Fin p => monomial z I) → m ≤ B) :
    ∀ (N b₀ : ℕ) (y₀ : Fin b₀ → L), B - b₀ ≤ N →
      Orthogonal (initialWeight L) (powerMap p (⊤ : Subfield L)) (fun I : Fin b₀ → Fin p => monomial y₀ I) →
      ∃ (b : ℕ) (z : Fin b → L), b₀ ≤ b ∧ (∀ (i : Fin b) (h : (i : ℕ) < b₀), z i = y₀ ⟨i, h⟩) ∧
        Orthogonal (initialWeight L) (powerMap p (⊤ : Subfield L)) (fun I : Fin b → Fin p => monomial z I) ∧ ∀ g, localRingAtP p z g := by
  intro N
  induction N with
  | zero =>
    intro b₀ y₀ hN hO
    refine ⟨b₀, y₀, le_rfl, fun i h => rfl, hO, fun g => ?_⟩
    by_contra hg
    have := hB _ _ (isOrthogonal_snoc hO hg)
    omega
  | succ N ih =>
    intro b₀ y₀ hN hO
    by_cases hex : ∃ g, ¬ localRingAtP p y₀ g
    · obtain ⟨g, hg⟩ := hex
      obtain ⟨b, z, h1, h2, h3, h4⟩ := ih (b₀ + 1) _ (by omega) (isOrthogonal_snoc hO hg)
      refine ⟨b, z, by omega, fun i h => ?_, h3, h4⟩
      rw [h2 i (by omega)]
      simp [Fin.snoc, h]
    · push Not at hex
      exact ⟨b₀, y₀, le_rfl, fun i h => rfl, hO, hex⟩

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.InitialForms
