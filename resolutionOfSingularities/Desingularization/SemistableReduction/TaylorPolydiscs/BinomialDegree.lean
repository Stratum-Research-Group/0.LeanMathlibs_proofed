import Desingularization.SemistableReduction.TaylorPolydiscs.UnipotentFiltrationInvariants
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.WeierstrassWeightedCoeffSize
universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.UnipotentInvariants

open Polynomial

section
variable {κ A : Type*} [Field κ] [CommRing A] [IsDomain A] [Algebra κ A] {γ : A →ₐ[κ] A[X]}

theorem natCast_ne_zero_of_not_dvd (p : ℕ) [CharP κ p] {c : ℕ} (hc : ¬ p ∣ c) : (c : A) ≠ 0 := by
  rw [← map_natCast (algebraMap κ A)]
  intro h
  exact hc ((CharP.cast_eq_zero_iff κ p c).1 ((map_eq_zero_iff _ (algebraMap κ A).injective).1 h))

theorem natDegree_coeff_le_sub_and_coeff_eq_choose_mul (hH : ∀ f l n, (γ ((γ f).coeff n)).coeff l = ((l + n).choose l : A) * (γ f).coeff (l + n))
    (f : A) {l : ℕ} (hl : l ≤ (γ f).natDegree) :
    (γ ((γ f).coeff l)).natDegree ≤ (γ f).natDegree - l ∧
      (γ ((γ f).coeff l)).coeff ((γ f).natDegree - l) = (((γ f).natDegree).choose l : A) * (γ f).leadingCoeff := by
  constructor
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro j hj
    rw [hH, coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
  · rw [hH, Nat.sub_add_cancel hl, Nat.choose_symm hl]; rfl

theorem natDegree_coeff_eq_sub_of_not_dvd_choose (p : ℕ) [CharP κ p]
    (h0 : ∀ f, (γ f).coeff 0 = f)
    (hH : ∀ f l n, (γ ((γ f).coeff n)).coeff l = ((l + n).choose l : A) * (γ f).coeff (l + n))
    (f : A) (hf : f ≠ 0) {l : ℕ} (hl : l ≤ (γ f).natDegree) (hc : ¬ p ∣ ((γ f).natDegree).choose l) :
    (γ ((γ f).coeff l)).natDegree = (γ f).natDegree - l := by
  obtain ⟨h1, h2⟩ := natDegree_coeff_le_sub_and_coeff_eq_choose_mul hH f hl
  refine le_antisymm h1 (le_natDegree_of_ne_zero ?_)
  rw [h2]
  refine mul_ne_zero (natCast_ne_zero_of_not_dvd (κ := κ) (A := A) p hc) (leadingCoeff_ne_zero.2 fun h => hf ?_)
  rw [← h0 f, h, coeff_zero]

theorem apply_coeff_eq_C_of_natDegree_le (h0 : ∀ f, (γ f).coeff 0 = f)
    (hH : ∀ f l n, (γ ((γ f).coeff n)).coeff l = ((l + n).choose l : A) * (γ f).coeff (l + n))
    (f : A) {d : ℕ} (hd : (γ f).natDegree ≤ d) : γ ((γ f).coeff d) = C ((γ f).coeff d) := by
  ext j
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [h0, coeff_C_zero]
  · rw [hH, coeff_eq_zero_of_natDegree_lt (by omega), mul_zero, coeff_C, if_neg (by omega)]

end

section
variable {κ A : Type u} [Field κ] [CommRing A] [IsDomain A] [Algebra κ A] {γ : A →ₐ[κ] A[X]}

theorem not_dvd_of_modEq {p a b : ℕ} (h : a ≡ b [MOD p]) (hb : ¬ p ∣ b) : ¬ p ∣ a :=
  fun hd => hb ((Nat.ModEq.dvd_iff h (dvd_refl p)).1 hd)

theorem dvd_natDegree_of_least_pos_natDegree (p : ℕ) [hp : Fact p.Prime] [CharP κ p]
    (h0 : ∀ f, (γ f).coeff 0 = f)
    (hH : ∀ f l n, (γ ((γ f).coeff n)).coeff l = ((l + n).choose l : A) * (γ f).coeff (l + n))
    (q : ℕ) (hq : 0 < q) (hqf : ∃ f, (γ f).natDegree = q)
    (hmin : ∀ d, 0 < d → d < q → ∀ f, (γ f).natDegree ≠ d) : ∀ f, q ∣ (γ f).natDegree := by
  obtain ⟨f₀, hf₀⟩ := hqf
  have hf₀0 : f₀ ≠ 0 := by rintro rfl; simp at hf₀; omega
  obtain ⟨e, r, hr, hqr⟩ := Nat.exists_eq_pow_mul_and_not_dvd hq.ne' p hp.out.one_lt.ne'
  have hr1 : r = 1 := by
    by_contra hne
    have hr0 : r ≠ 0 := by rintro rfl; simp at hqr; omega
    have hpe : 0 < p ^ e := pow_pos hp.out.pos e
    have hlt : p ^ e < q := by rw [hqr]; exact lt_mul_of_one_lt_right hpe (by omega)
    have hc : ¬ p ∣ q.choose (p ^ e) := by
      rw [hqr]; exact not_dvd_of_modEq (Desingularization.SemistableReduction.AlgClosedValuedFields.WeierstrassDivision.choose_prime_pow_mul_modEq e r) hr
    have := natDegree_coeff_eq_sub_of_not_dvd_choose p h0 hH f₀ hf₀0 (l := p ^ e) (by omega) (by rw [hf₀]; exact hc)
    rw [hf₀] at this
    exact hmin (q - p ^ e) (by omega) (by omega) _ this
  rw [hr1, mul_one] at hqr
  intro f
  by_cases hf : f = 0
  · subst hf; simp
  set d := (γ f).natDegree with hd
  by_contra hndvd
  have hrd : d % q ≠ 0 := fun h => hndvd (Nat.dvd_of_mod_eq_zero h)
  have hdq := Nat.div_add_mod d q
  have hrlt : d % q < q := Nat.mod_lt _ hq
  have hc : ¬ p ∣ d.choose (q * (d / q)) := by
    have h := Desingularization.SemistableReduction.AlgClosedValuedFields.WeierstrassDivision.choose_prime_pow_mul_add_modEq_one (p := p) e (d / q) (d % q) (by rw [← hqr]; exact hrlt)
    rw [← hqr, hdq] at h
    exact not_dvd_of_modEq h (Nat.Prime.not_dvd_one hp.out)
  have hle : q * (d / q) ≤ d := Nat.mul_div_le d q
  have := natDegree_coeff_eq_sub_of_not_dvd_choose p h0 hH f hf hle hc
  exact hmin (d % q) (by omega) hrlt _ (by rw [this]; omega)

theorem exists_monic_natDegree_eq (h0 : ∀ f, (γ f).coeff 0 = f) (hH : ∀ f l n, (γ ((γ f).coeff n)).coeff l = ((l + n).choose l : A) * (γ f).coeff (l + n))
    (Γ' : Subgroup (A ≃ₐ[κ] A)) (hcomm : ∀ g ∈ Γ', ∀ f n, (γ (g f)).coeff n = g ((γ f).coeff n))
    (o : A →ₐ[κ] κ) (hd : HasDenseOrbit Γ' o) {F : ℕ → Submodule κ A} (hF : IsUnipotentFiltration Γ' F)
    (q : ℕ) (hq : 0 < q) (hqf : ∃ f, (γ f).natDegree = q) : ∃ S, (γ S).Monic ∧ (γ S).natDegree = q := by
  let I : Submodule κ A :=
    { carrier := {x | ∃ f, (γ f).natDegree ≤ q ∧ (γ f).coeff q = x}
      add_mem' := by
        rintro _ _ ⟨f, hf, rfl⟩ ⟨f', hf', rfl⟩
        exact ⟨f + f', by rw [map_add]; exact (natDegree_add_le _ _).trans (max_le hf hf'),
          by rw [map_add, coeff_add]⟩
      zero_mem' := ⟨0, by simp, by simp⟩
      smul_mem' := by
        rintro c _ ⟨f, hf, rfl⟩
        exact ⟨c • f, by rw [map_smul]; exact (natDegree_smul_le _ _).trans hf, by rw [map_smul, Polynomial.coeff_smul]⟩ }
  have hmap : ∀ g ∈ Γ', ∀ f, γ (g f) = (γ f).map (g : A →+* A) := fun g hg f => by
    ext n; rw [coeff_map, hcomm g hg]; rfl
  have hI : ∀ g ∈ Γ', ∀ x ∈ I, g x ∈ I := by
    rintro g hg _ ⟨f, hf, rfl⟩
    refine ⟨g f, ?_, by rw [hcomm g hg]⟩
    rw [hmap g hg, natDegree_map_eq_of_injective (f := (g : A →+* A)) (fun x y h => g.injective h)]; exact hf
  obtain ⟨f₀, hf₀⟩ := hqf
  have hne : ∃ x ∈ I, x ≠ 0 := by
    refine ⟨(γ f₀).coeff q, ⟨f₀, hf₀.le, rfl⟩, ?_⟩
    rw [← hf₀]
    exact leadingCoeff_ne_zero.2 (by rintro h; rw [h, natDegree_zero] at hf₀; omega)
  obtain ⟨u, ⟨f₁, hf₁, rfl⟩, hu0, hfix⟩ := exists_ne_zero_invariant_of_isUnipotentFiltration hF I hI hne
  set u := (γ f₁).coeff q
  have hconst : u = algebraMap κ A (o u) := by
    rw [← sub_eq_zero]
    refine hd _ fun g hg => ?_
    rw [map_sub, AlgEquiv.commutes, hfix g hg, map_sub, AlgHom.commutes, Algebra.algebraMap_self,
      RingHom.id_apply, sub_self]
  have hc0 : o u ≠ 0 := fun h => hu0 (by rw [hconst, h, map_zero])
  refine ⟨(o u)⁻¹ • f₁, ?_⟩
  have hcq : (γ ((o u)⁻¹ • f₁)).coeff q = 1 := by
    rw [map_smul, Polynomial.coeff_smul, Algebra.smul_def]
    show algebraMap κ A (o u)⁻¹ * u = 1
    rw [hconst, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, ← map_mul,
      inv_mul_cancel₀ hc0, map_one]
  have hdeg : (γ ((o u)⁻¹ • f₁)).natDegree = q := by
    refine le_antisymm ?_ (le_natDegree_of_ne_zero (by rw [hcq]; exact one_ne_zero))
    rw [map_smul]; exact (natDegree_smul_le _ _).trans hf₁
  refine ⟨?_, hdeg⟩
  rw [Monic, leadingCoeff, hdeg, hcq]

end

end Desingularization.SemistableReduction.UniversalPolydiscs.UnipotentInvariants
