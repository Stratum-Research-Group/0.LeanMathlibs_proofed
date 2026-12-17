import Desingularization.SemistableReduction.PthRootSeries.RadicialFiberPredicates
import Desingularization.CompleteValuedFields.SupNormEvalTsum
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.VirtualCoordinateDefs
import Desingularization.CompleteValuedFields.VanishesBelowDegree
import Desingularization.SemistableReduction.PthRootSeries.IterateFrobeniusInv
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.BaseFiberDescent
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable {S : Type u} [CommRing S] {m : ℕ}

def IndepOfVar (i : Fin m) (F : MvPowerSeries (Fin m) S) : Prop :=
  ∀ J : Fin m →₀ ℕ, J i ≠ 0 → coeff J F = 0

theorem IndepOfVar.mul {i : Fin m} {F G : MvPowerSeries (Fin m) S} (hF : IndepOfVar i F) (hG : IndepOfVar i G) :
    IndepOfVar i (F * G) := by
  classical
  intro J hJ
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  by_cases h1 : x.1 i = 0
  · have h2 : x.2 i ≠ 0 := by
      intro h2; apply hJ; rw [← hx, Finsupp.add_apply, h1, h2]
    rw [hG _ h2, mul_zero]
  · rw [hF _ h1, zero_mul]

theorem indepOfVar_one (i : Fin m) : IndepOfVar i (1 : MvPowerSeries (Fin m) S) := by
  classical
  intro J hJ; rw [coeff_one, if_neg]; rintro rfl; exact hJ rfl

theorem IndepOfVar.pow {i : Fin m} {F : MvPowerSeries (Fin m) S} (hF : IndepOfVar i F) (e : ℕ) :
    IndepOfVar i (F ^ e) := by
  induction e with
  | zero => simpa using indepOfVar_one (S := S) i
  | succ e ih => rw [pow_succ]; exact ih.mul hF

theorem IndepOfVar.prod {ι : Type*} (s : Finset ι) {i : Fin m} (F : ι → MvPowerSeries (Fin m) S)
    (h : ∀ k ∈ s, IndepOfVar i (F k)) : IndepOfVar i (∏ k ∈ s, F k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using indepOfVar_one (S := S) i
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

theorem indepOfVar_C_add_X (a : S) {k i : Fin m} (hk : k ≠ i) : IndepOfVar i (C a + X k) := by
  classical
  intro J hJ
  rw [map_add, coeff_C, coeff_X, if_neg, if_neg, add_zero]
  · rintro rfl; exact hJ (by simp [hk])
  · rintro rfl; exact hJ (by simp)

theorem pos_and_le_of_le_single {i : Fin m} {n : ℕ} {x : Fin m →₀ ℕ} (hx : x ≤ Finsupp.single i n) (h0 : x ≠ 0) :
    0 < x i ∧ x i ≤ n := by
  classical
  have hle : x i ≤ n := by simpa using hx i
  refine ⟨Nat.pos_of_ne_zero fun hi => h0 ?_, hle⟩
  ext k
  by_cases hk : k = i
  · subst hk; simpa using hi
  · have := hx k; simp [Ne.symm hk] at this; simpa using this

theorem coeff_single_mul_of_indepOfVar (i : Fin m) (n : ℕ) (A' B' : MvPowerSeries (Fin m) S) (hB : IndepOfVar i B') :
    coeff (Finsupp.single i n) (A' * B') = coeff (Finsupp.single i n) A' * constantCoeff B' := by
  classical
  rw [coeff_mul, Finset.sum_eq_single (Finsupp.single i n, 0)]
  · simp
  · intro x hx hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    by_cases h2 : x.2 = 0
    · exfalso; apply hne; ext <;> simp [← hx, h2]
    · have hle : x.2 ≤ Finsupp.single i n := by rw [← hx]; exact le_add_self
      rw [hB _ (pos_and_le_of_le_single hle h2).1.ne', mul_zero]
  · intro h; exfalso; exact h (by simp)

theorem coeff_single_C_add_X_pow (a : S) (i : Fin m) (e n : ℕ) :
    coeff (Finsupp.single i n) ((C a + X i) ^ e) = (e.choose n : S) * a ^ (e - n) := by
  classical
  rw [add_comm, add_pow, map_sum]
  have ht : ∀ t, coeff (Finsupp.single i n) (X i ^ t * C a ^ (e - t) * ((e.choose t : ℕ) : MvPowerSeries (Fin m) S))
      = if t = n then (e.choose n : S) * a ^ (e - n) else 0 := by
    intro t
    have : X i ^ t * C a ^ (e - t) * ((e.choose t : ℕ) : MvPowerSeries (Fin m) S) =
        C ((e.choose t : S) * a ^ (e - t)) * X i ^ t := by
      rw [map_mul, map_pow, map_natCast]; ring
    rw [this, coeff_C_mul, coeff_X_pow]
    by_cases h : t = n
    · subst h; simp
    · rw [if_neg, if_neg h, mul_zero]
      intro h'; exact h (Finsupp.single_injective i h').symm
  simp only [ht]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Finset.mem_range, not_lt] at h
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]

theorem coeff_single_prod_C_add_X_pow (a : Fin m → S) (e : Fin m → ℕ) (i : Fin m) (n : ℕ) :
    coeff (Finsupp.single i n) (∏ k, (C (a k) + X k) ^ e k) =
      ((e i).choose n : S) * ∏ k, a k ^ (Function.update e i (e i - n) k) := by
  classical
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  rw [coeff_single_mul_of_indepOfVar i n _ _ (IndepOfVar.prod _ _ fun k hk => (indepOfVar_C_add_X _ (Finset.ne_of_mem_erase hk)).pow _),
    coeff_single_C_add_X_pow, map_prod]
  simp only [Function.update_self, map_pow, map_add, constantCoeff_C, constantCoeff_X, add_zero]
  rw [mul_assoc]
  congr 2
  refine Finset.prod_congr rfl fun k hk => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]

theorem prod_X_pow_eq_monomial (e : Fin m → ℕ) :
    ∏ k, (X k : MvPowerSeries (Fin m) S) ^ e k = monomial (Finsupp.equivFunOnFinite.symm e) 1 := by
  classical
  have h : ∀ s : Finset (Fin m), ∏ k ∈ s, (X k : MvPowerSeries (Fin m) S) ^ e k =
      monomial (∑ k ∈ s, Finsupp.single k (e k)) 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, X_pow_eq, monomial_mul_monomial, one_mul]
  have he : (∑ k, Finsupp.single k (e k)) = Finsupp.equivFunOnFinite.symm e := by
    ext k; rw [Finsupp.finsetSum_apply]; simp [Finsupp.single_apply]
  rw [h, he]
end

section
variable {p : ℕ} [hp : Fact p.Prime] {S : Type u} [CommRing S] [CharP S p] {m : ℕ}

theorem coeff_single_mul_pow_char_pow (Y Z : MvPowerSeries (Fin m) S) (i : Fin m) (n N : ℕ) (hn : n < p ^ N) :
    coeff (Finsupp.single i n) (Y * Z ^ p ^ N) =
      coeff (Finsupp.single i n) Y * (constantCoeff Z) ^ p ^ N := by
  classical
  have hq : p ^ N ≠ 0 := pow_ne_zero N hp.out.ne_zero
  rw [pow_eq_expand_map_iterateFrobenius (p := p) N Z, coeff_mul, Finset.sum_eq_single (Finsupp.single i n, 0)]
  · simp only [coeff_zero_eq_constantCoeff_apply, constantCoeff_expand]
    congr 1
  · intro x hx hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    by_cases h2 : x.2 = 0
    · exfalso; apply hne; ext <;> simp [← hx, h2]
    · have hle : x.2 ≤ Finsupp.single i n := by rw [← hx]; exact le_add_self
      obtain ⟨h3, h4⟩ := pos_and_le_of_le_single hle h2
      rw [coeff_expand_of_not_dvd (p ^ N) hq _ (i := i), mul_zero]
      intro hd; exact absurd (Nat.le_of_dvd h3 hd) (by omega)
  · intro h; exfalso; exact h (by simp)
end

theorem coeff_natCast_mul {R : Type u} [CommRing R] {σ : Type} (c : ℕ) (Y : MvPowerSeries σ R)
    (K : σ →₀ ℕ) : coeff K ((c : MvPowerSeries σ R) * Y) = (c : R) * coeff K Y := by
  rw [← map_natCast (C (σ := σ) (R := R)) c, coeff_C_mul]

theorem scaleAddIndex_mod {m : ℕ} (q : ℕ) (s : Fin m → Fin q) (I : Fin m →₀ ℕ) (k : Fin m) :
    (scaleAddIndex q s I) k % q = s k := by
  simp [scaleAddIndex, Nat.mod_eq_of_lt (s k).2]

theorem scaleAddIndex_div_eq {m : ℕ} (q : ℕ) (hq : q ≠ 0) (s : Fin m → Fin q) (I : Fin m →₀ ℕ) :
    (Finsupp.equivFunOnFinite.symm fun k => (scaleAddIndex q s I) k / q) = I := by
  ext k
  simp only [scaleAddIndex, Finsupp.coe_equivFunOnFinite_symm, Finsupp.coe_add, Finsupp.coe_smul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [Nat.mul_add_div (Nat.pos_of_ne_zero hq), Nat.div_eq_of_lt (s k).isLt, add_zero]

theorem algHom_apply_C {P : Type u} [Field P] {m : ℕ} {T : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P →ₐ[P] MvPowerSeries (Fin m) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P)} (c : P) :
    T (C c) = C (C c) := by
  have e1 : (C c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) = algebraMap P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) c := by
    rw [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
  rw [e1, T.commutes, MvPowerSeries.algebraMap_apply, ← e1]

theorem expand_eq_subst_X_pow {R : Type u} [CommRing R] {σ : Type} (q : ℕ) (hq : q ≠ 0) (h : MvPowerSeries σ R) :
    expand q hq h = subst (fun s => (X s : MvPowerSeries σ R) ^ q) h := by
  rw [expand, MvPowerSeries.substAlgHom_apply]

theorem coeff_monomial_mul_expand {R : Type u} [CommRing R] {m : ℕ} (q : ℕ) (hq : q ≠ 0) (e : Fin m → ℕ)
    (he : ∀ k, e k < q) (g : MvPowerSeries (Fin m) R) (K : Fin m →₀ ℕ) :
    coeff K (monomial (Finsupp.equivFunOnFinite.symm e) 1 * expand q hq g) =
      if ∀ k, K k % q = e k then coeff (Finsupp.equivFunOnFinite.symm fun k => K k / q) g else 0 := by
  have := coeff_monomialOfRem_mul_expand q hq (fun k => (⟨e k, he k⟩ : Fin q)) g K
  exact this

section
variable {p : ℕ} [hp : Fact p.Prime] {P : Type u} [NormedField P] [CharP P p] [PerfectRing P p] {m : ℕ}
include hp
open Desingularization.SemistableReduction.UniversalPolydiscs

theorem exists_expand_subst_of_isKilledByHasseDerivs {β : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P} {T : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P →ₐ[P] MvPowerSeries (Fin m) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P)}
    (hT : IsTaylorExpansionInCoords β T) (i : Fin m) (N : ℕ) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) (hf : IsKilledByHasseDerivs T i (p ^ N) f) {n : ℕ}
    (ψ : Fin m → MvPowerSeries (Fin n) P) (hψ0 : ∀ l, constantCoeff (ψ l) = 0)
    (hψ : ∀ l, l ≠ i → ∃ e, subst ψ (β l) = expand (p ^ N) (pow_ne_zero N hp.out.ne_zero) e) :
    ∃ e, subst ψ f = expand (p ^ N) (pow_ne_zero N hp.out.ne_zero) e := by
  classical
  have hq : p ^ N ≠ 0 := pow_ne_zero N hp.out.ne_zero
  have : CharP (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) p := charP_mvPowerSeries
  obtain ⟨B, hAB⟩ := exists_linearPart_mul_eq_one_of_isTaylorExpansionInCoords (p := p) hT
  set E : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P := fun l => β l - C (constantCoeff (β l)) with hEdef
  have hE0 : ∀ l, constantCoeff (E l) = 0 := fun l => by simp [E]
  have hE1 : ∀ a l, coeff (Finsupp.single l 1) (E a) =
      Matrix.of (fun a l => coeff (Finsupp.single l 1) (β a)) a l := by
    intro a l; simp [E, coeff_C]
  obtain ⟨G, hG0, hGE, hEG⟩ := exists_substInverse_of_linearPart_mul_eq_one E _ B hE0 hE1 hAB
  have hsE := hasSubst_of_constantCoeff_zero hE0
  have hsG := hasSubst_of_constantCoeff_zero hG0
  have hGinv : ∀ h : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P, subst G (subst E h) = h := by
    intro h
    rw [subst_comp_subst_apply hsE hsG]
    simp only [hGE]
    exact congrFun subst_self h
  have hEinv : ∀ h : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P, subst E (subst G h) = h := by
    intro h
    rw [subst_comp_subst_apply hsG hsE]
    simp only [hEG]
    exact congrFun subst_self h
  set F := subst G f with hF
  have hfF : f = subst E F := (hEinv f).symm
  have hTE : ∀ l, T (E l) = C (E l) + X l := by
    intro l; simp only [E, map_sub, hT.2, algHom_apply_C]; ring
  set g : (Fin m → Fin (p ^ N)) → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P := fun r => subst E (map (iterateFrobeniusInv (p := p) (R := P) N) (decompComponent (p ^ N) F r))
  have hsub_xr : ∀ r : Fin m → Fin (p ^ N), subst E (monomialOfRem (R := P) (p ^ N) r) = ∏ k, E k ^ (r k : ℕ) := by
    intro r
    rw [monomialOfRem, ← prod_X_pow_eq_monomial, ← MvPowerSeries.substAlgHom_apply hsE, map_prod]
    simp only [map_pow, MvPowerSeries.substAlgHom_apply, subst_X hsE]
  have hsub_exp : ∀ h : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P,
      subst E (expand (p ^ N) hq h) = (subst E (map (iterateFrobeniusInv (p := p) (R := P) N) h)) ^ p ^ N := by
    intro h; rw [expand_eq_map_iterateFrobeniusInv_pow (p := p) N, subst_pow hsE]
  have hf2 : f = ∑ r, (∏ k, E k ^ (r k : ℕ)) * g r ^ p ^ N := by
    have h1 : F = ∑ r, monomialOfRem (p ^ N) r * expand (p ^ N) hq (decompComponent (p ^ N) F r) := eq_sum_monomialOfRem_mul_expand_decompComponent (p ^ N) hq F
    rw [hfF]; conv_lhs => rw [h1]
    rw [← MvPowerSeries.substAlgHom_apply hsE, map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_mul, MvPowerSeries.substAlgHom_apply, MvPowerSeries.substAlgHom_apply, hsub_xr, hsub_exp]
  have hK : ∀ n', 0 < n' → n' < p ^ N →
      ∑ r : Fin m → Fin (p ^ N), (((r i : ℕ).choose n' : ℕ) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) *
        (∏ k, E k ^ (Function.update (fun k => (r k : ℕ)) i ((r i : ℕ) - n') k)) * g r ^ p ^ N = 0 := by
    intro n' h0 h1
    have := hf n' h0 h1
    rw [hf2, map_sum, map_sum] at this
    rw [← this]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_mul, map_pow, map_prod]
    simp only [map_pow, hTE]
    rw [coeff_single_mul_pow_char_pow (p := p) _ _ i n' N h1, coeff_single_prod_C_add_X_pow, hT.1]
  have hK2 : ∀ n', 0 < n' → n' < p ^ N →
      ∑ r : Fin m → Fin (p ^ N), (((r i : ℕ).choose n' : ℕ) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) *
        (∏ k, (X k : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) ^ (Function.update (fun k => (r k : ℕ)) i ((r i : ℕ) - n') k)) *
          expand (p ^ N) hq (decompComponent (p ^ N) F r) = 0 := by
    intro n' h0 h1
    have := congrArg (MvPowerSeries.substAlgHom hsG) (hK n' h0 h1)
    rw [map_sum, map_zero] at this
    rw [← this]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [map_mul, map_natCast, map_prod, map_pow, MvPowerSeries.substAlgHom_apply, hGE, g, hGinv]
    rw [expand_eq_map_iterateFrobeniusInv_pow (p := p) N]
  have hd0 : ∀ r₀ : Fin m → Fin (p ^ N), (r₀ i : ℕ) ≠ 0 → decompComponent (p ^ N) F r₀ = 0 := by
    intro r₀ hr₀
    set s : Fin m → Fin (p ^ N) := Function.update r₀ i ⟨0, Nat.pos_of_ne_zero hq⟩ with hs
    ext I
    have h := congrArg (coeff (scaleAddIndex (p ^ N) s I)) (hK2 (r₀ i : ℕ) (Nat.pos_of_ne_zero hr₀) (r₀ i).2)
    rw [map_sum, map_zero] at h
    have hterm : ∀ r : Fin m → Fin (p ^ N), coeff (scaleAddIndex (p ^ N) s I)
        ((((r i : ℕ).choose (r₀ i : ℕ) : ℕ) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) *
          (∏ k, (X k : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) ^ (Function.update (fun k => (r k : ℕ)) i ((r i : ℕ) - (r₀ i : ℕ)) k)) *
            expand (p ^ N) hq (decompComponent (p ^ N) F r)) =
        if r = r₀ then coeff I (decompComponent (p ^ N) F r₀) else 0 := by
      intro r
      have he : ∀ k, Function.update (fun k => (r k : ℕ)) i ((r i : ℕ) - (r₀ i : ℕ)) k < p ^ N := by
        intro k; by_cases hk : k = i
        · subst hk; rw [Function.update_self]; have := (r k).2; omega
        · rw [Function.update_of_ne hk]; exact (r k).2
      rw [mul_assoc, coeff_natCast_mul, prod_X_pow_eq_monomial, coeff_monomial_mul_expand _ hq _ he, scaleAddIndex_div_eq _ hq]
      simp only [scaleAddIndex_mod]
      by_cases hrr : r = r₀
      · subst hrr
        rw [if_pos, if_pos rfl, Nat.choose_self, Nat.cast_one, one_mul]
        intro k; by_cases hk : k = i
        · subst hk; simp [s]
        · simp [s, Function.update_of_ne hk]
      · rw [if_neg hrr]
        split_ifs with hc
        · have hk' : ∀ k, k ≠ i → r k = r₀ k := by
            intro k hk; have := hc k
            simp only [s, Function.update_of_ne hk] at this; exact Fin.ext this.symm
          have hi' : (r i : ℕ) ≤ r₀ i := by
            have := hc i; simp only [s, Function.update_self] at this; omega
          have hlt : (r i : ℕ) < r₀ i := by
            rcases lt_or_eq_of_le hi' with h1 | h1
            · exact h1
            · exfalso; apply hrr; funext k; by_cases hk : k = i
              · subst hk; exact Fin.ext h1
              · exact hk' k hk
          rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, zero_mul]
        · rw [mul_zero]
    rw [Finset.sum_congr rfl (fun r _ => hterm r), Finset.sum_ite_eq'] at h
    simpa using h
  have hsψ := hasSubst_of_constantCoeff_zero hψ0
  set Eψ : Fin m → MvPowerSeries (Fin n) P := fun k => subst ψ (E k) with hEψdef
  have hEψ0 : ∀ k, constantCoeff (Eψ k) = 0 := fun k => by
    simp only [Eψ]; rw [constantCoeff_subst_of_constantCoeff_eq_zero hψ0, hE0]
  have hsEψ := hasSubst_of_constantCoeff_zero hEψ0
  have hR : ∀ k, k ≠ i → Eψ k ∈ (expand (p ^ N) hq : MvPowerSeries (Fin n) P →ₐ[P] _).range := by
    intro k hk
    obtain ⟨e, he⟩ := hψ k hk
    refine ⟨e - C (constantCoeff (β k)), ?_⟩
    change expand (p ^ N) hq (e - C (constantCoeff (β k))) = subst ψ (E k)
    rw [map_sub, expand_C, ← he]
    simp only [E]; rw [subst_sub hsψ, subst_C]
  have hmem : subst ψ f ∈ (expand (p ^ N) hq : MvPowerSeries (Fin n) P →ₐ[P] _).range := by
    rw [hfF, subst_comp_subst_apply hsE hsψ]
    change subst Eψ F ∈ _
    rw [eq_sum_monomialOfRem_mul_expand_decompComponent (p ^ N) hq F]
    rw [← MvPowerSeries.substAlgHom_apply hsEψ, map_sum]
    refine Subalgebra.sum_mem _ fun r _ => ?_
    rw [map_mul, MvPowerSeries.substAlgHom_apply, MvPowerSeries.substAlgHom_apply]
    by_cases hri : (r i : ℕ) = 0
    · refine Subalgebra.mul_mem _ ?_ ?_
      · rw [monomialOfRem, ← prod_X_pow_eq_monomial, ← MvPowerSeries.substAlgHom_apply hsEψ, map_prod]
        refine Subalgebra.prod_mem _ fun k _ => ?_
        rw [map_pow, MvPowerSeries.substAlgHom_apply, subst_X hsEψ]
        by_cases hk : k = i
        · subst hk; rw [hri, pow_zero]; exact Subalgebra.one_mem _
        · exact Subalgebra.pow_mem _ (hR k hk) _
      · rw [expand_eq_subst_X_pow, subst_comp_subst_apply (HasSubst.X_pow hq) hsEψ]
        have e1 : (fun s => subst Eψ ((X s : MvPowerSeries (Fin m) P) ^ p ^ N)) =
            fun s => expand (p ^ N) hq (map (iterateFrobenius P p N) (Eψ s)) := by
          funext s; rw [subst_pow hsEψ, subst_X hsEψ, pow_eq_expand_map_iterateFrobenius (p := p) N]
        rw [e1, ← expand_subst (p ^ N) hq (hasSubst_of_constantCoeff_zero (fun s => by
          rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
            hEψ0, map_zero]))]
        exact ⟨_, rfl⟩
    · have h0 : subst Eψ (0 : MvPowerSeries (Fin m) P) = 0 := by
        rw [← MvPowerSeries.substAlgHom_apply hsEψ, map_zero]
      rw [hd0 r hri, map_zero, h0, mul_zero]
      exact Subalgebra.zero_mem _
  obtain ⟨e, he⟩ := hmem
  exact ⟨e, he.symm⟩
end
end Desingularization.SemistableReduction.ArtinSchreierDiscs.BaseFiberDescent
