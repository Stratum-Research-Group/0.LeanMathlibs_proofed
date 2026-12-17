import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.PowerSeriesSystem
open MvPolynomial

universe u

namespace Desingularization.LogResolution.ThickLocalUniformization.NondegenerateZeros
open Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions

variable {Ω : Type u} [NormedField Ω]

section
variable {A : Type*} [CommRing A] {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]

noncomputable def directionalDeriv (θ : A →+* Ω) (val w : σ → Ω) (P : MvPolynomial σ A) : Ω :=
  ∑ v, eval₂ θ val (pderiv v P) * w v

variable (θ : A →+* Ω) (val w : σ → Ω)

@[simp] theorem directionalDeriv_C (a : A) : directionalDeriv θ val w (C a) = 0 := by simp [directionalDeriv]

@[simp] theorem directionalDeriv_X (v : σ) : directionalDeriv θ val w (X v) = w v := by
  unfold directionalDeriv
  rw [Finset.sum_eq_single v]
  · simp
  · intro b _ hb; rw [pderiv_X_of_ne hb.symm]; simp
  · simp

@[simp] theorem directionalDeriv_add (P Q : MvPolynomial σ A) : directionalDeriv θ val w (P + Q) = directionalDeriv θ val w P + directionalDeriv θ val w Q := by
  simp [directionalDeriv, add_mul, Finset.sum_add_distrib]

@[simp] theorem directionalDeriv_sub (P Q : MvPolynomial σ A) : directionalDeriv θ val w (P - Q) = directionalDeriv θ val w P - directionalDeriv θ val w Q := by
  simp [directionalDeriv, sub_mul, Finset.sum_sub_distrib]

@[simp] theorem directionalDeriv_mul (P Q : MvPolynomial σ A) :
    directionalDeriv θ val w (P * Q) = eval₂ θ val P * directionalDeriv θ val w Q + eval₂ θ val Q * directionalDeriv θ val w P := by
  simp only [directionalDeriv, Derivation.leibniz, smul_eq_mul, eval₂_add, eval₂_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun v _ => by ring

@[simp] theorem directionalDeriv_one : directionalDeriv θ val w (1 : MvPolynomial σ A) = 0 := by simp [directionalDeriv]

theorem directionalDeriv_sum {J : Type*} (s : Finset J) (P : J → MvPolynomial σ A) :
    directionalDeriv θ val w (∑ j ∈ s, P j) = ∑ j ∈ s, directionalDeriv θ val w (P j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [directionalDeriv]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, directionalDeriv_add, ih]

theorem directionalDeriv_pow_char (p : ℕ) [CharP Ω p] (P : MvPolynomial σ A) : directionalDeriv θ val w (P ^ p) = 0 := by
  unfold directionalDeriv
  refine Finset.sum_eq_zero fun v _ => ?_
  rw [Derivation.leibniz_pow, nsmul_eq_mul, eval₂_mul]
  have : eval₂ θ val (p : MvPolynomial σ A) = 0 := by
    rw [← coe_eval₂Hom, map_natCast, CharP.cast_eq_zero]
  rw [this, zero_mul, zero_mul]

theorem directionalDeriv_rename (r : τ → σ) (P : MvPolynomial τ A) :
    directionalDeriv θ val w (rename r P) = directionalDeriv θ (val ∘ r) (w ∘ r) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => rw [map_add, directionalDeriv_add, directionalDeriv_add, hP, hQ]
  | mul_X P v hP => rw [map_mul, rename_X, directionalDeriv_mul, directionalDeriv_mul, hP, directionalDeriv_X, directionalDeriv_X, eval₂_rename, eval₂_X, eval₂_X]; rfl

theorem eval₂_map_and_directionalDeriv_map {B : Type*} [CommRing B] (f : A →+* B) (θ' : B →+* Ω) (g : Ω →+* Ω) (h : ∀ a, θ' (f a) = g (θ a))
    (P : MvPolynomial σ A) :
    eval₂ θ' (g ∘ val) (map f P) = g (eval₂ θ val P) ∧ directionalDeriv θ' (g ∘ val) (g ∘ w) (map f P) = g (directionalDeriv θ val w P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [h]
  | add P Q hP hQ => simp [hP.1, hP.2, hQ.1, hQ.2]
  | mul_X P v hP => simp [hP.1, hP.2]
end

section
variable {κ : Subfield Ω} {ν ν' : Type} [Fintype ν] [DecidableEq ν] [Fintype ν'] [DecidableEq ν']

noncomputable def evalSeries (φ : MvPowerSeries ν κ) (z : ν → Ω) : Ω := ∑' d : ν →₀ ℕ, (φ d : Ω) * ∏ i, z i ^ d i

noncomputable def evalPartialDeriv (φ : MvPowerSeries ν κ) (z : ν → Ω) (i : ν) : Ω :=
  ∑' d : ν →₀ ℕ, ((φ d : Ω) * (d i : Ω)) * ∏ i', z i' ^ ((d - Finsupp.single i 1 : ν →₀ ℕ) i')

def reindex (e : ν ≃ ν') (φ : MvPowerSeries ν κ) : MvPowerSeries ν' κ := fun d => φ (Finsupp.equivMapDomain e.symm d)

theorem evalSeries_reindex (e : ν ≃ ν') (φ : MvPowerSeries ν κ) (z : ν' → Ω) : evalSeries (reindex e φ) z = evalSeries φ (z ∘ e) := by
  unfold evalSeries
  rw [← (Finsupp.equivCongrLeft (M := ℕ) e).tsum_eq]
  refine tsum_congr fun d => ?_
  have h1 : Finsupp.equivMapDomain e.symm (Finsupp.equivCongrLeft e d) = d := by ext x; simp
  simp only [reindex, h1]
  congr 1
  exact (Fintype.prod_equiv e _ _ fun i => by simp).symm

theorem evalPartialDeriv_reindex (e : ν ≃ ν') (φ : MvPowerSeries ν κ) (z : ν' → Ω) (i : ν) :
    evalPartialDeriv (reindex e φ) z (e i) = evalPartialDeriv φ (z ∘ e) i := by
  unfold evalPartialDeriv
  rw [← (Finsupp.equivCongrLeft (M := ℕ) e).tsum_eq]
  refine tsum_congr fun d => ?_
  have h1 : Finsupp.equivMapDomain e.symm (Finsupp.equivCongrLeft e d) = d := by ext x; simp
  simp only [reindex, h1]
  congr 1
  · simp
  · refine (Fintype.prod_equiv e _ _ fun j => ?_).symm
    simp [Finsupp.single_apply]
end

section
variable {κ L : Subfield Ω} {ι ρ : Type} {ν : ρ → Type} [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ]
  [∀ l, Fintype (ν l)] [∀ l, DecidableEq (ν l)]

noncomputable def evalVars (arg : ∀ l, ν l → ι) (φ : ∀ l, MvPowerSeries (ν l) κ) (y : ι → Ω) : ι ⊕ ρ → Ω :=
  Sum.elim y fun l => evalSeries (φ l) fun i => y (arg l i)

noncomputable def tangentVector (arg : ∀ l, ν l → ι) (φ : ∀ l, MvPowerSeries (ν l) κ) (y u : ι → Ω) : ι ⊕ ρ → Ω :=
  Sum.elim u fun l => ∑ i, evalPartialDeriv (φ l) (fun i => y (arg l i)) i * u (arg l i)

def IsNondegenerateZero (arg : ∀ l, ν l → ι) (φ : ∀ l, MvPowerSeries (ν l) κ) (G : ι → MvPolynomial (ι ⊕ ρ) L) (y : ι → Ω)
    (Lc : Set Ω) : Prop :=
  (∀ j, y j ∈ Lc) ∧ (∀ l i, ‖y (arg l i)‖ < 1) ∧ (∀ j, eval₂ L.subtype (evalVars arg φ y) (G j) = 0) ∧
    ∀ u, (∀ j, directionalDeriv L.subtype (evalVars arg φ y) (tangentVector arg φ y u) (G j) = 0) → u = 0

theorem jacobian_mulVec (S : PowerSeriesSystem κ L) (y u : Fin S.m → Ω) (j : Fin S.m) :
    (S.jacobian y).mulVec u j = directionalDeriv L.subtype (evalVars S.arg S.φ y) (tangentVector S.arg S.φ y u) (S.G j) := by
  have hv : evalVars S.arg S.φ y = Sum.elim y (S.seriesValue y) := rfl
  rw [hv]
  unfold directionalDeriv
  rw [Fintype.sum_sum_type]
  simp only [Matrix.mulVec, dotProduct, PowerSeriesSystem.jacobian, Matrix.of_apply, add_mul, Finset.sum_add_distrib, Finset.sum_mul,
    tangentVector, Sum.elim_inl, Sum.elim_inr]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [mul_assoc (eval₂ _ _ _), ← Finset.mul_sum]
  congr 1
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single (S.arg l i)]
  · rw [if_pos rfl]; rfl
  · intro b _ hb; rw [if_neg (Ne.symm hb), zero_mul]
  · simp

theorem isSimpleZero_iff_isNondegenerateZero (S : PowerSeriesSystem κ L) (y : Fin S.m → Ω) :
    S.IsSimpleZero y ↔ IsNondegenerateZero S.arg S.φ S.G y (closure (L : Set Ω)) := by
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ?_))
  rw [Ne, ← Matrix.exists_mulVec_eq_zero_iff]
  constructor
  · intro h u hu
    by_contra hne
    refine h ⟨u, hne, funext fun j => ?_⟩
    rw [jacobian_mulVec, hu j]; rfl
  · rintro h ⟨u, hne, hu⟩
    refine hne (h u fun j => ?_)
    rw [← jacobian_mulVec, hu]; rfl

theorem mem_sharpClosure_of_isNondegenerateZero {arg : ∀ l, ν l → ι} {φ : ∀ l, MvPowerSeries (ν l) κ} {G : ι → MvPolynomial (ι ⊕ ρ) L} {y : ι → Ω}
    (hS : IsNondegenerateZero arg φ G y (closure (L : Set Ω))) (j : ι) : y j ∈ sharpClosure κ L := by
  obtain ⟨m, ⟨e⟩⟩ : ∃ m, Nonempty (ι ≃ Fin m) := ⟨_, ⟨Fintype.equivFin ι⟩⟩
  obtain ⟨r, ⟨f⟩⟩ : ∃ r, Nonempty (ρ ≃ Fin r) := ⟨_, ⟨Fintype.equivFin ρ⟩⟩
  have hc : ∀ l, ∃ n, Nonempty (ν l ≃ Fin n) := fun l => ⟨_, ⟨Fintype.equivFin _⟩⟩
  choose n hn using hc
  have c := fun l => (hn l).some
  let arg' : ∀ l : Fin r, Fin (n (f.symm l)) → Fin m := fun l i => e (arg _ ((c _).symm i))
  let φ' : ∀ l : Fin r, MvPowerSeries (Fin (n (f.symm l))) κ := fun l => reindex (c _) (φ (f.symm l))
  let y' : Fin m → Ω := fun a => y (e.symm a)
  have hz : ∀ l, (fun i => y' (arg' l i)) ∘ c (f.symm l) = fun i => y (arg (f.symm l) i) := fun l => by
    funext i; simp [y', arg']
  have hval : evalVars arg' φ' y' ∘ Sum.map e f = evalVars arg φ y := by
    funext v
    rcases v with a | l
    · simp [evalVars, y']
    · have : ∀ l', evalVars arg' φ' y' (Sum.inr l') = evalVars arg φ y (Sum.inr (f.symm l')) := fun l' => by
        simp only [evalVars, Sum.elim_inr, φ']
        rw [evalSeries_reindex, hz]
      have h2 := this (f l)
      rw [Equiv.symm_apply_apply] at h2
      exact h2
  have htan : ∀ u, tangentVector arg' φ' y' u ∘ Sum.map e f = tangentVector arg φ y (u ∘ e) := by
    intro u
    funext v
    rcases v with a | l
    · rfl
    · have : ∀ l', tangentVector arg' φ' y' u (Sum.inr l') = tangentVector arg φ y (u ∘ e) (Sum.inr (f.symm l')) := fun l' => by
        simp only [tangentVector, Sum.elim_inr, φ']
        refine (Fintype.sum_equiv (c (f.symm l')) _ _ fun i => ?_).symm
        rw [evalPartialDeriv_reindex, hz]
        simp [arg']
      have h2 := this (f l)
      rw [Equiv.symm_apply_apply] at h2
      exact h2
  have hG : IsNondegenerateZero arg' φ' (fun a => rename (Sum.map e f) (G (e.symm a))) y' (closure (L : Set Ω)) := by
    refine ⟨fun a => hS.1 _, fun l i => ?_, fun a => ?_, fun u hu => ?_⟩
    · have := hS.2.1 (f.symm l) ((c _).symm i)
      simpa [y', arg'] using this
    · rw [eval₂_rename, hval]; exact hS.2.2.1 _
    · have h0 : u ∘ e = 0 := hS.2.2.2 _ fun a => by
        have := hu (e a)
        rwa [directionalDeriv_rename, hval, htan, Equiv.symm_apply_apply] at this
      funext a
      simpa using congrFun h0 (e.symm a)
  exact ⟨⟨m, r, fun l => n (f.symm l), arg', φ', fun a => rename (Sum.map e f) (G (e.symm a))⟩, y', e j,
    (isSimpleZero_iff_isNondegenerateZero ⟨m, r, fun l => n (f.symm l), arg', φ', _⟩ y').2 hG, by simp [y']⟩
end

end Desingularization.LogResolution.ThickLocalUniformization.NondegenerateZeros
