import Desingularization.LogResolution.ThickLocalUniformization.NondegenerateZero
open MvPolynomial

universe u

namespace Desingularization.LogResolution.ThickLocalUniformization.NondegenerateZeros
open Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions

variable {Ω : Type u} [NormedField Ω] {κ L : Subfield Ω}

theorem sharpClosure_subset_closure : sharpClosure κ L ⊆ closure (L : Set Ω) := by
  rintro z ⟨S, y, j, h, rfl⟩; exact h.1 j

section
variable {ι ρ μ : Type} {ν : ρ → Type} [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ] [Fintype μ] [DecidableEq μ]
  [∀ l, Fintype (ν l)] [∀ l, DecidableEq (ν l)]

theorem mem_sharpClosure_of_nondegenerate_zero_with_params (c : μ → Ω) (hc : ∀ m, c m ∈ sharpClosure κ L) (arg : ∀ l, ν l → ι) (φ : ∀ l, MvPowerSeries (ν l) κ)
    (G : ι → MvPolynomial ((ι ⊕ ρ) ⊕ μ) L) (y : ι → Ω) (hy : ∀ j, y j ∈ closure (L : Set Ω))
    (hs : ∀ l i, ‖y (arg l i)‖ < 1) (h0 : ∀ j, eval₂ L.subtype (Sum.elim (evalVars arg φ y) c) (G j) = 0)
    (hi : ∀ u, (∀ j, directionalDeriv L.subtype (Sum.elim (evalVars arg φ y) c) (Sum.elim (tangentVector arg φ y u) 0) (G j) = 0) → u = 0)
    (j : ι) : y j ∈ sharpClosure κ L := by
  choose S Y J hS hJ using hc
  have hG := fun m => (isSimpleZero_iff_isNondegenerateZero (S m) (Y m)).1 (hS m)
  let ν' : (ρ ⊕ Σ m, Fin (S m).r) → Type := fun l => match l with
    | .inl l => ν l
    | .inr x => Fin ((S x.1).n x.2)
  letI : ∀ l, Fintype (ν' l) := fun l => match l with
    | .inl l => inferInstanceAs (Fintype (ν l))
    | .inr x => inferInstanceAs (Fintype (Fin ((S x.1).n x.2)))
  letI : ∀ l, DecidableEq (ν' l) := fun l => match l with
    | .inl l => inferInstanceAs (DecidableEq (ν l))
    | .inr x => inferInstanceAs (DecidableEq (Fin ((S x.1).n x.2)))
  let arg' : ∀ l, ν' l → ι ⊕ Σ m, Fin (S m).m := fun l => match l with
    | .inl l => fun i => .inl (arg l i)
    | .inr x => fun i => .inr ⟨x.1, (S x.1).arg x.2 i⟩
  let φ' : ∀ l, MvPowerSeries (ν' l) κ := fun l => match l with
    | .inl l => φ l
    | .inr x => (S x.1).φ x.2
  let y' : (ι ⊕ Σ m, Fin (S m).m) → Ω := Sum.elim y fun x => Y x.1 x.2
  let r₂ : (ι ⊕ ρ) ⊕ μ → (ι ⊕ Σ m, Fin (S m).m) ⊕ (ρ ⊕ Σ m, Fin (S m).r) :=
    Sum.elim (Sum.map .inl .inl) fun m => .inl (.inr ⟨m, J m⟩)
  let r : ∀ m, Fin (S m).m ⊕ Fin (S m).r → (ι ⊕ Σ m, Fin (S m).m) ⊕ (ρ ⊕ Σ m, Fin (S m).r) :=
    fun m => Sum.map (fun a => .inr ⟨m, a⟩) fun l => .inr ⟨m, l⟩
  have v₂ : evalVars arg' φ' y' ∘ r₂ = Sum.elim (evalVars arg φ y) c := by
    funext v
    rcases v with (a | l) | m
    · rfl
    · rfl
    · exact (hJ m).symm
  have vm : ∀ m, evalVars arg' φ' y' ∘ r m = evalVars (S m).arg (S m).φ (Y m) := fun m => by
    funext v
    rcases v with a | l <;> rfl
  have tm : ∀ u m, tangentVector arg' φ' y' u ∘ r m = tangentVector (S m).arg (S m).φ (Y m) fun a => u (.inr ⟨m, a⟩) := fun u m => by
    funext v
    rcases v with a | l <;> rfl
  have key : IsNondegenerateZero arg' φ' (Sum.elim (fun j => rename r₂ (G j)) fun x => rename (r x.1) ((S x.1).G x.2)) y'
      (closure (L : Set Ω)) := by
    refine ⟨?_, ?_, ?_, fun u hu => ?_⟩
    · rintro (a | x)
      · exact hy a
      · exact (hG x.1).1 x.2
    · rintro (l | x) i
      · exact hs l i
      · exact (hG x.1).2.1 x.2 i
    · rintro (a | x)
      · rw [Sum.elim_inl, eval₂_rename, v₂]; exact h0 a
      · rw [Sum.elim_inr, eval₂_rename, vm]; exact (hG x.1).2.2.1 x.2
    · have h1 : ∀ m a, u (.inr ⟨m, a⟩) = 0 := fun m a =>
        congrFun ((hG m).2.2.2 (fun a => u (.inr ⟨m, a⟩)) fun b => by
          have := hu (.inr ⟨m, b⟩)
          rwa [Sum.elim_inr, directionalDeriv_rename, vm, tm] at this) a
      have t₂ : tangentVector arg' φ' y' u ∘ r₂ = Sum.elim (tangentVector arg φ y fun a => u (.inl a)) 0 := by
        funext v
        rcases v with (a | l) | m
        · rfl
        · rfl
        · exact h1 m _
      have h2 := hi (fun a => u (.inl a)) fun b => by
        have := hu (.inl b)
        rwa [Sum.elim_inl, directionalDeriv_rename, v₂, t₂] at this
      funext v
      rcases v with a | x
      · exact congrFun h2 a
      · exact h1 x.1 x.2
  exact mem_sharpClosure_of_isNondegenerateZero key (.inl j)
end

theorem mem_sharpClosure_of_simple_root_of_one_unknown {μ : Type} [Fintype μ] [DecidableEq μ] (c : μ → Ω) (hc : ∀ m, c m ∈ sharpClosure κ L) (z : Ω)
    (hz : z ∈ closure (L : Set Ω)) (G : MvPolynomial ((Unit ⊕ Empty) ⊕ μ) L)
    (h0 : ∀ v : (Unit ⊕ Empty) → Ω, v (.inl ()) = z → eval₂ L.subtype (Sum.elim v c) G = 0)
    (hi : ∀ v w : (Unit ⊕ Empty) → Ω, v (.inl ()) = z → directionalDeriv L.subtype (Sum.elim v c) (Sum.elim w 0) G = 0 →
      w (.inl ()) = 0) : z ∈ sharpClosure κ L :=
  mem_sharpClosure_of_nondegenerate_zero_with_params (ι := Unit) (ρ := Empty) (ν := fun _ => Empty) c hc (fun l => l.elim) (fun l => l.elim) (fun _ => G) (fun _ => z)
    (fun _ => hz) (fun l => l.elim) (fun _ => h0 _ rfl) (fun u hu => funext fun _ => hi _ _ rfl (hu ())) ()

theorem mem_sharpClosure_of_mem {z : Ω} (hz : z ∈ L) : z ∈ sharpClosure κ L :=
  mem_sharpClosure_of_simple_root_of_one_unknown (μ := Empty) (fun m => m.elim) (fun m => m.elim) z (subset_closure hz) (X (.inl (.inl ())) - C ⟨z, hz⟩)
    (fun v hv => by simp [hv]) fun v w _ h => by simpa using h

theorem mem_closure_iff_mem_topologicalClosure {z : Ω} : z ∈ closure (L : Set Ω) ↔ z ∈ L.topologicalClosure := Iff.rfl

def sharpClosureSubfield (κ L : Subfield Ω) : Subfield Ω where
  carrier := sharpClosure κ L
  one_mem' := mem_sharpClosure_of_mem L.one_mem
  zero_mem' := mem_sharpClosure_of_mem L.zero_mem
  add_mem' := fun {a b} ha hb =>
    mem_sharpClosure_of_simple_root_of_one_unknown (μ := Bool) (fun m => cond m a b) (fun m => by cases m; exacts [hb, ha]) (a + b)
      (mem_closure_iff_mem_topologicalClosure.2 (add_mem (mem_closure_iff_mem_topologicalClosure.1 (sharpClosure_subset_closure ha)) (mem_closure_iff_mem_topologicalClosure.1 (sharpClosure_subset_closure hb))))
      (X (.inl (.inl ())) - (X (.inr true) + X (.inr false))) (fun v hv => by simp [hv]) fun v w _ h => by simpa using h
  mul_mem' := fun {a b} ha hb =>
    mem_sharpClosure_of_simple_root_of_one_unknown (μ := Bool) (fun m => cond m a b) (fun m => by cases m; exacts [hb, ha]) (a * b)
      (mem_closure_iff_mem_topologicalClosure.2 (mul_mem (mem_closure_iff_mem_topologicalClosure.1 (sharpClosure_subset_closure ha)) (mem_closure_iff_mem_topologicalClosure.1 (sharpClosure_subset_closure hb))))
      (X (.inl (.inl ())) - X (.inr true) * X (.inr false)) (fun v hv => by simp [hv]) fun v w _ h => by simpa using h
  neg_mem' := fun {a} ha =>
    mem_sharpClosure_of_simple_root_of_one_unknown (μ := Unit) (fun _ => a) (fun _ => ha) (-a) (mem_closure_iff_mem_topologicalClosure.2 (neg_mem (mem_closure_iff_mem_topologicalClosure.1 (sharpClosure_subset_closure ha))))
      (X (.inl (.inl ())) + X (.inr ())) (fun v hv => by simp [hv]) fun v w _ h => by simpa using h
  inv_mem' := fun a ha => by
    by_cases h0 : a = 0
    · rw [h0, inv_zero]; exact mem_sharpClosure_of_mem L.zero_mem
    · exact mem_sharpClosure_of_simple_root_of_one_unknown (μ := Unit) (fun _ => a) (fun _ => ha) a⁻¹ (mem_closure_iff_mem_topologicalClosure.2 (inv_mem (mem_closure_iff_mem_topologicalClosure.1 (sharpClosure_subset_closure ha))))
        (X (.inl (.inl ())) * X (.inr ()) - 1) (fun v hv => by simp [hv, h0]) fun v w _ h => by simpa [h0] using h

noncomputable def liftCoeffs {σ μ : Type} [Fintype σ] {A B : Type*} [CommRing A] [CommRing B] (P : MvPolynomial σ A)
    (a : P.support → μ) : MvPolynomial (σ ⊕ μ) B :=
  ∑ d : P.support, X (.inr (a d)) * ∏ v, X (.inl v) ^ (d : σ →₀ ℕ) v

theorem eq_sum_coeff_mul_prod_X_pow {σ : Type} [Fintype σ] {A : Type*} [CommRing A] (P : MvPolynomial σ A) :
    P = ∑ d : P.support, C (P.coeff d) * ∏ v, X v ^ (d : σ →₀ ℕ) v := by
  rw [Finset.sum_coe_sort P.support fun d => C (P.coeff d) * ∏ v, (X v : MvPolynomial σ A) ^ d v]
  conv_lhs => rw [P.as_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [monomial_eq, Finsupp.prod_fintype _ _ fun i => pow_zero _]

theorem eval_liftCoeffs_and_directionalDeriv_liftCoeffs {σ μ : Type} [Fintype σ] [DecidableEq σ] [Fintype μ] [DecidableEq μ] {A B : Type*} [CommRing A]
    [CommRing B] (θ : A →+* Ω) (θ' : B →+* Ω) (P : MvPolynomial σ A) (a : P.support → μ) (c : μ → Ω)
    (hc : ∀ d, c (a d) = θ (P.coeff d)) (v w : σ → Ω) :
    eval₂ θ' (Sum.elim v c) (liftCoeffs P a) = eval₂ θ v P ∧
      directionalDeriv θ' (Sum.elim v c) (Sum.elim w 0) (liftCoeffs P a) = directionalDeriv θ v w P := by
  have m1 : ∀ d : σ →₀ ℕ, (∏ x, (X (.inl x) : MvPolynomial (σ ⊕ μ) B) ^ d x) =
      rename Sum.inl (map (Int.castRingHom B) (∏ x, (X x : MvPolynomial σ ℤ) ^ d x)) := fun d => by simp
  have m2 : ∀ d : σ →₀ ℕ, (∏ x, (X x : MvPolynomial σ A) ^ d x) =
      map (Int.castRingHom A) (∏ x, (X x : MvPolynomial σ ℤ) ^ d x) := fun d => by simp
  have d1 := fun Q : MvPolynomial σ ℤ =>
    eval₂_map_and_directionalDeriv_map (Int.castRingHom Ω) v w (Int.castRingHom B) θ' (RingHom.id Ω) (fun a => by simp) Q
  have d2 := fun Q : MvPolynomial σ ℤ =>
    eval₂_map_and_directionalDeriv_map (Int.castRingHom Ω) v w (Int.castRingHom A) θ (RingHom.id Ω) (fun a => by simp) Q
  simp only [RingHom.coe_id, Function.id_comp, id] at d1 d2
  constructor
  · conv_rhs => rw [eq_sum_coeff_mul_prod_X_pow P]
    simp [liftCoeffs, eval₂_sum, eval₂_prod, hc]
  · conv_rhs => rw [eq_sum_coeff_mul_prod_X_pow P]
    rw [liftCoeffs, directionalDeriv_sum, directionalDeriv_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [directionalDeriv_mul, directionalDeriv_mul, directionalDeriv_X, directionalDeriv_C, eval₂_X, eval₂_C, m1, m2, directionalDeriv_rename, Sum.elim_comp_inl, Sum.elim_comp_inl,
      (d1 _).2, (d2 _).2]
    simp [hc]

theorem mem_sharpClosure_of_coeffs_subset_sharpClosure {ι ρ : Type} {ν : ρ → Type} [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ]
    [∀ l, Fintype (ν l)] [∀ l, DecidableEq (ν l)] {L' : Subfield Ω} (hL : (L' : Set Ω) ⊆ sharpClosure κ L)
    {arg : ∀ l, ν l → ι} {φ : ∀ l, MvPowerSeries (ν l) κ} {G : ι → MvPolynomial (ι ⊕ ρ) L'} {y : ι → Ω}
    (h : IsNondegenerateZero arg φ G y (closure (L : Set Ω))) (j : ι) : y j ∈ sharpClosure κ L := by
  classical
  let c : (Σ j, (G j).support) → Ω := fun x => ((G x.1).coeff x.2 : L')
  have sp := fun j => eval_liftCoeffs_and_directionalDeriv_liftCoeffs L'.subtype L.subtype (G j) (fun d => (⟨j, d⟩ : Σ j, (G j).support)) c fun _ => rfl
  refine mem_sharpClosure_of_nondegenerate_zero_with_params c (fun x => hL ((G x.1).coeff x.2).2) arg φ (fun j => liftCoeffs (G j) fun d => ⟨j, d⟩) y h.1 h.2.1
    (fun j => ?_) (fun u hu => h.2.2.2 u fun j => ?_) j
  · rw [(sp j _ 0).1]; exact h.2.2.1 j
  · rw [← (sp j _ _).2]; exact hu j

end Desingularization.LogResolution.ThickLocalUniformization.NondegenerateZeros
