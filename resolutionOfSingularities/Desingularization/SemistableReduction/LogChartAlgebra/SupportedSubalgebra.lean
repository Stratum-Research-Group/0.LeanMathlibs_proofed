import Desingularization.SemistableReduction.LogChartAlgebra.LogCharts
open scoped BigOperators
namespace Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.HomogeneousComponents
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BirationalAlgebra.LogCharts
universe u

section
variable {r : ℕ}

theorem exists_mem_add_mem_of_closure_eq_top {Q : AddSubmonoid (Fin r → ℤ)} (hQ : AddSubgroup.closure (Q : Set (Fin r → ℤ)) = ⊤)
    (a : Fin r → ℤ) : ∃ b ∈ Q, a + b ∈ Q := by
  have ha : a ∈ AddSubgroup.closure (Q : Set (Fin r → ℤ)) := hQ ▸ AddSubgroup.mem_top a
  induction ha using AddSubgroup.closure_induction with
  | mem x hx => exact ⟨0, Q.zero_mem, by simpa using hx⟩
  | zero => exact ⟨0, Q.zero_mem, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨b, hb, hxb⟩ := hx
    obtain ⟨c, hc, hyc⟩ := hy
    exact ⟨b + c, Q.add_mem hb hc, by
      have := Q.add_mem hxb hyc
      convert this using 1; abel⟩
  | neg x _ hx =>
    obtain ⟨b, hb, hxb⟩ := hx
    exact ⟨x + b, hxb, by simpa using hb⟩

theorem exists_mem_forall_add_mem_of_closure_eq_top {Q : AddSubmonoid (Fin r → ℤ)} (hQ : AddSubgroup.closure (Q : Set (Fin r → ℤ)) = ⊤)
    (s : Finset (Fin r → ℤ)) : ∃ b ∈ Q, ∀ a ∈ s, a + b ∈ Q := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, Q.zero_mem, by simp⟩
  | insert a s _ ih =>
    obtain ⟨b, hb, hs⟩ := ih
    obtain ⟨c, hc, hac⟩ := exists_mem_add_mem_of_closure_eq_top hQ a
    refine ⟨b + c, Q.add_mem hb hc, ?_⟩
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · have := Q.add_mem hac hb
      convert this using 1; abel
    · have := Q.add_mem (hs x hx) hc
      convert this using 1; abel

theorem closure_eq_top_of_le {Q Q' : AddSubmonoid (Fin r → ℤ)} (hQ : AddSubgroup.closure (Q : Set (Fin r → ℤ)) = ⊤)
    (h : Q ≤ Q') : AddSubgroup.closure (Q' : Set (Fin r → ℤ)) = ⊤ :=
  top_le_iff.1 (hQ ▸ AddSubgroup.closure_mono h)

theorem exists_nsmul_sub_mem_of_le {Q Q' : AddSubmonoid (Fin r → ℤ)} (hQ : AddSubgroup.closure (Q : Set (Fin r → ℤ)) = ⊤)
    (h : Q ≤ Q') {a₀ : Fin r → ℤ} (ha : ∀ a ∈ Q, ∃ n : ℕ, n • a₀ - a ∈ Q) :
    ∀ a ∈ Q', ∃ n : ℕ, n • a₀ - a ∈ Q' := by
  intro a _
  obtain ⟨b, hb, hab⟩ := exists_mem_add_mem_of_closure_eq_top hQ a
  obtain ⟨n, hn⟩ := ha _ hab
  refine ⟨n, ?_⟩
  have := Q'.add_mem (h hn) (h hb)
  convert this using 1; abel
end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {r c d : ℕ}

theorem laurentMonomial_add (e : Fin r → Kˣ) (a b : Fin r → ℤ) : laurentMonomial e (a + b) = laurentMonomial e a * laurentMonomial e b := by
  simp only [laurentMonomial, Pi.add_apply, zpow_add, Finset.prod_mul_distrib, Units.val_mul]

theorem laurentMonomial_zero (e : Fin r → Kˣ) : laurentMonomial e 0 = 1 := by simp [laurentMonomial]

theorem laurentMonomial_ne_zero (e : Fin r → Kˣ) (a : Fin r → ℤ) : laurentMonomial e a ≠ 0 := Units.ne_zero _

abbrev ExponentMonoid (r c d : ℕ) := (Fin r → ℤ) × ((Fin c ⊕ Fin d) →₀ ℕ)

noncomputable def evalMonomial (e : Fin r → Kˣ) (y : Fin c → K) (W : Fin d → K) (t : ExponentMonoid r c d) : K :=
  laurentMonomial e t.1 * t.2.prod fun i n => Sum.elim y W i ^ n

theorem evalMonomial_add (e : Fin r → Kˣ) (y : Fin c → K) (W : Fin d → K) (s t : ExponentMonoid r c d) :
    evalMonomial e y W (s + t) = evalMonomial e y W s * evalMonomial e y W t := by
  simp only [evalMonomial, Prod.fst_add, Prod.snd_add, laurentMonomial_add]
  rw [Finsupp.prod_add_index' (by simp) (by intros; rw [pow_add])]
  ring

theorem evalMonomial_zero (e : Fin r → Kˣ) (y : Fin c → K) (W : Fin d → K) : evalMonomial e y W 0 = 1 := by
  simp [evalMonomial, laurentMonomial_zero]
end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {r c d : ℕ}

theorem linearIndependent_evalMonomial_of_closure_eq_top (e : Fin r → Kˣ) (Q : AddSubmonoid (Fin r → ℤ)) (y : Fin c → K) (W : Fin d → K)
    (hQ : AddSubgroup.closure (Q : Set (Fin r → ℤ)) = ⊤) (hL : MonomialsLinearIndependent (k := k) e Q y W) :
    LinearIndependent k (evalMonomial e y W) := by
  classical
  rw [linearIndependent_iff_finset_linearIndependent]
  intro s
  obtain ⟨b, hb, hs⟩ := exists_mem_forall_add_mem_of_closure_eq_top hQ (s.image Prod.fst)
  have h1 : LinearIndependent k (fun i : s => evalMonomial e y W (i.1.1 + b, i.1.2)) := by
    have := hL.comp (fun i : s => ((⟨i.1.1 + b, hs _ (Finset.mem_image_of_mem _ i.2)⟩ : Q), i.1.2))
      (by
        intro i j hij
        simp only [Prod.mk.injEq, Subtype.mk.injEq, add_left_inj] at hij
        exact Subtype.ext (Prod.ext hij.1 hij.2))
    exact this
  have h2 := h1.map' (LinearMap.mulLeft k (laurentMonomial e b)⁻¹) (by
    rw [LinearMap.ker_eq_bot]
    intro x z hxz
    simpa [laurentMonomial_ne_zero] using hxz)
  have e1 : (fun i : s => evalMonomial e y W i.1) =
      ⇑(LinearMap.mulLeft k (laurentMonomial e b)⁻¹) ∘ fun i : s => evalMonomial e y W (i.1.1 + b, i.1.2) := by
    funext i
    simp only [Function.comp_apply, LinearMap.mulLeft_apply, evalMonomial, laurentMonomial_add]
    field_simp [laurentMonomial_ne_zero]
  show LinearIndependent k (fun i : s => evalMonomial e y W i.1)
  rw [e1]; exact h2

theorem monomialsLinearIndependent_of_linearIndependent (e : Fin r → Kˣ) (Q' : AddSubmonoid (Fin r → ℤ)) (y : Fin c → K) (W : Fin d → K)
    (h : LinearIndependent k (evalMonomial e y W)) : MonomialsLinearIndependent (k := k) e Q' y W :=
  h.comp (fun t : Q' × ((Fin c ⊕ Fin d) →₀ ℕ) => ((t.1 : Fin r → ℤ), t.2))
    (fun s t hst => by
      simp only [Prod.mk.injEq] at hst
      exact Prod.ext (Subtype.ext hst.1) hst.2)

abbrev ModelRing (k : Type u) [Field k] (r c d : ℕ) := AddMonoidAlgebra k (ExponentMonoid r c d)

noncomputable def evalAlgHom (e : Fin r → Kˣ) (y : Fin c → K) (W : Fin d → K) : ModelRing k r c d →ₐ[k] K :=
  AddMonoidAlgebra.lift k K (ExponentMonoid r c d)
    { toFun := fun t => evalMonomial e y W (Multiplicative.toAdd t)
      map_one' := evalMonomial_zero e y W
      map_mul' := fun s t => evalMonomial_add e y W _ _ }

theorem evalAlgHom_apply (e : Fin r → Kˣ) (y : Fin c → K) (W : Fin d → K) (x : ModelRing k r c d) :
    evalAlgHom (k := k) e y W x = Finsupp.linearCombination k (evalMonomial e y W) x.coeff := by
  rw [evalAlgHom, AddMonoidAlgebra.lift_apply, Finsupp.linearCombination_apply]; rfl

theorem evalAlgHom_single (e : Fin r → Kˣ) (y : Fin c → K) (W : Fin d → K) (t : ExponentMonoid r c d) (a : k) :
    evalAlgHom (k := k) e y W (AddMonoidAlgebra.single t a) = a • evalMonomial e y W t := by
  rw [evalAlgHom, AddMonoidAlgebra.lift_single]; rfl

theorem evalAlgHom_injective (e : Fin r → Kˣ) (y : Fin c → K) (W : Fin d → K) (h : LinearIndependent k (evalMonomial e y W)) :
    Function.Injective (evalAlgHom (k := k) e y W) := by
  intro x z hxz
  rw [evalAlgHom_apply, evalAlgHom_apply] at hxz
  exact AddMonoidAlgebra.coeff_injective (h hxz)

def supportedSubalgebra (Q' : AddSubmonoid (Fin r → ℤ)) : Subalgebra k (ModelRing k r c d) where
  carrier := {x | ∀ t ∈ x.coeff.support, t.1 ∈ Q'}
  mul_mem' := by
    intro a b ha hb t ht
    classical
    obtain ⟨s, hs, s', hs', rfl⟩ := Finset.mem_add.1 (AddMonoidAlgebra.support_coeff_mul_subset a b ht)
    exact Q'.add_mem (ha s hs) (hb s' hs')
  add_mem' := by
    intro a b ha hb t ht
    classical
    rw [AddMonoidAlgebra.coeff_add] at ht
    rcases Finset.mem_union.1 (Finsupp.support_add ht) with h | h
    · exact ha t h
    · exact hb t h
  algebraMap_mem' := by
    intro a t ht
    rw [Algebra.algebraMap_eq_smul_one, AddMonoidAlgebra.coeff_smul] at ht
    have := AddMonoidAlgebra.support_coeff_one_subset (Finsupp.support_smul ht)
    rw [Finset.mem_zero] at this
    subst this; exact Q'.zero_mem
end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {r c d : ℕ}

theorem single_mem_supportedSubalgebra {Q' : AddSubmonoid (Fin r → ℤ)} {t : ExponentMonoid r c d} (ht : t.1 ∈ Q') (a : k) :
    AddMonoidAlgebra.single t a ∈ (supportedSubalgebra Q' : Subalgebra k (ModelRing k r c d)) := by
  intro s hs
  rw [AddMonoidAlgebra.coeff_single] at hs
  have := Finsupp.support_single_subset hs
  rw [Finset.mem_singleton] at this
  subst this; exact ht

theorem supportedSubalgebra_map_evalAlgHom (e : Fin r → Kˣ) (Q' : AddSubmonoid (Fin r → ℤ)) (y : Fin c → K) (W : Fin d → K) :
    (supportedSubalgebra Q').map (evalAlgHom (k := k) e y W) = monomialSubalgebra e Q' y W := by
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    change evalAlgHom (k := k) e y W x ∈ _
    rw [evalAlgHom_apply, Finsupp.linearCombination_apply]
    refine Subalgebra.sum_mem _ fun t ht => Subalgebra.smul_mem _ ?_ _
    have h1 : laurentMonomial e t.1 ∈ monomialSubalgebra (k := k) e Q' y W :=
      Algebra.subset_adjoin (Or.inl (Or.inl ⟨t.1, hx t ht, rfl⟩))
    unfold evalMonomial Finsupp.prod
    refine Subalgebra.mul_mem _ h1 (Subalgebra.prod_mem _ fun i _ => Subalgebra.pow_mem _ ?_ _)
    rcases i with i | i
    · exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))
    · exact Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)
  · refine Algebra.adjoin_le ?_
    rintro _ ((⟨a, ha, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · refine ⟨AddMonoidAlgebra.single (a, 0) 1, single_mem_supportedSubalgebra ha 1, ?_⟩
      simp [evalAlgHom_single, evalMonomial]
    · refine ⟨AddMonoidAlgebra.single (0, Finsupp.single (Sum.inl i) 1) 1, single_mem_supportedSubalgebra Q'.zero_mem 1, ?_⟩
      simp [evalAlgHom_single, evalMonomial, laurentMonomial_zero]
    · refine ⟨AddMonoidAlgebra.single (0, Finsupp.single (Sum.inr i) 1) 1, single_mem_supportedSubalgebra Q'.zero_mem 1, ?_⟩
      simp [evalAlgHom_single, evalMonomial, laurentMonomial_zero]

theorem supportedSubalgebra_top : (supportedSubalgebra ⊤ : Subalgebra k (ModelRing k r c d)) = ⊤ :=
  eq_top_iff.2 fun _ _ _ _ => AddSubmonoid.mem_top _

theorem range_evalAlgHom (e : Fin r → Kˣ) (y : Fin c → K) (W : Fin d → K) :
    (evalAlgHom (k := k) e y W).range = monomialSubalgebra e ⊤ y W := by
  rw [← supportedSubalgebra_map_evalAlgHom, supportedSubalgebra_top, Algebra.map_top]
end
end Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.HomogeneousComponents
