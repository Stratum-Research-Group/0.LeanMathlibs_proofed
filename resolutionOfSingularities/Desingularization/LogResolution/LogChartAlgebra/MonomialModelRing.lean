import Desingularization.LogResolution.LogChartAlgebra.LogCharts
open scoped BigOperators
namespace Desingularization.LogResolution.BirationalAlgebra.LogCharts.SaturatedMonomials
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra Desingularization.LogResolution.BirationalAlgebra.LogCharts
universe u

section
variable {r : ℕ}

theorem exists_add_mem_of_closure_eq_top {Q : AddSubmonoid (Fin r → ℤ)} (hQ : AddSubgroup.closure (Q : Set (Fin r → ℤ)) = ⊤)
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

theorem exists_forall_add_mem_of_closure_eq_top {Q : AddSubmonoid (Fin r → ℤ)} (hQ : AddSubgroup.closure (Q : Set (Fin r → ℤ)) = ⊤)
    (s : Finset (Fin r → ℤ)) : ∃ b ∈ Q, ∀ a ∈ s, a + b ∈ Q := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, Q.zero_mem, by simp⟩
  | insert a s _ ih =>
    obtain ⟨b, hb, hs⟩ := ih
    obtain ⟨c, hc, hac⟩ := exists_add_mem_of_closure_eq_top hQ a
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
  obtain ⟨b, hb, hab⟩ := exists_add_mem_of_closure_eq_top hQ a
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

abbrev ModelExponents (r c d : ℕ) := (Fin r → ℤ) × ((Fin c ⊕ Fin d) →₀ ℕ)

noncomputable def modelMonomial (e : Fin r → Kˣ) (y : Fin c → K) (W : Fin d → K) (t : ModelExponents r c d) : K :=
  laurentMonomial e t.1 * t.2.prod fun i n => Sum.elim y W i ^ n

theorem modelMonomial_add (e : Fin r → Kˣ) (y : Fin c → K) (W : Fin d → K) (s t : ModelExponents r c d) :
    modelMonomial e y W (s + t) = modelMonomial e y W s * modelMonomial e y W t := by
  simp only [modelMonomial, Prod.fst_add, Prod.snd_add, laurentMonomial_add]
  rw [Finsupp.prod_add_index' (by simp) (by intros; rw [pow_add])]
  ring

theorem modelMonomial_zero (e : Fin r → Kˣ) (y : Fin c → K) (W : Fin d → K) : modelMonomial e y W 0 = 1 := by
  simp [modelMonomial, laurentMonomial_zero]
end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {r c d : ℕ}

theorem linearIndependent_modelMonomial_of_closure_eq_top (e : Fin r → Kˣ) (Q : AddSubmonoid (Fin r → ℤ)) (y : Fin c → K) (W : Fin d → K)
    (hQ : AddSubgroup.closure (Q : Set (Fin r → ℤ)) = ⊤) (hL : MonomialsLinearIndependent (k := k) e Q y W) :
    LinearIndependent k (modelMonomial e y W) := by
  classical
  rw [linearIndependent_iff_finset_linearIndependent]
  intro s
  obtain ⟨b, hb, hs⟩ := exists_forall_add_mem_of_closure_eq_top hQ (s.image Prod.fst)
  have h1 : LinearIndependent k (fun i : s => modelMonomial e y W (i.1.1 + b, i.1.2)) := by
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
  have e1 : (fun i : s => modelMonomial e y W i.1) =
      ⇑(LinearMap.mulLeft k (laurentMonomial e b)⁻¹) ∘ fun i : s => modelMonomial e y W (i.1.1 + b, i.1.2) := by
    funext i
    simp only [Function.comp_apply, LinearMap.mulLeft_apply, modelMonomial, laurentMonomial_add]
    field_simp [laurentMonomial_ne_zero]
  show LinearIndependent k (fun i : s => modelMonomial e y W i.1)
  rw [e1]; exact h2

theorem monomialsLinearIndependent_of_linearIndependent (e : Fin r → Kˣ) (Q' : AddSubmonoid (Fin r → ℤ)) (y : Fin c → K) (W : Fin d → K)
    (h : LinearIndependent k (modelMonomial e y W)) : MonomialsLinearIndependent (k := k) e Q' y W :=
  h.comp (fun t : Q' × ((Fin c ⊕ Fin d) →₀ ℕ) => ((t.1 : Fin r → ℤ), t.2))
    (fun s t hst => by
      simp only [Prod.mk.injEq] at hst
      exact Prod.ext (Subtype.ext hst.1) hst.2)

abbrev ModelRing (k : Type u) [Field k] (r c d : ℕ) := AddMonoidAlgebra k (ModelExponents r c d)

noncomputable def modelRingEval (e : Fin r → Kˣ) (y : Fin c → K) (W : Fin d → K) : ModelRing k r c d →ₐ[k] K :=
  AddMonoidAlgebra.lift k K (ModelExponents r c d)
    { toFun := fun t => modelMonomial e y W (Multiplicative.toAdd t)
      map_one' := modelMonomial_zero e y W
      map_mul' := fun s t => modelMonomial_add e y W _ _ }

theorem modelRingEval_apply (e : Fin r → Kˣ) (y : Fin c → K) (W : Fin d → K) (x : ModelRing k r c d) :
    modelRingEval (k := k) e y W x = Finsupp.linearCombination k (modelMonomial e y W) x.coeff := by
  rw [modelRingEval, AddMonoidAlgebra.lift_apply, Finsupp.linearCombination_apply]; rfl

theorem modelRingEval_single (e : Fin r → Kˣ) (y : Fin c → K) (W : Fin d → K) (t : ModelExponents r c d) (a : k) :
    modelRingEval (k := k) e y W (AddMonoidAlgebra.single t a) = a • modelMonomial e y W t := by
  rw [modelRingEval, AddMonoidAlgebra.lift_single]; rfl

theorem modelRingEval_injective (e : Fin r → Kˣ) (y : Fin c → K) (W : Fin d → K) (h : LinearIndependent k (modelMonomial e y W)) :
    Function.Injective (modelRingEval (k := k) e y W) := by
  intro x z hxz
  rw [modelRingEval_apply, modelRingEval_apply] at hxz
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

theorem single_mem_supportedSubalgebra {Q' : AddSubmonoid (Fin r → ℤ)} {t : ModelExponents r c d} (ht : t.1 ∈ Q') (a : k) :
    AddMonoidAlgebra.single t a ∈ (supportedSubalgebra Q' : Subalgebra k (ModelRing k r c d)) := by
  intro s hs
  rw [AddMonoidAlgebra.coeff_single] at hs
  have := Finsupp.support_single_subset hs
  rw [Finset.mem_singleton] at this
  subst this; exact ht

theorem map_supportedSubalgebra_modelRingEval (e : Fin r → Kˣ) (Q' : AddSubmonoid (Fin r → ℤ)) (y : Fin c → K) (W : Fin d → K) :
    (supportedSubalgebra Q').map (modelRingEval (k := k) e y W) = monomialSubalgebra e Q' y W := by
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    change modelRingEval (k := k) e y W x ∈ _
    rw [modelRingEval_apply, Finsupp.linearCombination_apply]
    refine Subalgebra.sum_mem _ fun t ht => Subalgebra.smul_mem _ ?_ _
    have h1 : laurentMonomial e t.1 ∈ monomialSubalgebra (k := k) e Q' y W :=
      Algebra.subset_adjoin (Or.inl (Or.inl ⟨t.1, hx t ht, rfl⟩))
    unfold modelMonomial Finsupp.prod
    refine Subalgebra.mul_mem _ h1 (Subalgebra.prod_mem _ fun i _ => Subalgebra.pow_mem _ ?_ _)
    rcases i with i | i
    · exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))
    · exact Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)
  · refine Algebra.adjoin_le ?_
    rintro _ ((⟨a, ha, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · refine ⟨AddMonoidAlgebra.single (a, 0) 1, single_mem_supportedSubalgebra ha 1, ?_⟩
      simp [modelRingEval_single, modelMonomial]
    · refine ⟨AddMonoidAlgebra.single (0, Finsupp.single (Sum.inl i) 1) 1, single_mem_supportedSubalgebra Q'.zero_mem 1, ?_⟩
      simp [modelRingEval_single, modelMonomial, laurentMonomial_zero]
    · refine ⟨AddMonoidAlgebra.single (0, Finsupp.single (Sum.inr i) 1) 1, single_mem_supportedSubalgebra Q'.zero_mem 1, ?_⟩
      simp [modelRingEval_single, modelMonomial, laurentMonomial_zero]

theorem supportedSubalgebra_top : (supportedSubalgebra ⊤ : Subalgebra k (ModelRing k r c d)) = ⊤ :=
  eq_top_iff.2 fun _ _ _ _ => AddSubmonoid.mem_top _

theorem range_modelRingEval (e : Fin r → Kˣ) (y : Fin c → K) (W : Fin d → K) :
    (modelRingEval (k := k) e y W).range = monomialSubalgebra e ⊤ y W := by
  rw [← map_supportedSubalgebra_modelRingEval, supportedSubalgebra_top, Algebra.map_top]
end
end Desingularization.LogResolution.BirationalAlgebra.LogCharts.SaturatedMonomials
