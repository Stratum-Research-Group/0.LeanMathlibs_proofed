import Desingularization.LogResolution.ThickLocalUniformization.GenericMatrixSeries
import Desingularization.LogResolution.ThickLocalUniformization.HenselFunctionSolution
open MvPolynomial Matrix

universe u

namespace Desingularization.LogResolution.ThickLocalUniformization.GenericMatrixDifferential
open Desingularization.LogResolution.FFiniteRings.SharpClosureProperties Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions

variable {A E : Type u} [CommRing A] [CommRing E] [Algebra A E] {n : ℕ}

theorem mul_eq_sum_repr_smul (b : Module.Basis (Fin n) A E) (c x : E) : c * x = ∑ K, b.repr x K • (c * b K) := by
  calc c * x = c * ∑ K, b.repr x K • b K := by rw [b.sum_repr]
    _ = _ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun K _ => mul_smul_comm _ _ _

theorem repr_mem_of_mem_map (b : Module.Basis (Fin n) A E) (I : Ideal A) {e : E}
    (he : e ∈ I.map (algebraMap A E)) (J : Fin n) : b.repr e J ∈ I := by
  revert J
  refine Submodule.span_induction (p := fun e _ => ∀ J, b.repr e J ∈ I) ?_ ?_ ?_ ?_ he
  · rintro _ ⟨a, ha, rfl⟩ J
    rw [Algebra.algebraMap_eq_smul_one, map_smul, Finsupp.smul_apply, smul_eq_mul]
    exact I.mul_mem_right _ ha
  · simp
  · intro x y _ _ hx hy J
    simpa using add_mem (hx J) (hy J)
  · intro c x _ hx J
    rw [smul_eq_mul, mul_eq_sum_repr_smul b c x, map_sum, Finsupp.finsetSum_apply]
    refine sum_mem fun K _ => ?_
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
    exact I.mul_mem_right _ (hx K)

theorem exists_eq_sum_map_mul_C {σ : Type*} (b : Module.Basis (Fin n) A E) (P : MvPolynomial σ E) :
    ∃ R : Fin n → MvPolynomial σ A, P = ∑ J, map (algebraMap A E) (R J) * C (b J) := by
  induction P using MvPolynomial.induction_on with
  | C e =>
    refine ⟨fun J => C (b.repr e J), ?_⟩
    simp only [map_C, ← C_mul, ← map_sum]
    congr 1
    conv_lhs => rw [← b.sum_repr e]
    simp [Algebra.smul_def]
  | add p q hp hq =>
    obtain ⟨R₁, h₁⟩ := hp
    obtain ⟨R₂, h₂⟩ := hq
    refine ⟨R₁ + R₂, ?_⟩
    rw [h₁, h₂]
    simp [add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    obtain ⟨R, h⟩ := hp
    refine ⟨fun J => R J * X i, ?_⟩
    rw [h, Finset.sum_mul]
    refine Finset.sum_congr rfl fun J _ => ?_
    simp only [map_mul, map_X]
    ring

theorem eval₂_eq_sum_eval₂_coord {B : Type u} [CommRing B] {σ : Type*} (b : Module.Basis (Fin n) A E) (χ : E →+* B) (ŷ : σ → B)
    (Q : MvPolynomial σ E) (R : Fin n → MvPolynomial σ A) (h : Q = ∑ J, map (algebraMap A E) (R J) * C (b J)) :
    eval₂ χ ŷ Q = ∑ J, eval₂ (χ.comp (algebraMap A E)) ŷ (R J) * χ (b J) := by
  rw [h, eval₂_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [eval₂_mul, eval₂_map, eval₂_C]

theorem repr_sum_algebraMap_mul (b : Module.Basis (Fin n) A E) (x : Fin n → A) (J : Fin n) :
    b.repr (∑ K, algebraMap A E (x K) * b K) J = x J := by
  simp only [← Algebra.smul_def]
  rw [b.repr_sum_self]

theorem sum_algebraMap_repr_mul (b : Module.Basis (Fin n) A E) (x : E) : ∑ K, algebraMap A E (b.repr x K) * b K = x := by
  simp only [← Algebra.smul_def]
  exact b.sum_repr x

variable {κ : Type u} [Field κ] [Algebra κ A] [Algebra κ E] [IsScalarTower κ A E] {I : Ideal A}
  (b : Module.Basis (Fin n) A E) (p : ImplicitPresentation κ (I.map (algebraMap A E)))

abbrev numEntries (n : ℕ) (l : Fin p.r) : ℕ := Fintype.card (Fin (p.n l) × Fin n × Fin n)
noncomputable abbrev entryEquivFin (n : ℕ) (l : Fin p.r) : Fin (p.n l) × Fin n × Fin n ≃ Fin (numEntries p n l) := Fintype.equivFin _
abbrev RestrictedUnknowns (n : ℕ) := (Fin p.m × Fin n) ⊕ (Σ l : Fin p.r, Fin (numEntries p n l))
abbrev SeriesEntryIndex (n : ℕ) := Fin p.r × Fin n × Fin n

noncomputable def originalValues {B : Type u} [CommRing B] (χ : E →+* B) (v : RestrictedUnknowns p n ⊕ SeriesEntryIndex p n → B) : Fin p.m ⊕ Fin p.r → B :=
  Sum.elim (fun a => ∑ K, v (Sum.inl (Sum.inl (a, K))) * χ (b K))
    fun l => ∑ J, ∑ L, χ (algebraMap A E (b.repr 1 J)) * v (Sum.inr (l, J, L)) * χ (b L)

noncomputable def substGenericPoint (P : MvPolynomial (Fin p.m ⊕ Fin p.r) E) : MvPolynomial (RestrictedUnknowns p n ⊕ SeriesEntryIndex p n) E :=
  eval₂ C (originalValues b p C X) P

theorem eval₂_substGenericPoint {B : Type u} [CommRing B] (χ : E →+* B) (v : RestrictedUnknowns p n ⊕ SeriesEntryIndex p n → B)
    (P : MvPolynomial (Fin p.m ⊕ Fin p.r) E) : eval₂ χ v (substGenericPoint b p P) = eval₂ χ (originalValues b p χ v) P := by
  have h := eval₂_comp_left (eval₂Hom χ v) C (originalValues b p C X) P
  rw [substGenericPoint, ← coe_eval₂Hom, h]
  congr 1
  · ext x; simp
  · funext x
    rcases x with a | l <;> simp [originalValues, eval₂_sum]

noncomputable def structureConst (K J L : Fin n) : A := b.repr (b K * b J) L

theorem sum_algebraMap_structureConst_mul (K J : Fin n) : ∑ L, algebraMap A E (structureConst b K J L) * b L = b K * b J := sum_algebraMap_repr_mul b _

theorem sum_repr_one_mul_structureConst (x : Fin n → E) :
    ∑ J, ∑ L, algebraMap A E (b.repr 1 J) * (∑ K, x K * algebraMap A E (structureConst b K J L)) * b L = ∑ K, x K * b K := by
  have h : ∀ J, ∑ L, algebraMap A E (b.repr 1 J) * (∑ K, x K * algebraMap A E (structureConst b K J L)) * b L =
      (∑ K, x K * b K) * (algebraMap A E (b.repr 1 J) * b J) := fun J => by
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun K _ => ?_
    calc _ = algebraMap A E (b.repr 1 J) * x K * ∑ L, algebraMap A E (structureConst b K J L) * b L := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun L _ => by ring
      _ = _ := by rw [sum_algebraMap_structureConst_mul]; ring
  rw [Finset.sum_congr rfl fun J _ => h J, ← Finset.mul_sum, sum_algebraMap_repr_mul, mul_one]

noncomputable def entryLinearForm {B : Type u} [CommRing B] (π : A →+* B) (v : Fin p.m × Fin n → B) (l : Fin p.r)
    (q : Fin (numEntries p n l)) : B :=
  ∑ K, v (p.arg l ((entryEquivFin p n l).symm q).1, K) * π (structureConst b K ((entryEquivFin p n l).symm q).2.1 ((entryEquivFin p n l).symm q).2.2)

noncomputable def entryEquation (l : Fin p.r) (q : Fin (numEntries p n l)) : MvPolynomial (RestrictedUnknowns p n ⊕ SeriesEntryIndex p n) A :=
  X (Sum.inl (Sum.inr ⟨l, q⟩)) - entryLinearForm b p C (fun x => X (Sum.inl (Sum.inl x))) l q

theorem eval₂_entryEquation {B : Type u} [CommRing B] (π : A →+* B) (v : RestrictedUnknowns p n ⊕ SeriesEntryIndex p n → B) (l : Fin p.r)
    (q : Fin (numEntries p n l)) : eval₂ π v (entryEquation b p l q) =
      v (Sum.inl (Sum.inr ⟨l, q⟩)) - entryLinearForm b p π (fun x => v (Sum.inl (Sum.inl x))) l q := by
  simp [entryEquation, entryLinearForm, MvPolynomial.eval₂_sub, eval₂_sum]

section
variable {B : Type u} [CommRing B]
def dualNumberMk (a c : B) : DualNumber B := TrivSqZeroExt.inl a + TrivSqZeroExt.inr c
theorem dualNumberMk_mul_algebraMap (a c x : B) : dualNumberMk a c * algebraMap B (DualNumber B) x = dualNumberMk (a * x) (c * x) := by
  ext <;> simp [dualNumberMk, TrivSqZeroExt.algebraMap_eq_inl]
theorem algebraMap_mul_dualNumberMk (a c x : B) : algebraMap B (DualNumber B) x * dualNumberMk a c = dualNumberMk (x * a) (x * c) := by
  rw [mul_comm, dualNumberMk_mul_algebraMap, mul_comm a, mul_comm c]
theorem dualNumberMk_sub (a c a' c' : B) : dualNumberMk a c - dualNumberMk a' c' = dualNumberMk (a - a') (c - c') := by ext <;> simp [dualNumberMk]
theorem sum_dualNumberMk {ι : Type*} (s : Finset ι) (a c : ι → B) : ∑ i ∈ s, dualNumberMk (a i) (c i) = dualNumberMk (∑ i ∈ s, a i) (∑ i ∈ s, c i) := by
  ext <;> simp [dualNumberMk, TrivSqZeroExt.fst_sum, TrivSqZeroExt.snd_sum]
theorem dualNumberMk_inj {a c a' c' : B} (h : dualNumberMk a c = dualNumberMk a' c') : a = a' ∧ c = c' :=
  ⟨by simpa [dualNumberMk] using congrArg TrivSqZeroExt.fst h, by simpa [dualNumberMk] using congrArg TrivSqZeroExt.snd h⟩
theorem eval₂_dualNumberMk {σ : Type} [Fintype σ] (r v : σ → B) (P : MvPolynomial σ B) :
    eval₂ (algebraMap B (DualNumber B)) (fun x => dualNumberMk (r x) (v x)) P = dualNumberMk (aeval r P) (differentialAt r P v) := eval₂_inl_add_inr_eq_differentialAt r v P
end

theorem aeval_map_algebraMap {σ : Type*} (w₀ : σ → A) (R : MvPolynomial σ A) :
    aeval (algebraMap A E ∘ w₀) (map (algebraMap A E) R) = algebraMap A E (aeval w₀ R) := by
  rw [aeval_def, aeval_def, eval₂_map, eval₂_comp_left (algebraMap A E) (algebraMap A A) w₀ R]
  simp [Function.comp_def]

theorem differentialAt_map {σ : Type} [Fintype σ] (r v : σ → A) (R : MvPolynomial σ A) :
    differentialAt (algebraMap A E ∘ r) (map (algebraMap A E) R) (algebraMap A E ∘ v) = algebraMap A E (differentialAt r R v) := by
  simp only [differentialAt, pderiv_map, aeval_map_algebraMap, map_sum, map_mul, Function.comp_apply]

theorem differentialAt_entryEquation (r v : RestrictedUnknowns p n ⊕ SeriesEntryIndex p n → A) (l : Fin p.r) (q : Fin (numEntries p n l)) : differentialAt r (entryEquation b p l q) v =
    v (Sum.inl (Sum.inr ⟨l, q⟩)) - entryLinearForm b p (RingHom.id A) (fun x => v (Sum.inl (Sum.inl x))) l q := by
  have h := eval₂_dualNumberMk r v (entryEquation b p l q)
  rw [eval₂_entryEquation] at h
  simp only [entryLinearForm, dualNumberMk_mul_algebraMap, sum_dualNumberMk, dualNumberMk_sub] at h
  exact (dualNumberMk_inj h).2.symm

theorem sum_coord_aeval_and_differentialAt (P : MvPolynomial (Fin p.m ⊕ Fin p.r) E) (R : Fin n → MvPolynomial (RestrictedUnknowns p n ⊕ SeriesEntryIndex p n) A)
    (h : substGenericPoint b p P = ∑ J, map (algebraMap A E) (R J) * C (b J)) (r v : RestrictedUnknowns p n ⊕ SeriesEntryIndex p n → A) :
    ∑ J, algebraMap A E (aeval r (R J)) * b J = aeval (originalValues b p (RingHom.id E) (algebraMap A E ∘ r)) P ∧
    ∑ J, algebraMap A E (differentialAt r (R J) v) * b J =
      differentialAt (originalValues b p (RingHom.id E) (algebraMap A E ∘ r)) P (originalValues b p (RingHom.id E) (algebraMap A E ∘ v)) := by
  let w : RestrictedUnknowns p n ⊕ SeriesEntryIndex p n → DualNumber E := fun x => dualNumberMk ((algebraMap A E ∘ r) x) ((algebraMap A E ∘ v) x)
  have h1 := eval₂_eq_sum_eval₂_coord b (algebraMap E (DualNumber E)) w _ R h
  rw [eval₂_substGenericPoint] at h1
  have h2 : originalValues b p (algebraMap E (DualNumber E)) w = fun x =>
      dualNumberMk (originalValues b p (RingHom.id E) (algebraMap A E ∘ r) x) (originalValues b p (RingHom.id E) (algebraMap A E ∘ v) x) := by
    funext x
    rcases x with a | l <;> simp only [originalValues, w, Sum.elim_inl, Sum.elim_inr, dualNumberMk_mul_algebraMap, algebraMap_mul_dualNumberMk, sum_dualNumberMk, RingHom.id_apply]
  have h3 : ∀ J, eval₂ ((algebraMap E (DualNumber E)).comp (algebraMap A E)) w (R J) =
      dualNumberMk (algebraMap A E (aeval r (R J))) (algebraMap A E (differentialAt r (R J) v)) := fun J => by
    rw [← eval₂_map, eval₂_dualNumberMk, aeval_map_algebraMap, differentialAt_map]
  rw [h2, eval₂_dualNumberMk] at h1
  simp only [h3, dualNumberMk_mul_algebraMap, sum_dualNumberMk] at h1
  exact ⟨(dualNumberMk_inj h1).1.symm, (dualNumberMk_inj h1).2.symm⟩

end Desingularization.LogResolution.ThickLocalUniformization.GenericMatrixDifferential
