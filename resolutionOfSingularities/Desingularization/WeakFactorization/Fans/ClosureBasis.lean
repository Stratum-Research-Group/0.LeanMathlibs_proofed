import Desingularization.WeakFactorization.Fans.LatticeMultiplicity
import Desingularization.WeakFactorization.Fans.MultiplicityExchangeFormula
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
open Classical

namespace Desingularization.WeakFactorization.Fans
open Desingularization.WeakFactorization

section
variable {k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem linearIndependent_int_of_rat (f : ι → Fin k → ℤ) (h : LinearIndependent ℚ (fun i => toRatVec (f i))) :
    LinearIndependent ℤ f := by
  have h2 : LinearIndependent ℤ (fun i => toRatVec (f i)) :=
    h.restrict_scalars (fun a b hab => by simpa using hab)
  let g : (Fin k → ℤ) →ₗ[ℤ] (Fin k → ℚ) :=
    { toFun := toRatVec
      map_add' := fun u v => by funext i; simp [toRatVec]
      map_smul' := fun c u => by funext i; simp [toRatVec] }
  exact LinearIndependent.of_comp g h2

theorem span_int_eq_closure_toIntSubmodule (s : Set (Fin k → ℤ)) :
    Submodule.span ℤ s = (AddSubgroup.closure s).toIntSubmodule := by
  apply le_antisymm
  · rw [Submodule.span_le]
    exact fun x hx => AddSubgroup.subset_closure hx
  · intro x hx
    have hle : AddSubgroup.closure s ≤ (Submodule.span ℤ s).toAddSubgroup :=
      (AddSubgroup.closure_le _).2 Submodule.subset_span
    exact hle hx

noncomputable def closureBasis (f : ι → Fin k → ℤ) (hf : LinearIndependent ℤ f) :
    Module.Basis ι ℤ (AddSubgroup.closure (Set.range f)).toIntSubmodule :=
  (Module.Basis.span hf).map (LinearEquiv.ofEq _ _ (span_int_eq_closure_toIntSubmodule _))

theorem closureBasis_apply (f : ι → Fin k → ℤ) (hf : LinearIndependent ℤ f) (i : ι) :
    ((closureBasis f hf i : (AddSubgroup.closure (Set.range f)).toIntSubmodule) : Fin k → ℤ) = f i := by
  first
  | rfl
  | simp [closureBasis]

theorem basis_det_update_smul {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] (b : Module.Basis ι R M) (x : ι) (N : R) :
    b.det (Function.update b x (N • b x)) = N := by
  rw [AlternatingMap.map_update_smul, Function.update_eq_self, Module.Basis.det_self, smul_eq_mul, mul_one]

theorem basis_det_update_sum {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] (b : Module.Basis ι R M) (x : ι) (n : ι → R) :
    b.det (Function.update b x (∑ i, n i • b i)) = n x := by
  have h1 : b.det (Function.update b x (∑ i, n i • b i)) = ∑ i, b.det (Function.update b x (n i • b i)) :=
    (b.det).toMultilinearMap.map_update_sum Finset.univ x (fun i => n i • b i) b
  rw [h1, Finset.sum_eq_single x]
  · rw [AlternatingMap.map_update_smul, Function.update_eq_self, Module.Basis.det_self, smul_eq_mul, mul_one]
  · intro i _ hi
    rw [AlternatingMap.map_update_smul,
      (b.det).map_eq_zero_of_eq (Function.update b x (b i)) (i := x) (j := i)
        (by simp [Function.update_of_ne hi]) (Ne.symm hi), smul_zero]
  · intro hx
    exact absurd (Finset.mem_univ x) hx

end

variable {m : ℕ}

theorem projectionIndependent_of_primitivePart {σ : Finset (Fin (m + 1) → ℤ)} (hpr : ∀ u ∈ σ, projInt u ≠ 0)
    (h : ∀ d : (Fin (m + 1) → ℤ) → ℚ, ∑ u ∈ σ, d u • toRatVec (primitivePart (projInt u)) = 0 → ∀ u ∈ σ, d u = 0) : ProjectionIndependent σ := by
  have hgcd : ∀ p : Fin m → ℤ,
      toRatVec p = ((Finset.univ.gcd p : ℤ) : ℚ) • toRatVec (primitivePart p) := by
    intro p
    funext i
    simp only [toRatVec, primitivePart, Pi.smul_apply, smul_eq_mul]
    rw [← Int.cast_mul, Int.mul_ediv_cancel' (Finset.gcd_dvd (Finset.mem_univ i))]
  have hne : ∀ u ∈ σ, ((Finset.univ.gcd (projInt u) : ℤ) : ℚ) ≠ 0 := by
    intro u hu h0
    apply hpr u hu
    have hz : Finset.univ.gcd (projInt u) = 0 := by exact_mod_cast h0
    funext i
    exact Finset.gcd_eq_zero_iff.1 hz i (Finset.mem_univ i)
  have hproj : ∀ v : Fin (m + 1) → ℤ, projRat (toRatVec v) = toRatVec (projInt v) := fun v => rfl
  rw [ProjectionIndependent, Fintype.linearIndependent_iff]
  intro c hc v
  obtain ⟨v, hv⟩ := v
  let g : (Fin (m + 1) → ℤ) → ℚ := fun u => ((Finset.univ.gcd (projInt u) : ℤ) : ℚ)
  let d : (Fin (m + 1) → ℤ) → ℚ := fun u => if hu : u ∈ σ then c ⟨u, hu⟩ * g u else 0
  have hd : ∑ u ∈ σ, d u • toRatVec (primitivePart (projInt u)) = 0 := by
    rw [← hc, ← Finset.sum_coe_sort σ]
    refine Finset.sum_congr rfl ?_
    rintro ⟨u, hu⟩ _
    rw [hproj, hgcd (projInt u)]
    simp [d, g, hu, mul_smul]
  have hdv := h d hd v hv
  rw [show d v = c ⟨v, hv⟩ * g v from dif_pos hv] at hdv
  exact (mul_eq_zero.1 hdv).resolve_right (hne v hv)

end Desingularization.WeakFactorization.Fans

namespace Desingularization.WeakFactorization.Fans
open Desingularization.WeakFactorization

section
variable {k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem exists_clear_denominators_family (a : ι → ℚ) : ∃ N : ℕ, 0 < N ∧ ∀ i, ∃ z : ℤ, (N : ℚ) * a i = z := by
  refine ⟨∏ i, (a i).den, Finset.prod_pos (fun i _ => Rat.den_pos _), fun i => ?_⟩
  have hdvd : (a i).den ∣ ∏ j, (a j).den := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  obtain ⟨t, ht⟩ := hdvd
  refine ⟨(t : ℤ) * (a i).num, ?_⟩
  rw [ht]
  push_cast
  rw [mul_comm ((a i).den : ℚ) (t : ℚ), mul_assoc, Rat.den_mul_eq_num]

theorem relIndex_eq_natAbs_det {E : Type*} [AddCommGroup E] (L₁ L₂ : AddSubgroup E) (h : L₁ ≤ L₂)
    (b₁ : Module.Basis ι ℤ L₁.toIntSubmodule) (b₂ : Module.Basis ι ℤ L₂.toIntSubmodule)
    (F : ι → L₂.toIntSubmodule) (hF : ∀ i, (F i : E) = b₁ i) : L₁.relIndex L₂ = (b₂.det F).natAbs := by
  let M := L₂.toIntSubmodule
  let f : M →+ E := M.subtype.toAddMonoidHom
  let H : AddSubgroup M := L₁.comap f
  have hrange : f.range = L₂ := by
    ext y
    constructor
    · rintro ⟨z, rfl⟩
      exact z.2
    · intro hy
      exact ⟨⟨y, hy⟩, rfl⟩
  have hidx : H.index = L₁.relIndex L₂ := by
    rw [AddSubgroup.index_comap, hrange]
  let e : L₁.toIntSubmodule ≃+ H :=
    { toFun := fun y => ⟨⟨(y : E), h y.2⟩, y.2⟩
      invFun := fun z => ⟨((z : M) : E), z.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
  let bN : Module.Basis ι ℤ H := b₁.map e.toIntLinearEquiv
  have hbN : (fun i => (bN i : M)) = F := by
    funext i
    apply Subtype.ext
    rw [hF i]
    rfl
  rw [← hidx, AddSubgroup.index_eq_natAbs_det b₂ H bN, hbN]

theorem linearIndependent_update_sum (e : ι → Fin k → ℚ) (he : LinearIndependent ℚ e) (x : ι) (a : ι → ℚ) (hax : a x ≠ 0) :
    LinearIndependent ℚ (Function.update e x (∑ j, a j • e j)) := by
  rw [Fintype.linearIndependent_iff] at he ⊢
  intro c hc
  set w := ∑ j, a j • e j with hw
  have h1 : ∀ i, c i • Function.update e x w i
      = (if i = x then 0 else c i) • e i + (if i = x then c x • w else 0) := by
    intro i
    by_cases hi : i = x
    · subst hi
      simp
    · simp [hi]
  have h2 : ∑ j, ((if j = x then 0 else c j) + c x * a j) • e j = 0 := by
    rw [← hc, Finset.sum_congr rfl (fun i _ => h1 i)]
    simp [Finset.sum_add_distrib, add_smul, hw, Finset.smul_sum, mul_smul]
  have h3 := he _ h2
  have hcx : c x = 0 := by
    have hx3 := h3 x
    simp only [if_true, zero_add] at hx3
    exact (mul_eq_zero.1 hx3).resolve_right hax
  intro i
  by_cases hi : i = x
  · subst hi
    exact hcx
  · have hi3 := h3 i
    simpa [hi, hcx] using hi3

end

end Desingularization.WeakFactorization.Fans
