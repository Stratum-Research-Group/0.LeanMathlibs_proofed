import Mathlib
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
universe u
namespace Desingularization.SemistableReduction.LevelIdeals.EtaleDescent

open TensorProduct

section
variable {R A S B : Type u} [CommRing R] [CommRing A] [CommRing S] [CommRing B] [Algebra R A] [Algebra R S] [Algebra A B]
  [Algebra S B] [Algebra R B] [IsScalarTower R A B] [IsScalarTower R S B]

def HasLinearlyDisjointSpans (R A S B : Type u) [CommRing R] [CommRing A] [CommRing S] [CommRing B] [Algebra R A] [Algebra A B] [Algebra S B] : Prop :=
  ∀ s : Finset A, ∃ (m : ℕ) (e : Fin (m + 1) → A) (u : A → Fin (m + 1) → R), e 0 = 1 ∧ (∀ a ∈ s, a = ∑ j, u a j • e j) ∧
    ∀ w : Fin (m + 1) → S, ∑ j, algebraMap A B (e j) * algebraMap S B (w j) = 0 → ∀ j, w j = 0

theorem eq_zero_of_sum_smul_eq_zero_of_injective (hg : Function.Injective (algebraMap R S)) {m : ℕ} {e : Fin m → A}
    (he : ∀ w : Fin m → S, ∑ j, algebraMap A B (e j) * algebraMap S B (w j) = 0 → ∀ j, w j = 0)
    (w : Fin m → R) (hw : ∑ j, w j • e j = 0) : ∀ j, w j = 0 := by
  intro j
  apply hg
  rw [map_zero]
  refine he (fun j => algebraMap R S (w j)) ?_ j
  have := congrArg (algebraMap A B) hw
  rw [map_sum, map_zero] at this
  rw [← this]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply R S B, ← IsScalarTower.algebraMap_apply R A B, mul_comm]

theorem flat_of_hasLinearlyDisjointSpans (hg : Function.Injective (algebraMap R S)) (hH : HasLinearlyDisjointSpans R A S B) : Module.Flat R A := by
  classical
  refine Module.Flat.of_forall_isTrivialRelation fun {l f x} hfx => ?_
  obtain ⟨m, e, u, -, hu, he⟩ := hH (Finset.univ.image x)
  have hx : ∀ i, x i = ∑ j, u (x i) j • e j := fun i => hu _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  refine ⟨m + 1, fun i j => u (x i) j, e, hx, ?_⟩
  refine eq_zero_of_sum_smul_eq_zero_of_injective (S := S) (B := B) hg he _ ?_
  rw [← hfx]
  simp only [Finset.sum_smul, mul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_rhs => rw [hx i, Finset.smul_sum]

theorem faithfullyFlat_of_hasLinearlyDisjointSpans (hg : Function.Injective (algebraMap R S)) (hH : HasLinearlyDisjointSpans R A S B) : Module.FaithfullyFlat R A := by
  classical
  have := flat_of_hasLinearlyDisjointSpans hg hH
  refine ⟨fun I hI htop => hI.ne_top ((Ideal.eq_top_iff_one I).mpr ?_)⟩
  have h1 : (1 : A) ∈ I • Submodule.span R (Set.range (id : A → A)) := by
    rw [Set.range_id, Submodule.span_univ, htop]; trivial
  obtain ⟨c, hc, hsum⟩ := (Submodule.mem_ideal_smul_span_iff_exists_sum I id 1).mp h1
  obtain ⟨m, e, u, he0, hu, he⟩ := hH c.support
  have key := eq_zero_of_sum_smul_eq_zero_of_injective (S := S) (B := B) hg he (fun j => (∑ a ∈ c.support, c a * u a j) - if j = 0 then 1 else 0) (by
    simp only [sub_smul, Finset.sum_sub_distrib, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true, he0]
    rw [sub_eq_zero, ← hsum, Finsupp.sum]
    simp only [Finset.sum_smul, mul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [← Finset.smul_sum, ← hu a ha]; rfl) 0
  rw [if_pos rfl, sub_eq_zero] at key
  rw [← key]
  exact I.sum_mem fun a _ => I.mul_mem_right _ (hc a)

noncomputable def tensorProductToCorner (R A S B : Type u) [CommRing R] [CommRing A] [CommRing S] [CommRing B] [Algebra R A] [Algebra R S] [Algebra A B]
    [Algebra S B] [Algebra R B] [IsScalarTower R A B] [IsScalarTower R S B] : A ⊗[R] S →ₐ[A] B :=
  Algebra.TensorProduct.lift (Algebra.ofId A B) (IsScalarTower.toAlgHom R S B) fun _ _ => Commute.all _ _

theorem tensorProductToCorner_tmul (a : A) (s : S) : tensorProductToCorner R A S B (a ⊗ₜ s) = algebraMap A B a * algebraMap S B s := by
  simp [tensorProductToCorner, Algebra.ofId_apply]

theorem bijective_tensorProductToCorner (hH : HasLinearlyDisjointSpans R A S B)
    (hsurj : ∀ b : B, ∃ (n : ℕ) (a : Fin n → A) (s : Fin n → S), b = ∑ i, algebraMap A B (a i) * algebraMap S B (s i)) :
    Function.Bijective (tensorProductToCorner R A S B) := by
  classical
  constructor
  · rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨T, rfl⟩ := TensorProduct.exists_finset z
    obtain ⟨m, e, u, -, hu, he⟩ := hH (T.image Prod.fst)
    have h1 : ∑ i ∈ T, i.1 ⊗ₜ[R] i.2 = ∑ j, e j ⊗ₜ[R] (∑ i ∈ T, u i.1 j • i.2) := by
      simp only [TensorProduct.tmul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i hi => ?_
      conv_lhs => rw [hu i.1 (Finset.mem_image_of_mem _ hi), TensorProduct.sum_tmul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [TensorProduct.smul_tmul]
    rw [h1] at hz ⊢
    rw [map_sum] at hz
    simp only [tensorProductToCorner_tmul] at hz
    have := he _ hz
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [this j, TensorProduct.tmul_zero]
  · intro b
    obtain ⟨n, a, s, rfl⟩ := hsurj b
    exact ⟨∑ i, a i ⊗ₜ s i, by simp only [map_sum, tensorProductToCorner_tmul]⟩

theorem etale_iff_etale_of_hasLinearlyDisjointSpans (hg : Function.Injective (algebraMap R S)) (hH : HasLinearlyDisjointSpans R A S B)
    (hsurj : ∀ b : B, ∃ (n : ℕ) (a : Fin n → A) (s : Fin n → S), b = ∑ i, algebraMap A B (a i) * algebraMap S B (s i)) :
    Algebra.Etale A B ↔ Algebra.Etale R S := by
  have := faithfullyFlat_of_hasLinearlyDisjointSpans hg hH
  let E : A ⊗[R] S ≃ₐ[A] B := AlgEquiv.ofBijective (tensorProductToCorner R A S B) (bijective_tensorProductToCorner hH hsurj)
  constructor
  · intro h
    have : Algebra.Etale A (A ⊗[R] S) := Algebra.Etale.of_equiv E.symm
    exact Algebra.Etale.of_etale_tensorProduct_of_faithfullyFlat A
  · intro h
    exact Algebra.Etale.of_equiv E

end

theorem ringHom_etale_iff_etale_of_linearlyDisjoint {R A S B : Type u} [CommRing R] [CommRing A] [CommRing S] [CommRing B] (f : R →+* A) (g : R →+* S)
    (p : A →+* B) (q : S →+* B) (hcomm : p.comp f = q.comp g) (hg : Function.Injective g)
    (hH : ∀ s : Finset A, ∃ (m : ℕ) (e : Fin (m + 1) → A) (u : A → Fin (m + 1) → R), e 0 = 1 ∧ (∀ a ∈ s, a = ∑ j, f (u a j) * e j) ∧
      ∀ w : Fin (m + 1) → S, ∑ j, p (e j) * q (w j) = 0 → ∀ j, w j = 0)
    (hsurj : ∀ b : B, ∃ (n : ℕ) (a : Fin n → A) (s : Fin n → S), b = ∑ i, p (a i) * q (s i)) :
    p.Etale ↔ g.Etale := by
  let _ := f.toAlgebra
  let _ := g.toAlgebra
  let _ := p.toAlgebra
  let _ := q.toAlgebra
  let _ := (p.comp f).toAlgebra
  have : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower R S B := IsScalarTower.of_algebraMap_eq fun x => RingHom.congr_fun hcomm x
  exact etale_iff_etale_of_hasLinearlyDisjointSpans (R := R) (A := A) (S := S) (B := B) hg hH hsurj

end Desingularization.SemistableReduction.LevelIdeals.EtaleDescent
