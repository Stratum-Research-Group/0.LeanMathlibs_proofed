import Desingularization.SemistableReduction.ResidueCharP.ChartFormDescent.SmallLevelDescent
import Mathlib.RingTheory.Etale.Descent
open scoped TensorProduct
universe u
namespace Desingularization.SemistableReduction.LevelIdeals.FaithfullyFlatEtaleDescent

theorem isPushout_of_linearIndependent_decomposition {O O' B B' : Type u} [CommRing O] [CommRing O'] [CommRing B] [CommRing B']
    [Algebra O O'] [Algebra O B] [Algebra O' B'] [Algebra B B'] [Algebra O B'] [IsScalarTower O O' B'] [IsScalarTower O B B']
    (Ind : ∀ m : ℕ, (Fin m → O') → Prop)
    (split : ∀ (n : ℕ) (c : Fin n → O'), ∃ (m : ℕ) (d : Fin m → O') (α : Fin n → Fin m → O),
      Ind m d ∧ ∀ i, c i = ∑ j, α i j • d j)
    (surj : ∀ x : B', ∃ (n : ℕ) (c : Fin n → O') (b : Fin n → B), x = ∑ i, algebraMap O' B' (c i) * algebraMap B B' (b i))
    (inj : ∀ (m : ℕ) (d : Fin m → O') (b : Fin m → B), Ind m d →
      ∑ j, algebraMap O' B' (d j) * algebraMap B B' (b j) = 0 → ∀ j, b j = 0) :
    Algebra.IsPushout O B O' B' := by
  let φ : B ⊗[O] O' →ₐ[B] B' :=
    Algebra.TensorProduct.lift (Algebra.ofId B B') (IsScalarTower.toAlgHom O O' B') (fun _ _ => Commute.all _ _)
  have hφ : ∀ (b : B) (c : O'), φ (b ⊗ₜ c) = algebraMap O' B' c * algebraMap B B' b := fun b c => by
    simp [φ, Algebra.ofId_apply, mul_comm]
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro t ht
    obtain ⟨S, hS⟩ := TensorProduct.exists_finset t
    let ε := S.equivFin
    have h1 : t = ∑ k : Fin S.card, (ε.symm k).1.1 ⊗ₜ[O] (ε.symm k).1.2 := by
      rw [hS, ← Finset.sum_coe_sort S, ← Equiv.sum_comp ε.symm]
    obtain ⟨m, d, α, hd, hc⟩ := split S.card fun k => (ε.symm k).1.2
    have h2 : t = ∑ j : Fin m, (∑ k : Fin S.card, α k j • (ε.symm k).1.1) ⊗ₜ[O] d j := by
      rw [h1]
      simp only [TensorProduct.sum_tmul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk : (ε.symm k).1.2 = ∑ j, α k j • d j := hc k
      rw [hk, TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    have h3 : ∑ j : Fin m, algebraMap O' B' (d j) * algebraMap B B' (∑ k : Fin S.card, α k j • (ε.symm k).1.1) = 0 := by
      rw [← ht, h2, map_sum]
      exact Finset.sum_congr rfl fun j _ => (hφ _ _).symm
    have h4 := inj m d _ hd h3
    rw [h2]
    exact Finset.sum_eq_zero fun j _ => by rw [h4 j, TensorProduct.zero_tmul]
  have hsurj : Function.Surjective φ := by
    intro x
    obtain ⟨n, c, b, rfl⟩ := surj x
    exact ⟨∑ i, b i ⊗ₜ c i, by rw [map_sum]; exact Finset.sum_congr rfl fun i _ => hφ _ _⟩
  let e : B ⊗[O] O' ≃ₐ[B] B' := AlgEquiv.ofBijective φ ⟨hinj, hsurj⟩
  rw [Algebra.isPushout_iff]
  refine IsBaseChange.of_equiv e.toLinearEquiv fun x => ?_
  show φ (1 ⊗ₜ x) = _
  rw [hφ, map_one, mul_one]
  rfl

theorem etale_of_isPushout_of_faithfullyFlat {O O' P P' A A' : Type u} [CommRing O] [CommRing O'] [CommRing P] [CommRing P'] [CommRing A] [CommRing A']
    [Algebra O O'] [Algebra O P] [Algebra O A] [Algebra P A] [IsScalarTower O P A]
    [Algebra O' P'] [Algebra P P'] [Algebra O P'] [IsScalarTower O O' P'] [IsScalarTower O P P']
    [Algebra O A'] [Algebra P' A'] [Algebra P A'] [Algebra A A'] [Algebra O' A']
    [IsScalarTower O A A'] [IsScalarTower P A A'] [IsScalarTower P P' A'] [IsScalarTower O O' A'] [IsScalarTower O P' A']
    [IsScalarTower O' P' A'] [Module.FaithfullyFlat O O']
    (h1 : Algebra.IsPushout O P O' P') (h2 : Algebra.IsPushout O A O' A') [Algebra.Etale P' A'] : Algebra.Etale P A := by
  have h3 : Algebra.IsPushout P A P' A' := (Algebra.IsPushout.comp_iff O P O' (S' := P') (T := A) (T' := A')).1 h2
  have h4 : Algebra.IsPushout P P' A A' := h3.symm
  have h5 : Module.FaithfullyFlat P P' := Module.FaithfullyFlat.of_linearEquiv P (P ⊗[O] O') h1.equiv.toLinearEquiv.symm
  have h6 : Algebra.Etale P' (P' ⊗[P] A) := Algebra.Etale.of_equiv h4.equiv.symm
  exact Algebra.Etale.of_etale_tensorProduct_of_faithfullyFlat P'

theorem ringHom_etale_of_faithfullyFlat_baseChange {O O' P P' A A' : Type u} [CommRing O] [CommRing O'] [CommRing P] [CommRing P'] [CommRing A] [CommRing A']
    (a : O →+* O') (p : O →+* P) (p' : O' →+* P') (f : P →+* A) (f' : P' →+* A') (w : P →+* P') (w' : A →+* A')
    (c1 : w.comp p = p'.comp a) (c2 : w'.comp f = f'.comp w) (ff : a.FaithfullyFlat)
    (Ind : ∀ m : ℕ, (Fin m → O') → Prop)
    (split : ∀ (n : ℕ) (c : Fin n → O'), ∃ (m : ℕ) (d : Fin m → O') (α : Fin n → Fin m → O),
      Ind m d ∧ ∀ i, c i = ∑ j, a (α i j) * d j)
    (surjP : ∀ x : P', ∃ (n : ℕ) (c : Fin n → O') (b : Fin n → P), x = ∑ i, p' (c i) * w (b i))
    (injP : ∀ (m : ℕ) (d : Fin m → O') (b : Fin m → P), Ind m d → ∑ j, p' (d j) * w (b j) = 0 → ∀ j, b j = 0)
    (surjA : ∀ x : A', ∃ (n : ℕ) (c : Fin n → O') (b : Fin n → A), x = ∑ i, f' (p' (c i)) * w' (b i))
    (injA : ∀ (m : ℕ) (d : Fin m → O') (b : Fin m → A), Ind m d → ∑ j, f' (p' (d j)) * w' (b j) = 0 → ∀ j, b j = 0)
    (het : f'.Etale) : f.Etale := by
  let _ : Algebra O O' := a.toAlgebra
  let _ : Algebra O P := p.toAlgebra
  let _ : Algebra P A := f.toAlgebra
  let _ : Algebra O A := (f.comp p).toAlgebra
  let _ : Algebra O' P' := p'.toAlgebra
  let _ : Algebra P' A' := f'.toAlgebra
  let _ : Algebra O' A' := (f'.comp p').toAlgebra
  let _ : Algebra P P' := w.toAlgebra
  let _ : Algebra A A' := w'.toAlgebra
  let _ : Algebra O P' := (w.comp p).toAlgebra
  let _ : Algebra O A' := (w'.comp (f.comp p)).toAlgebra
  let _ : Algebra P A' := (w'.comp f).toAlgebra
  have t1 : IsScalarTower O P A := IsScalarTower.of_algebraMap_eq' rfl
  have t2 : IsScalarTower O O' P' := IsScalarTower.of_algebraMap_eq' c1
  have t3 : IsScalarTower O P P' := IsScalarTower.of_algebraMap_eq' rfl
  have t4 : IsScalarTower O A A' := IsScalarTower.of_algebraMap_eq' rfl
  have t5 : IsScalarTower P A A' := IsScalarTower.of_algebraMap_eq' rfl
  have t6 : IsScalarTower P P' A' := IsScalarTower.of_algebraMap_eq' c2
  have e7 : w'.comp (f.comp p) = f'.comp (w.comp p) := by rw [← RingHom.comp_assoc, c2, RingHom.comp_assoc]
  have t7 : IsScalarTower O P' A' := IsScalarTower.of_algebraMap_eq' e7
  have t8 : IsScalarTower O O' A' := IsScalarTower.of_algebraMap_eq' (by
    show w'.comp (f.comp p) = (f'.comp p').comp a
    rw [e7, c1, RingHom.comp_assoc])
  have t9 : IsScalarTower O' P' A' := IsScalarTower.of_algebraMap_eq' rfl
  have : Module.FaithfullyFlat O O' := ff
  have : Algebra.Etale P' A' := het
  have sp : ∀ (n : ℕ) (c : Fin n → O'), ∃ (m : ℕ) (d : Fin m → O') (α : Fin n → Fin m → O),
      Ind m d ∧ ∀ i, c i = ∑ j, α i j • d j := split
  exact etale_of_isPushout_of_faithfullyFlat (O := O) (O' := O') (P := P) (P' := P') (A := A) (A' := A')
    (isPushout_of_linearIndependent_decomposition Ind sp surjP injP) (isPushout_of_linearIndependent_decomposition Ind sp surjA injA)

theorem exists_linearIndependent_combination_of_isPrincipalIdealRing {O O' : Type u} [CommRing O] [IsDomain O] [IsPrincipalIdealRing O] [CommRing O'] [Algebra O O']
    [Module.IsTorsionFree O O'] (n : ℕ) (c : Fin n → O') :
    ∃ (m : ℕ) (d : Fin m → O') (α : Fin n → Fin m → O), LinearIndependent O d ∧ ∀ i, c i = ∑ j, α i j • d j := by
  let N : Submodule O O' := Submodule.span O (Set.range c)
  have : Module.Finite O N := Module.Finite.span_of_finite O (Set.finite_range c)
  obtain ⟨m, bs⟩ := Module.basisOfFiniteTypeTorsionFree' (R := O) (M := N)
  refine ⟨m, fun j => (bs j : O'), fun i j => bs.repr ⟨c i, Submodule.subset_span ⟨i, rfl⟩⟩ j,
    bs.linearIndependent.map' N.subtype (Submodule.ker_subtype N), fun i => ?_⟩
  have h := congrArg Subtype.val (bs.sum_repr ⟨c i, Submodule.subset_span ⟨i, rfl⟩⟩)
  refine h.symm.trans ?_
  simp only [Submodule.coe_sum, Submodule.coe_smul]

end Desingularization.SemistableReduction.LevelIdeals.FaithfullyFlatEtaleDescent
