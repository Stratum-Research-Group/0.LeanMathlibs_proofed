import Mathlib
import Foliation.AllRanks.Local.Slicing.StronglyGoodFlatDescent

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing Statement.RationalCharts GoodLocus

section Flat

variable {O O' : Type*} [CommRing O] [CommRing O'] [Algebra O O'] [Module.Flat O O']

theorem exists_relations_of_flat {N s : ℕ} (A : Fin N → Fin s → O) (d : Fin s → O')
    (h : ∀ l, ∑ i, algebraMap O O' (A l i) * d i = 0) :
    ∃ (K : ℕ) (y : Fin K → O') (rr : Fin K → Fin s → O), (∀ κ l, ∑ i, A l i * rr κ i = 0) ∧
      ∀ i, d i = ∑ κ, algebraMap O O' (rr κ i) * y κ := by
  classical
  let f : (Fin N → O) →ₗ[O] (Fin s → O) := Fintype.linearCombination O (fun l => A l)
  let x : (Fin s → O) →ₗ[O] O' := Fintype.linearCombination O d
  have hxf : x ∘ₗ f = 0 := by
    apply LinearMap.ext; intro v
    show ∑ i, (∑ l, v l • A l) i • d i = 0
    have e : ∀ i, (∑ l, v l • A l) i • d i = ∑ l, algebraMap O O' (v l) * (algebraMap O O' (A l i) * d i) := by
      intro i
      rw [Finset.sum_apply, Finset.sum_smul]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Pi.smul_apply, smul_eq_mul, Algebra.smul_def, map_mul, mul_assoc]
    simp only [e]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, h, mul_zero, Finset.sum_const_zero]
  obtain ⟨K, a, y, hxy, haf⟩ := Module.Flat.exists_factorization_of_comp_eq_zero_of_free hxf
  refine ⟨K, fun κ => y (Finsupp.single κ 1), fun κ i => a (Pi.single i 1) κ, ?_, ?_⟩
  · intro κ l
    have h1 := congrArg (fun g => g (Pi.single l 1)) haf
    simp only [LinearMap.comp_apply, LinearMap.zero_apply] at h1
    have e : f (Pi.single l 1) = ∑ i, A l i • (Pi.single i 1 : Fin s → O) := by
      simp only [f, Fintype.linearCombination_apply_single, one_smul]
      ext i'
      simp [Pi.single_apply, Finset.sum_apply]
    rw [e, map_sum] at h1
    have h2 := congrArg (fun g : Fin K →₀ O => g κ) h1
    simpa [map_smul] using h2
  · intro i
    have h1 := congrArg (fun g => g (Pi.single i 1)) hxy
    simp only [LinearMap.comp_apply, x, Fintype.linearCombination_apply_single, one_smul] at h1
    have e : a (Pi.single i 1) = ∑ κ, (a (Pi.single i 1) κ) • Finsupp.single κ (1 : O) := by
      conv_lhs => rw [← Finsupp.univ_sum_single (a (Pi.single i 1))]
      congr 1; funext κ; rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [e, map_sum] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun κ _ => ?_
    rw [map_smul, Algebra.smul_def]

end Flat

section Down

variable {k : Type*} [Field k] {O O' : Type*} [CommRing O] [CommRing O'] [Algebra k O] [Algebra k O']
  [Algebra O O'] [IsLocalRing O] [IsLocalRing O'] [IsLocalHom (algebraMap O O')] [IsNoetherianRing O]
  {TT : Submodule O (Derivation k O O)} {ext : Derivation k O O → Derivation k O' O'}

theorem module_finite_of_injective_eval {N : ℕ} (g : Fin N → O) (hinj : ∀ X ∈ TT, (∀ l, X (g l) = 0) → X = 0) :
    Module.Finite O TT := by
  let f : TT →ₗ[O] (Fin N → O) :=
    { toFun := fun X l => (X : Derivation k O O) (g l)
      map_add' := fun X Y => by funext l; simp
      map_smul' := fun c X => by funext l; simp }
  refine Module.Finite.of_injective f ?_
  intro X Y hXY
  have : (X : Derivation k O O) - Y = 0 := hinj _ (TT.sub_mem X.2 Y.2) (fun l => by
    have := congrFun hXY l
    simp only [f, LinearMap.coe_mk, AddHom.coe_mk] at this
    simp [this])
  exact Subtype.ext (sub_eq_zero.1 this)

variable [Module.Flat O O']

theorem module_free_of_free_extendedDerivations (hφ : Function.Injective (algebraMap O O')) (hext : IsDerivationExtension TT ext) [Module.Finite O TT]
    {N : ℕ} (g : Fin N → O) (hinj : ∀ X ∈ TT, (∀ l, X (g l) = 0) → X = 0)
    [hfree' : Module.Free O' (extendedDerivations TT ext)] : Module.Free O TT := by
  classical
  have hfin : TT.FG := Module.Finite.iff_fg.1 inferInstance
  obtain ⟨s, z, hz1, hz2, hz3⟩ := exists_basis_modulo_of_fg TT TT (maximalIdeal O • TT) le_rfl le_rfl hfin
  have hspan : TT ≤ Submodule.span O (Set.range z) := by
    refine Submodule.le_of_le_smul_of_le_jacobson_bot hfin
      (IsLocalRing.jacobson_eq_maximalIdeal (⊥ : Ideal O) bot_ne_top).ge ?_
    intro y hy
    obtain ⟨b, hb⟩ := hz2 y hy
    have e : y = ∑ j, b j • z j + (y - ∑ j, b j • z j) := by abel
    rw [e]
    exact Submodule.add_mem_sup
      (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)) hb
  have hrel : ∀ a : Fin s → O, ∑ j, a j • z j = 0 → ∀ j, a j ∈ maximalIdeal O := fun a ha =>
    hz3 a (by rw [ha]; exact Submodule.zero_mem _)
  have hext0 : ext 0 = 0 := by
    have h0 := hext.map_smul 0 0 TT.zero_mem
    simpa using h0
  have hrel' : ∀ d : Fin s → O', ∑ j, d j • ext (z j) = 0 → ∀ j, d j ∈ maximalIdeal O' := by
    intro d hd
    have h1 : ∀ l, ∑ j, algebraMap O O' ((z j) (g l)) * d j = 0 := by
      intro l
      have := congrArg (fun Y : Derivation k O' O' => Y (algebraMap O O' (g l))) hd
      simp only [derivation_sum_smul_apply_algebra, Derivation.zero_apply] at this
      rw [← this]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hext.apply_algebraMap _ (hz1 j), mul_comm]
    obtain ⟨K, y, rr, hrr, hd'⟩ := exists_relations_of_flat (fun l j => (z j) (g l)) d h1
    have hrrm : ∀ κ j, rr κ j ∈ maximalIdeal O := by
      intro κ
      apply hrel
      apply hinj _ (TT.sum_mem fun j _ => TT.smul_mem _ (hz1 j))
      intro l
      rw [derivation_sum_smul_apply, ← hrr κ l]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    intro j
    rw [hd' j]
    exact Ideal.sum_mem _ fun κ _ => Ideal.mul_mem_right _ _ (map_nonunit _ _ (hrrm κ j))
  have hTTz : ∀ y ∈ TT, ∃ b : Fin s → O, y = ∑ j, b j • z j := fun y hy => by
    obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun O).1 (hspan hy)
    exact ⟨b, hb.symm⟩
  have hextspan : extendedDerivations TT ext = Submodule.span O' (Set.range fun j => ext (z j)) := by
    apply le_antisymm
    · rw [extendedDerivations, Submodule.span_le]
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨b, rfl⟩ := hTTz y hy
      rw [isDerivationExtension_map_sum_smul hext b z hz1]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    · rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩; exact ext_mem_extendedDerivations (hz1 j)
  have hmin' : ∀ b : Fin s → O', ∑ j, b j • ext (z j) ∈ maximalIdeal O' • extendedDerivations TT ext →
      ∀ j, b j ∈ maximalIdeal O' := by
    intro b hb
    rw [hextspan, Submodule.mem_ideal_smul_span_iff_exists_sum] at hb
    obtain ⟨c, hc, hcs⟩ := hb
    rw [Finsupp.sum_fintype c (fun i c => c • ext (z i)) (fun i => zero_smul _ _)] at hcs
    have h0 : ∑ j, (b j - c j) • ext (z j) = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib, hcs, sub_self]
    intro j
    have h2 := Ideal.add_mem _ (hrel' _ h0 j) (hc j)
    simpa using h2
  let M := extendedDerivations TT ext
  let v : Fin s → M := fun j => ⟨ext (z j), ext_mem_extendedDerivations (hz1 j)⟩
  have hker : LinearMap.ker (TensorProduct.mk O' (ResidueField O') M 1) = maximalIdeal O' • ⊤ :=
    LinearMap.ker_tensorProductMk M (I := maximalIdeal O')
  have hcoe : ∀ w : M, w ∈ maximalIdeal O' • (⊤ : Submodule O' M) →
      (w : Derivation k O' O') ∈ maximalIdeal O' • extendedDerivations TT ext := by
    intro w hw
    refine Submodule.smul_induction_on hw (fun r hr n _ => ?_) (fun x y hx hy => ?_)
    · rw [Submodule.coe_smul]; exact Submodule.smul_mem_smul hr n.2
    · rw [Submodule.coe_add]; exact add_mem hx hy
  have hliv : LinearIndependent O' v := by
    apply Module.IsLocalRing.linearIndependent_of_flat
    rw [Fintype.linearIndependent_iff]
    intro gg hgg j
    choose bb hbb using fun j => IsLocalRing.residue_surjective (R := O') (gg j)
    have e : ∑ j, gg j • (TensorProduct.mk O' (ResidueField O') M 1 ∘ v) j =
        TensorProduct.mk O' (ResidueField O') M 1 (∑ j, bb j • v j) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, ← hbb j]
      exact algebraMap_smul (ResidueField O') (bb j) _
    rw [e] at hgg
    have hk : ∑ j, bb j • v j ∈ maximalIdeal O' • (⊤ : Submodule O' M) := by
      rw [← hker]; exact hgg
    have h3 := hmin' bb (by
      have h := hcoe _ hk
      simpa [v] using h)
    rw [← hbb j]
    exact (residue_eq_zero_iff _).2 (h3 j)
  let u : Fin s → TT := fun j => ⟨z j, hz1 j⟩
  have hliu : LinearIndependent O u := by
    rw [Fintype.linearIndependent_iff]
    intro a ha j
    have h1 : ∑ j, a j • z j = 0 := by
      have := congrArg Subtype.val ha
      simpa [u] using this
    have h2 : ∑ j, algebraMap O O' (a j) • v j = 0 := by
      apply Subtype.ext
      have := isDerivationExtension_map_sum_smul hext a z hz1
      rw [h1, hext0] at this
      simpa [v] using this.symm
    have h4 := (Fintype.linearIndependent_iff.1 hliv) _ h2 j
    exact hφ (by rw [h4, map_zero])
  have hsp : ⊤ ≤ Submodule.span O (Set.range u) := by
    rintro y -
    obtain ⟨b, hb⟩ := hTTz y y.2
    have : y = ∑ j, b j • u j := Subtype.ext (by simp [u, hb])
    rw [this]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  exact Module.Free.of_basis (Module.Basis.mk hliu hsp)

end Down

end Foliation.AllRanks.Local.Slicing
