import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.Ideal.Cotangent
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.CotangentClasses
section

open IsLocalRing Module

variable {R : Type*} [CommRing R] [IsLocalRing R]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.cotangentClass (a : R) : CotangentSpace R := by
  classical exact if h : a ∈ maximalIdeal R then (maximalIdeal R).toCotangent ⟨a, h⟩ else 0

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.cotangentClass_of_mem {a : R} (h : a ∈ maximalIdeal R) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.cotangentClass a = (maximalIdeal R).toCotangent ⟨a, h⟩ := by
  classical simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.cotangentClass, h]

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.exists_cotangentClass_eq (y : CotangentSpace R) : ∃ a, a ∈ maximalIdeal R ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.cotangentClass a = y := by
  obtain ⟨⟨a, ha⟩, rfl⟩ := (maximalIdeal R).toCotangent_surjective y
  exact ⟨a, ha, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.cotangentClass_of_mem ha⟩

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.span_eq_maximalIdeal_iff_submodule_span_eq_top {ι : Type*} (f : ι → R) (hf : ∀ i, f i ∈ maximalIdeal R) :
    Ideal.span (Set.range f) = maximalIdeal R ↔
      Submodule.span R (Set.range (fun i => (⟨f i, hf i⟩ : maximalIdeal R))) = ⊤ := by
  have hmap : Submodule.map (maximalIdeal R).subtype
      (Submodule.span R (Set.range (fun i => (⟨f i, hf i⟩ : maximalIdeal R)))) = Ideal.span (Set.range f) := by
    rw [Submodule.map_span, ← Set.range_comp]
    rfl
  constructor
  · intro h
    apply Submodule.map_injective_of_injective (f := (maximalIdeal R).subtype) (Submodule.injective_subtype _)
    rw [hmap, Submodule.map_subtype_top, h]
  · intro h
    rw [← hmap, h, Submodule.map_subtype_top]

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.span_eq_maximalIdeal_iff_cotangent_span_eq_top [IsNoetherianRing R] {ι : Type*} (f : ι → R) (hf : ∀ i, f i ∈ maximalIdeal R) :
    Ideal.span (Set.range f) = maximalIdeal R ↔
      Submodule.span (ResidueField R) (Set.range (fun i => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.cotangentClass (f i))) = ⊤ := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.span_eq_maximalIdeal_iff_submodule_span_eq_top f hf, ← CotangentSpace.span_image_eq_top_iff, ← Set.range_comp]
  have : ((maximalIdeal R).toCotangent ∘ fun i => (⟨f i, hf i⟩ : maximalIdeal R)) = fun i => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.cotangentClass (f i) := by
    funext i; simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.cotangentClass_of_mem (hf i)]
  rw [this]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.exists_generators_extending_independent [IsNoetherianRing R] {m : ℕ} (z : Fin m → R)
    (hz : Ideal.span (Set.range z) = maximalIdeal R) {κ : Type*} (w : κ → R)
    (hw : ∀ k, w k ∈ maximalIdeal R) (hli : LinearIndependent (ResidueField R) (fun k => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.cotangentClass (w k))) :
    ∃ (z' : Fin m → R) (ρ : κ → Fin m), Function.Injective ρ ∧ (∀ k, z' (ρ k) = w k) ∧
      Ideal.span (Set.range z') = maximalIdeal R := by
  classical
  have hzm : ∀ i, z i ∈ maximalIdeal R := fun i => hz ▸ Ideal.subset_span ⟨i, rfl⟩
  have hspan := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.span_eq_maximalIdeal_iff_cotangent_span_eq_top z hzm).1 hz
  have hfin : finrank (ResidueField R) (CotangentSpace R) ≤ m := by
    have := finrank_range_le_card (R := ResidueField R) (fun i => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.cotangentClass (z i))
    rw [Set.finrank, hspan, finrank_top] at this
    simpa using this
  set v : κ → CotangentSpace R := fun k => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.cotangentClass (w k) with hv
  have hs : LinearIndepOn (ResidueField R) id (Set.range v) :=
    (linearIndepOn_id_range_iff hli.injective).mpr hli
  set b := hs.extend (Set.subset_univ _) with hb
  let Bs := Basis.extend hs
  have hsb : Set.range v ⊆ b := hs.subset_extend (Set.subset_univ _)
  let E := {y : CotangentSpace R // y ∈ b ∧ y ∉ Set.range v}
  let g : κ ⊕ E → CotangentSpace R := Sum.elim v (fun y => y.1)
  have hgb : ∀ a, g a ∈ b := by
    rintro (k | y)
    · exact hsb ⟨k, rfl⟩
    · exact y.2.1
  have hg : Function.Injective g := by
    rintro (k | y) (k' | y') h
    · exact congrArg Sum.inl (hli.injective h)
    · exact absurd ⟨k, h⟩ y'.2.2
    · exact absurd ⟨k', h.symm⟩ y.2.2
    · exact congrArg Sum.inr (Subtype.ext h)
  have : Finite b := Module.Finite.finite_basis Bs
  let gb : κ ⊕ E → b := fun a => ⟨g a, hgb a⟩
  have hgb_inj : Function.Injective gb := fun a a' h => hg (congrArg Subtype.val h)
  have : Finite (κ ⊕ E) := Finite.of_injective gb hgb_inj
  have hcard : Nat.card (κ ⊕ E) ≤ m := by
    calc Nat.card (κ ⊕ E) ≤ Nat.card b := Nat.card_le_card_of_injective gb hgb_inj
      _ = finrank (ResidueField R) (CotangentSpace R) := (Module.finrank_eq_nat_card_basis Bs).symm
      _ ≤ m := hfin
  let emb : κ ⊕ E → Fin m := fun a => Fin.castLE hcard (Finite.equivFin (κ ⊕ E) a)
  have hemb : Function.Injective emb := fun a a' h =>
    (Finite.equivFin (κ ⊕ E)).injective (Fin.castLE_injective hcard h)
  choose lf hlfm hlfc using fun y : CotangentSpace R => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.exists_cotangentClass_eq (R := R) y
  let L : κ ⊕ E → R := Sum.elim w (fun y => lf y.1)
  have hLm : ∀ a, L a ∈ maximalIdeal R := by
    rintro (k | y)
    · exact hw k
    · exact hlfm _
  have hLc : ∀ a, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.cotangentClass (L a) = g a := by
    rintro (k | y)
    · rfl
    · exact hlfc _
  let z' : Fin m → R := Function.extend emb L 0
  have hz'm : ∀ i, z' i ∈ maximalIdeal R := by
    intro i
    by_cases h : ∃ a, emb a = i
    · obtain ⟨a, rfl⟩ := h
      simp only [z', hemb.extend_apply]
      exact hLm a
    · simp only [z', Function.extend_apply' _ _ _ h]
      exact zero_mem _
  refine ⟨z', emb ∘ Sum.inl, hemb.comp Sum.inl_injective, fun k => ?_, ?_⟩
  · simp only [z', Function.comp_apply, hemb.extend_apply]
    rfl
  · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.span_eq_maximalIdeal_iff_cotangent_span_eq_top z' hz'm, eq_top_iff]
    have htop : Submodule.span (ResidueField R) b = ⊤ := by
      have := Bs.span_eq
      rwa [Basis.coe_extend, Subtype.range_coe_subtype, Set.ofPred_mem_eq] at this
    rw [← htop]
    apply Submodule.span_mono
    intro y hy
    by_cases hyv : y ∈ Set.range v
    · obtain ⟨k, rfl⟩ := hyv
      refine ⟨emb (Sum.inl k), ?_⟩
      simp only [z', hemb.extend_apply]
      exact hLc (Sum.inl k)
    · refine ⟨emb (Sum.inr ⟨y, hy, hyv⟩), ?_⟩
      simp only [z', hemb.extend_apply]
      exact hLc (Sum.inr ⟨y, hy, hyv⟩)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.CotangentClasses
