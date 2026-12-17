import Mathlib

universe u
namespace Desingularization.SemistableReduction.LevelIdeals
open IsLocalRing TensorProduct

theorem sum_mul_mem_map_maximalIdeal_of_mem_maximalIdeal {E S R E' : Type u} [Field E] [CharZero E] [CommRing S] [IsLocalRing S] [CommRing R] [IsLocalRing R] [Field E']
    [Algebra E S] [Algebra S R] [Algebra E R] [IsScalarTower E S R] [IsLocalHom (algebraMap S R)] [Algebra E E']
    [FiniteDimensional E E'] (φ : E' →ₐ[E] R) {n : ℕ} (s : Fin n → S) (c : Fin n → E')
    (h : ∑ i, algebraMap S R (s i) * φ (c i) ∈ maximalIdeal R) :
    ∑ i, algebraMap S R (s i) * φ (c i) ∈ (maximalIdeal S).map (algebraMap S R) := by
  let Φ : S ⊗[E] E' →ₐ[S] R := Algebra.TensorProduct.lift (Algebra.ofId S R) φ (fun _ _ => Commute.all _ _)
  let 𝔮 : Ideal (S ⊗[E] E') := (maximalIdeal R).comap Φ
  have hq : 𝔮.IsPrime := Ideal.comap_isPrime _ _
  have hlo : 𝔮.LiesOver (maximalIdeal S) := ⟨by
    ext a
    show a ∈ maximalIdeal S ↔ Φ (algebraMap S (S ⊗[E] E') a) ∈ maximalIdeal R
    rw [Φ.commutes]
    simp only [mem_maximalIdeal, mem_nonunits_iff, isUnit_map_iff]⟩
  have hsep : Algebra.IsSeparable E E' := inferInstance
  have hu0 : Algebra.FormallyUnramified E E' := Algebra.FormallyUnramified.of_isSeparable E E'
  have hu : Algebra.FormallyUnramified S (S ⊗[E] E') := inferInstance
  have hft : Algebra.EssFiniteType S (S ⊗[E] E') := inferInstance
  let _ := Localization.AtPrime.algebraOfLiesOver (maximalIdeal S) 𝔮
  have h0 : Algebra.FormallyUnramified (S ⊗[E] E') (Localization.AtPrime 𝔮) := .of_isLocalization 𝔮.primeCompl
  have h1 : Algebra.IsUnramifiedAt S 𝔮 := Algebra.FormallyUnramified.comp S (S ⊗[E] E') _
  have hm := ((Algebra.isUnramifiedAt_iff_map_eq S (maximalIdeal S) 𝔮).mp h1).2
  have hun : ∀ y : 𝔮.primeCompl, IsUnit ((Φ : S ⊗[E] E' →+* R) y) := fun y => by
    by_contra hy
    exact y.2 ((mem_maximalIdeal _).2 hy)
  let Ψ : Localization.AtPrime 𝔮 →+* R := IsLocalization.lift hun
  have hΨ : Ψ.comp (algebraMap S (Localization.AtPrime 𝔮)) = algebraMap S R := by
    ext a
    rw [RingHom.comp_apply, IsScalarTower.algebraMap_apply S (S ⊗[E] E') (Localization.AtPrime 𝔮)]
    show IsLocalization.lift hun _ = _
    rw [IsLocalization.lift_eq]
    exact Φ.commutes a
  have hz : Φ (∑ i, s i ⊗ₜ[E] c i) = ∑ i, algebraMap S R (s i) * φ (c i) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.TensorProduct.lift_tmul]
    rfl
  have hzq : (∑ i, s i ⊗ₜ[E] c i) ∈ 𝔮 := by
    show Φ _ ∈ maximalIdeal R
    rw [hz]; exact h
  have hzm : algebraMap (S ⊗[E] E') (Localization.AtPrime 𝔮) (∑ i, s i ⊗ₜ[E] c i) ∈ maximalIdeal (Localization.AtPrime 𝔮) :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff _ 𝔮 _).2 hzq
  rw [← hm] at hzm
  have h2 := Ideal.mem_map_of_mem Ψ hzm
  rw [Ideal.map_map, hΨ] at h2
  have h3 : Ψ (algebraMap (S ⊗[E] E') (Localization.AtPrime 𝔮) (∑ i, s i ⊗ₜ[E] c i)) = Φ (∑ i, s i ⊗ₜ[E] c i) :=
    IsLocalization.lift_eq hun _
  rw [h3, hz] at h2
  exact h2

section
variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

private theorem span_toCotangent_eq_top_iff {ι : Type*} (x : ι → maximalIdeal R) :
    Submodule.span (ResidueField R) (Set.range fun i => (maximalIdeal R).toCotangent (x i)) = ⊤ ↔
      Ideal.span (Set.range fun i => (x i : R)) = maximalIdeal R := by
  have e1 : (Set.range fun i => (maximalIdeal R).toCotangent (x i)) = (maximalIdeal R).toCotangent '' Set.range x := by
    rw [← Set.range_comp]; rfl
  have e2 : (Set.range fun i => (x i : R)) = (maximalIdeal R).subtype '' Set.range x := by
    rw [← Set.range_comp]; rfl
  rw [e1, CotangentSpace.span_image_eq_top_iff, e2, Ideal.span, ← Submodule.map_span]
  constructor
  · intro h
    rw [h, Submodule.map_subtype_top]
  · intro h
    apply Submodule.map_injective_of_injective (maximalIdeal R).injective_subtype
    rw [h, Submodule.map_subtype_top]

theorem exists_generators_mem_of_span_eq_maximalIdeal {c : ℕ} (y : Fin c → R) (hy : Ideal.span (Set.range y) = maximalIdeal R) (T : Set R) (h0 : (0 : R) ∈ T)
    (hT : Ideal.span T = maximalIdeal R) : ∃ x : Fin c → R, (∀ i, x i ∈ T) ∧ Ideal.span (Set.range x) = maximalIdeal R := by
  have hym : ∀ i, y i ∈ maximalIdeal R := fun i => hy ▸ Ideal.subset_span ⟨i, rfl⟩
  have hTm : ∀ t ∈ T, t ∈ maximalIdeal R := fun t ht => hT ▸ Ideal.subset_span ht
  have hY := (span_toCotangent_eq_top_iff (fun i => (⟨y i, hym i⟩ : maximalIdeal R))).2 hy
  have hfin : Module.finrank (ResidueField R) (CotangentSpace R) ≤ c := by
    have := finrank_range_le_card (R := ResidueField R) (fun i => (maximalIdeal R).toCotangent (⟨y i, hym i⟩ : maximalIdeal R))
    rw [Set.finrank, hY, finrank_top, Fintype.card_fin] at this
    exact this
  have hTT := (span_toCotangent_eq_top_iff (fun t : T => (⟨t.1, hTm t.1 t.2⟩ : maximalIdeal R))).2 (by
    show Ideal.span (Set.range fun t : T => (t : R)) = _
    rw [Subtype.range_coe]; exact hT)
  obtain ⟨f, hf, hspan, -⟩ := Submodule.exists_fun_fin_finrank_span_eq (ResidueField R)
    (Set.range fun t : T => (maximalIdeal R).toCotangent (⟨t.1, hTm t.1 t.2⟩ : maximalIdeal R))
  replace hspan := hspan.trans hTT
  have hn : Module.finrank (ResidueField R) (Submodule.span (ResidueField R)
      (Set.range fun t : T => (maximalIdeal R).toCotangent (⟨t.1, hTm t.1 t.2⟩ : maximalIdeal R))) ≤ c := by
    rw [hTT, finrank_top]; exact hfin
  choose t ht using hf
  let x : Fin c → T := fun i => if h : i.1 < _ then t ⟨i.1, h⟩ else ⟨0, h0⟩
  refine ⟨fun i => (x i).1, fun i => (x i).2, ?_⟩
  refine (span_toCotangent_eq_top_iff (fun i => (⟨(x i).1, hTm _ (x i).2⟩ : maximalIdeal R))).1 ?_
  rw [eq_top_iff, ← hspan]
  apply Submodule.span_mono
  rintro _ ⟨j, rfl⟩
  refine ⟨⟨j.1, lt_of_lt_of_le j.2 hn⟩, ?_⟩
  have hx : x ⟨j.1, lt_of_lt_of_le j.2 hn⟩ = t j := dif_pos j.2
  simp only [hx]
  exact ht j

end

theorem algebraicIndependent_comp_of_algebraic {O₁ O₂ κ₁ κ₂ : Type u} {ι : Type*} [CommRing O₁] [CommRing O₂] [Field κ₁] [Field κ₂] [Algebra O₁ κ₁]
    [Algebra O₂ κ₂] (j : κ₁ →+* κ₂) (f : O₁ →+* O₂) (hc : (algebraMap O₂ κ₂).comp f = j.comp (algebraMap O₁ κ₁))
    (hi : Function.Injective (algebraMap O₂ κ₂)) (ha : ∀ z : O₂, ∃ P : Polynomial O₁, P ≠ 0 ∧ P.eval₂ f z = 0) {x : ι → κ₁}
    (hx : AlgebraicIndependent O₁ x) : AlgebraicIndependent O₂ (j ∘ x) := by
  let _ : Algebra O₁ O₂ := f.toAlgebra
  let _ : Algebra κ₁ κ₂ := j.toAlgebra
  let _ : Algebra O₁ κ₂ := (j.comp (algebraMap O₁ κ₁)).toAlgebra
  have : IsScalarTower O₁ κ₁ κ₂ := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower O₁ O₂ κ₂ := .of_algebraMap_eq fun a => (RingHom.congr_fun hc a).symm
  have : NoZeroDivisors O₂ := hi.noZeroDivisors _ (map_zero _) (map_mul _)
  have : Algebra.IsAlgebraic O₁ O₂ := ⟨fun z => let ⟨P, h, e⟩ := ha z; ⟨P, h, e⟩⟩
  have h1 : AlgebraicIndependent O₁ (IsScalarTower.toAlgHom O₁ κ₁ κ₂ ∘ x) := hx.map' j.injective
  exact h1.extendScalars O₂

end Desingularization.SemistableReduction.LevelIdeals
