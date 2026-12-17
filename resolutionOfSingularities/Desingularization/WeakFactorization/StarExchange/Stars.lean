import Desingularization.WeakFactorization.Fans.StarSubdivisionExistence
import Desingularization.WeakFactorization.StarSubdivision.BasisFrame.BasisFrame
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
open Classical

namespace Desingularization.WeakFactorization.StarExchange
open Desingularization.WeakFactorization Desingularization.WeakFactorization.Fans

variable {m : ℕ}

theorem isPrimitive_basis (b : Module.Basis (Fin m) ℤ (Fin m → ℤ)) (i : Fin m) : IsPrimitive (b i) := by
  unfold IsPrimitive
  set g := Finset.univ.gcd (b i) with hg
  have hdvd : ∀ k, g ∣ b i k := fun k => Finset.gcd_dvd (Finset.mem_univ k)
  have hsmul : b i = g • (fun k => b i k / g) := by
    funext k
    simp only [Pi.smul_apply, smul_eq_mul]
    exact (Int.mul_ediv_cancel' (hdvd k)).symm
  have h1 : g * b.repr (fun k => b i k / g) i = 1 := by
    have h := congrArg (fun x => b.repr x i) hsmul
    simp only [Module.Basis.repr_self, Finsupp.single_eq_same, map_smul, Finsupp.smul_apply,
      smul_eq_mul] at h
    exact h.symm
  have hnn : 0 ≤ g := Int.nonneg_of_normalize_eq_self Finset.normalize_gcd
  exact Int.eq_one_of_dvd_one hnn ⟨_, h1.symm⟩

noncomputable def toSimplicialFan (A : RegularFan m) : SimplicialFan m where
  cones := A.cones
  subset_mem := A.face_mem
  linearIndependent := fun σ hσ => (Classical.choice (A.nonempty_frame_of_mem_cones hσ)).linearIndependent_cast
  isPrimitive := fun σ hσ v hv => by
    obtain ⟨b, hb⟩ := A.unimodular σ hσ
    obtain ⟨i, rfl⟩ := hb hv
    exact isPrimitive_basis b i
  cone_inter := A.cone_inter

theorem mem_starCones_iff {C : Finset (Finset (Fin m → ℤ))} {τ σ : Finset (Fin m → ℤ)} {v : Fin m → ℤ} :
    σ ∈ starCones C τ v ↔ (σ ∈ C ∧ ¬ τ ⊆ σ) ∨ ∃ ρ ∈ C, ¬ τ ⊆ ρ ∧ ρ ∪ τ ∈ C ∧ σ = insert v ρ := by
  unfold starCones
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro (h | ⟨ρ, ⟨hρ, h1, h2⟩, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨ρ, hρ, h1, h2, rfl⟩
  · rintro (h | ⟨ρ, hρ, h1, h2, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨ρ, ⟨hρ, h1, h2⟩, rfl⟩

theorem exists_basis_insert_sum (b : Module.Basis (Fin m) ℤ (Fin m → ℤ)) {ρ τ : Finset (Fin m → ℤ)}
    (hb : ((ρ ∪ τ : Finset (Fin m → ℤ)) : Set (Fin m → ℤ)) ⊆ Set.range b) (hτρ : ¬ τ ⊆ ρ) :
    ∃ b' : Module.Basis (Fin m) ℤ (Fin m → ℤ),
      ((insert (∑ v ∈ τ, v) ρ : Finset (Fin m → ℤ)) : Set (Fin m → ℤ)) ⊆ Set.range b' := by
  obtain ⟨w, hwτ, hwρ⟩ := Finset.not_subset.mp hτρ
  have hmem : ∀ x, x ∈ ρ ∨ x ∈ τ → ∃ k, b k = x := fun x hx =>
    hb (by simpa [Finset.mem_union] using hx)
  obtain ⟨j, hj⟩ := hmem w (Or.inr hwτ)
  set d : Fin m → ℤ := (∑ v ∈ τ, v) - w with hd
  have hcoord : ∀ k, b.coord j (b k) = if k = j then 1 else 0 := by
    intro k
    simp [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  have hd0 : b.coord j d = 0 := by
    have hsum : d = ∑ v ∈ τ.erase w, v := by
      rw [hd, ← Finset.add_sum_erase τ (fun v => v) hwτ]
      abel_nf
    rw [hsum, map_sum]
    apply Finset.sum_eq_zero
    intro v hv
    obtain ⟨hvw, hvτ⟩ := Finset.mem_erase.mp hv
    obtain ⟨k, rfl⟩ := hmem v (Or.inr hvτ)
    rw [hcoord, if_neg]
    rintro rfl
    exact hvw hj
  let f : (Fin m → ℤ) →ₗ[ℤ] (Fin m → ℤ) := LinearMap.id + (b.coord j).smulRight d
  let g : (Fin m → ℤ) →ₗ[ℤ] (Fin m → ℤ) := LinearMap.id - (b.coord j).smulRight d
  have hfg : f.comp g = LinearMap.id := by
    apply LinearMap.ext
    intro y
    simp only [f, g, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.id_apply, LinearMap.smulRight_apply, map_sub, map_smul, hd0]
    abel_nf
  have hgf : g.comp f = LinearMap.id := by
    apply LinearMap.ext
    intro y
    simp only [f, g, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.id_apply, LinearMap.smulRight_apply, map_add, map_smul, hd0]
    abel_nf
  let e : (Fin m → ℤ) ≃ₗ[ℤ] (Fin m → ℤ) := LinearEquiv.ofLinear f g hfg hgf
  have hb' : ∀ k, b.map e k = b k + b.coord j (b k) • d := by
    intro k
    rfl
  refine ⟨b.map e, ?_⟩
  intro x hx
  simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
  rcases hx with rfl | hxρ
  · refine ⟨j, ?_⟩
    rw [hb', hcoord, if_pos rfl, one_smul, hj, hd]
    abel_nf
  · obtain ⟨k, hk⟩ := hmem x (Or.inl hxρ)
    refine ⟨k, ?_⟩
    rw [hb', hcoord, if_neg, zero_smul, add_zero, hk]
    rintro rfl
    apply hwρ
    rw [← hj, hk]
    exact hxρ

theorem sum_mem_relativeInterior (τ : Finset (Fin m → ℤ)) : InRelativeInterior τ (∑ v ∈ τ, v) := by
  refine ⟨fun _ => 1, fun _ _ => one_pos, ?_⟩
  funext k
  simp [toRatVec, Finset.sum_apply]

theorem exists_isStar (A : RegularFan m) {τ : Finset (Fin m → ℤ)} (hτ : τ ∈ A.cones) (h2 : 2 ≤ τ.card) :
    ∃ C : RegularFan m, C.IsStarSubdivision A τ := by
  have hne : τ.Nonempty := Finset.card_pos.mp (by omega)
  have hrel := sum_mem_relativeInterior τ
  refine ⟨{ cones := starCones A.cones τ (∑ v ∈ τ, v)
            face_mem := ?_
            unimodular := ?_
            cone_inter := ?_ }, hτ, h2, fun σ => mem_starCones_iff⟩
  · intro σ hσ η hησ
    rw [mem_starCones_iff] at hσ ⊢
    rcases hσ with ⟨hσA, hτσ⟩ | ⟨ρ, hρ, hτρ, hρτ, rfl⟩
    · exact Or.inl ⟨A.face_mem σ hσA η hησ, fun h => hτσ (h.trans hησ)⟩
    · have hηρ : η.erase (∑ v ∈ τ, v) ⊆ ρ := Finset.subset_insert_iff.mp hησ
      by_cases hv : (∑ v ∈ τ, v) ∈ η
      · right
        refine ⟨η.erase (∑ v ∈ τ, v), A.face_mem ρ hρ _ hηρ,
          fun h => hτρ (h.trans hηρ),
          A.face_mem _ hρτ _ (Finset.union_subset_union hηρ (Finset.Subset.refl τ)),
          (Finset.insert_erase hv).symm⟩
      · left
        have hηρ' : η ⊆ ρ := by
          intro x hx
          have hx' := hησ hx
          rw [Finset.mem_insert] at hx'
          rcases hx' with rfl | hx'
          · exact absurd hx hv
          · exact hx'
        exact ⟨A.face_mem ρ hρ η hηρ', fun h => hτρ (h.trans hηρ')⟩
  · intro σ hσ
    rw [mem_starCones_iff] at hσ
    rcases hσ with ⟨hσA, -⟩ | ⟨ρ, hρ, hτρ, hρτ, rfl⟩
    · exact A.unimodular σ hσA
    · obtain ⟨b, hb⟩ := A.unimodular _ hρτ
      exact exists_basis_insert_sum b hb hτρ
  · intro σ₁ h₁ σ₂ h₂
    exact cone_inter_of_mem_starCones (S := toSimplicialFan A) hτ hne hrel h₁ h₂

end Desingularization.WeakFactorization.StarExchange
