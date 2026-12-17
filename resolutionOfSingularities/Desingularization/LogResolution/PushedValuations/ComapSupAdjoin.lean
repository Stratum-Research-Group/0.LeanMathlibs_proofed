import Desingularization.LogResolution.PushedValuations.AffineModelExtension
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.PushedRefinement
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions
namespace GaussGroundField
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

section
variable {K L : IntermediateField k Ω}

theorem comap_val_sup_adjoin (A : Subalgebra k Ω) (hA : ∀ x ∈ A, x ∈ L) (S : Set Ω) (hS : ∀ s ∈ S, s ∈ L) :
    (A ⊔ Algebra.adjoin k S).comap L.val = A.comap L.val ⊔ Algebra.adjoin k (L.val ⁻¹' S) := by
  apply Subalgebra.map_injective (f := L.val) Subtype.val_injective
  have hBL : ∀ x ∈ A ⊔ Algebra.adjoin k S, x ∈ L := by
    intro x hx
    have h1 : A ⊔ Algebra.adjoin k S ≤ L.toSubalgebra :=
      sup_le (fun y hy => hA y hy) (Algebra.adjoin_le fun s hs => hS s hs)
    exact h1 hx
  rw [map_comap_val_eq_of_forall_mem hBL, Algebra.map_sup, map_comap_val_eq_of_forall_mem hA, AlgHom.map_adjoin,
    Set.image_preimage_eq_of_subset (fun s hs => ⟨⟨s, hS s hs⟩, rfl⟩)]

theorem map_comap_sup_adjoin_eq_sup_adjoin (hKL : K ≤ L) (φ : K →ₐ[k] Ω) (ψ : L →ₐ[k] Ω) (A : Subalgebra k Ω) (hA : ∀ x ∈ A, x ∈ K)
    (S : Set Ω) (hS : ∀ s ∈ S, s ∈ L) (hφ : ∀ (z : K) (f : L), (z : Ω) = f → ψ f = φ z)
    (hψS : ∀ s ∈ S, ∀ f : L, (f : Ω) = s → ψ f = s) :
    ((A ⊔ Algebra.adjoin k S).comap L.val).map ψ = (A.comap K.val).map φ ⊔ Algebra.adjoin k S := by
  rw [comap_val_sup_adjoin A (fun x hx => hKL (hA x hx)) S hS, Algebra.map_sup, AlgHom.map_adjoin]
  congr 1
  · ext y; constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hA _ hx⟩, hx, (hφ _ x rfl).symm⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, hKL z.2⟩, hz, hφ z _ rfl⟩
  · congr 1
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩; rw [hψS _ hx x rfl]; exact hx
    · intro hy; exact ⟨⟨y, hS y hy⟩, hy, hψS y hy _ rfl⟩
end

theorem map_comap_sup_adjoin_append_eq_sup_adjoin (Y : PushedValuationWithFamilies X) (A : Subalgebra k Ω) (hA : ∀ x ∈ A, x ∈ K) {m s : ℕ} (b : Fin m → Ω)
    (u'' : Fin s → Ω) (Qb₀ : adjoinTuple (adjoinTuple K ![Y.u]) b →ₐ[k] Ω)
    (hQ₀ : ∀ (f : adjoinTuple K ![Y.u]) (f' : adjoinTuple (adjoinTuple K ![Y.u]) b), (f : Ω) = f' → Qb₀ f' = Y.Q f)
    (hb₀ : ∀ i (f' : adjoinTuple (adjoinTuple K ![Y.u]) b), (f' : Ω) = b i → Qb₀ f' = b i)
    (Qb : adjoinTuple (adjoinTuple K ![Y.u]) (Fin.append b u'') →ₐ[k] Ω)
    (hQ : ∀ (f : adjoinTuple K ![Y.u]) (f' : adjoinTuple (adjoinTuple K ![Y.u]) (Fin.append b u'')), (f : Ω) = f' → Qb f' = Y.Q f)
    (hb : ∀ i (f' : adjoinTuple (adjoinTuple K ![Y.u]) (Fin.append b u'')), (f' : Ω) = Fin.append b u'' i →
      Qb f' = Fin.append b u'' i) :
    ((A ⊔ Algebra.adjoin k (insert Y.u (Set.range (Fin.append b u'')))).comap
        (adjoinTuple (adjoinTuple K ![Y.u]) (Fin.append b u'')).val).map Qb =
      ((A ⊔ Algebra.adjoin k (insert Y.u (Set.range b))).comap (adjoinTuple (adjoinTuple K ![Y.u]) b).val).map Qb₀ ⊔
        Algebra.adjoin k (Set.range u'') := by
  have hKL : ∀ {m'} (c : Fin m' → Ω), K ≤ adjoinTuple (adjoinTuple K ![Y.u]) c := fun c =>
    (le_sup_left : K ≤ adjoinTuple K ![Y.u]).trans le_sup_left
  have hSmem : ∀ {m'} (c : Fin m' → Ω), ∀ s ∈ insert Y.u (Set.range c), s ∈ adjoinTuple (adjoinTuple K ![Y.u]) c := by
    intro m' c s hs
    rcases hs with rfl | ⟨i, rfl⟩
    · exact (le_sup_left : adjoinTuple K ![Y.u] ≤ _) (gaussVariable_mem_adjoinTuple Y)
    · exact mem_adjoinTuple _ c i
  have hφ : ∀ (z : K) (f : adjoinTuple (adjoinTuple K ![Y.u]) (Fin.append b u'')), (z : Ω) = f → Qb f = baseAlgHom Y z := by
    intro z f h; rw [baseAlgHom_apply]; exact hQ _ f (by rw [IntermediateField.coe_inclusion]; exact h)
  have hφ₀ : ∀ (z : K) (f : adjoinTuple (adjoinTuple K ![Y.u]) b), (z : Ω) = f → Qb₀ f = baseAlgHom Y z := by
    intro z f h; rw [baseAlgHom_apply]; exact hQ₀ _ f (by rw [IntermediateField.coe_inclusion]; exact h)
  have hS : ∀ s ∈ insert Y.u (Set.range (Fin.append b u'')), ∀ f : adjoinTuple (adjoinTuple K ![Y.u]) (Fin.append b u''),
      (f : Ω) = s → Qb f = s := by
    rintro s (rfl | ⟨i, rfl⟩) f h
    · rw [hQ ⟨_, gaussVariable_mem_adjoinTuple Y⟩ f h.symm, Y.Q_u _ rfl]
    · exact hb i f h
  have hS₀ : ∀ s ∈ insert Y.u (Set.range b), ∀ f : adjoinTuple (adjoinTuple K ![Y.u]) b, (f : Ω) = s → Qb₀ f = s := by
    rintro s (rfl | ⟨i, rfl⟩) f h
    · rw [hQ₀ ⟨_, gaussVariable_mem_adjoinTuple Y⟩ f h.symm, Y.Q_u _ rfl]
    · exact hb₀ i f h
  have hr : Set.range (Fin.append b u'') = Set.range b ∪ Set.range u'' := by
    ext y; constructor
    · rintro ⟨i, rfl⟩
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · left; exact ⟨i, (Fin.append_left _ _ _).symm⟩
      · right; exact ⟨i, (Fin.append_right _ _ _).symm⟩
    · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact ⟨Fin.castAdd s i, Fin.append_left _ _ _⟩
      · exact ⟨Fin.natAdd m i, Fin.append_right _ _ _⟩
  rw [map_comap_sup_adjoin_eq_sup_adjoin (hKL _) (baseAlgHom Y) Qb A hA _ (hSmem _) hφ hS, map_comap_sup_adjoin_eq_sup_adjoin (hKL _) (baseAlgHom Y) Qb₀ A hA _ (hSmem _) hφ₀ hS₀,
    sup_assoc, ← Algebra.adjoin_union, hr, Set.insert_union]

end GaussGroundField
end Desingularization.LogResolution.PushedBall.PushedRefinement
