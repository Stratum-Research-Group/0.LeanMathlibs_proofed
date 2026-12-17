import Desingularization.SemistableReduction.LevelModels.LocalUniformization.GaussTuples.AffineModelExtension
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationInduction
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
namespace GaussBaseField
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

section
variable {K L : IntermediateField k Ω}

theorem comap_val_sup_adjoin (A : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) (hA : ∀ x ∈ A, x ∈ L) (S : Set Ω) (hS : ∀ s ∈ S, s ∈ L) :
    (A ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) S).comap (L.val.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω))) =
      A.comap (L.val.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω))) ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) ((L.val.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω))) ⁻¹' S) := by
  apply Subalgebra.map_injective (f := L.val.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω))) Subtype.val_injective
  have hBL : ∀ x ∈ A ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) S, x ∈ L := by
    intro x hx
    have h1 : A ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) S ≤ L.toSubalgebra.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) :=
      sup_le (fun y hy => hA y hy) (Algebra.adjoin_le fun s hs => hS s hs)
    exact h1 hx
  rw [map_comap_val_eq_of_mem hBL, Algebra.map_sup, map_comap_val_eq_of_mem hA, AlgHom.map_adjoin,
    Set.image_preimage_eq_of_subset (fun s hs => ⟨⟨s, hS s hs⟩, rfl⟩)]

theorem map_comap_sup_adjoin_of_extends (hKL : K ≤ L) (φ : K →ₐ[k] Ω) (ψ : L →ₐ[k] Ω) (A : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) (hA : ∀ x ∈ A, x ∈ K)
    (S : Set Ω) (hS : ∀ s ∈ S, s ∈ L) (hφ : ∀ (z : K) (f : L), (z : Ω) = f → ψ f = φ z)
    (hψS : ∀ s ∈ S, ∀ f : L, (f : Ω) = s → ψ f = s) :
    ((A ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) S).comap (L.val.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)))).map (AlgHom.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) ψ) = (A.comap (K.val.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)))).map (AlgHom.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) φ) ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) S := by
  rw [comap_val_sup_adjoin A (fun x hx => hKL (hA x hx)) S hS, Algebra.map_sup, AlgHom.map_adjoin]
  congr 1
  · ext y; constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hA _ hx⟩, hx, (hφ _ x rfl).symm⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, hKL z.2⟩, hz, hφ z _ rfl⟩
  · congr 1
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩; rw [AlgHom.restrictScalars_apply, hψS _ hx x rfl]; exact hx
    · intro hy; exact ⟨⟨y, hS y hy⟩, hy, hψS y hy _ rfl⟩
end

theorem map_comap_sup_adjoin_append (Y : PushedValuationData X) (A : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) (hA : ∀ x ∈ A, x ∈ K) {m s : ℕ} (b : Fin m → Ω)
    (u'' : Fin s → Ω) (Qb₀ : adjoinParams (adjoinParams K ![Y.u]) b →ₐ[k] Ω)
    (hQ₀ : ∀ (f : adjoinParams K ![Y.u]) (f' : adjoinParams (adjoinParams K ![Y.u]) b), (f : Ω) = f' → Qb₀ f' = Y.Q f)
    (hb₀ : ∀ i (f' : adjoinParams (adjoinParams K ![Y.u]) b), (f' : Ω) = b i → Qb₀ f' = b i)
    (Qb : adjoinParams (adjoinParams K ![Y.u]) (Fin.append b u'') →ₐ[k] Ω)
    (hQ : ∀ (f : adjoinParams K ![Y.u]) (f' : adjoinParams (adjoinParams K ![Y.u]) (Fin.append b u'')), (f : Ω) = f' → Qb f' = Y.Q f)
    (hb : ∀ i (f' : adjoinParams (adjoinParams K ![Y.u]) (Fin.append b u'')), (f' : Ω) = Fin.append b u'' i →
      Qb f' = Fin.append b u'' i) :
    ((A ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (insert Y.u (Set.range (Fin.append b u'')))).comap
        ((adjoinParams (adjoinParams K ![Y.u]) (Fin.append b u'')).val.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)))).map (AlgHom.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Qb) =
      ((A ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (insert Y.u (Set.range b))).comap ((adjoinParams (adjoinParams K ![Y.u]) b).val.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)))).map (AlgHom.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Qb₀) ⊔
        Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range u'') := by
  have hKL : ∀ {m'} (c : Fin m' → Ω), K ≤ adjoinParams (adjoinParams K ![Y.u]) c := fun c =>
    (le_sup_left : K ≤ adjoinParams K ![Y.u]).trans le_sup_left
  have hSmem : ∀ {m'} (c : Fin m' → Ω), ∀ s ∈ insert Y.u (Set.range c), s ∈ adjoinParams (adjoinParams K ![Y.u]) c := by
    intro m' c s hs
    rcases hs with rfl | ⟨i, rfl⟩
    · exact (le_sup_left : adjoinParams K ![Y.u] ≤ _) (var_mem_adjoinParams Y)
    · exact apply_mem_adjoinParams _ c i
  have hφ : ∀ (z : K) (f : adjoinParams (adjoinParams K ![Y.u]) (Fin.append b u'')), (z : Ω) = f → Qb f = restrictToBase Y z := by
    intro z f h; rw [restrictToBase_apply]; exact hQ _ f (by rw [IntermediateField.coe_inclusion]; exact h)
  have hφ₀ : ∀ (z : K) (f : adjoinParams (adjoinParams K ![Y.u]) b), (z : Ω) = f → Qb₀ f = restrictToBase Y z := by
    intro z f h; rw [restrictToBase_apply]; exact hQ₀ _ f (by rw [IntermediateField.coe_inclusion]; exact h)
  have hS : ∀ s ∈ insert Y.u (Set.range (Fin.append b u'')), ∀ f : adjoinParams (adjoinParams K ![Y.u]) (Fin.append b u''),
      (f : Ω) = s → Qb f = s := by
    rintro s (rfl | ⟨i, rfl⟩) f h
    · rw [hQ ⟨_, var_mem_adjoinParams Y⟩ f h.symm, Y.Q_u _ rfl]
    · exact hb i f h
  have hS₀ : ∀ s ∈ insert Y.u (Set.range b), ∀ f : adjoinParams (adjoinParams K ![Y.u]) b, (f : Ω) = s → Qb₀ f = s := by
    rintro s (rfl | ⟨i, rfl⟩) f h
    · rw [hQ₀ ⟨_, var_mem_adjoinParams Y⟩ f h.symm, Y.Q_u _ rfl]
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
  rw [map_comap_sup_adjoin_of_extends (hKL _) (restrictToBase Y) Qb A hA _ (hSmem _) hφ hS, map_comap_sup_adjoin_of_extends (hKL _) (restrictToBase Y) Qb₀ A hA _ (hSmem _) hφ₀ hS₀,
    sup_assoc, ← Algebra.adjoin_union, hr, Set.insert_union]

end GaussBaseField
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationInduction
