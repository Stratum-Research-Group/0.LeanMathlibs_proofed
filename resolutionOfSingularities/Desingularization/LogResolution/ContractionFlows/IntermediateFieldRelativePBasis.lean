import Desingularization.LogResolution.ContractionFlows.RadicialFibrations
import Desingularization.LogResolution.ContractionFlows.PBasisExpChar
import Desingularization.LogResolution.FFiniteResolution.GroundChange.PIndependence
universe u

namespace Desingularization.LogResolution.ArtinSchreierFlows.PIndependence

open Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness Desingularization.LogResolution.PBasisDegree.PDegree

variable (p : ℕ) [hp : Fact p.Prime]

theorem isPIndependent_left_of_sum_elim {K : Type u} [Field K] [CharP K p] {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (u : ι → K) (v : κ → K) (h : IsPIndependent p (Sum.elim u v)) : IsPIndependent p u := by
  rw [← linearIndependent_pMonomial_iff p (Sum.elim u v)] at h
  rw [← linearIndependent_pMonomial_iff p u]
  let ext : (ι → Fin p) → (ι ⊕ κ → Fin p) := fun I => Sum.elim I (fun _ => ⟨0, hp.out.pos⟩)
  have hext : Function.Injective ext := fun I I' hI => funext fun i => by
    simpa [ext] using congrFun hI (Sum.inl i)
  have hcomp : pMonomial p (Sum.elim u v) ∘ ext = pMonomial p u := by
    funext I
    simp [ext, pMonomial, Fintype.prod_sum_type]
  rw [← hcomp]
  exact h.comp ext hext

theorem isPIndependent_of_map {S K : Type u} [CommRing S] [CommRing K] (f : S →+* K) (hf : Function.Injective f)
    {ι : Type} [Fintype ι] [DecidableEq ι] (b : ι → S) (h : IsPIndependent p (fun i => f (b i))) : IsPIndependent p b := by
  intro a ha I
  have h1 := h (fun J => f (a J)) (by
    have := congrArg f ha
    simpa [pMonomial, map_sum, map_mul, map_prod, map_pow] using this) I
  exact hf (by rw [h1, map_zero])

end Desingularization.LogResolution.ArtinSchreierFlows.PIndependence

namespace Desingularization.LogResolution.ArtinSchreierFlows

open Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness Desingularization.LogResolution.PBasisDegree.PDegree Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

theorem intermediateFieldHasRelativePBasis {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] : IntermediateFieldHasRelativePBasis k p := by
  intro K _ _ n j a t M hb ht hM
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  have : CharP M p := charP_of_injective_algebraMap (algebraMap k M).injective p
  have htB : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsPBasis p t := (Desingularization.LogResolution.FiberSystems.PBasisOfSubfield.isPBasis_iff_isPBasis_of_charP p t).1 ht
  obtain ⟨t₀, ht₀⟩ := Desingularization.LogResolution.FiberSystems.PBasisOfSubfield.subfield_exists_isPBasis_of_pow_mem p K t ht M.toSubfield a hM
  let eM : M.toSubfield ≃+* M :=
    { toFun := fun x => ⟨x.1, x.2⟩
      invFun := fun x => ⟨x.1, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  have ht₁ : Desingularization.LogResolution.AlgClosedValuedFields.IsPBasis (fun i => eM (t₀ i)) := Desingularization.LogResolution.ArtinSchreierFlows.PBasisRingExpChar.isPBasis_ringExpChar_ringEquiv eM ht₀
  have hfin : HasFinitePBasis M := ⟨n, _, ht₁⟩
  obtain ⟨hFd, hFr⟩ := finrank_frobeniusFieldRange_of_isPBasis p _ ((Desingularization.LogResolution.FiberSystems.PBasisOfSubfield.isPBasis_iff_isPBasis_of_charP p _).1 ht₁)
  rw [Fintype.card_fin] at hFr
  have := hFd
  have hbI : IsPIndependent p (fun m : Desingularization.NonarchimedeanAnalysis.FinBelow n j => (⟨t m.1, hb m⟩ : M)) := by
    apply Desingularization.LogResolution.ArtinSchreierFlows.PIndependence.isPIndependent_of_map p (algebraMap M K) (algebraMap M K).injective
    let σ := Equiv.sumCompl (fun m : Fin n => (m : ℕ) < j)
    have h1 := isPBasis_comp_equiv p t σ htB
    have h2 : t ∘ σ = Sum.elim (fun m : Desingularization.NonarchimedeanAnalysis.FinBelow n j => t m.1)
        (fun m : {m : Fin n // ¬ (m : ℕ) < j} => t m.1) := by
      funext x; cases x <;> rfl
    rw [h2] at h1
    exact Desingularization.LogResolution.ArtinSchreierFlows.PIndependence.isPIndependent_left_of_sum_elim p _ _ (Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.isPIndependent_of_isPBasis p h1)
  have hcard : Fintype.card (Desingularization.NonarchimedeanAnalysis.FinBelow n j) + Fintype.card (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) = n := by
    have e1 := Fintype.card_congr (Equiv.sumCompl (fun m : Fin n => (m : ℕ) < j))
    rw [Fintype.card_sum, Fintype.card_fin] at e1
    have e2 : Fintype.card {m : Fin n // ¬ (m : ℕ) < j} = Fintype.card (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) :=
      Fintype.card_congr (Equiv.subtypeEquivRight fun m => not_lt)
    have e3 : Fintype.card (Desingularization.NonarchimedeanAnalysis.FinBelow n j) = Fintype.card {m : Fin n // (m : ℕ) < j} :=
      Fintype.card_congr (Equiv.refl _)
    omega
  obtain ⟨y, hy⟩ := Desingularization.LogResolution.FFiniteRings.GroundFieldChange.PIndependentExtension.exists_field_isPBasis_sumElim_of_isPIndependent p hFr _ hbI hcard
  refine ⟨hfin, y, ?_, ?_⟩
  · refine ⟨0, Fin.elim0, ?_, ?_⟩
    · rw [Set.range_eq_empty, IntermediateField.adjoin_empty]
    · have e : Sum.elim (Fin.elim0 : Fin 0 → M) (Sum.elim (fun m : Desingularization.NonarchimedeanAnalysis.FinBelow n j => (⟨t m.1, hb m⟩ : M)) y) =
          (Sum.elim (fun m : Desingularization.NonarchimedeanAnalysis.FinBelow n j => (⟨t m.1, hb m⟩ : M)) y) ∘ Equiv.emptySum (Fin 0) _ := by
        funext x; rcases x with x | x
        · exact x.elim0
        · rfl
      rw [e]
      exact Desingularization.LogResolution.ArtinSchreierFlows.PBasisRingExpChar.isPBasis_ringExpChar_comp_equiv _ hy
  · let e := (Fintype.equivFin (Desingularization.NonarchimedeanAnalysis.FinBelow n j)).symm
    refine ⟨Fintype.card (Desingularization.NonarchimedeanAnalysis.FinBelow n j), fun i => (⟨t (e i).1, hb (e i)⟩ : M), ?_, ?_⟩
    · rw [show (Set.range fun i => (⟨t (e i).1, hb (e i)⟩ : M)) =
          Set.range (fun m : Desingularization.NonarchimedeanAnalysis.FinBelow n j => (⟨t m.1, hb m⟩ : M)) from
        e.surjective.range_comp (fun m : Desingularization.NonarchimedeanAnalysis.FinBelow n j => (⟨t m.1, hb m⟩ : M))]
    · have e' : Sum.elim (fun i => (⟨t (e i).1, hb (e i)⟩ : M)) y =
          (Sum.elim (fun m : Desingularization.NonarchimedeanAnalysis.FinBelow n j => (⟨t m.1, hb m⟩ : M)) y) ∘ Equiv.sumCongr e (Equiv.refl _) := by
        funext x; rcases x with x | x <;> rfl
      rw [e']
      exact Desingularization.LogResolution.ArtinSchreierFlows.PBasisRingExpChar.isPBasis_ringExpChar_comp_equiv _ hy

end Desingularization.LogResolution.ArtinSchreierFlows
