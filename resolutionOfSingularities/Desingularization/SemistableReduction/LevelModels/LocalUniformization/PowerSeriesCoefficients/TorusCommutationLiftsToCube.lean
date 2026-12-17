import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.ComposeExpansionsRenameSubst
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.CubeFieldOfDefinition
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorusCommutationLiftsToCube
universe u

theorem TorusCommutationLiftsToCube.rename_congr {L : Type u} [Field L] {σ τ : Type} {f g : σ → τ} [Filter.TendstoCofinite f]
    [Filter.TendstoCofinite g] (h : f = g) (p : MvPowerSeries σ L) : rename f p = rename g p := by
  subst h; rfl

variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem torusCommutationLiftsToCube_of_coeffSpan_powerSeriesExtension (hA : CoeffSpanProperties vk) (hB : PowerSeriesExtensionProperties vk) : TorusCommutationLiftsToCube vk := by
  intro K K' _ _ _ _ i ι _ v N j j' G G' σ R R' tor q tor' q' hQ hpc htor htor' hR hvR hC hInd
  obtain ⟨-, -, hN, hτ⟩ := htor
  obtain ⟨-, -, hN', hτ'⟩ := htor'
  obtain ⟨⟨hq, -, -, hqτ⟩, hqv⟩ := hInd
  have hq' : ∀ x, q'.τ (i x) = rename (finCongr hq).symm.toEmbedding (mapCoeffs i (q.τ x)) := by
    intro x; ext d
    obtain ⟨_, hd⟩ := hqτ ⟨x, Algebra.mem_top⟩ d
    have hd' := eq_embDomain_equivMapDomain (finCongr hq).symm d
    rw [Equiv.symm_symm] at hd'
    conv_rhs => rw [hd']
    rw [coeff_embDomain_rename, coeff_mapCoeffs]
    exact hd
  have hti := expansion_map_eq_rename_mapCoeffs i v G G' σ tor tor' hB hpc hN hN' hτ hτ'
  have htv := expansion_cubeVariable i v G G' σ tor' hpc hN' hτ'
  set ρ := baseVarEmbedding σ hN hN' with hρ
  set e₂ : Fin q.N ↪ Fin q'.N := (finCongr hq).symm.toEmbedding with he₂
  set S : Fin tor.N ⊕ Fin q.N ↪ Fin tor'.N ⊕ Fin q'.N := ρ.sumMap e₂ with hS
  have hcoef : ∀ (F : MvPowerSeries (Fin tor.N ⊕ Fin q.N) K) (d : (Fin tor'.N ⊕ Fin q'.N) →₀ ℕ),
      coeff d (rename S (mapCoeffs i F)) = 0 ∨ ∃ d₀, coeff d (rename S (mapCoeffs i F)) = i (coeff d₀ F) := by
    intro F d
    by_cases hex : ∃ d₀, d = Finsupp.embDomain S d₀
    · obtain ⟨d₀, rfl⟩ := hex
      exact Or.inr ⟨d₀, by rw [coeff_embDomain_rename, coeff_mapCoeffs]⟩
    · exact Or.inl (coeff_rename_eq_zero_of_forall_ne_embDomain _ _ _ hex)
  have key : ∀ g : Fin q.N → MvPowerSeries (Fin tor.N ⊕ Fin q.N) K,
      (∀ m, HasCoeffsIn R (g m) ∧ ∀ d : (Fin tor.N ⊕ Fin q.N) →₀ ℕ,
        (Finsupp.sumFinsuppEquivProdFinsupp d).1 = 0 → coeff d (g m) = coeff d (X (Sum.inr m))) →
      (∀ m, ∀ d : (Fin tor.N ⊕ Fin q.N) →₀ ℕ, (Finsupp.sumFinsuppEquivProdFinsupp d).2 = 0 → coeff d (g m) = 0) →
      (∀ f, (fun d => composeExpansions q.τ tor.τ f (Finsupp.equivMapDomain (Equiv.sumComm _ _) d)) =
        subst (Sum.elim (fun b => X (Sum.inl b)) g) (composeExpansions tor.τ q.τ f)) →
      ∀ g' : Fin q'.N → MvPowerSeries (Fin tor'.N ⊕ Fin q'.N) K',
      g' = (fun m => rename S (mapCoeffs i (g (finCongr hq m)))) →
      (∀ m, HasCoeffsIn R' (g' m) ∧ ∀ d : (Fin tor'.N ⊕ Fin q'.N) →₀ ℕ,
        (Finsupp.sumFinsuppEquivProdFinsupp d).1 = 0 → coeff d (g' m) = coeff d (X (Sum.inr m))) ∧
      (∀ m, ∀ d : (Fin tor'.N ⊕ Fin q'.N) →₀ ℕ, (Finsupp.sumFinsuppEquivProdFinsupp d).2 = 0 → coeff d (g' m) = 0) ∧
      ∀ f, (fun d => composeExpansions q'.τ tor'.τ f (Finsupp.equivMapDomain (Equiv.sumComm _ _) d)) =
        subst (Sum.elim (fun b => X (Sum.inl b)) g') (composeExpansions tor'.τ q'.τ f) := by
   intro g hg1 hg2 hg g' hg'
   have hXm : ∀ m, (X (Sum.inr m) : MvPowerSeries (Fin tor'.N ⊕ Fin q'.N) K') =
       rename S (mapCoeffs i (X (Sum.inr (finCongr hq m)))) := by
     intro m; rw [mapCoeffs_X, rename_X]; simp [hS, he₂]
   have hg2' : ∀ m, ∀ d : (Fin tor'.N ⊕ Fin q'.N) →₀ ℕ, (Finsupp.sumFinsuppEquivProdFinsupp d).2 = 0 →
       coeff d (g' m) = 0 := by
     intro m d hd
     rw [hg']
     by_cases hex : ∃ d₀, d = Finsupp.embDomain S d₀
     · obtain ⟨d₀, rfl⟩ := hex
       rw [hS, sumFinsuppEquivProdFinsupp_embDomain_sumMap] at hd
       rw [coeff_embDomain_rename, coeff_mapCoeffs, hg2 _ d₀ (Finsupp.embDomain_eq_zero.1 hd), map_zero]
     · exact coeff_rename_eq_zero_of_forall_ne_embDomain _ _ _ hex
   have hsub' : HasSubst (Sum.elim (fun b => (X (Sum.inl b) : MvPowerSeries (Fin tor'.N ⊕ Fin q'.N) K')) g') := by
     refine hasSubst_of_constantCoeff_zero (fun s => ?_)
     cases s with
     | inl b => simp
     | inr m =>
       rw [Sum.elim_inr, ← coeff_zero_eq_constantCoeff_apply]
       exact hg2' m 0 (Finsupp.ext fun _ => rfl)
   have hsub : HasSubst (Sum.elim (fun b => (X (Sum.inl b) : MvPowerSeries (Fin tor.N ⊕ Fin q.N) K)) g) := by
     refine hasSubst_of_constantCoeff_zero (fun s => ?_)
     cases s with
     | inl b => simp
     | inr m =>
       rw [Sum.elim_inr, ← coeff_zero_eq_constantCoeff_apply]
       exact hg2 m 0 (Finsupp.ext fun _ => rfl)
   refine ⟨fun m => ⟨?_, ?_⟩, hg2', ?_⟩
   · intro d
     rw [hg']
     by_cases hex : ∃ d₀, d = Finsupp.embDomain S d₀
     · obtain ⟨d₀, rfl⟩ := hex
       rw [coeff_embDomain_rename, coeff_mapCoeffs]
       exact hR (Subalgebra.mem_map.2 ⟨_, (hg1 _).1 d₀, rfl⟩)
     · rw [coeff_rename_eq_zero_of_forall_ne_embDomain _ _ _ hex]; exact R'.zero_mem
   · intro d hd
     rw [hXm m, hg']
     by_cases hex : ∃ d₀, d = Finsupp.embDomain S d₀
     · obtain ⟨d₀, rfl⟩ := hex
       rw [hS, sumFinsuppEquivProdFinsupp_embDomain_sumMap] at hd
       rw [coeff_embDomain_rename, coeff_mapCoeffs, coeff_embDomain_rename, coeff_mapCoeffs,
         (hg1 _).2 d₀ (Finsupp.embDomain_eq_zero.1 hd)]
     · rw [coeff_rename_eq_zero_of_forall_ne_embDomain _ _ _ hex, coeff_rename_eq_zero_of_forall_ne_embDomain _ _ _ hex]
   · have : IsDomain (MvPowerSeries (Fin tor'.N ⊕ Fin q'.N) K') := NoZeroDivisors.to_isDomain _
     obtain ⟨Φ₁, hΦ₁⟩ := hA.exists_powerSeriesHom_compose q'.τ tor'.τ
     obtain ⟨Φ₂, hΦ₂⟩ := hA.exists_powerSeriesHom_compose tor'.τ q'.τ
     let Ψ₁ : K' →ₐ[k] MvPowerSeries (Fin tor'.N ⊕ Fin q'.N) K' :=
       ((rename (Equiv.sumComm (Fin q'.N) (Fin tor'.N)).toEmbedding :
         MvPowerSeries (Fin q'.N ⊕ Fin tor'.N) K' →ₐ[K'] _).restrictScalars k).comp Φ₁
     let Ψ₂ : K' →ₐ[k] MvPowerSeries (Fin tor'.N ⊕ Fin q'.N) K' := ((substAlgHom hsub').restrictScalars k).comp Φ₂
     have hΨ₁ : ∀ f, Ψ₁ f = rename (Equiv.sumComm (Fin q'.N) (Fin tor'.N)).toEmbedding (composeExpansions q'.τ tor'.τ f) := by
       intro f; rw [← hΦ₁]; rfl
     have hΨ₂ : ∀ f, Ψ₂ f = subst (Sum.elim (fun b => (X (Sum.inl b) : MvPowerSeries (Fin tor'.N ⊕ Fin q'.N) K')) g')
         (composeExpansions tor'.τ q'.τ f) := by
       intro f; rw [← hΦ₂, ← substAlgHom_apply hsub']; rfl
     have key : Ψ₁ = Ψ₂ := by
       refine hB.hom_ext (Set.range i ∪ Set.range v) Ψ₁ Ψ₂ hQ.2.2 ?_
       rintro f (⟨x, rfl⟩ | ⟨a, rfl⟩)
       · have hsa : ∀ s, Sum.elim (fun b => (X (Sum.inl b) : MvPowerSeries (Fin tor'.N ⊕ Fin q'.N) K')) g' (S s) =
             rename S (mapCoeffs i (Sum.elim (fun b => (X (Sum.inl b) : MvPowerSeries (Fin tor.N ⊕ Fin q.N) K)) g s)) := by
           intro s
           cases s with
           | inl b => rw [Sum.elim_inl, mapCoeffs_X, rename_X]; rfl
           | inr m =>
             show g' (e₂ m) = _
             rw [hg', Sum.elim_inr, he₂]
             simp only [Equiv.toEmbedding_apply, Equiv.apply_symm_apply]
         rw [hΨ₁, hΨ₂, composeExpansions_map_eq_rename_mapCoeffs i e₂ ρ q.τ tor.τ q'.τ tor'.τ hq' hti x,
           composeExpansions_map_eq_rename_mapCoeffs i ρ e₂ tor.τ q.τ tor'.τ q'.τ hti hq' x, subst_rename_mapCoeffs i S hsub hsub' hsa, ← hg x,
           comp_equivMapDomain_sumComm_eq_rename, mapCoeffs_eq_map, mapCoeffs_eq_map, ← rename_map, rename_rename, rename_rename]
         refine TorusCommutationLiftsToCube.rename_congr ?_ _
         funext s
         cases s <;> rfl
       · have hfix : ∀ e, q'.τ (coeff e (tor'.τ (v a))) = C (coeff e (tor'.τ (v a))) := by
           classical
           intro e
           have h1 : q'.τ (coeff e (1 + X ((cubeVarEquiv σ hN').symm (Sum.inr a)) : MvPowerSeries (Fin tor'.N) K')) =
               C (coeff e (1 + X ((cubeVarEquiv σ hN').symm (Sum.inr a)) : MvPowerSeries (Fin tor'.N) K')) := by
             rw [map_add, coeff_one, coeff_X]
             split_ifs <;> simp
           rw [htv a, coeff_C_mul, map_mul, hqv a, h1, map_mul]
         rw [hΨ₁, hΨ₂, composeExpansions_of_forall_coeff_eq_C q'.τ tor'.τ (v a) hfix, composeExpansions_of_eq_C tor'.τ q'.τ (v a) (hqv a),
           subst_rename _ hsub', rename_rename, rename_eq_subst]
         congr 1
     intro f
     rw [comp_equivMapDomain_sumComm_eq_rename, ← hΨ₁, key, hΨ₂]
  refine ⟨?_, ?_⟩
  · obtain ⟨g, hg1, hg2, hg⟩ := hC
    obtain ⟨k1, k2, k3⟩ := key g (fun m => (hg1 m).2) hg2 hg _ rfl
    refine ⟨_, fun m => ⟨?_, k1 m⟩, k2, k3⟩
    obtain ⟨K₀, hK₀, hc⟩ := (hg1 (finCongr hq m)).1
    obtain ⟨K₀', hK₀', hi, -⟩ := fieldOfDefinitionExtendsToCube vk i ι v N hQ K₀ hK₀
    refine ⟨K₀', hK₀', fun d => ?_⟩
    have h : coeff d (rename S (mapCoeffs i (g (finCongr hq m)))) ∈ K₀' := by
      rcases hcoef (g (finCongr hq m)) d with h | ⟨d₀, h⟩
      · rw [h]; exact K₀'.zero_mem
      · rw [h]; exact hi _ (hc d₀)
    exact h
  · rintro K₀ K₀' hi - ⟨g, hg1, hg2, hg⟩
    obtain ⟨k1, k2, k3⟩ := key g (fun m => (hg1 m).2) hg2 hg _ rfl
    refine ⟨_, fun m => ⟨fun d => ?_, k1 m⟩, k2, k3⟩
    have h : coeff d (rename S (mapCoeffs i (g (finCongr hq m)))) ∈ K₀' := by
      rcases hcoef (g (finCongr hq m)) d with h | ⟨d₀, h⟩
      · rw [h]; exact K₀'.zero_mem
      · rw [h]; exact hi _ ((hg1 (finCongr hq m)).1 d₀)
    exact h

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
