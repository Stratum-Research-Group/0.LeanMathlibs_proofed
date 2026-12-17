import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.AlgHomExt
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.SubstRename
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeTorusCommutesInduced
universe u

theorem CubeTorusCommutesInduced.rename_congr {L : Type u} [Field L] {σ τ : Type} {f g : σ → τ} [Filter.TendstoCofinite f]
    [Filter.TendstoCofinite g] (h : f = g) (p : MvPowerSeries σ L) : rename f p = rename g p := by
  subst h; rfl

variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem cubeTorusCommutesInduced_of_powerSeriesMapProperties (hA : PowerSeriesMapProperties k) (hB : PowerSeriesHomExtensionLaws k) : CubeTorusCommutesInduced k := by
  intro K K' _ _ _ _ i ι _ v N j j' G G' σ R R' tor q tor' q' hQ hpc htor htor' hR hvR hC hInd
  obtain ⟨-, -, hN, hτ⟩ := htor
  obtain ⟨-, -, hN', hτ'⟩ := htor'
  obtain ⟨⟨hq, -, -, hqτ⟩, hqv⟩ := hInd
  have hq' : ∀ x, q'.τ (i x) = rename (finCongr hq).symm.toEmbedding (mapCoeffs i (q.τ x)) := by
    intro x; ext d
    obtain ⟨_, hd⟩ := hqτ ⟨x, Algebra.mem_top⟩ d
    have hd' := eq_embDomain_equivMapDomain_symm (finCongr hq).symm d
    rw [Equiv.symm_symm] at hd'
    conv_rhs => rw [hd']
    rw [coeff_embDomain_rename, coeff_mapCoeffs]
    exact hd
  have hti := expansion_map_eq_rename_mapCoeffs i v G G' σ tor tor' hB hpc hN hN' hτ hτ'
  have htv := expansion_cubeVariable_eq i v G G' σ tor' hpc hN' hτ'
  obtain ⟨g, hg1, hg2, hg⟩ := hC
  set ρ := baseVarEmbedding σ hN hN' with hρ
  set e₂ : Fin q.N ↪ Fin q'.N := (finCongr hq).symm.toEmbedding with he₂
  set S : Fin tor.N ⊕ Fin q.N ↪ Fin tor'.N ⊕ Fin q'.N := ρ.sumMap e₂ with hS
  set g' : Fin q'.N → MvPowerSeries (Fin tor'.N ⊕ Fin q'.N) K' :=
    fun m => rename S (mapCoeffs i (g (finCongr hq m))) with hg'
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
    · exact coeff_rename_eq_zero_of_not_exists_embDomain _ _ _ hex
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
  refine ⟨g', fun m => ⟨?_, ?_⟩, hg2', ?_⟩
  · intro d
    rw [hg']
    by_cases hex : ∃ d₀, d = Finsupp.embDomain S d₀
    · obtain ⟨d₀, rfl⟩ := hex
      rw [coeff_embDomain_rename, coeff_mapCoeffs]
      exact hR (Subalgebra.mem_map.2 ⟨_, (hg1 _).1 d₀, rfl⟩)
    · rw [coeff_rename_eq_zero_of_not_exists_embDomain _ _ _ hex]; exact R'.zero_mem
  · intro d hd
    rw [hXm m, hg']
    by_cases hex : ∃ d₀, d = Finsupp.embDomain S d₀
    · obtain ⟨d₀, rfl⟩ := hex
      rw [hS, sumFinsuppEquivProdFinsupp_embDomain_sumMap] at hd
      rw [coeff_embDomain_rename, coeff_mapCoeffs, coeff_embDomain_rename, coeff_mapCoeffs,
        (hg1 _).2 d₀ (Finsupp.embDomain_eq_zero.1 hd)]
    · rw [coeff_rename_eq_zero_of_not_exists_embDomain _ _ _ hex, coeff_rename_eq_zero_of_not_exists_embDomain _ _ _ hex]
  · have : IsDomain (MvPowerSeries (Fin tor'.N ⊕ Fin q'.N) K') := NoZeroDivisors.to_isDomain _
    obtain ⟨Φ₁, hΦ₁⟩ := hA.exists_powerSeriesHom_compose q'.τ tor'.τ
    obtain ⟨Φ₂, hΦ₂⟩ := hA.exists_powerSeriesHom_compose tor'.τ q'.τ
    let Ψ₁ : K' →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin tor'.N ⊕ Fin q'.N) K' :=
      ((rename (Equiv.sumComm (Fin q'.N) (Fin tor'.N)).toEmbedding :
        MvPowerSeries (Fin q'.N ⊕ Fin tor'.N) K' →ₐ[K'] _).restrictScalars (⊥ : Subfield k)).comp Φ₁
    let Ψ₂ : K' →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin tor'.N ⊕ Fin q'.N) K' :=
      ((substAlgHom hsub').restrictScalars (⊥ : Subfield k)).comp Φ₂
    have hΨ₁ : ∀ f, Ψ₁ f = rename (Equiv.sumComm (Fin q'.N) (Fin tor'.N)).toEmbedding (compExpansion q'.τ tor'.τ f) := by
      intro f; rw [← hΦ₁]; rfl
    have hΨ₂ : ∀ f, Ψ₂ f = subst (Sum.elim (fun b => (X (Sum.inl b) : MvPowerSeries (Fin tor'.N ⊕ Fin q'.N) K')) g')
        (compExpansion tor'.τ q'.τ f) := by
      intro f; rw [← hΦ₂, ← substAlgHom_apply hsub']; rfl
    have key : Ψ₁ = Ψ₂ := by
      refine hB.algHom_ext_of_range_algebraMap_subset (Set.range i ∪ Set.range v) Ψ₁ Ψ₂ hQ.2.2 ?_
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
        rw [hΨ₁, hΨ₂, compExpansion_map_eq_rename_mapCoeffs i e₂ ρ q.τ tor.τ q'.τ tor'.τ hq' hti x,
          compExpansion_map_eq_rename_mapCoeffs i ρ e₂ tor.τ q.τ tor'.τ q'.τ hti hq' x, subst_rename_mapCoeffs i S hsub hsub' hsa, ← hg x,
          comp_equivMapDomain_sumComm_eq_rename, mapCoeffs_eq_map, mapCoeffs_eq_map, ← rename_map, rename_rename, rename_rename]
        refine CubeTorusCommutesInduced.rename_congr ?_ _
        funext s
        cases s <;> rfl
      · have hfix : ∀ e, q'.τ (coeff e (tor'.τ (v a))) = C (coeff e (tor'.τ (v a))) := by
          classical
          intro e
          have h1 : q'.τ (coeff e (1 + X ((cubeTorusVarEquiv σ hN').symm (Sum.inr a)) : MvPowerSeries (Fin tor'.N) K')) =
              C (coeff e (1 + X ((cubeTorusVarEquiv σ hN').symm (Sum.inr a)) : MvPowerSeries (Fin tor'.N) K')) := by
            rw [map_add, coeff_one, coeff_X]
            split_ifs <;> simp
          rw [htv a, coeff_C_mul, map_mul, hqv a, h1, map_mul]
        rw [hΨ₁, hΨ₂, compExpansion_of_forall_coeff_eq_C q'.τ tor'.τ (v a) hfix, compExpansion_of_eq_C tor'.τ q'.τ (v a) (hqv a),
          subst_rename _ hsub', rename_rename, rename_eq_subst]
        congr 1
    intro f
    rw [comp_equivMapDomain_sumComm_eq_rename, ← hΨ₁, key, hΨ₂]

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
