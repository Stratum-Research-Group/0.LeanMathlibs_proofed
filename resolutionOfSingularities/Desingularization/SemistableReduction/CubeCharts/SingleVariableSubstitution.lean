import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.CubeCharts.UnitMultiplesOfNormalization
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.LogBlowupOfCube
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes
universe u

section
variable {K : Type u} [Field K]

noncomputable def substSingleVar {n : ℕ} (j0 : Fin n) : Fin n → MvPowerSeries Unit K :=
  fun j => if j = j0 then X () else 0

theorem hasZeroConstantCoeffIn_substSingleVar {k : Type u} [Field k] [Algebra k K] {n : ℕ} (j0 : Fin n) (S : Subalgebra k K) : HasZeroConstantCoeffIn (S : Set K) (substSingleVar (K := K) j0) := by
  intro j
  unfold substSingleVar; split_ifs
  · exact ⟨hasCoeffsIn_X S (), by simp⟩
  · exact ⟨fun d => by rw [map_zero]; exact S.zero_mem, map_zero _⟩

theorem substSingleVar_hasSubst {n : ℕ} (j0 : Fin n) : HasSubst (substSingleVar (K := K) j0) :=
  hasSubst_of_constantCoeff_zero (fun j => by unfold substSingleVar; split_ifs <;> simp)

theorem substAlgHom_prod_one_add_X_pow {n : ℕ} (j0 : Fin n) (e : Fin n → ℕ) :
    substAlgHom (substSingleVar_hasSubst (K := K) j0) (∏ j, (1 + X j) ^ e j : MvPowerSeries (Fin n) K) =
      (1 + X ()) ^ e j0 := by
  rw [map_prod, Finset.prod_eq_single j0]
  · rw [map_pow, map_add, map_one, substAlgHom_apply, subst_X (substSingleVar_hasSubst j0)]; simp [substSingleVar]
  · intro j _ hj
    rw [map_pow, map_add, map_one, substAlgHom_apply, subst_X (substSingleVar_hasSubst j0)]; simp [substSingleVar, hj]
  · intro h; exact absurd (Finset.mem_univ _) h

end

variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem torusPreservesCoeffsStableModel_of_hasTorusPresentations (hN : BirationalAlgebra.NormalizedBlowupChartDescription k) (hI : BirationalAlgebra.CoherentIdealProperties k) (hT : BallFamilies.HasTorusPresentations k) (hK : BallFamilies.CoeffPreservationProperties k)
    (hA : BallFamilies.CoeffSpanProperties k) (hB : BallFamilies.DeformationExtensionProperties k) : ExistsGoodModelOnProductCube.TorusPreservesCoeffsStableModel k := by
  intro A B i ι _ _ v N hc W x a θ hW hx hθi hθv
  classical
  obtain ⟨_, _, hNj, hw⟩ := B.c.isTor
  obtain ⟨σ, hσ⟩ := hc.wt
  let j0 : Fin B.c.tor.N := Fin.cast hNj.symm (σ.symm (Sum.inr a))
  have hj0 : σ (Fin.cast hNj j0) = Sum.inr a := by simp [j0]
  have hcs : HasSubst (substSingleVar (K := B.K) j0) := substSingleVar_hasSubst j0
  let φ := substAlgHom (R := B.K) hcs
  let θ' : SeriesAlgHom k B.K Unit := (φ.restrictScalars k).comp B.c.tor.τ
  have hθ' : ∀ f, θ' f = φ (B.c.tor.τ f) := fun f => rfl
  have key : ∀ (l : Fin B.j → ℤ) (f : B.K), f ∈ B.F.G.pc l →
      θ' f * (1 + X ()) ^ (-l (Fin.cast hNj j0)).toNat = C f * (1 + X ()) ^ (l (Fin.cast hNj j0)).toNat := by
    intro l f hf
    have h1 := congrArg φ (hw l f hf)
    rw [map_mul, map_mul, substAlgHom_prod_one_add_X_pow j0 (fun j => (-l (Fin.cast hNj j)).toNat),
      substAlgHom_prod_one_add_X_pow j0 (fun j => (l (Fin.cast hNj j)).toNat)] at h1
    rw [hθ', h1]
    congr 1
    show substAlgHom (R := B.K) hcs (C f) = C f
    rw [substAlgHom_apply, subst_C]
  have hIf : ∀ (l : Fin A.j → ℤ) (f : A.K), f ∈ A.F.G.pc l → θ' (i f) = C (i f) := by
    intro l f hf
    have hmem : i f ∈ B.F.G.pc (fun b => Sum.elim l (0 : ι → ℤ) (σ b)) := by
      have := hσ l 0 f hf
      rwa [show (∏ a, v a ^ (0 : ι → ℤ) a) = 1 by simp, mul_one] at this
    have := key _ _ hmem
    simp only [hj0, Sum.elim_inr, Pi.zero_apply, neg_zero, Int.toNat_zero, pow_zero, mul_one] at this
    exact this
  have hV : ∀ b, θ' (v b) = if b = a then C (v b) * (1 + X ()) else C (v b) := by
    intro b
    have hmem : v b ∈ B.F.G.pc (fun b' => Sum.elim (0 : Fin A.j → ℤ) (Pi.single b 1) (σ b')) := by
      have := hσ 0 (Pi.single b 1) 1 A.F.G.one
      rwa [map_one, one_mul, Finset.prod_eq_single b (fun c _ hc => by simp [hc]) (by simp),
        Pi.single_eq_same, zpow_one] at this
    have := key _ _ hmem
    simp only [hj0, Sum.elim_inr] at this
    by_cases hb : b = a
    · subst hb; simp at this; rw [if_pos rfl]; exact this
    · rw [if_neg hb]; simp [Ne.symm hb] at this; exact this
  have hS : IntermediateField.adjoin k (i '' {f | ∃ l, f ∈ A.F.G.pc l} ∪ Set.range v) = ⊤ := by
    rw [eq_top_iff, ← hc.gen, IntermediateField.adjoin_le_iff]
    rintro _ (⟨f, rfl⟩ | ⟨b, rfl⟩)
    · obtain ⟨p, hp, q, hq, _, rfl⟩ := A.F.G.frac f
      have hsum : ∀ g ∈ ⨆ l, A.F.G.pc l,
          i g ∈ IntermediateField.adjoin k (i '' {f | ∃ l, f ∈ A.F.G.pc l} ∪ Set.range v) := by
        intro g hg
        refine Submodule.iSup_induction _ (motive := fun g =>
          i g ∈ IntermediateField.adjoin k (i '' {f | ∃ l, f ∈ A.F.G.pc l} ∪ Set.range v)) hg ?_ ?_ ?_
        · intro l g hg; exact IntermediateField.subset_adjoin k _ (Or.inl ⟨g, ⟨l, hg⟩, rfl⟩)
        · rw [map_zero]; exact zero_mem _
        · intro x y hx hy; rw [map_add]; exact add_mem hx hy
      rw [map_div₀]; exact div_mem (hsum p hp) (hsum q hq)
    · exact IntermediateField.subset_adjoin k _ (Or.inr ⟨b, rfl⟩)
  have : IsDomain (MvPowerSeries Unit B.K) := NoZeroDivisors.to_isDomain _
  have heq : θ = θ' := hB.hom_ext _ θ θ' hS (by
    rintro _ (⟨f, ⟨l, hl⟩, rfl⟩ | ⟨b, rfl⟩)
    · rw [hθi, hIf l f hl]
    · rw [hθv, hV])
  have hθeq : ∀ f, θ f = subst (substSingleVar j0) (B.c.tor.τ f) := fun f => by rw [heq, hθ', substAlgHom_apply]
  have hQ := hW.1
  have hvar := hN.var B.F.var hQ.1
  have hinvsp : B.F.G.IsCoveredByInvariantCharts (Desingularization.LogRegularModels.normalizedBlowup B.space W) := hvar.2.2.2 B.F.G B.F.inv hQ.2.1
  have htx : PreservesCoeffs B.c.tor.τ (x : Set B.K) := hT.keeps_sp B.c.isTor hinvsp x hx
  have hkeep : PreservesCoeffs θ (x : Set B.K) := by
    intro f hf
    rw [hθeq]
    have := hA.coefIn_subst (R := x) (S := (x : Set B.K)) (hasZeroConstantCoeffIn_substSingleVar j0 x)
      (by rw [spanIn_self]; exact htx f hf)
    rwa [spanIn_self] at this
  refine ⟨hkeep, fun m hm => ?_⟩
  have hmove : IsDeformation (θ : B.K → MvPowerSeries Unit B.K) := fun f => by
    rw [hθeq, (hA.subst_lin (B.c.tor.τ f) () (fun j => (hasZeroConstantCoeffIn_substSingleVar j0 x j).2)).1]; exact B.c.tor.id0 f
  set G0 : Set B.K := {f | ∃ R ∈ B.F.X, Desingularization.LogRegularModels.Dominates x R ∧ f ∈ B.F.π R} with hG0
  have hπx : B.uniformizerIdeal x = Desingularization.LogRegularModels.spanIn x G0 := rfl
  have hG0x : G0 ⊆ x := by
    rintro f ⟨R, hR, hdom, hf⟩
    exact hdom.1 ((hI.at_pt (isOpenSubspace_self B.F.var) B.F.idl hR).1 hf)
  have hnz : ∃ f ∈ B.uniformizerIdeal x, f ≠ 0 := by
    obtain ⟨R0, hR0, _, _, _, _, _, _, hdom⟩ := hx
    obtain ⟨_, _, T, _, ⟨f, hfT, hf0⟩, hπ⟩ := hI.at_pt (isOpenSubspace_self B.F.var) B.F.idl hR0
    refine ⟨f, ?_, hf0⟩
    rw [hπx]
    exact subset_spanIn _ _ ⟨R0, hR0, hdom, by rw [hπ]; exact subset_spanIn _ _ hfT⟩
  have hco : ∀ f ∈ G0, HasCoeffsIn (Desingularization.LogRegularModels.spanIn x G0) (θ f) := by
    rintro f ⟨R, hR, hdom, hf⟩
    have h1 : HasCoeffsIn (B.F.π R) (B.c.tor.τ f) :=
      (hT.invIdl_iff B.c.isTor B.F.inv B.F.idl).1 B.F.πinv R hR f hf
    rw [hθeq]
    exact hA.coefIn_subst (R := x) (S := G0) (hasZeroConstantCoeffIn_substSingleVar j0 x)
      (hasCoeffsIn_mono (S := B.F.π R) (T := Desingularization.LogRegularModels.spanIn x G0) (fun g hg => subset_spanIn x G0 ⟨R, hR, hdom, hg⟩) h1)
  have hrad : ∀ f ∈ B.uniformizerIdeal x, HasCoeffsIn (Desingularization.LogRegularModels.radical x (B.uniformizerIdeal x)) (θ f) := by
    intro f hf
    rw [hπx] at hf ⊢
    refine hasCoeffsIn_mono (S := Desingularization.LogRegularModels.spanIn x G0) (T := Desingularization.LogRegularModels.radical x (Desingularization.LogRegularModels.spanIn x G0)) (fun g hg => ⟨spanIn_subset_of_subset hG0x hg, 1, ?_⟩)
      (hK.kspan θ hkeep hco f hf)
    rw [pow_one]; exact subset_spanIn _ _ hg
  exact hK.kmono θ hmove (isPoint_of_mem_of_isNormalVariety hvar.1 hx) hkeep (by rw [hπx]; exact spanIn_subset_of_subset hG0x) hnz hrad
    hm.1 hm.2.1 hm.2.2
end Desingularization.SemistableReduction.CubeTranslations.LogBlowupOfCube
