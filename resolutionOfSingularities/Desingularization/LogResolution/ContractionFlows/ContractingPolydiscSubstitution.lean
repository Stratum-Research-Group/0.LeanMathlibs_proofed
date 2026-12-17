import Desingularization.LogResolution.ContractionFlows.ConstantCoeffDominanceMap
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.ScaledLine
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.FiberSystems

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j' : ℕ} {η : K →ₐ[k] P} {t : Fin n → K}

lemma exists_subst_eq_of_isContractingPolydisc (S : TangentModelData p η t j') (hVC : FiberSystems.VirtualCoordinatesIsFiberSystem k p) (hExistsSeparatingBasis : IntermediateFieldHasRelativePBasis k p)
    (hsep : IsSeparatingBasis k t) (hSm : DeckTransformations.CardLtResidueField (Set.range η)) (E : BigIsometricExtension k P) {σ : Type} [Fintype σ]
    (Ψ : S.M →ₐ[k] MvPowerSeries σ E.Q) (B : IntermediateField k S.M)
    (hΨ : IsContractingPolydisc B ((E.i.comp η).comp S.M.val) Ψ) :
    ∃ τ : Fin n → MvPowerSeries σ E.Q, (∀ m, CoeffNormLeOne (τ m) ∧ constantCoeff (τ m) = 0) ∧
      ∀ h, Ψ h = subst τ (map (E.i : P →+* E.Q) (S.Φ h)) := by
  have hb : ∀ m : Desingularization.NonarchimedeanAnalysis.FinBelow n 0, t m.1 ∈ S.M := fun m => absurd m.2 (Nat.not_lt_zero _)
  obtain ⟨-, y, hy, -⟩ := hExistsSeparatingBasis K n 0 S.a t S.M hb hsep S.pow_mem
  obtain ⟨-, h2⟩ := hVC S.M P n (η.comp S.M.val) S.Φ S.vc
    ⟨lt_of_le_of_lt (Cardinal.mk_le_mk_of_subset (by rintro _ ⟨x, rfl⟩; exact ⟨_, rfl⟩)) hSm.1, hSm.2⟩
  obtain ⟨Ψ₀, hΨ₀, hfib⟩ := h2 0 (fun m => ⟨t m.1, hb m⟩) y hy
    (fun m => absurd m.2 (Nat.not_lt_zero _))
  have hle : IntermediateField.adjoin k (Set.range fun m : Desingularization.NonarchimedeanAnalysis.FinBelow n 0 => (⟨t m.1, hb m⟩ : S.M)) ≤ B := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨m, -⟩; exact absurd m.2 (Nat.not_lt_zero _)
  obtain ⟨τ₀, hτ₀, hrep⟩ := hfib.univ E.Q E.i E.iso σ Ψ
    ⟨fun h => hΨ.const h, fun h I => hΨ.contr h I, fun b hb' => hΨ.cst b (hle hb')⟩
  let g : Fin n → Desingularization.NonarchimedeanAnalysis.FrameIndex n 0 := fun m => ⟨m, Nat.zero_le _⟩
  have hg : Function.Injective g := fun a b h => congrArg Subtype.val h
  refine ⟨fun m => τ₀ (g m), fun m => hτ₀ _, fun h => ?_⟩
  rw [hrep h, hΨ₀ h]
  refine subst_eq_subst_comp_of_coeff_mapDomain g hg (fun m => (hτ₀ m).2) _ _ (fun I => ?_) (fun K _ => ?_)
  · rw [coeff_map, coeff_map]
    congr 1
    show _ = coeff (Finsupp.mapDomain Subtype.val (Finsupp.mapDomain g I)) (S.Φ h)
    rw [← Finsupp.mapDomain_comp, show (Subtype.val ∘ g) = id from rfl, Finsupp.mapDomain_id]
  · rintro x -
    exact ⟨x.1, rfl⟩

lemma subst_map_eq_subst_castLE_fiberCoeff (hj : j' ≤ n) {σ : Type} {Q : Type u} [NormedField Q] (i : P →+* Q)
    {τ : Fin n → MvPowerSeries σ Q} (hτ : ∀ m, constantCoeff (τ m) = 0)
    (F : MvPowerSeries (Fin n) P) (hF : Desingularization.NonarchimedeanAnalysis.VarsSubset {m' : Fin n | (m' : ℕ) < j'} F) :
    subst τ (map i F) = subst (τ ∘ Fin.castLE hj) (map i (fiberCoeff hj F 0)) := by
  refine subst_eq_subst_comp_of_coeff_mapDomain (Fin.castLE hj) (Fin.castLE_injective hj) hτ _ _ (fun I => ?_)
    (fun K hK => ?_)
  · rw [coeff_map, coeff_map]
    congr 1
    show coeff (Finsupp.mapDomain (Fin.castLE hj) I + Finsupp.mapDomain Subtype.val 0) F = _
    rw [Finsupp.mapDomain_zero, add_zero]
  · rw [coeff_map] at hK
    have hK' : coeff K F ≠ 0 := fun h0 => hK (by rw [h0, map_zero])
    intro m hm
    exact ⟨⟨m, hF K hK' m hm⟩, rfl⟩

end

lemma norm_sub_le_max {F : Type u} [NormedField F] [IsUltrametricDist F] (x y : F) :
    ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  simpa [sub_eq_add_neg, norm_neg] using IsUltrametricDist.norm_add_le_max x (-y)

end Desingularization.LogResolution.ArtinSchreierFlows.ScaledLine
