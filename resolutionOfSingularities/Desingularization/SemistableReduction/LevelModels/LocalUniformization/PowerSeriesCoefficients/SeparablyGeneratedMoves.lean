import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.AdmissibleMove
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.AdmissibleMoves
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

section
variable {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem isSeparablyGenerated_of_range_eq {ι ι' : Type} {x : ι → K} {x' : ι' → K} (h : Set.range x = Set.range x')
    (hs : IsSeparablyGenerated vk x) : IsSeparablyGenerated vk x' := by
  intro f
  unfold IsSeparablyGenerated at hs
  rw [← h]
  exact hs f

theorem isPureTranscendentalGeneratedBy_of_algebraicIndependent (i : K →ₐ[k] K') (T : K') (hind : AlgebraicIndependent i.fieldRange (fun _ : Unit => T))
    (hgen : IntermediateField.adjoin k (Set.range i ∪ Set.range (fun _ : Unit => T)) = ⊤) : IsPureTranscendentalGeneratedBy i ![T] := by
  have hv : (![T] : Fin 1 → K') = (fun _ : Unit => T) ∘ (fun _ : Fin 1 => ()) := by
    funext j
    simp
  have hsurj : Function.Surjective (fun _ : Fin 1 => ()) := fun _ => ⟨0, rfl⟩
  refine ⟨?_, ?_⟩
  · rw [hv]
    exact hind.comp _ (Function.injective_of_subsingleton _)
  · rw [hv, hsurj.range_comp]
    exact hgen

theorem isSeparablyGenerated_sum_elim_of_isPureTranscendental (hBallPresentationProperties : BallPresentationProperties vk) (i : K →ₐ[k] K') (T : K') (hvars : IsPureTranscendentalGeneratedBy i ![T]) {σ : Type} (x : σ → K)
    (hsep : IsSeparablyGenerated vk x) {N : ℕ} (e : Fin N ≃ σ) :
    IsSeparablyGenerated vk (Sum.elim (fun a => i (x (e a))) (fun _ : Unit => T)) := by
  refine isSeparablyGenerated_of_range_eq ?_ (hBallPresentationProperties.sep i T x hvars hsep)
  rw [Set.Sum.elim_range, Set.Sum.elim_range]
  congr 1
  exact (e.surjective.range_comp (fun a => i (x a))).symm

theorem commutesUpToSubstitution_of_isAdmissibleMove (hA : CoeffSpanProperties vk) (hCB : MoveCommutesWithBall vk) (hBallPresentationProperties : BallPresentationProperties vk) (i : K →ₐ[k] K') (π : IdealSheaf vk K) (T : K')
    (y : Subalgebra vk.integer K) (z : Subalgebra vk.integer K') (hyz : y.map (i.restrictScalars vk.integer) ≤ z) (hTz : T ∈ z) (hT0 : T ≠ 0)
    (hvars : IsPureTranscendentalGeneratedBy i ![T]) {σ : Type} [Fintype σ] {x : σ → K} {ε : σ → Bool} {τ₀ : PowerSeriesHom vk K σ}
    (hL : IsLogCoordSystem π y x ε τ₀) (q : LocalPresentation vk K') (e : Fin q.N ≃ σ) (hq : IsBallTranslation i x ε T q e)
    {σ' : Type} [Finite σ'] (τ : PowerSeriesHom vk K' σ') (hτ : IsDeformationMap τ) (hG : IsAdmissibleMove i π T y τ) :
    CommutesUpToSubstitution z τ q.τ := by
  have hfix : q.τ T = C T := by
    have := q.expansion_radius
    rw [hq.1] at this
    exact this
  refine (hCB (y.map (i.restrictScalars vk.integer)) z τ q.τ (fun a => i (x (e a))) (fun a => ε (e a)) (fun _ : Unit => T) T hτ q.id0 hyz
    (isSeparablyGenerated_sum_elim_of_isPureTranscendental hBallPresentationProperties i T hvars x hL.sep e) hq.2 (fun _ => hfix) hTz hT0 ?_ ?_ (fun _ => hG.2.2)
    (scalesByUnit_mono bot_le hG.2.2)).1
  · intro f hf d hd
    obtain ⟨f', hf', rfl⟩ := Subalgebra.mem_map.1 hf
    rw [AlgHom.coe_restrictScalars', hBallPresentationProperties.coef i T x ε τ₀ q e hL.move hL.tr hL.sep hq f' d]
    have hdeg : Finsupp.degree d ≠ 0 := by
      intro h0
      exact hd ((Finsupp.degree_eq_zero_iff d).1 h0)
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hdeg
    refine ⟨T ^ n * i (coeff (Finsupp.equivMapDomain e d) (τ₀ f')),
      z.mul_mem (z.pow_mem hTz n) (hyz (Subalgebra.mem_map.2 ⟨_, hL.keeps f' hf' _, rfl⟩)), ?_⟩
    rw [hn, pow_succ]
    ring
  · intro a
    have hm := hL.mem (e a)
    split_ifs with h
    · rw [if_pos h] at hm
      obtain ⟨m, hm1, m', hm2, hx⟩ := hm
      rw [hx, map_div₀]
      exact scalesByUnit_div hA τ (hG.2.1 m hm1) (hG.2.1 m' hm2) ((map_ne_zero i).2 hm2.2.1)
    · rw [if_neg h] at hm
      exact hG.1 _ hm
end
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.AdmissibleMoves
