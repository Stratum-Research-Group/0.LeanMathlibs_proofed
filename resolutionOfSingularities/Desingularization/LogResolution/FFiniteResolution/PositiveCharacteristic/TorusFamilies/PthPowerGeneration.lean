import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.TorusMonomialScaling
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.BallPresentationExpansions
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k : Type u} [Field k]

section
variable {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem generatesOverPthPowers_of_range_eq {ι ι' : Type} {x : ι → K} {x' : ι' → K} (h : Set.range x = Set.range x')
    (hs : GeneratesOverPthPowers k x) : GeneratesOverPthPowers k x' := by
  unfold GeneratesOverPthPowers at hs ⊢; rw [← h]; exact hs

theorem isAlgIndepGenerators_of_adjoin_eq_top (i : K →ₐ[k] K') (T : K') (hind : AlgebraicIndependent i.fieldRange (fun _ : Unit => T))
    (hgen : IntermediateField.adjoin k (Set.range i ∪ Set.range (fun _ : Unit => T)) = ⊤) : IsAlgIndepGenerators i ![T] := by
  have hv : (![T] : Fin 1 → K') = (fun _ : Unit => T) ∘ (fun _ : Fin 1 => ()) := by
    funext j; simp
  have hsurj : Function.Surjective (fun _ : Fin 1 => ()) := fun _ => ⟨0, rfl⟩
  refine ⟨?_, ?_⟩
  · rw [hv]; exact hind.comp _ (Function.injective_of_subsingleton _)
  · rw [hv, hsurj.range_comp]; exact hgen

theorem generatesOverPthPowers_sumElim_of_isAlgIndepGenerators (hBallTranslationProperties : BallTranslationProperties k) (i : K →ₐ[k] K') (T : K') (hvars : IsAlgIndepGenerators i ![T]) {σ : Type} (x : σ → K)
    (hsep : GeneratesOverPthPowers k x) {N : ℕ} (e : Fin N ≃ σ) :
    GeneratesOverPthPowers k (Sum.elim (fun a => i (x (e a))) (fun _ : Unit => T)) := by
  refine generatesOverPthPowers_of_range_eq ?_ (hBallTranslationProperties.sep i T x hvars hsep)
  rw [Set.Sum.elim_range, Set.Sum.elim_range]
  congr 1
  exact (e.surjective.range_comp (fun a => i (x a))).symm

theorem seriesCommute_of_isBallTranslation (hA : PowerSeriesMapProperties k) (hCB : CommutesWithBall k) (hBallTranslationProperties : BallTranslationProperties k) (i : K →ₐ[k] K') (π : IdealSheaf k K) (T : K')
    (y : Subalgebra k K) (z : Subalgebra k K') (hyz : y.map i ≤ z) (hTz : T ∈ z) (hT0 : T ≠ 0)
    (hvars : IsAlgIndepGenerators i ![T]) {σ : Type} [Fintype σ] {x : σ → K} {ε : σ → Bool} {τ₀ : PowerSeriesHom k K σ}
    (hL : IsLogCoordinateSystem π y x ε τ₀) (q : LocalPresentation k K') (e : Fin q.N ≃ σ) (hq : IsBallTranslation i x ε T q e)
    {σ' : Type} [Finite σ'] (τ : PowerSeriesHom k K' σ') (hτ : IsConstantCoeffSection τ) (hG : KeepsAndScalesMonomials i π T y τ) :
    SeriesCommute z τ q.τ := by
  have hfix : q.τ T = C T := by have := q.apply_radius; rw [hq.1] at this; exact this
  refine hCB (y.map i) z τ q.τ (fun a => i (x (e a))) (fun a => ε (e a)) (fun _ : Unit => T) T hτ q.id0 hyz
    (generatesOverPthPowers_sumElim_of_isAlgIndepGenerators hBallTranslationProperties i T hvars x hL.sep e) hq.2 (fun _ => hfix) hTz hT0 ?_ ?_ (fun _ => hG.2.2)
    (isUnitMultiple_mono bot_le (let ⟨u, hu, h1, h2⟩ := hG.2.2; ⟨u, fun d => mem_of_mem_primeSubfield_bot _ (hu d), h1, h2⟩))
  · intro f hf d hd
    obtain ⟨f', hf', rfl⟩ := Subalgebra.mem_map.1 hf
    rw [hBallTranslationProperties.coef i T x ε τ₀ q e hL.move hL.tr hL.sep hq f' d]
    have hdeg : Finsupp.degree d ≠ 0 := by
      intro h0; exact hd ((Finsupp.degree_eq_zero_iff d).1 h0)
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hdeg
    refine ⟨T ^ n * i (coeff (Finsupp.equivMapDomain e d) (τ₀ f')),
      z.mul_mem (z.pow_mem hTz n) (hyz (Subalgebra.mem_map.2 ⟨_, hL.keeps f' hf' _, rfl⟩)), ?_⟩
    rw [hn, pow_succ]; ring
  · intro a
    have hm := hL.mem (e a)
    split_ifs with h
    · rw [if_pos h] at hm
      obtain ⟨m, hm1, m', hm2, hx⟩ := hm
      rw [hx, map_div₀]
      exact isUnitMultiple_div hA τ (hG.2.1 m hm1) (hG.2.1 m' hm2) ((map_ne_zero i).2 hm2.2.1)
    · rw [if_neg h] at hm
      exact hG.1 _ hm
end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.BallPresentationExpansions
