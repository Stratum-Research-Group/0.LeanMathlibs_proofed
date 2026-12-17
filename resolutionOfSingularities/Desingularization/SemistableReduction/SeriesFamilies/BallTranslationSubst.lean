import Desingularization.SemistableReduction.SeriesFamilies.ScaledPositiveDegreePart
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.BallPresentations
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem exists_expand_eq_subst_of_isBallTranslation (hB : DeformationExtensionProperties k) (i : K →ₐ[k] K') (T : K') (π : Desingularization.LogRegularModels.IdealSheaf k K) (y : Subalgebra k K)
    (z : Subalgebra k K') {σ σ' : Type} [Fintype σ] [Fintype σ'] (x : σ → K) (ε : σ → Bool) (τ₀ : SeriesAlgHom k K σ)
    (x' : σ' → K) (ε' : σ' → Bool) (τ₀' : SeriesAlgHom k K σ') (p p' : LocalPresentation k K') (e : Fin p.N ≃ σ) (e' : Fin p'.N ≃ σ')
    (hv : IsPureTranscendentalBasis i ![T]) (hL : IsLogCoordSystem π y x ε τ₀) (hL' : IsLogCoordSystem π y x' ε' τ₀') (hb : IsBallTranslation i x ε T p e)
    (hb' : IsBallTranslation i x' ε' T p' e') (hyz : y.map i ≤ z) (hT : T ∈ z) :
    ∃ g : Fin p.N → MvPowerSeries (Fin p'.N) K', (∀ a, HasCoeffsIn (z : Set K') (g a) ∧ constantCoeff (g a) = 0) ∧
      ∀ f, p'.τ f = subst g (p.τ f) := by
  have hg : ∀ a : Fin p.N, ∃ G, HasCoeffsIn (z : Set K') G ∧ constantCoeff G = 0 ∧
      p'.τ (i (x (e a))) = if ε (e a) then C (i (x (e a))) * (1 + C T * G) else C (i (x (e a))) + C T * G := by
    intro a
    have hcoef := coeff_expand_eq_pow_degree_mul hB i T x' ε' τ₀' p' e' hL'.move hL'.tr hL'.sep hb' (x (e a))
    have hmem := hL.mem (e a)
    split_ifs at hmem ⊢ with hε
    · obtain ⟨m, hm, m', hm', hxm⟩ := hmem
      obtain ⟨U, hU, hU1, hτ⟩ := exists_eq_C_div_mul_of_mapsToUnitMultiple τ₀' y m m' hm'.2.1 (hL'.scales m hm) (hL'.scales m' hm')
      rw [← hxm] at hτ
      exact ⟨scaledPositiveDegreePart i T e' U, hasCoeffsIn_scaledPositiveDegreePart i T e' U y z hU hyz hT, constantCoeff_scaledPositiveDegreePart i T e' U,
        eq_C_mul_one_add_C_mul_scaledPositiveDegreePart i T e' _ U hU1 _ (fun d => by rw [hcoef d, hτ])⟩
    · exact ⟨scaledPositiveDegreePart i T e' (τ₀' (x (e a))), hasCoeffsIn_scaledPositiveDegreePart i T e' _ y z (hL'.keeps _ hmem) hyz hT,
        constantCoeff_scaledPositiveDegreePart i T e' _, eq_C_add_C_mul_scaledPositiveDegreePart i T e' _ _ (hL'.move _) _ hcoef⟩
  choose g hgz hg0 hgτ using hg
  refine ⟨g, fun a => ⟨hgz a, hg0 a⟩, ?_⟩
  exact hB.fac p.τ p'.τ (fun a => i (x (e a))) (fun a => ε (e a)) (fun _ : Unit => T) T g p.id0 p'.id0
    (isSeparablyGenerated_of_range_eq (range_sumElim_reindex e (fun a => i (x a)) T).symm (isSeparablyGenerated_sumElim_map i T x hv hL.sep)) hb.2
    (fun _ => ⟨by rw [← hb.1]; exact p.expand_radius, by rw [← hb'.1]; exact p'.expand_radius⟩) hg0 hgτ

theorem det_mem_of_forall_mem {n : Type} [Fintype n] [DecidableEq n] (z : Subalgebra k K') (M : Matrix n n K')
    (h : ∀ a b, M a b ∈ z) : M.det ∈ z := by
  let M' : Matrix n n z := fun a b => ⟨M a b, h a b⟩
  have hM : M = (z.val.toRingHom).mapMatrix M' := by ext a b; rfl
  rw [hM, ← RingHom.map_det]
  exact (M'.det).2

end Desingularization.SemistableReduction.BallFamilies.BallPresentations
