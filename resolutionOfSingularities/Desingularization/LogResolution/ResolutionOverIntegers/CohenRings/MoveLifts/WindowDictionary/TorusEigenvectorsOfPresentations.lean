import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.CoefficientsOfRenamedPolynomials
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.TorusEigenvectors
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.MixedPresentationExistence
open MvPowerSeries Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CommutesWithBall Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

namespace ResidueFieldGaussNorm

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TorusExpansionProducts Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.ExpansionCommutation

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem torusEigenvector_coeff_presentation [Desingularization.LogResolution.FFiniteCharPos k] (hU : RingHomToPowerSeriesUniqueOnPBasis k) {j : ℕ} (G : TorusGrading k K j) (tor : LocalPresentation k K) {r : ℕ} (Co : MixedCoordinates K r)
    (T : K) (p : LocalPresentation k K) (htor : IsTorusPresentation G tor) (hS : MixedCoordsIsPBasis k Co) (hH : MixedCoordsHomogeneous G Co)
    (hlT : ∃ l, T ∈ G.pc l) (hp : IsMixedTaylorPresentation Co T p) (f : K) (hf : TorusGaussNorm.IsTorusEigenvector tor f) (d : Fin p.N →₀ ℕ) :
    TorusGaussNorm.IsTorusEigenvector tor (coeff d (p.τ f)) := by
  classical
  obtain ⟨lT, hlT⟩ := hlT
  obtain ⟨-, -, hN, hτ⟩ := htor
  obtain ⟨-, -, e, hpX, hpθ, hpω⟩ := hp
  choose wt hwt using hH
  let cl : (Fin j → ℤ) → Fin tor.N → ℤ := fun l i => l (Fin.cast hN i)
  let W : Fin p.N → MvPowerSeries (Fin tor.N) ℤ := fun i =>
    Sum.elim (fun a => prodOneAddXZPow (cl lT) * prodOneAddXZPowInv (cl (wt (Sum.inr (Sum.inl a)))))
      (fun b => prodOneAddXZPowInv (cl (wt (Sum.inr (Sum.inr b))))) (e.symm i)
  let V : Fin p.N → MvPowerSeries (Fin tor.N) K := fun i => map (Int.castRingHom K) (W i)
  let g : Fin p.N → MvPowerSeries (Fin tor.N ⊕ Fin p.N) K := fun i =>
    rename (embInl (Fin tor.N) (Fin p.N)) (V i) * X (Sum.inr i)
  have hg : g = fun i => rename (embInl (Fin tor.N) (Fin p.N)) (V i) * X (Sum.inr i) := rfl
  let s : Fin tor.N ⊕ Fin p.N → MvPowerSeries (Fin tor.N ⊕ Fin p.N) K := Sum.elim (fun i => X (Sum.inl i)) g
  have hs0 : ∀ x, constantCoeff (s x) = 0 := by
    rintro (x | x) <;> simp [s, g]
  have hc := hasSubst_of_constantCoeff_zero hs0
  have tq : ∀ f, p.τ.toRingHom f = p.τ f := fun _ => rfl
  have tp : ∀ f, tor.τ.toRingHom f = tor.τ f := fun _ => rfl
  have hqk : ∀ c : Desingularization.LogResolution.primeSubfield k, p.τ.toRingHom (algebraMap _ K c) = C (algebraMap _ K c) := fun c => by
    rw [tq, p.τ.commutes, MvPowerSeries.algebraMap_apply]
  have hqq : ∀ F : MvPowerSeries (Fin tor.N) ℤ, coeffMapSumSwap p.τ.toRingHom (map (Int.castRingHom K) F) =
      rename (embInl (Fin tor.N) (Fin p.N)) (map (Int.castRingHom K) F) := fun F => coeffMapSumSwap_eq_rename_of_hasCoeffsIn_bot _ hqk (hasCoeffsIn_bot_map_intCast F)
  have hUV : ∀ l, rename (embInl (Fin tor.N) (Fin p.N)) (map (Int.castRingHom K) (prodOneAddXZPow l)) *
      rename (embInl (Fin tor.N) (Fin p.N)) (map (Int.castRingHom K) (prodOneAddXZPowInv l)) = 1 := fun l => by
    rw [← map_mul, ← map_mul, prodOneAddXZPow_mul_prodOneAddXZPowInv, map_one, map_one]
  let Lh : K →+* MvPowerSeries (Fin tor.N ⊕ Fin p.N) K :=
    (substAlgHom hc).toRingHom.comp (expandLeftThenRight tor.τ p.τ).toRingHom
  let Mh : K →+* MvPowerSeries (Fin tor.N ⊕ Fin p.N) K := (expandRightThenLeft tor.τ p.τ).toRingHom
  have hLh : ∀ f, Lh f = subst s (coeffMapSumSwap p.τ.toRingHom (tor.τ f)) := fun f => by
    show substAlgHom hc _ = _
    rw [substAlgHom_apply]; rfl
  have hMh : ∀ f, Mh f = coeffMapSumRingHom tor.τ.toRingHom (p.τ f) := fun f => rfl
  have hSL : ∀ B : MvPowerSeries (Fin tor.N) K,
      subst s (rename (embInl (Fin tor.N) (Fin p.N)) B) = rename (embInl (Fin tor.N) (Fin p.N)) B := by
    intro B
    rw [rename_eq_subst, subst_comp_subst_apply (HasSubst.X_comp _) hc]
    congr 1
    funext x
    simp [subst_X hc, s]
  have hSR : ∀ B : MvPowerSeries (Fin p.N) K,
      subst s (rename (embInr (Fin tor.N) (Fin p.N)) B) = subst g B := by
    intro B
    rw [rename_eq_subst, subst_comp_subst_apply (HasSubst.X_comp _) hc]
    congr 1
    funext x
    simp [subst_X hc, s]
  have hSubstC : ∀ a : K, subst s (C a : MvPowerSeries (Fin tor.N ⊕ Fin p.N) K) = C a := fun a => by
    have := hSL (C a)
    rwa [rename_C] at this
  have hSX : ∀ i, subst s (X (Sum.inr i) : MvPowerSeries (Fin tor.N ⊕ Fin p.N) K) = g i := fun i => by
    rw [subst_X hc]; rfl
  have heq : Lh = Mh := by
    refine hU K Co hS Lh Mh ?_ ?_ ?_
    · intro f
      rw [hLh, constantCoeff_subst_of_constantCoeff_eq_zero _ hc hs0, ← coeff_zero_eq_constantCoeff_apply, coeff_qq]
      simp only [splitMonomial_zero, Prod.fst_zero, Prod.snd_zero, coeff_zero_eq_constantCoeff_apply]
      rw [tor.id0]; exact p.id0 f
    · intro f
      rw [hMh, ← coeff_zero_eq_constantCoeff_apply, coeff_coeffMapSumRingHom]
      simp only [splitMonomial_zero, Prod.fst_zero, Prod.snd_zero, coeff_zero_eq_constantCoeff_apply]
      rw [p.id0]; exact tor.id0 f
    · rintro (i | a | b)
      · show Lh (Co.X i) = Mh (Co.X i)
        have ht := expansion_eq_C_mul_prodOneAddXZPow_of_mem_component hN hτ _ (Co.X i) (hwt (Sum.inl i))
        rw [hLh, hMh, ht, map_mul, qq_C, hqq, tq, hpX i, coeffMapSumRingHom_C, tp, ht, rename_C, subst_mul hc, hSubstC, hSL,
          map_mul, rename_C]
      · show Lh (Co.θ a) = Mh (Co.θ a)
        have ht := expansion_eq_C_mul_prodOneAddXZPow_of_mem_component hN hτ _ (Co.θ a) (hwt (Sum.inr (Sum.inl a)))
        have htT := expansion_eq_C_mul_prodOneAddXZPow_of_mem_component hN hτ _ T hlT
        rw [hLh, hMh, ht, map_mul, qq_C, hqq, tq, hpθ a]
        rw [show coeffMapSumRingHom tor.τ.toRingHom (C (Co.θ a) + C T * X (e (Sum.inl a))) =
            rename (embInl (Fin tor.N) (Fin p.N)) (tor.τ (Co.θ a)) +
              rename (embInl (Fin tor.N) (Fin p.N)) (tor.τ T) * X (Sum.inr (e (Sum.inl a))) by
          rw [map_add, map_mul, coeffMapSumRingHom_C, coeffMapSumRingHom_C, coeffMapSumRingHom_X]; rfl]
        rw [ht, htT]
        simp only [map_add, map_mul, rename_C, rename_X, subst_mul hc, subst_add hc, hSubstC, hSL, hSX,
          Function.Embedding.inr_apply]
        have h1 := hUV (cl (wt (Sum.inr (Sum.inl a))))
        simp only [g, V, W, Equiv.symm_apply_apply, Sum.elim_inl, map_mul, rename_C, Function.Embedding.inr_apply,
          Function.Embedding.inl_apply] at h1 ⊢
        linear_combination (C T * X (Sum.inr (e (Sum.inl a))) *
          rename (embInl (Fin tor.N) (Fin p.N)) (map (Int.castRingHom K) (prodOneAddXZPow (cl lT)))) * h1
      · show Lh (Co.ω b) = Mh (Co.ω b)
        have ht := expansion_eq_C_mul_prodOneAddXZPow_of_mem_component hN hτ _ (Co.ω b) (hwt (Sum.inr (Sum.inr b)))
        rw [hLh, hMh, ht, map_mul, qq_C, hqq, tq, hpω b]
        rw [show coeffMapSumRingHom tor.τ.toRingHom (C (Co.ω b) + X (e (Sum.inr b))) =
            rename (embInl (Fin tor.N) (Fin p.N)) (tor.τ (Co.ω b)) + X (Sum.inr (e (Sum.inr b))) by
          rw [map_add, coeffMapSumRingHom_C, coeffMapSumRingHom_X]; rfl]
        rw [ht]
        simp only [map_add, map_mul, rename_C, rename_X, subst_mul hc, subst_add hc, hSubstC, hSL, hSX,
          Function.Embedding.inr_apply]
        have h1 := hUV (cl (wt (Sum.inr (Sum.inr b))))
        simp only [g, V, W, Equiv.symm_apply_apply, Sum.elim_inr, map_mul, rename_C, Function.Embedding.inr_apply,
          Function.Embedding.inl_apply] at h1 ⊢
        linear_combination X (Sum.inr (e (Sum.inr b))) * h1
  obtain ⟨c, hcf⟩ := hf
  have key : Lh f = Mh f := by rw [heq]
  refine ⟨(d.prod fun s n => W s ^ n) * c, ?_⟩
  ext e₀
  have h2 := congrArg (coeff (Finsupp.sumFinsuppEquivProdFinsupp.symm (e₀, d))) key
  rw [hLh, hMh, hcf, map_mul, qq_C, hqq, tq, subst_mul hc, hSR, hSL, hg, coeff_subst_rename_embInl_mul_X_mul_rename, coeff_coeffMapSumRingHom,
    splitMonomial_sumFinsuppEquivProdFinsupp_symm] at h2
  dsimp only at h2
  refine Eq.trans h2.symm ?_
  rw [coeff_C_mul]
  congr 2
  rw [RingHom.map_mul (map (Int.castRingHom K)), map_finsuppProd]
  simp only [map_pow, V]

end

end ResidueFieldGaussNorm

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ResidueFieldGaussNorm in
theorem presentationPreservesTorusEigenvectors (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k] : TorusGaussNorm.CoeffIsTorusEigenvectorOfMixedPresentation k := by
  intro K _ _ j F D i q hq f hf d
  rcases hq with h | h
  · exact torusEigenvector_coeff_presentation (ringHomToPowerSeriesUniqueOnPBasis k) F.G D.tor (D.CA i) D.T q D.isTor (D.sep i).1 (D.hom i).1 D.T_hom h f hf d
  · exact torusEigenvector_coeff_presentation (ringHomToPowerSeriesUniqueOnPBasis k) F.G D.tor (D.CB i) D.T q D.isTor (D.sep i).2 (D.hom i).2 D.T_hom h f hf d

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
