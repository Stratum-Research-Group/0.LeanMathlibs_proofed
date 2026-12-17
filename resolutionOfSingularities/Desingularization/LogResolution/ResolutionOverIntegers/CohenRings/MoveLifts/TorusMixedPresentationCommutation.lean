import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.MixedTaylorPresentation
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.MixedPresentationCommutation
open MvPowerSeries

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CommutesWithBall

namespace TorusExpansionProducts
section
variable {N : ℕ}

noncomputable def prodOneAddXPow (n : Fin N → ℕ) : MvPowerSeries (Fin N) ℤ := ∏ i, (1 + X i) ^ n i

lemma constantCoeff_prodOneAddXPow (n : Fin N → ℕ) : constantCoeff (prodOneAddXPow n) = 1 := by
  simp [prodOneAddXPow, map_prod, map_pow]

noncomputable def prodOneAddXPowInv (n : Fin N → ℕ) : MvPowerSeries (Fin N) ℤ := invOfUnit (prodOneAddXPow n) 1

lemma prodOneAddXPow_mul_prodOneAddXPowInv (n : Fin N → ℕ) : prodOneAddXPow n * prodOneAddXPowInv n = 1 :=
  mul_invOfUnit _ _ (by rw [constantCoeff_prodOneAddXPow, Units.val_one])

lemma constantCoeff_prodOneAddXPowInv (n : Fin N → ℕ) : constantCoeff (prodOneAddXPowInv n) = 1 := by
  have h := congrArg constantCoeff (prodOneAddXPow_mul_prodOneAddXPowInv n)
  rwa [map_mul, constantCoeff_prodOneAddXPow, one_mul, map_one] at h

noncomputable def prodOneAddXZPow (l : Fin N → ℤ) : MvPowerSeries (Fin N) ℤ :=
  prodOneAddXPow (fun i => (l i).toNat) * prodOneAddXPowInv (fun i => (-l i).toNat)

noncomputable def prodOneAddXZPowInv (l : Fin N → ℤ) : MvPowerSeries (Fin N) ℤ :=
  prodOneAddXPow (fun i => (-l i).toNat) * prodOneAddXPowInv (fun i => (l i).toNat)

lemma prodOneAddXZPow_mul_prodOneAddXZPowInv (l : Fin N → ℤ) : prodOneAddXZPow l * prodOneAddXZPowInv l = 1 := by
  have h1 := prodOneAddXPow_mul_prodOneAddXPowInv (fun i => (l i).toNat)
  have h2 := prodOneAddXPow_mul_prodOneAddXPowInv (fun i => (-l i).toNat)
  unfold prodOneAddXZPow prodOneAddXZPowInv
  linear_combination (prodOneAddXPow (fun i => (-l i).toNat) * prodOneAddXPowInv (fun i => (-l i).toNat)) * h1 + h2

lemma constantCoeff_prodOneAddXZPow (l : Fin N → ℤ) : constantCoeff (prodOneAddXZPow l) = 1 := by
  rw [prodOneAddXZPow, map_mul, constantCoeff_prodOneAddXPow, constantCoeff_prodOneAddXPowInv, one_mul]

lemma constantCoeff_prodOneAddXZPowInv (l : Fin N → ℤ) : constantCoeff (prodOneAddXZPowInv l) = 1 := by
  rw [prodOneAddXZPowInv, map_mul, constantCoeff_prodOneAddXPow, constantCoeff_prodOneAddXPowInv, one_mul]

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

lemma map_prodOneAddXPow (n : Fin N → ℕ) :
    map (Int.castRingHom K) (prodOneAddXPow n) = ∏ i, ((1 : MvPowerSeries (Fin N) K) + X i) ^ n i := by
  simp [prodOneAddXPow, map_prod, map_pow, map_add, map_one, map_X]

lemma constantCoeff_map_intCast_eq_one {σ : Type} {F : MvPowerSeries σ ℤ} (h : constantCoeff F = 1) :
    constantCoeff (map (Int.castRingHom K) F) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, h, map_one]

lemma hasCoeffsIn_bot_map_intCast {σ : Type} (F : MvPowerSeries σ ℤ) :
    HasCoeffsIn ((⊥ : Subalgebra (Desingularization.LogResolution.primeSubfield k) K) : Set K) (map (Int.castRingHom K) F) := fun d => by
  rw [coeff_map]; exact Subalgebra.intCast_mem _ _

lemma hasCoeffsIn_map_intCast {σ : Type} (R : Subalgebra k K) (F : MvPowerSeries σ ℤ) :
    HasCoeffsIn (R : Set K) (map (Int.castRingHom K) F) := fun d => by
  rw [coeff_map]; exact Subalgebra.intCast_mem _ _

lemma expansion_eq_C_mul_prodOneAddXZPow_of_mem_component {j : ℕ} {G : TorusGrading k K j} {tor : LocalPresentation k K} (h : tor.N = j)
    (hτ : ∀ l : Fin j → ℤ, ∀ f ∈ G.pc l, tor.τ f * ∏ i : Fin tor.N, (1 + X i) ^ (-l (Fin.cast h i)).toNat =
      C f * ∏ i : Fin tor.N, (1 + X i) ^ (l (Fin.cast h i)).toNat)
    (l : Fin j → ℤ) (f : K) (hf : f ∈ G.pc l) :
    tor.τ f = C f * map (Int.castRingHom K) (prodOneAddXZPow (fun i => l (Fin.cast h i))) := by
  have e : tor.τ f * map (Int.castRingHom K) (prodOneAddXPow (fun i => (-l (Fin.cast h i)).toNat)) =
      C f * map (Int.castRingHom K) (prodOneAddXPow (fun i => (l (Fin.cast h i)).toNat)) := by
    rw [map_prodOneAddXPow, map_prodOneAddXPow]; exact hτ l f hf
  calc tor.τ f = tor.τ f * map (Int.castRingHom K)
        (prodOneAddXPow (fun i => (-l (Fin.cast h i)).toNat) * prodOneAddXPowInv (fun i => (-l (Fin.cast h i)).toNat)) := by
          rw [prodOneAddXPow_mul_prodOneAddXPowInv, map_one, mul_one]
    _ = (tor.τ f * map (Int.castRingHom K) (prodOneAddXPow (fun i => (-l (Fin.cast h i)).toNat))) *
        map (Int.castRingHom K) (prodOneAddXPowInv (fun i => (-l (Fin.cast h i)).toNat)) := by rw [map_mul, mul_assoc]
    _ = _ := by rw [e, prodOneAddXZPow, map_mul, mul_assoc]

end
end TorusExpansionProducts

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.ExpansionCommutation Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TorusExpansionProducts in
theorem torusCommutesWithMixedPresentation_of_uniqueOnPBasis (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (hU : RingHomToPowerSeriesUniqueOnPBasis k) (hEq : MixedPresentationHasCoeffsInChart k) : TorusCommutesWithMixedPresentation k := by
  intro K _ _ j G tor A r Co T p R htor hA hE hS hTA hT0 hR hH hlT hp
  classical
  obtain ⟨lT, hlT⟩ := hlT
  obtain ⟨-, -, hN, hτ⟩ := htor
  obtain ⟨-, -, e, hpX, hpθ, hpω⟩ := hp
  choose wt hwt using hH
  let cl : (Fin j → ℤ) → Fin tor.N → ℤ := fun l i => l (Fin.cast hN i)
  let W : Fin p.N → MvPowerSeries (Fin tor.N) ℤ := fun i =>
    Sum.elim (fun a => prodOneAddXZPow (cl (wt (Sum.inr (Sum.inl a)))) * prodOneAddXZPowInv (cl lT))
      (fun b => prodOneAddXZPow (cl (wt (Sum.inr (Sum.inr b))))) (e.symm i)
  have hW1 : ∀ i, constantCoeff (W i) = 1 := by
    intro i
    show constantCoeff (Sum.elim _ _ (e.symm i)) = 1
    cases e.symm i with
    | inl a => simp only [Sum.elim_inl, map_mul, constantCoeff_prodOneAddXZPow, constantCoeff_prodOneAddXZPowInv, one_mul]
    | inr b => simp only [Sum.elim_inr, constantCoeff_prodOneAddXZPow]
  let g : Fin p.N → MvPowerSeries (Fin tor.N ⊕ Fin p.N) K := fun i =>
    rename (embInl (Fin tor.N) (Fin p.N)) (map (Int.castRingHom K) (W i)) * X (Sum.inr i)
  have hg : ∀ i, HasCoeffsIn (R : Set K) (g i) ∧ killCompl (embInr (Fin tor.N) (Fin p.N)) (g i) = X i ∧
      killCompl (embInl (Fin tor.N) (Fin p.N)) (g i) = 0 := by
    intro i
    refine ⟨hasCoeffsIn_mul (hasCoeffsIn_rename_embInl (hasCoeffsIn_map_intCast R _)) (hasCoeffsIn_X _), ?_, ?_⟩
    · show killCompl _ (_ * _) = _
      rw [map_mul, killCompl_eR_rename_eL, killCompl_eR_X_inr, constantCoeff_map_intCast_eq_one (hW1 i), map_one, one_mul]
    · show killCompl _ (_ * _) = _
      rw [map_mul, killCompl_eL_X_inr, mul_zero]
  have hc0 : ∀ s, constantCoeff ((Sum.elim (fun i => X (Sum.inl i)) g :
      Fin tor.N ⊕ Fin p.N → MvPowerSeries (Fin tor.N ⊕ Fin p.N) K) s) = 0 := by
    rintro (s | i)
    · simp
    · show constantCoeff (g i) = 0
      rw [← coeff_zero_eq_constantCoeff_apply]
      exact coeff_eq_zero_of_killCompl_eL_eq_zero (hg i).2.2 0 (by rw [splitMonomial_zero]; rfl)
  have hc := hasSubst_of_constantCoeff_zero hc0
  have tq : ∀ f, p.τ.toRingHom f = p.τ f := fun _ => rfl
  have tp : ∀ f, tor.τ.toRingHom f = tor.τ f := fun _ => rfl
  have hqk : ∀ c : Desingularization.LogResolution.primeSubfield k, p.τ.toRingHom (algebraMap _ K c) = C (algebraMap _ K c) := fun c => by
    rw [tq, p.τ.commutes, MvPowerSeries.algebraMap_apply]
  have hqq : ∀ F : MvPowerSeries (Fin tor.N) ℤ, coeffMapSumSwap p.τ.toRingHom (map (Int.castRingHom K) F) =
      rename (embInl (Fin tor.N) (Fin p.N)) (map (Int.castRingHom K) F) := fun F => coeffMapSumSwap_eq_rename_of_hasCoeffsIn_bot _ hqk (hasCoeffsIn_bot_map_intCast F)
  have hUV : ∀ l, rename (embInl (Fin tor.N) (Fin p.N)) (map (Int.castRingHom K) (prodOneAddXZPow l)) *
      rename (embInl (Fin tor.N) (Fin p.N)) (map (Int.castRingHom K) (prodOneAddXZPowInv l)) = 1 := fun l => by
    rw [← map_mul, ← map_mul, prodOneAddXZPow_mul_prodOneAddXZPowInv, map_one, map_one]
  let Lh : K →+* MvPowerSeries (Fin tor.N ⊕ Fin p.N) K := (expandLeftThenRight tor.τ p.τ).toRingHom
  let Rh : K →+* MvPowerSeries (Fin tor.N ⊕ Fin p.N) K := (substAlgHom hc).toRingHom.comp (expandRightThenLeft tor.τ p.τ).toRingHom
  have hLh : ∀ f, Lh f = coeffMapSumSwap p.τ.toRingHom (tor.τ f) := fun f => rfl
  have hRh : ∀ f, Rh f = substAlgHom hc (coeffMapSumRingHom tor.τ.toRingHom (p.τ f)) := fun f => rfl
  have hSL : ∀ B : MvPowerSeries (Fin tor.N) K,
      substAlgHom hc (rename (embInl (Fin tor.N) (Fin p.N)) B) = rename (embInl (Fin tor.N) (Fin p.N)) B := by
    intro B
    rw [substAlgHom_apply, rename_eq_subst, subst_comp_subst_apply (HasSubst.X_comp _) hc]
    congr 1
    funext s
    simp [subst_X hc]
  have hSX : ∀ i, substAlgHom hc (X (Sum.inr i) : MvPowerSeries (Fin tor.N ⊕ Fin p.N) K) = g i := fun i => by
    rw [substAlgHom_apply, subst_X hc]; rfl
  have heq : Lh = Rh := by
    refine hU K Co hS Lh Rh ?_ ?_ ?_
    · intro f
      rw [hLh, ← coeff_zero_eq_constantCoeff_apply, coeff_qq]
      simp only [splitMonomial_zero, Prod.fst_zero, Prod.snd_zero, coeff_zero_eq_constantCoeff_apply]
      rw [tor.id0]; exact p.id0 f
    · intro f
      rw [hRh, substAlgHom_apply, constantCoeff_subst_of_constantCoeff_eq_zero _ hc hc0, ← coeff_zero_eq_constantCoeff_apply, coeff_coeffMapSumRingHom]
      simp only [splitMonomial_zero, Prod.fst_zero, Prod.snd_zero, coeff_zero_eq_constantCoeff_apply]
      rw [p.id0]; exact tor.id0 f
    · rintro (i | a | b)
      · show Lh (Co.X i) = Rh (Co.X i)
        have ht := expansion_eq_C_mul_prodOneAddXZPow_of_mem_component hN hτ _ (Co.X i) (hwt (Sum.inl i))
        rw [hLh, hRh, hpX i, coeffMapSumRingHom_C, hSL, tp, ht, map_mul, qq_C, hqq, tq, hpX i, rename_C, map_mul, rename_C]
      · show Lh (Co.θ a) = Rh (Co.θ a)
        have ht := expansion_eq_C_mul_prodOneAddXZPow_of_mem_component hN hτ _ (Co.θ a) (hwt (Sum.inr (Sum.inl a)))
        have htT := expansion_eq_C_mul_prodOneAddXZPow_of_mem_component hN hτ _ T hlT
        rw [hLh, hRh, hpθ a, map_add, map_mul, coeffMapSumRingHom_C, coeffMapSumRingHom_C, coeffMapSumRingHom_X, map_add, map_mul, hSL, hSL, hSX, tp, tp, ht, htT,
          map_mul, qq_C, hqq, tq, hpθ a]
        have h1 := hUV (cl lT)
        simp only [g, W, Equiv.symm_apply_apply, Sum.elim_inl, map_mul, map_add, rename_C, rename_X, Function.Embedding.inr_apply] at h1 ⊢
        linear_combination (-(C T * X (Sum.inr (e (Sum.inl a))) *
          rename (embInl (Fin tor.N) (Fin p.N)) (map (Int.castRingHom K) (prodOneAddXZPow (cl (wt (Sum.inr (Sum.inl a)))))))) * h1
      · show Lh (Co.ω b) = Rh (Co.ω b)
        have ht := expansion_eq_C_mul_prodOneAddXZPow_of_mem_component hN hτ _ (Co.ω b) (hwt (Sum.inr (Sum.inr b)))
        rw [hLh, hRh, hpω b, map_add, coeffMapSumRingHom_C, coeffMapSumRingHom_X, map_add, hSL, hSX, tp, ht, map_mul, qq_C, hqq, tq, hpω b]
        simp only [g, W, Equiv.symm_apply_apply, Sum.elim_inr, map_mul, map_add, rename_C, rename_X, Function.Embedding.inr_apply]
        ring
  refine ⟨g, fun i => ⟨(hg i).1, fun d hd => ?_⟩, fun i d hd => coeff_eq_zero_of_killCompl_eL_eq_zero (hg i).2.2 d hd, fun f => ?_⟩
  · exact coeff_eq_of_killCompl_eR_eq (W' := X (Sum.inr i)) (by rw [(hg i).2.1, killCompl_eR_X_inr]) d hd
  · have e1 : coeffMapSumSwap p.τ.toRingHom (tor.τ f) = subst (Sum.elim (fun i => X (Sum.inl i)) g) (compExpansion tor.τ p.τ f) := by
      rw [← hLh, heq, hRh, substAlgHom_apply]; rfl
    refine Eq.trans (?_ : _ = coeffMapSumSwap p.τ.toRingHom (tor.τ f)) e1
    ext d
    show coeff (splitMonomial (Finsupp.equivMapDomain (Equiv.sumComm (Fin tor.N) (Fin p.N)) d)).1
        (p.τ (coeff (splitMonomial (Finsupp.equivMapDomain (Equiv.sumComm (Fin tor.N) (Fin p.N)) d)).2 (tor.τ f))) =
        coeff d (coeffMapSumSwap p.τ.toRingHom (tor.τ f))
    rw [coeff_qq, splitMonomial_equivMapDomain_sumComm]; rfl

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
