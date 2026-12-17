import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.DerivationExpansion
open MvPowerSeries

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.LogCoordinateJacobian

theorem LogCoordinateJacobian.isUnitIn_mul {k K : Type u} [Field k] [Field K] [Algebra k K] {R : Subalgebra k K} {a b : K}
    (ha : IsUnitIn R a) (hb : IsUnitIn R b) : IsUnitIn R (a * b) :=
  ⟨mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, by rw [mul_inv]; exact mul_mem ha.2.2 hb.2.2⟩

theorem LogCoordinateJacobian.isUnitIn_prod {k K : Type u} [Field k] [Field K] [Algebra k K] {R : Subalgebra k K} {ι : Type}
    [Fintype ι] (f : ι → K) (h : ∀ i, IsUnitIn R (f i)) : IsUnitIn R (∏ i, f i) :=
  Finset.prod_induction _ (IsUnitIn R) (fun _ _ ha hb => isUnitIn_mul ha hb) (isUnitIn_one R) (fun i _ => h i)

theorem torusMixedPresentationLogSubmersive_of_hasCoeffsInChart (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (_hU : RingHomToPowerSeriesUniqueOnPBasis k) (hEq : MixedPresentationHasCoeffsInChart k) : TorusMixedPresentationLogSubmersive k := by
  intro K _ _ j F tor A r C T p R htor hChart hEt hSep hTA hRA hRX hHom hThom hwt hp hTUnit hXU h1
  classical
  obtain ⟨c0⟩ := F.reg R hRX h1
  let c := toPullback F hRX h1 c0
  have hr : c.r = 0 := numMonomials_eq_zero_of_one_mem c0 h1
  obtain ⟨w, s, hwX, hws⟩ := hwt
  obtain ⟨_, _, e, hpX, hpθ, hpω⟩ := id hp
  obtain ⟨_, _, hN, _⟩ := id htor
  let Dc : (Fin r ⊕ Fin C.m ⊕ Fin C.e) → Derivation (⊥ : Subfield k) K K :=
    Sum.elim (fun i => linearCoeffDerivation tor.τ tor.id0 (Fin.cast hN.symm (s i))) (fun u => linearCoeffDerivation p.τ p.id0 (e u))
  let col : (Fin r ⊕ Fin C.m ⊕ Fin C.e) → (wordExpansion [tor, p]).σ :=
    Sum.elim (fun i => (Sum.inl (Fin.cast hN.symm (s i)) : Fin tor.N ⊕ (Fin p.N ⊕ Empty)))
      (fun u => (Sum.inr (Sum.inl (e u)) : Fin tor.N ⊕ (Fin p.N ⊕ Empty)))
  have col_lin : ∀ u f, coeff (Finsupp.single (col u) 1) ((wordExpansion [tor, p]).τ f) = Dc u f := by
    rintro (i | u) f
    · exact coeff_single_inl_wordExpansion_pair tor p _ f
    · exact coeff_single_inr_wordExpansion_pair tor p _ f
  have hcard : Fintype.card (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) = Fintype.card (Fin r ⊕ Fin C.m ⊕ Fin C.e) := by
    have := logCoordinates_card_eq_of_mixedCoordsIsPBasis c C hSep
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  let E := Fintype.equivOfCardEq hcard
  have hAR : ∀ f ∈ A, f ∈ R := by
    obtain ⟨P, _, hP⟩ := hRA
    intro f hf; rw [hP]; exact Algebra.subset_adjoin (Or.inl hf)
  have hallR : ∀ u, C.allCoords u ∈ R := fun u => by
    obtain ⟨hle, _⟩ := hEt
    have h := hle (finSumFinEquiv (Sum.map id finSumFinEquiv u))
    simp only [MixedCoordinates.finCoords, Equiv.symm_apply_apply, Sum.map_map, Function.comp_id] at h
    refine hAR _ ?_
    convert h using 2
    rcases u with i | a | b <;> simp
  have hpR := (hEq K A C T p hChart hEt hSep hTA hp).2 R hRA
  have hDR : ∀ u f, f ∈ R → Dc u f ∈ R := by
    rintro (i | u) f hf
    · exact linearCoeffDerivation_mem_of_mem_space F htor _ hRX f hf
    · exact hpR f hf _
  have hXX : ∀ i i', Dc (Sum.inl i') (C.X i) = if i = i' then C.X i else 0 := by
    intro i i'
    show linearCoeffDerivation tor.τ tor.id0 (Fin.cast hN.symm (s i')) (C.X i) = _
    rw [linearCoeffDerivation_of_mem_component htor hN _ (hwX i)]
    simp [hws]
  have hXp : ∀ i u, Dc (Sum.inr u) (C.X i) = 0 := by
    intro i u
    show linearCoeffDerivation p.τ p.id0 (e u) (C.X i) = 0
    rw [linearCoeffDerivation_apply, hpX, coeff_C]
    simp
  have hθ : ∀ a u, Dc (Sum.inr u) (C.θ a) = if u = Sum.inl a then T else 0 := by
    intro a u
    show linearCoeffDerivation p.τ p.id0 (e u) (C.θ a) = _
    rw [linearCoeffDerivation_apply, hpθ, map_add, coeff_C, coeff_C_mul, coeff_X]
    simp [Finsupp.single_left_inj]
  have hω : ∀ b u, Dc (Sum.inr u) (C.ω b) = if u = Sum.inr b then 1 else 0 := by
    intro b u
    show linearCoeffDerivation p.τ p.id0 (e u) (C.ω b) = _
    rw [linearCoeffDerivation_apply, hpω, map_add, coeff_C, coeff_X]
    simp [Finsupp.single_left_inj]
  let B0 : Matrix (Fin r ⊕ Fin C.m ⊕ Fin C.e) (Fin r ⊕ Fin C.m ⊕ Fin C.e) K :=
    Matrix.of fun u l => Dc l (C.allCoords u)
  have h12 : B0.toBlocks₁₂ = 0 := by
    ext i u; simp [B0, Matrix.toBlocks₁₂, MixedCoordinates.allCoords, hXp]
  have h11 : B0.toBlocks₁₁ = Matrix.diagonal C.X := by
    ext i i'; simp [B0, Matrix.toBlocks₁₁, MixedCoordinates.allCoords, hXX, Matrix.diagonal_apply]
  have h22 : B0.toBlocks₂₂ = Matrix.diagonal (Sum.elim (fun _ => T) (fun _ => 1)) := by
    ext u u'
    rcases u with a | b <;> rcases u' with a' | b' <;>
      simp [B0, Matrix.toBlocks₂₂, MixedCoordinates.allCoords, hθ, hω, Matrix.diagonal_apply, eq_comm]
  have hdetB0 : IsUnitIn R B0.det := by
    rw [← Matrix.fromBlocks_toBlocks B0, h12, Matrix.det_fromBlocks_zero₁₂, h11, h22, Matrix.det_diagonal,
      Matrix.det_diagonal]
    refine isUnitIn_mul (isUnitIn_prod _ hXU) (isUnitIn_prod _ ?_)
    rintro (a | b)
    · exact hTUnit
    · exact isUnitIn_one R
  have hB : IsUnitIn R (Matrix.det (Matrix.of fun u l => (Dc (E l)) (C.allCoords (E u)))) := by
    rw [← Matrix.det_reindex_self E.symm B0] at hdetB0
    convert hdetB0 using 2
    ext u l
    simp [B0, Matrix.reindex_apply]
  refine ⟨c, fun l => col (E l), ?_⟩
  have hc := isUnitIn_det_derivation_logCoordinates c hr (fun u => C.allCoords (E u)) (fun u => hallR _) (fun l => Dc (E l))
    (fun l f hf => hDR _ f hf) hB
  convert hc using 2
  ext i l
  have : IsEmpty (Fin c.r) := by rw [hr]; infer_instance
  rcases i with i | i | i
  · exact isEmptyElim i
  · exact col_lin _ _
  · exact col_lin _ _

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
