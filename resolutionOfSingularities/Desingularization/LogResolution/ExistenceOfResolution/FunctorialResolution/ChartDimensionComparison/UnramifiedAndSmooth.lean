import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartDimensionComparison.DerivationHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogPartialDerivative
import Mathlib.RingTheory.RingHom.Smooth
import Mathlib.RingTheory.RingHom.Unramified
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartDimensionComparison.UnramifiedAndSmooth
section

open TrivSqZeroExt

universe w

variable {n n' : ℕ} {S S' : Type w} [CommRing S] [CommRing S']

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartDimensionComparison.chart_dimension_le_of_unramified (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n' S') (Φ : S →+* S') (E : S) (E' : S') (v : S') (hv : IsUnit v)
    (hE : Φ E = v * E') (φq : (S ⧸ Ideal.span {E}) →+* (S' ⧸ Ideal.span {E'}))
    (hφ : φq.comp (Ideal.Quotient.mk _) = (Ideal.Quotient.mk _).comp Φ)
    (hU : φq.FormallyUnramified) [Nontrivial (S' ⧸ Ideal.span {E'})] : n' ≤ n := by
  let R' := S' ⧸ Ideal.span {E'}
  let mk' : S' →+* R' := Ideal.Quotient.mk _
  let Mb : Matrix (Fin n) (Fin n') R' := Matrix.of fun i l => mk' (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogPartialDerivative.partialDeriv C' l (Φ (C.coord i)))
  have hinj : Function.Injective Mb.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    have hc' : ∀ i, ∑ l, mk' (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogPartialDerivative.partialDeriv C' l (Φ (C.coord i))) * c l = 0 := fun i => by
      have := congrFun hc i
      simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Mb] using this
    let η := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartDimensionComparison.derivationHom C' mk' c
    have h1 : ∀ s, (η (Φ s)).snd = 0 := fun s => by
      have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartDimensionComparison.snd_eq_sum_partial_derivatives C (mk'.comp Φ) (η.comp Φ) (fun s => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartDimensionComparison.derivationHom_fst _ _ _ _) s
      simp only [RingHom.comp_apply] at this
      rw [this]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartDimensionComparison.derivationHom_snd, hc', mul_zero]
    have h0 : mk' E' = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
    have h2 : η E' = 0 := by
      have hm := congrArg TrivSqZeroExt.snd (congrArg η hE)
      rw [map_mul, h1, snd_mul, smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartDimensionComparison.derivationHom_fst,
        _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartDimensionComparison.derivationHom_fst, h0, mul_zero, add_zero] at hm
      ext
      · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartDimensionComparison.derivationHom_fst, h0]; rfl
      · exact ((hv.map mk').mul_right_eq_zero).1 hm.symm
    have hker : Ideal.span {E'} ≤ RingHom.ker η := by
      rw [Ideal.span_le, Set.singleton_subset_iff]; exact h2
    let ηb : R' →+* TrivSqZeroExt R' R' := Ideal.Quotient.lift _ η (fun a ha => hker ha)
    let R := S ⧸ Ideal.span {E}
    let _ : Algebra R R' := φq.toAlgebra
    let _ : Algebra R (TrivSqZeroExt R' R') := (ηb.comp φq).toAlgebra
    have : Algebra.FormallyUnramified R R' := hU
    have hcomm : ∀ r : R, inl (φq r) = ηb (φq r) := by
      intro r
      obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective r
      have e1 : φq (Ideal.Quotient.mk _ s) = mk' (Φ s) := RingHom.congr_fun hφ s
      rw [e1]
      change inl (mk' (Φ s)) = η (Φ s)
      ext
      · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartDimensionComparison.derivationHom_fst, fst_inl]
      · rw [h1, snd_inl]
    let g₁ : R' →ₐ[R] TrivSqZeroExt R' R' := { ηb with commutes' := fun r => rfl }
    let g₂ : R' →ₐ[R] TrivSqZeroExt R' R' := { inlHom R' R' with commutes' := fun r => hcomm r }
    have h := Algebra.FormallyUnramified.ext' (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogPartialDerivative.fstRingHom R') (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogPartialDerivative.isNilpotent_ker_fstRingHom R') g₁ g₂ (fun x => ?_)
    · funext l
      have := congrArg TrivSqZeroExt.snd (AlgHom.congr_fun h (mk' (C'.coord l)))
      change (η (C'.coord l)).snd = (inl (mk' (C'.coord l)) : TrivSqZeroExt R' R').snd at this
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartDimensionComparison.derivationHom_snd_coordinate, snd_inl] at this
      exact this
    · obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective x
      change (η s).fst = (inl (mk' s) : TrivSqZeroExt R' R').fst
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartDimensionComparison.derivationHom_fst, fst_inl]
  have := LinearMap.finrank_le_finrank_of_injective hinj
  simpa using this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartDimensionComparison.chart_dimension_le_of_smooth (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n' S') (Φ : S →+* S') (p : ℕ)
    (φb : (S ⧸ Ideal.span {(p : S)}) →+* (S' ⧸ Ideal.span {(p : S')}))
    (hφ : φb.comp (Ideal.Quotient.mk _) = (Ideal.Quotient.mk _).comp Φ)
    (hS : φb.Smooth) [Nontrivial (S' ⧸ Ideal.span {(p : S')})] : n ≤ n' := by
  let R' := S' ⧸ Ideal.span {(p : S')}
  let mk' : S' →+* R' := Ideal.Quotient.mk _
  let R := S ⧸ Ideal.span {(p : S)}
  have hp : mk' (p : S') = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
  have key : ∀ i : Fin n, ∃ Nf : Fin n' → R',
      ∀ k, ∑ l, mk' (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogPartialDerivative.partialDeriv C' l (Φ (C.coord k))) * Nf l = if k = i then 1 else 0 := by
    intro i
    let η := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartDimensionComparison.derivationHom C (mk'.comp Φ) (Pi.single i 1)
    have hηp : η (p : S) = 0 := by
      rw [map_natCast]
      ext
      · rw [fst_natCast, ← map_natCast mk', hp]; rfl
      · rw [snd_natCast]; rfl
    have hker : Ideal.span {(p : S)} ≤ RingHom.ker η := by
      rw [Ideal.span_le, Set.singleton_subset_iff]; exact hηp
    let ηb : R →+* TrivSqZeroExt R' R' := Ideal.Quotient.lift _ η (fun a ha => hker ha)
    let _ : Algebra R R' := φb.toAlgebra
    let _ : Algebra R (TrivSqZeroExt R' R') := ηb.toAlgebra
    have : Algebra.Smooth R R' := hS
    have hcomm : ∀ r : R, (ηb r).fst = φb r := by
      intro r
      obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective r
      change (η s).fst = _
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartDimensionComparison.derivationHom_fst]
      exact (RingHom.congr_fun hφ s).symm
    let g : TrivSqZeroExt R' R' →ₐ[R] R' := { _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogPartialDerivative.fstRingHom R' with commutes' := fun r => hcomm r }
    have hg : Function.Surjective g := fun s => ⟨inl s, rfl⟩
    have hg' : IsNilpotent (RingHom.ker (g : TrivSqZeroExt R' R' →+* R')) := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogPartialDerivative.isNilpotent_ker_fstRingHom R'
    let lam := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id R R') g hg hg'
    have hlam : ∀ x, (lam x).fst = x := fun x =>
      Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id R R') g hg hg' x
    let η' : S' →+* TrivSqZeroExt R' R' := lam.toRingHom.comp mk'
    refine ⟨fun l => (η' (C'.coord l)).snd, fun k => ?_⟩
    have hc := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartDimensionComparison.snd_eq_sum_partial_derivatives C' mk' η' (fun s => hlam (mk' s)) (Φ (C.coord k))
    have e : η' (Φ (C.coord k)) = η (C.coord k) := by
      change lam (mk' (Φ (C.coord k))) = _
      have : mk' (Φ (C.coord k)) = algebraMap R R' (Ideal.Quotient.mk _ (C.coord k)) :=
        (RingHom.congr_fun hφ (C.coord k)).symm
      rw [this, lam.commutes]
      rfl
    rw [e, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartDimensionComparison.derivationHom_snd] at hc
    refine hc.symm.trans ?_
    simp only [RingHom.comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogPartialDerivative.partialDeriv_coord]
    rw [Finset.sum_eq_single k]
    · simp [Pi.single_apply]
    · intro l _ hl
      rw [if_neg (Ne.symm hl), map_zero, map_zero, zero_mul]
    · simp
  choose Nf hN using key
  let Mb : Matrix (Fin n) (Fin n') R' := Matrix.of fun k l => mk' (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogPartialDerivative.partialDeriv C' l (Φ (C.coord k)))
  let Nb : Matrix (Fin n') (Fin n) R' := Matrix.of fun l i => Nf i l
  have hMN : Mb * Nb = 1 := by
    ext k i
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, Mb, Nb]
    exact hN i k
  have hinj : Function.Injective Nb.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have : Matrix.mulVec Mb (Matrix.mulVec Nb x) = x := by
      rw [Matrix.mulVec_mulVec, hMN, Matrix.one_mulVec]
    rw [← this]
    rw [Matrix.mulVecLin_apply] at hx
    rw [hx, Matrix.mulVec_zero]
  have := LinearMap.finrank_le_finrank_of_injective hinj
  simpa using this

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartDimensionComparison.UnramifiedAndSmooth
