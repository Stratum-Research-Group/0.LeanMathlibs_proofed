import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.HullPointsOverFiber
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.HullPoints

section
variable {k : Type u} [Field k] {L P : Type u} [Field L] [Algebra k L] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {m : ℕ} {B : IntermediateField k L} {y : Fin m → L}
  {η : L →ₐ[k] P} {Ψ : L →ₐ[k] MvPowerSeries (Fin m) P} [CompleteSpace P]

theorem exists_isometry (hL : Desingularization.SemistableReduction.RegularModels.GeometricFields.DenseOrbitProperty.{u}) (hBig : LargeAction k P) (hF : IsFibration B y η Ψ) (H : Hull η Ψ)
    {b : Fin m → P} (hb : ∀ l, ‖b l‖ ≤ 1) :
    ∃ g : P ≃ₐ[k] P, MemValueGroup g ∧ ∀ h, g (η h) = evalAt b (H.ex h) := by
  haveI := hBig.ac
  set Qb := evalHom H.ex H.restr b hb
  set f : L →+* P := (η : L →+* P)
  set E := f.rangeRestrictFieldEquiv
  let σ : f.fieldRange →+* P := (Qb : L →+* P).comp E.symm.toRingHom
  have hσ : ∀ x : f.fieldRange, x ≠ 0 → ‖σ x - x‖ < ‖(x : P)‖ := by
    intro x hx
    have hx' : f (E.symm x) = x := f.rangeRestrictFieldEquiv_apply_symm_apply x
    have h0 : E.symm x ≠ 0 := by
      intro h0; apply hx; rw [← E.apply_symm_apply x, h0, map_zero]
    have := eval_sub_lt H hF hb h0
    rw [← hx']
    exact this
  obtain ⟨ρ, hρ, hρσ⟩ := hL P hBig.sph f.fieldRange σ hσ
  have hρη : ∀ h, ρ (η h) = evalAt b (H.ex h) := by
    intro h
    have := hρσ (E h)
    have e1 : ((E h : f.fieldRange) : P) = η h := rfl
    rw [e1] at this
    rw [this]
    show Qb (E.symm (E h)) = _
    rw [E.symm_apply_apply]; rfl
  have hk : ∀ c : k, ρ (algebraMap k P c) = algebraMap k P c := by
    intro c
    have := hρη (algebraMap k L c)
    rw [η.commutes, ← evalHom_apply H.ex H.restr b hb, AlgHom.commutes] at this
    exact this
  refine ⟨AlgEquiv.ofRingEquiv (f := ρ) hk, fun a ha => hρ a ha, fun h => hρη h⟩

lemma sum_fin_eq {α M : Type*} [AddCommMonoid M] (s : Finset α) (F : α → M) :
    ∑ x ∈ s, F x = ∑ i : Fin s.card, F (s.equivFin.symm i) := by
  rw [← Finset.sum_coe_sort s]
  exact Fintype.sum_equiv s.equivFin _ _ (fun x => by simp)

theorem exists_mem_hull_of_center (H : Hull η Ψ) (hF : IsFibration B y η Ψ) {g : P ≃ₐ[k] P} (hg : MemValueGroupHull B η Ψ g) :
    ∃ b : Fin m → P, (∀ l, ‖b l‖ ≤ 1) ∧ ∀ h, g (η h) = evalAt b (H.ex h) := by
  classical
  have giso := isometry_of_mem hg.1
  have key : ∀ (r : ℕ) (c : Fin r → P) (h : Fin r → L),
      ‖∑ s, c s * g (η (h s))‖ ≤ supNorm (∑ s, c s • H.ex (h s)) := by
    intro r c h
    have e1 : ∑ s, c s * g (η (h s)) = g (∑ s, g.symm (c s) * η (h s)) := by
      simp [map_sum, map_mul]
    have e2 : ∑ s, g.symm (c s) * η (h s) = constantCoeff (∑ s, g.symm (c s) • Ψ (h s)) := by
      simp [map_sum, smul_eq_C_mul, hF.ctr.const]
    have hbd : IsBounded (∑ s, g.symm (c s) • Ψ (h s)) :=
      hasBoundedCoeffs_sum_smul _ _ fun s => ⟨_, hF.ctr.contr (h s)⟩
    have e3 := hg.2.2 r (fun s => g.symm (c s)) h
    simp only [AlgEquiv.apply_symm_apply] at e3
    rw [e1, giso, e2, ← hull_supNorm, e3, ← coeff_zero_eq_constantCoeff_apply]
    exact norm_coeff_le_supNorm hbd 0
  let E := MonoidAlgebra.lift P (GlobalFrames.series m P) L (H.ex : L →* GlobalFrames.series m P)
  let T := MonoidAlgebra.lift P P L (((g : P →+* P) : P →* P).comp (η : L →* P))
  have bound : ∀ z : MonoidAlgebra P L, ‖T z‖ ≤ supNorm (E z) := by
    intro z
    have hk := key _ (fun i => z.coeff (z.coeff.support.equivFin.symm i))
      (fun i => z.coeff.support.equivFin.symm i)
    simp only [T, E, MonoidAlgebra.lift_apply, Finsupp.sum]
    rw [sum_fin_eq z.coeff.support, sum_fin_eq z.coeff.support]
    simpa [smul_eq_mul] using hk
  choose c hc using fun l => Finsupp.mem_span_range_iff_exists_finsupp.1 (X_mem_span H l)
  let z : Fin m → MonoidAlgebra P L := fun l => MonoidAlgebra.ofCoeff (c l)
  have hEz : ∀ l, E (z l) = X l := fun l => by
    simp only [E, MonoidAlgebra.lift_apply]; exact hc l
  set b : Fin m → P := fun l => T (z l)
  have hb : ∀ l, ‖b l‖ ≤ 1 := fun l => by
    have := bound (z l); rwa [hEz, supNorm_X] at this
  have hE : ∀ q : MvPolynomial (Fin m) P, E (MvPolynomial.aeval z q) = (q : GlobalFrames.series m P) := by
    intro q
    have : E.comp (MvPolynomial.aeval z) = MvPolynomial.coeToMvPowerSeries.algHom P := by
      apply MvPolynomial.algHom_ext
      intro l
      rw [AlgHom.comp_apply, MvPolynomial.aeval_X, hEz]
      simp
    exact congrArg (fun F => F q) this
  have hT : ∀ q : MvPolynomial (Fin m) P, T (MvPolynomial.aeval z q) = MvPolynomial.eval b q := by
    intro q
    have : T.comp (MvPolynomial.aeval z) = MvPolynomial.aeval b := by
      apply MvPolynomial.algHom_ext
      intro l
      rw [AlgHom.comp_apply, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    rw [← AlgHom.comp_apply, this]; rfl
  refine ⟨b, hb, fun h => ?_⟩
  rw [← sub_eq_zero]
  refine eq_zero_of_norm_lt (B := 2) fun ε hε => ?_
  obtain ⟨q, hq, -⟩ := exists_polynomial_approx (H.restr h) hε
  have hs : supNorm (H.ex h - (q : GlobalFrames.series m P)) ≤ ε := supNorm_le_of_lt hε hq
  have hRq : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (H.ex h - (q : GlobalFrames.series m P)) := isRestricted_sub (H.restr h) (isRestricted_coe q)
  have t1 : T (MonoidAlgebra.single h 1 - MvPolynomial.aeval z q) = g (η h) - MvPolynomial.eval b q := by
    rw [map_sub, hT, MonoidAlgebra.lift_single, one_smul]; rfl
  have t2 : E (MonoidAlgebra.single h 1 - MvPolynomial.aeval z q) = H.ex h - (q : GlobalFrames.series m P) := by
    rw [map_sub, hE, MonoidAlgebra.lift_single, one_smul]; rfl
  have n1 := bound (MonoidAlgebra.single h 1 - MvPolynomial.aeval z q)
  rw [t1, t2] at n1
  have e4 : evalAt b (H.ex h) - MvPolynomial.eval b q = evalAt b (H.ex h - (q : GlobalFrames.series m P)) := by
    rw [← evalAt_coe, sub_eq_iff_eq_add, ← evalAt_add hb hRq (isRestricted_coe q), sub_add_cancel]
  have n2 := norm_evalAt_le hb (IsRestricted.hasBoundedCoeffs hRq)
  rw [← e4] at n2
  have e5 : g (η h) - evalAt b (H.ex h) =
      (g (η h) - MvPolynomial.eval b q) - (evalAt b (H.ex h) - MvPolynomial.eval b q) := by ring
  rw [e5]
  calc _ ≤ ‖g (η h) - MvPolynomial.eval b q‖ + ‖evalAt b (H.ex h) - MvPolynomial.eval b q‖ :=
        norm_sub_le _ _
    _ ≤ ε * 2 := by linarith

end

end Desingularization.SemistableReduction.RegularModels.HullDynamics.HullPoints
