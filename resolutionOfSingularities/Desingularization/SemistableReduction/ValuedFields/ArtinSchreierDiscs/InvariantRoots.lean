import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.InvariantSubalgebra
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.Rescaling
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AffineSemistableModels Desingularization.SemistableReduction.RegularModels.UniversalSplitting

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j + 1 ≤ n}
  {Y : ChartDatum p η t (j + 1) hj .flat} {W : FlowDatum Y} (Z : InitialData W)

lemma inclusion_mem_submonoid (x : Y.T.K') : Z.E.i (x : P) ∈ Z.N₀ := by
  rw [Z.N₀_eq]; exact ⟨x, Y.T.le₂ x.2, rfl⟩

lemma kappa_linear (x c : Y.T.K')
    (hψ : W.ψ x = PowerSeries.C x + PowerSeries.C c * PowerSeries.X) :
    Z.κ x = Z.E.i (x : P) - Z.E.i (c : P) * (Z.b₀ : Z.E.Q) := by
  set a' : Z.N₀ := ⟨_, inclusion_mem_submonoid Z x⟩
  set c' : Z.N₀ := ⟨_, inclusion_mem_submonoid Z c⟩
  have hbC : ∀ z : Z.N₀, IsBounded (PowerSeries.C z : PowerSeries Z.N₀) := fun z => hasBoundedCoeffs_C z
  have hbX : IsBounded (PowerSeries.X : PowerSeries Z.N₀) := hasBoundedCoeffs_X ()
  let fa : {f : PowerSeries Z.N₀ // IsBounded f} := ⟨PowerSeries.C a', hbC a'⟩
  let fc : {f : PowerSeries Z.N₀ // IsBounded f} := ⟨PowerSeries.C (-c'), hbC (-c')⟩
  let fX : {f : PowerSeries Z.N₀ // IsBounded f} := ⟨PowerSeries.X, hbX⟩
  let fcX : {f : PowerSeries Z.N₀ // IsBounded f} := ⟨PowerSeries.C (-c') * PowerSeries.X,
    hasBoundedCoeffs_mul (hbC _) hbX⟩
  let f : {f : PowerSeries Z.N₀ // IsBounded f} :=
    ⟨PowerSeries.C a' + PowerSeries.C (-c') * PowerSeries.X,
      hasBoundedCoeffs_add (hbC _) (hasBoundedCoeffs_mul (hbC _) hbX)⟩
  have hκ : Z.κ x = Z.Z.ζ f := by
    refine Z.κ_eq x f fun m => ?_
    rw [hψ]
    rcases m with _ | _ | m
    · simp [f, a']
    · simp [f, c']
    · simp [f]
  rw [hκ, Z.Z.add fa fcX f rfl, Z.Z.mul fc fX fcX rfl, Z.Z.cst a' fa rfl, Z.Z.cst (-c') fc rfl,
    Z.b₀_eq fX rfl]
  simp [a', c', sub_eq_add_neg]

lemma kappa_invariant (x : Y.T.K') (hψ : W.ψ x = PowerSeries.C x) : Z.κ x = Z.E.i (x : P) := by
  have := kappa_linear Z x 0 (by rw [hψ, map_zero, zero_mul, add_zero])
  rw [this]; simp

lemma kappa_lambda : Z.κ W.lam = Z.E.i (W.lam : P) := kappa_invariant Z _ (W.point_invariant _ W.lam_mem.1)

lemma shift_mem : η (pointSection t hj) ∈ Y.T.K' := by
  apply Y.T.B₀_le
  rw [Y.B₀_eq]
  exact IntermediateField.subset_adjoin k _ ⟨Fin.castLE hj (Fin.last j), by simp, rfl⟩

lemma kappa_shift : Z.κ ⟨_, shift_mem (Y := Y)⟩ =
    Z.E.i (η (pointSection t hj)) - Z.E.i (W.lam : P) * (Z.b₀ : Z.E.Q) :=
  kappa_linear Z _ _ (W.mv _ rfl)

lemma kappa_zero (x : Y.T.K') (h : K) (hh : h ∈ chartBasis k t j) (hx : (x : P) = η h) :
    Z.κ x = Z.E.i (x : P) := kappa_invariant Z x (W.base_invariant x h hh hx)

lemma frobenius_iterate_perfect {F : Type*} [CommRing F] {S : Set F} (hperf : ∀ x ∈ S, ∃ y ∈ S, y ^ p = x) :
    ∀ (M : ℕ), ∀ x ∈ S, ∃ y ∈ S, y ^ p ^ M = x := by
  intro M
  induction M with
  | zero => intro x hx; exact ⟨x, hx, by simp⟩
  | succ M ih =>
    intro x hx
    obtain ⟨y, hy, rfl⟩ := ih x hx
    obtain ⟨z, hz, rfl⟩ := hperf y hy
    exact ⟨z, hz, by rw [← pow_mul, pow_succ']⟩

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j + 1 ≤ n}
  {Y : ChartDatum p η t (j + 1) hj .flat} {W : FlowDatum Y} {Z : InitialData W}
  {T : Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ReductionSetting p (Z.E.i.comp η) n 1 (j + 1)} (hT : Z.CompatibleSetting T)
include hT

lemma kappa_mem (x : Y.T.K') : Z.κ x ∈ T.K' := by rw [hT.K']; exact ⟨x, rfl⟩

lemma kappa_mem_integralClosure (x : Y.T.K') : Z.κ x ∈ subalgebra T := extension_le_subalgebra T (kappa_mem hT x)

lemma constant_mem_integralClosure : (Z.b₀ : Z.E.Q) ∈ subalgebra T := by
  have hlam : (W.lam : P) ≠ 0 := fun h => W.lam_mem.2 (Subtype.ext h)
  have hilam : Z.E.i (W.lam : P) ≠ 0 := fun h => hlam (by
    have := Z.E.iso (W.lam : P); rw [h, norm_zero] at this; exact norm_eq_zero.1 this.symm)
  have e : (Z.b₀ : Z.E.Q) =
      ((Z.E.i.comp η) (pointSection t hj) - Z.κ ⟨_, shift_mem (Y := Y)⟩) * (Z.κ W.lam)⁻¹ := by
    rw [kappa_shift, kappa_lambda]; simp only [AlgHom.comp_apply]; field_simp; ring
  rw [e]
  refine (subalgebra T).mul_mem ((subalgebra T).sub_mem (eta_mem_subalgebra T _) (kappa_mem_integralClosure hT _)) ?_
  rw [← map_inv₀]; exact kappa_mem_integralClosure hT _

lemma lambda_mem_roots (M : ℕ) : ∃ y ∈ subalgebra T, y ^ p ^ M = Z.E.i (W.lam : P) := by
  obtain ⟨y, hy, hyx⟩ := frobenius_iterate_perfect (p := p) (S := (Y.T.P₀ : Set P)) Y.T.P₀_perf M _ W.lam_mem.1
  refine ⟨Z.E.i y, ?_, by rw [← map_pow, hyx]⟩
  have := kappa_invariant Z ⟨y, Y.T.le₁ hy⟩ (W.point_invariant _ hy)
  rw [← this]; exact kappa_mem_integralClosure hT _

end

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.Rescaling
