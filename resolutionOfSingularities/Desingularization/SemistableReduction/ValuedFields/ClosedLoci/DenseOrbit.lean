import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.XiParameter
open scoped NNReal Cardinal
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.HullDensity

lemma basisChange_det {σ : Type} {F : Type u} [NormedField F] [IsUltrametricDist F] {d : ℕ}
    (A : Matrix (Fin d) (Fin d) (MvPowerSeries σ F)) (hA : ∀ a b, changeOfBasis 1 (A a b)) : changeOfBasis 1 A.det := by
  rw [Matrix.det_apply]
  refine coeffBounded_sum _ zero_le_one _ fun τ _ => ?_
  have hp : changeOfBasis 1 (∏ i, A (τ i) i) := coeffBounded_prod _ _ fun i _ => hA _ _
  rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> rw [h]
  · rwa [one_smul]
  · rw [Units.neg_smul, one_smul]
    exact hp.neg

lemma sum_regroup {Q M : Type*} [Field Q] [AddCommGroup M] [Module Q M] {r d : ℕ} (c : Fin r → Q)
    (D : Fin r → Fin d → Q) (T : Fin d → M) :
    ∑ s, c s • ∑ b, D s b • T b = ∑ b, (∑ s, c s * D s b) • T b := by
  simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]
  exact Finset.sum_comm

section
variable {k L P Q : Type u} [Field k] [Field L] [Algebra k L] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] [PerfectRing P p] {m : ℕ}
  [NormedField Q] [IsUltrametricDist Q]

theorem denseRange_orbit (hsph : Desingularization.SemistableReduction.RegularModels.GeometricFields.IsSphericallyComplete P) (hon : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r)
    (G : GlobalFrames.GlobalFrame p m P) [CharP G.E p]
    (Ψ : L →ₐ[k] MvPowerSeries (Fin m) P) (hΨb : ∀ h, IsBounded (Ψ h)) (hAtt : IsAttracting Ψ)
    (i : P →+* Q) (hi : iso i) (ξ : G.E →+* Q) (hξ : iso ξ)
    (hξc : ∀ c, ξ (G.ψ (algebraMap P G.O c)) = i c)
    (Ψ₁ : L → MvPowerSeries (Fin m) Q)
    (hΨ₁ : ∀ h I, coeff I (Ψ₁ h) = ξ (coeff I (G.taylor (G.ψ ⟨Ψ h, (G.O_eq _).2 (hΨb h)⟩))))
    {r₀ : ℕ} (c₀ : Fin r₀ → Q) (h₀ : Fin r₀ → L) :
    supNorm (∑ s, c₀ s • Ψ₁ (h₀ s)) = supNorm (∑ s, c₀ s • map i (Ψ (h₀ s))) := by
  classical
  obtain ⟨d, y'', D, -, h1, ho, hD⟩ := exists_orthonormalBasis hsph hon G.O G.O_eq G.E G.ψ G.iso (specialization Ψ) hAtt
    (fun s => Ψ (h₀ s)) (fun s => Submodule.subset_span ⟨h₀ s, rfl⟩) (fun s => hΨb _)
  let yO : Fin d → G.O := fun b => ⟨y'' b, (G.O_eq _).2 ⟨1, h1 b⟩⟩
  let T : Fin d → MvPowerSeries (Fin m) Q := fun b => map ξ (G.taylor (G.ψ (yO b)))
  have hΨ₁D : ∀ s, Ψ₁ (h₀ s) = ∑ b, i (D s b) • T b := by
    intro s
    have hO : (⟨Ψ (h₀ s), (G.O_eq _).2 (hΨb (h₀ s))⟩ : G.O) = ∑ b, D s b • yO b := by
      apply Subtype.ext
      show Ψ (h₀ s) = ((∑ b, D s b • yO b : G.O) : MvPowerSeries (Fin m) P)
      rw [hD s]
      simp [yO]
    ext I
    rw [hΨ₁, hO]
    simp only [map_sum, coeff_smul, T, coeff_map]
    simp only [Algebra.smul_def, map_mul, taylor_C (p := p) G.ψ G.taylor G.taylor_coeff, coeff_C_mul, hξc]
  have hΨ'D : ∀ s, map i (Ψ (h₀ s)) = ∑ b, i (D s b) • map i (y'' b) := by
    intro s
    rw [hD s]
    ext I
    simp [coeff_map, map_sum]
  simp only [hΨ₁D, hΨ'D]
  rw [sum_regroup, sum_regroup]
  have hT1 : ∀ b J, ‖coeff J (T b)‖ ≤ 1 := by
    intro b J
    simp only [T, coeff_map]
    rw [hξ]
    refine (G.taylor_le _ J).trans ?_
    rw [G.iso]
    exact supNorm_le zero_le_one (h1 b)
  have hy1 : ∀ b J, ‖coeff J (map i (y'' b))‖ ≤ 1 := by
    intro b J
    rw [coeff_map, hi]
    exact h1 b J
  obtain ⟨I, hI⟩ := exists_minor_isUnit d y'' h1 ho
  obtain ⟨N, hN⟩ := exists_nat_bound (p := p) I
  let Δ : Matrix (Fin d) (Fin d) G.O := Matrix.of fun a b => delta G.O_eq G.u N (yO b) (I a)
  have hTcoef : ∀ a b, coeff (I a) (T b) = ξ (G.ψ (Δ a b)) := by
    intro a b
    simp only [T, coeff_map]
    rw [coeff_taylor_psi (hO := G.O_eq) G.u_eq G.ψ G.taylor G.taylor_coeff G.taylor_unit N (yO b) (I a) (hN a)]
    rfl
  have hdetT : ‖(minor T I).det‖ = 1 := by
    have hmin : minor T I = ξ.mapMatrix (G.ψ.mapMatrix Δ) := by
      ext a b
      simp [minor, hTcoef]
    rw [hmin, ← RingHom.map_det, ← RingHom.map_det, hξ, G.iso]
    have hcoe : ((Δ.det : G.O) : MvPowerSeries (Fin m) P) =
        ((G.O.val : G.O →+* MvPowerSeries (Fin m) P).mapMatrix Δ).det := by
      rw [← RingHom.map_det]
      rfl
    rw [hcoe]
    have hcb : changeOfBasis 1 ((G.O.val : G.O →+* MvPowerSeries (Fin m) P).mapMatrix Δ).det :=
      basisChange_det _ fun a b => basisChange_delta (hO := G.O_eq) G.u_eq N (yO b) (h1 b) (I a)
    have hcc : constantCoeff ((G.O.val : G.O →+* MvPowerSeries (Fin m) P).mapMatrix Δ).det =
        (minor y'' I).det := by
      rw [RingHom.map_det]
      congr 1
      ext a b
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, minor, Matrix.of_apply, Δ]
      exact constantCoeff_delta (hO := G.O_eq) G.u_eq N (yO b) (I a) (hN a)
    apply le_antisymm (supNorm_le zero_le_one hcb)
    rw [← hI, ← hcc, ← coeff_zero_eq_constantCoeff_apply]
    exact norm_coeff_le_supNorm hcb.isBounded 0
  refine supNorm_eq_of_isOrthogonal T (fun b => map i (y'' b)) hT1 hy1 ?_ (isOrthogonal_map i hi y'' h1 ho) _
  intro c b
  obtain ⟨a, ha⟩ := le_of_isUnit_minor T I (fun a b => hT1 b (I a)) hdetT c b
  exact ⟨I a, ha⟩

end

end Desingularization.SemistableReduction.RegularModels.HullDynamics.HullDensity
