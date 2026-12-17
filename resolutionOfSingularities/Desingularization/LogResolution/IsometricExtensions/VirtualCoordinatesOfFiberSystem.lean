import Desingularization.LogResolution.IsometricExtensions.ApproximationBySpan
import Desingularization.LogResolution.IsometricExtensions.PBasisTwistedDerivation
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

universe u
namespace Desingularization.LogResolution.FiberSystems.VirtualCoordinateFiberSystem

section
variable {k : Type u} [Field k] {L P : Type u} [Field L] [Algebra k L] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [hp : Fact p.Prime] {m : ℕ}
  {y : Fin m → L} {η : L →ₐ[k] P} {Ψ : L →ₐ[k] MvPowerSeries (Fin m) P}

theorem isVirtualCoordinates_of_isFiberSystem [CharP k p] (hf : IsFiberSystem ⊥ y η Ψ) (hrel : IsRelativePBasis (⊥ : IntermediateField k L) y)
    (Φ : L →ₐ[k] MvPowerSeries (Fin m) P) (hVC : Desingularization.NonarchimedeanAnalysis.IsVirtualCoordinates p η Φ) : Desingularization.NonarchimedeanAnalysis.IsVirtualCoordinates p η Ψ := by
  classical
  obtain ⟨l, τ0, hτ0, hτ0T⟩ := Desingularization.LogResolution.FiberSystems.TwistedDerivationPBasis.exists_isPBasis_of_isRelativePBasis_bot p hrel
  have hΦf : IsFiberSystem ⊥ y η Φ := Desingularization.LogResolution.FiberSystems.TwistedDerivationPBasis.isFiberSystem_of_isVirtualCoordinates_of_isPBasis p hVC y τ0 hτ0 hτ0T
  obtain ⟨τ, hτ, hτe⟩ := hΦf.univ P (AlgHom.id k P) (fun x => rfl) (Fin m) Ψ
    (by rw [AlgHom.id_comp]; exact hf.ctr)
  have hτe' : ∀ h, Ψ h = subst τ (Φ h) := fun h => by rw [hτe h]; congr 1
  obtain ⟨τ', hτ', hτ'e⟩ := hf.univ P (AlgHom.id k P) (fun x => rfl) (Fin m) Φ
    (by rw [AlgHom.id_comp]; exact hΦf.ctr)
  have hτ'e' : ∀ h, Φ h = subst τ' (Ψ h) := fun h => by rw [hτ'e h]; congr 1
  have hτ1 : ∀ c, HasOrderAtLeast 1 (τ c) := fun c => hasOrderAtLeast_one_iff.2 (hτ c).2
  have hτ'1 : ∀ c, HasOrderAtLeast 1 (τ' c) := fun c => hasOrderAtLeast_one_iff.2 (hτ' c).2
  have hs := hasSubst_of_hasOrderAtLeast_one hτ1
  have hinv : ∀ c, subst τ (τ' c) = X c := by
    set E : Fin m → MvPowerSeries (Fin m) P := fun c => Ψ (y c) - C (η (y c)) with hEdef
    have hE0 : ∀ c, constantCoeff (E c) = 0 := fun c => by simp [hEdef, hf.ctr.const]
    set A : Matrix (Fin m) (Fin m) P := Matrix.of fun c l => coeff (Finsupp.single l 1) (E c)
      with hAdef
    have hE1 : ∀ c l, coeff (Finsupp.single l 1) (E c) = A c l := fun _ _ => rfl
    have hdet : A.det ≠ 0 := by
      have : A.det = Desingularization.LogResolution.FiberSystems.jacobianAtOrigin (fun a => Ψ (y a)) := by
        unfold Desingularization.LogResolution.FiberSystems.jacobianAtOrigin; congr 1; ext c l; simp [hAdef, hEdef, coeff_C]
      rw [this]; exact hf.et
    have hAB : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.2 hdet)
    have hρ : ∀ c, HasOrderAtLeast 1 (subst τ (τ' c)) := fun c => hasOrderAtLeast_subst hτ1 _ (hτ'1 c)
    have := eq_X_of_subst_eq_self hE0 hE1 hAB hρ (fun c => by
      simp only [hEdef]
      rw [subst_sub (hasSubst_of_hasOrderAtLeast_one hρ), subst_C,
        ← subst_comp_subst_apply (hasSubst_of_hasOrderAtLeast_one hτ'1) hs, ← hτ'e', ← hτe'])
    exact fun c => congrFun this c
  refine ⟨hf.ctr.const, hf.ctr.contr, fun N mm c hc => ?_⟩
  have hm : 0 < m := mm.pos
  set D := p ^ N with hDdef
  have hD : 0 < D := pow_pos hp.out.pos N
  set K := m * D with hKdef
  have hK : 0 < K := Nat.mul_pos hm hD
  set c1 : ℝ := c ^ (1 / (K : ℝ)) with hc1def
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hc1 : 1 < c1 := Real.one_lt_rpow hc (by positivity)
  have hc1K : c1 ^ K = c := by
    rw [hc1def, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith), one_div_mul_cancel hKr.ne',
      Real.rpow_one]
  have hX : ∀ l, IsApproxBySpan Φ η c1 K (X l) := fun l => by
    obtain ⟨r, h, a, ha, hord⟩ := exists_hasOrderAtLeast_X_sub_sum hVC l K c1 hc1
    refine ⟨_, ⟨r, h, a, ha, rfl⟩, ?_⟩
    have := hord.neg; rwa [neg_sub] at this
  have hmon : ∀ J : Fin m →₀ ℕ, J.degree ≤ K → IsApproxBySpan Φ η c K (monomial J (1 : P)) := by
    intro J hJ
    rw [MvPowerSeries.monomial_one_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    have := isApproxBySpan_prod Finset.univ (fun l => c1 ^ J l) (fun l => X l ^ J l) (fun l => by positivity)
      (fun l _ => isApproxBySpan_pow (by linarith) (hX l) (J l))
    rw [Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_eq_sum] at this
    exact isApproxBySpan_mono ((pow_le_pow_right₀ hc1.le hJ).trans hc1K.le) this
  set S := (Finsupp.finite_of_degree_lt (σ := Fin m) K).toFinset with hSdef
  have hmemS : ∀ J, J ∈ S ↔ J.degree < K := fun J => by simp [hSdef]
  set W0 : MvPowerSeries (Fin m) P := ∑ J ∈ S, coeff J (τ' mm) • monomial J (1 : P) with hW0def
  have hW0 : IsApproxBySpan Φ η c K W0 :=
    isApproxBySpan_sum S (by linarith) _ fun J hJ => isApproxBySpan_smul_of_norm_le_one ((hτ' mm).1 J) (hmon J ((hmemS J).1 hJ).le)
  have hW0σ : HasOrderAtLeast K (W0 - τ' mm) := fun I hI => by
    rw [map_sub, hW0def, map_sum]
    simp only [coeff_smul, coeff_monomial, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq, if_pos ((hmemS I).2 hI), sub_self]
  obtain ⟨W, ⟨r, h, a, ha, rfl⟩, hW⟩ := hW0
  refine ⟨r, h, a, ha, fun I hI => ?_⟩
  have hord : HasOrderAtLeast K ((∑ s, a s • Φ (h s)) - τ' mm) := by
    have := hW.add hW0σ; rwa [sub_add_sub_cancel] at this
  have hsub : HasOrderAtLeast K ((∑ s, a s • Ψ (h s)) - X mm) := by
    have := hasOrderAtLeast_subst hτ1 _ hord
    rw [subst_sub hs, hinv, ← substAlgHom_apply hs, map_sum] at this
    simp only [map_smul, substAlgHom_apply, ← hτe'] at this
    exact this
  have hdeg : I.degree < K := by
    rw [Finsupp.degree_eq_sum, hKdef]
    calc ∑ l, I l < ∑ _l : Fin m, D :=
          Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.2 ⟨mm⟩) fun l _ => hI l
      _ = m * D := by simp
  have := hsub I hdeg
  rwa [map_sub, sub_eq_zero] at this

end

end Desingularization.LogResolution.FiberSystems.VirtualCoordinateFiberSystem
