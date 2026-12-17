import LargeCharacteristic.LimitLemma.Hasse.ExpansionHasse

noncomputable section

namespace LargeCharacteristic

namespace LimitLemma

open MvPowerSeries
open scoped ENNReal NNReal

universe u

namespace NuHasse

open ExpansionSmall ExpansionHasse

variable {p n : ℕ} (S : Setting.{u} p n)

theorem maxWeight_nonneg : 0 ≤ S.maxWeight :=
  Real.iSup_nonneg fun i => S.centre.nonneg i

theorem le_maxWeight (s : Fin n) : S.centre.w s ≤ S.maxWeight :=
  le_ciSup (Set.finite_range _).bddAbove s

theorem constantCoeff_constantCoeff_eq_zero {Xc : Fin n → S.Lam} (hX : S.IsCoordinates Xc)
    (j : Fin n) : PowerSeries.constantCoeff (constantCoeff (Xc j)) = 0 := by
  have h1 := hX.mem_maximalIdeal j
  rw [mem_seriesMaximalIdeal] at h1
  rw [← h1]
  simp [Setting.red]

theorem nuK_le_nuK_hasseDerivRing (hio : S.IsExpansion S.io)
    (hExp : ∀ S' : Setting.{u} p n, ∃ φ, S'.IsExpansion φ)
    (hDVR : IsDiscreteValuationRing (integralClosure (PowerSeries S.k) S.K'))
    {Xc : Fin n → S.Lam} (hX : S.IsCoordinates Xc) (hpar : IsParameters (S.recentred Xc))
    (φ : S.Lam ≃ₐ[PowerSeries S.k] S.Lam) (hφ : ∀ i, φ (X i) = Xc i) (μ : Fin n →₀ ℕ)
    (g : S.Lam) :
    S.nuK g ≤ S.nuK (φ (hasseDerivRing μ (φ.symm g))) +
      ENNReal.ofReal (S.maxWeight * μ.degree) := by
  classical
  have := hDVR
  have hM : ⨅ i, (IsLocalRing.maximalIdeal (Oint S)) ^ i = ⊥ :=
    Ideal.iInf_pow_eq_bot_of_isLocalRing _ (Ideal.IsMaximal.ne_top inferInstance)
  choose zc hzc ezc using ev_mem_maximalIdeal hio hX
  let S' : Setting.{u} p n :=
    { S with
      xi := fun i => S.ev (Xc i)
      xi_isIntegral := fun i => by
        show IsIntegral _ (S.ev (Xc i))
        rw [← ezc i]
        exact (mem_integralClosure_iff _ _).1 (zc i).2
      xi_nonunit := fun i y hy => by
        show S.ev (Xc i) * y ≠ 1
        rw [← ezc i]
        exact mul_ne_one_of_mem_maximalIdeal S (hzc i) y hy }
  obtain ⟨E, hE⟩ := hExp S'
  have hEC : ∀ a, E (C a) = C (algebraMap (PowerSeries S.k) S.K' a) := hE.apply_C
  have hEX : ∀ i, E (X i) = C (S.ev (Xc i)) + X i := hE.apply_X
  have hEint : ∀ g e, IsIntegral (PowerSeries S.k) (coeff e (E g)) := hE.isIntegral_coeff
  have hcomm := expansion_hasseDerivRing S hM (c := fun i => S.ev (Xc i))
    (fun i => ⟨zc i, hzc i, ezc i⟩) E hEC hEX hEint
  obtain ⟨ψ, hψ⟩ := FormalInverseFunction.isStraightenable_of_isParameters hpar
  have hρX : ∀ i, ψ.symm (X i) = S.recentred Xc i := fun i => by
    rw [← hψ i, AlgEquiv.symm_apply_apply]
  have hφC : ∀ a, φ (C a) = C a := fun a => by
    have h1 := φ.commutes a
    rwa [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply] at h1
  have hρsmall : ∀ i, ψ.symm (X i) ∈ Small S (IsLocalRing.maximalIdeal (Oint S)) 0 := fun i => by
    rw [hρX, Setting.recentred, ← ezc i]
    exact sub_mem (io_mem_small_zero hio _ _) (C_mem_small_zero S _ (zc i))
  have huniq : (ψ.symm : S.BB →+* S.BB).comp E = S.io.comp (φ : S.Lam →+* S.Lam) := by
    refine ringHom_ext_of_filtration _ _ (Small S (IsLocalRing.maximalIdeal (Oint S)))
      ?_ ?_ ?_ ?_ ?_
    · intro a
      show ψ.symm (E (C a)) = S.io (φ (C a))
      rw [hEC, algEquiv_C, hφC, hio.apply_C]
    · intro j
      show ψ.symm (E (X j)) = S.io (φ (X j))
      rw [hEX, map_add, algEquiv_C, hρX, hφ, Setting.recentred]
      abel
    · intro f
      show ψ.symm (E f) - S.io (φ f) ∈ _
      exact sub_mem (algEquiv_mem_small_zero S _ ψ.symm hρsmall
        ((mem_small_zero_iff S).2 (hEint f))) (io_mem_small_zero hio _ _)
    · intro N j x hx
      show S.io (φ (X j)) * x ∈ _
      rw [hφ]
      have h1 := mul_mem_small S
        (io_mem_small_one hio (constantCoeff_constantCoeff_eq_zero S hX j)) hx
      rwa [add_comm] at h1
    · exact fun x hx => eq_zero_of_forall_mem_small S hM hx
  have h1 : ∀ f, S.io (φ f) = ψ.symm (E f) := fun f => (RingHom.congr_fun huniq f).symm
  have e1 : S.io g = ψ.symm (E (φ.symm g)) := by rw [← h1, φ.apply_symm_apply]
  have e2 : S.io (φ (hasseDerivRing μ (φ.symm g))) =
      ψ.symm (hasseDeriv μ (ψ.symm.symm (S.io g))) := by
    rw [h1, hcomm, e1, AlgEquiv.symm_apply_apply, HasseRing.hasseDerivRing_eq_hasseDeriv]
  show S.centre.value (S.io g) ≤ S.centre.value (S.io (φ (hasseDerivRing μ (φ.symm g)))) + _
  rw [e2]
  exact CentreLeibniz.value_le_value_conj_hasseDeriv_add S.centre ψ.symm (maxWeight_nonneg S)
    (le_maxWeight S) μ (S.io g)

end NuHasse

end LimitLemma

end LargeCharacteristic

end
