import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.WindowTruncation
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesTruncation

open MvPowerSeries NNReal

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem map_distinguishedPowerSeries {n : ℕ} (ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O)
    (π₀ : O) (h : MvPowerSeries (Fin n) (WittVector p O)) :
    ψ (distinguishedPowerSeries π₀ h) = (p : WittVector p O) - WittVector.teichmuller p π₀ * ψ h := by
  simp only [distinguishedPowerSeries, map_sub, map_mul, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]

theorem teichmuller_mem_of_v_le (V : PerfectCompleteValuation p O) (a c : O) (hca : V.v c ≤ V.v a)
    (J : Ideal (WittVector p O))
    (ha : WittVector.teichmuller p a ∈ J) : WittVector.teichmuller p c ∈ J := by
  obtain ⟨b, rfl⟩ := V.dvd_of_le c a hca
  rw [map_mul]; exact J.mul_mem_right _ ha

theorem map_mem_span_teichmuller_p_of_untiltNorm_le (V : PerfectCompleteValuation p O) (hN : UntiltNormIsValuation V) (hD : IsDistinguishedSubTeichmuller V) {n : ℕ}
    (π₀ a : O) (h f : MvPowerSeries (Fin n) (WittVector p O)) (hπ₀ : V.v π₀ < 1)
    (hπa : V.v π₀ ≤ V.v a)
    (ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O)
    (hf : untiltNorm V (ψ (distinguishedPowerSeries π₀ h)) (ψ f) ≤ V.v a) :
    ψ f ∈ Ideal.span ({WittVector.teichmuller p a, (p : WittVector p O)} : Set (WittVector p O)) := by
  have hd : IsDistinguished V (ψ (distinguishedPowerSeries π₀ h)) := by rw [map_distinguishedPowerSeries]; exact hD π₀ (ψ h) hπ₀
  have h1 := ((hN _ hd).2.2.2.1 (ψ f) a).1 hf
  refine (Ideal.span_le.2 ?_) h1
  intro x hx
  have ha : WittVector.teichmuller p a ∈
      Ideal.span ({WittVector.teichmuller p a, (p : WittVector p O)} : Set (WittVector p O)) :=
    Ideal.subset_span (Set.mem_insert _ _)
  have hp : (p : WittVector p O) ∈
      Ideal.span ({WittVector.teichmuller p a, (p : WittVector p O)} : Set (WittVector p O)) :=
    Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  rcases hx with rfl | hx
  · exact ha
  · rw [Set.mem_singleton_iff] at hx; subst hx
    rw [map_distinguishedPowerSeries]
    exact Ideal.sub_mem _ hp (Ideal.mul_mem_right _ _ (teichmuller_mem_of_v_le V a π₀ hπa _ ha))

theorem constantCoeff_aeval_teichmuller {n : ℕ} (ε : Fin n → O) (P : MvPolynomial (Fin n) (WittVector p O)) :
    WittVector.constantCoeff (MvPolynomial.aeval (fun i => WittVector.teichmuller p (ε i)) P) =
      MvPolynomial.eval ε (P.map WittVector.constantCoeff) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_comp_left, MvPolynomial.eval_map]
  congr 1

theorem dvd_constantCoeff_of_mem_span (a : O) (x : WittVector p O)
    (hx : x ∈ Ideal.span ({WittVector.teichmuller p a, (p : WittVector p O)} : Set (WittVector p O))) :
    a ∣ WittVector.constantCoeff x := by
  obtain ⟨y, z, rfl⟩ := Ideal.mem_span_pair.1 hx
  have hT : WittVector.constantCoeff (WittVector.teichmuller p a) = a := by
    rw [WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero]
  rw [map_add, map_mul, map_mul, map_natCast, CharP.cast_eq_zero, mul_zero, add_zero, hT]
  exact dvd_mul_left _ _

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesTruncation
