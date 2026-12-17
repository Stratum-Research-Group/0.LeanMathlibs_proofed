import Desingularization.LogResolution.ResolutionOverIntegers.RegularQuotients.CotangentLinearIndependence
open scoped BigOperators
open IsLocalRing

namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularQuotientsAndSymmetricAlgebras.RegularQuotientLocalFreeness

theorem free_localizedModule_of_local_generators_relations {A : Type*} [CommRing A] {M : Type*} [AddCommGroup M] [Module A M] (Q : Ideal A) [Q.IsPrime]
    {s : ℕ} (m : Fin s → M)
    (hgen : ∀ x : M, ∃ t ∉ Q, ∃ e : Fin s → A, t • x = ∑ i, e i • m i)
    (hind : ∀ α : Fin s → A, ∑ i, α i • m i = 0 → ∀ i, ∃ v ∉ Q, v * α i = 0) :
    Module.Free (Localization.AtPrime Q) (LocalizedModule Q.primeCompl M) := by
  classical
  set L := LocalizedModule.mkLinearMap Q.primeCompl M with hL
  let w : Fin s → LocalizedModule Q.primeCompl M := fun i => L (m i)
  have hli : LinearIndependent (Localization.AtPrime Q) w := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples Q.primeCompl Finset.univ g
    choose α hα using fun j => hb j (Finset.mem_univ j)
    have hsum : L (∑ j, α j • m j) = 0 := by
      have key : ∀ j, L (α j • m j) = (b : A) • (g j • w j) := by
        intro j
        rw [map_smul, ← algebraMap_smul (Localization.AtPrime Q) (α j), hα j, smul_assoc]
      rw [map_sum, Finset.sum_congr rfl (fun j _ => key j), ← Finset.smul_sum, hg, smul_zero]
    obtain ⟨u, hu⟩ := (IsLocalizedModule.eq_zero_iff Q.primeCompl L).mp hsum
    have hu' : ∑ j, ((u : A) * α j) • m j = 0 := by
      rw [← hu, Submonoid.smul_def, Finset.smul_sum]
      simp_rw [smul_smul]
    obtain ⟨v, hv, hvα⟩ := hind _ hu' i
    have h0 : algebraMap A (Localization.AtPrime Q) (α i) = 0 := by
      rw [IsLocalization.map_eq_zero_iff Q.primeCompl]
      exact ⟨⟨v * u, Q.primeCompl.mul_mem hv u.2⟩, by rw [← hvα]; simp only; ring⟩
    rw [hα i, Algebra.smul_def] at h0
    exact (IsLocalization.map_units (Localization.AtPrime Q) b).mul_right_eq_zero.mp h0
  have hsp : ⊤ ≤ Submodule.span (Localization.AtPrime Q) (Set.range w) := by
    intro x _
    induction x using LocalizedModule.induction_on with
    | h x t =>
    obtain ⟨t0, ht0, e, he⟩ := hgen x
    have ht0' : t0 ∈ Q.primeCompl := ht0
    have h1 : LocalizedModule.mk x t =
        (Localization.mk (1 : A) (t * ⟨t0, ht0'⟩) : Localization.AtPrime Q) • L (t0 • x) := by
      rw [hL, LocalizedModule.mkLinearMap_apply, LocalizedModule.mk_smul_mk, one_smul, mul_one]
      exact (LocalizedModule.mk_cancel_common_right t ⟨t0, ht0'⟩ x).symm
    rw [h1, he, map_sum]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ => ?_)
    rw [map_smul, ← algebraMap_smul (Localization.AtPrime Q) (e j)]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  exact Module.Free.of_basis (Module.Basis.mk hli hsp)

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularQuotientsAndSymmetricAlgebras.RegularQuotientLocalFreeness
