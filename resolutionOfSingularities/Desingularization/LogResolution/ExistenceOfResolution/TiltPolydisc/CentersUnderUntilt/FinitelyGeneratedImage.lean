import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.LiftOfTiltValuation
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.FinitelyGeneratedImage
section
section
universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.exists_scalar_image {Λ kb LL : Type u} [CommRing Λ] [Field kb] [Field LL] [Algebra kb LL] (M : Submonoid ℤ)
    [IsLocalization M Λ] (g : Λ →+* LL) (r : Λ) : ∃ a : kb, algebraMap kb LL a = g r := by
  obtain ⟨⟨n, m⟩, rfl⟩ := IsLocalization.mk'_surjective M r
  have hs := IsLocalization.mk'_spec Λ n m
  have hm : g (algebraMap ℤ Λ (m : ℤ)) ≠ 0 := ((IsLocalization.map_units Λ m).map g).ne_zero
  have e1 : ∀ t : ℤ, g (algebraMap ℤ Λ t) = (t : LL) := fun t => by
    rw [← RingHom.comp_apply]; exact eq_intCast _ t
  rw [e1] at hm
  refine ⟨(n : kb) / ((m : ℤ) : kb), ?_⟩
  rw [map_div₀, map_intCast, map_intCast, div_eq_iff hm]
  have := congrArg g hs
  rw [map_mul, e1, e1] at this
  exact this.symm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.exists_fg_image {Λ kb S' LL : Type u} [CommRing Λ] [Field kb] [CommRing S'] [Field LL] [Algebra kb LL]
    (M : Submonoid ℤ) [IsLocalization M Λ] (algΛ' : Λ →+* S') (hft : algΛ'.FiniteType) (β : S' →+* LL)
    (hkb : ∀ a : kb, ∃ n : ℕ, (n : kb) = a) :
    ∃ Aψ : Subalgebra kb LL, Aψ.FG ∧ ∀ x, x ∈ Aψ ↔ ∃ y, β y = x := by
  classical
  letI := algΛ'.toAlgebra
  haveI : Algebra.FiniteType Λ S' := hft
  obtain ⟨s, hs⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra Λ S').FG)
  let Rβ : Subalgebra kb LL :=
    { toSubsemiring := β.rangeS
      algebraMap_mem' := fun a => by
        obtain ⟨n, rfl⟩ := hkb a
        exact ⟨n, by rw [map_natCast, map_natCast]⟩ }
  refine ⟨Algebra.adjoin kb ((s.image β : Finset LL) : Set LL), ⟨s.image β, rfl⟩, fun x => ⟨fun hx => ?_, ?_⟩⟩
  · have hle : Algebra.adjoin kb ((s.image β : Finset LL) : Set LL) ≤ Rβ := by
      rw [Algebra.adjoin_le_iff]
      intro y hy
      obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hy
      exact ⟨t, rfl⟩
    exact hle hx
  · rintro ⟨y, rfl⟩
    have hy : y ∈ Algebra.adjoin Λ (s : Set S') := by rw [hs]; exact Algebra.mem_top
    induction hy using Algebra.adjoin_induction with
    | mem t ht => exact Algebra.subset_adjoin (Finset.mem_coe.2 (Finset.mem_image_of_mem β ht))
    | algebraMap r =>
      obtain ⟨a, ha⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.exists_scalar_image (kb := kb) M (β.comp algΛ') r
      rw [show algebraMap Λ S' r = algΛ' r from rfl, ← RingHom.comp_apply, ← ha]
      exact Subalgebra.algebraMap_mem _ a
    | add a b _ _ ha hb => rw [map_add]; exact Subalgebra.add_mem _ ha hb
    | mul a b _ _ ha hb => rw [map_mul]; exact Subalgebra.mul_mem _ ha hb

end
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.FinitelyGeneratedImage
